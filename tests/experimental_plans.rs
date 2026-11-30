//! The plan interface's own laws: independence, commands in order, the product of `each!`.
// This file uses std's iterators and collections, not the crate's.
// The experimental module puts its contracts on the loop that runs the
// requests, not on the iterators that feed it, so the iterators need none.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]
#![cfg(feature = "experimental")]
#[path = "../examples/experimental_plans.rs"]
mod plans;
use machines::nonblocking::experimental::*;
use machines::push_based::{ended, Faucet};
use plans::{chained, price_order, Got, Mock, Req};

/// A bin that answers the newest request first, and runs the effect only then: the worst
/// case for anything that depends on order.
struct NewestFirst<W, R>(W, Vec<(Seq, R)>);
impl<W, R: Request<W>> SinBin<(Seq, R), (Seq, R::Got)> for NewestFirst<W, R> {
    fn start(&mut self, r: (Seq, R)) {
        self.1.push(r)
    }
    fn next(&mut self) -> Option<(Seq, R::Got)> {
        self.1.pop().map(|(seq, r)| (seq, r.answered_by(&self.0)))
    }
}

#[test]
fn asks_that_do_not_use_each_other_are_in_flight_together() {
    let mut cx = Cx::<Req, Got>::default();
    let mut st = price_order::start(vec![3, 1, 4]);
    assert_eq!(price_order::run(&mut st, &mut cx), None);
    assert_eq!(
        cx.requests().len(),
        4,
        "one stock check and three prices, before any answer"
    );
    assert_eq!(
        price_order::at(&st),
        format!(
            "in_stock = ask!(Stock), line {}",
            line_of("let in_stock = ask!(")
        )
    );
}

#[test]
fn an_ask_that_uses_an_answer_waits_for_it() {
    let mut cx = Cx::<Req, Got>::default();
    let mut st = chained::start(5);
    assert_eq!(chained::run(&mut st, &mut cx), None);
    let first = cx.requests();
    assert_eq!(first.len(), 1);
    first
        .into_iter()
        .for_each(|(slot, r, _)| cx.file(slot, r.answered_by(&Mock)));
    assert_eq!(chained::run(&mut st, &mut cx), None);
    assert_eq!(
        cx.requests().len(),
        1,
        "the second, now that the first is answered"
    );
}

#[test]
fn each_is_a_product_the_same_on_every_schedule_and_as_fast_as_its_slowest() {
    let skus = vec![3, 1, 4, 1, 5, 9, 2, 6];
    let want: u64 = skus.iter().map(|&s| u64::from(s) * 100 + 99).sum();
    (0..300).for_each(|seed| {
        let sim = Sim::new(Mock, seed, |_: &Req, rng: &mut Rng| 1 + rng.below(100));
        let clock = sim.clock();
        let (plans, asks) = Plans::start([(0, price_order::start(skus.clone()))]);
        let out = ended::<_, (Seq, Got)>(Effects::new(sim, asks).pump_into(plans));
        assert_eq!(out[&0].as_ref().ok(), Some(&(want, false)), "seed {seed}");
        assert!(
            clock.get() <= 100,
            "seed {seed}: took {} ms, the slowest of nine and not their sum",
            clock.get()
        );
    });
}

/// The line of the example's source that holds `text`: what a label names.
fn line_of(text: &str) -> usize {
    let source = include_str!("../examples/experimental_plans.rs");
    source
        .lines()
        .position(|l| l.contains(text))
        .expect("in the example")
        + 1
}

#[test]
fn the_graph_is_known_before_the_plan_runs() {
    let labels: Vec<&str> = price_order::STEPS.iter().map(|s| s.label).collect();
    assert_eq!(
        labels,
        [
            "start".to_string(),
            format!(
                "in_stock = ask!(Stock), line {}",
                line_of("let in_stock = ask!(")
            ),
            format!(
                "prices = each!(Price), line {}",
                line_of("let prices = each!(")
            )
        ]
    );
    assert!(price_order::STEPS[2].may_finish && price_order::STEPS[2].next.is_empty());
}

/// One world, a counter. `Next` changes it; `Peek` reads it.
mod ordered {
    use machines::nonblocking::experimental::*;
    #[derive(Clone, Debug, PartialEq)]
    pub struct Next(pub u32);
    #[derive(Clone, Debug, PartialEq)]
    pub struct Peek(pub u32);
    protocol! {
        #[derive(Clone, Debug, PartialEq)] pub enum Req;
        #[derive(Clone, Debug)] pub enum Got;
        pub trait World {
            command Next(Next) -> u32 = next;
            query Peek(Peek) -> u32 = peek;
        }
    }
    plan! {
        pub fn two() -> (u32, u32) in Req, Got {
            let a = ask!(Next(1));
            let b = ask!(Next(2));
            (a, b)
        }
        pub fn bump_then_peek() -> (u32, u32) in Req, Got {
            let n = ask!(Next(1));
            let seen = ask!(Peek(0));
            (n, seen)
        }
        pub fn peek_then_bump() -> (u32, u32) in Req, Got {
            let seen = ask!(Peek(0));
            let n = ask!(Next(1));
            (seen, n)
        }
    }
}
/// The same world, with `Next` wrongly declared a query.
mod mislabelled {
    use machines::nonblocking::experimental::*;
    #[derive(Clone, Debug, PartialEq)]
    pub struct Next(pub u32);
    protocol! {
        #[derive(Clone, Debug, PartialEq)] pub enum Req;
        #[derive(Clone, Debug)] pub enum Got;
        pub trait World {
            query Next(Next) -> u32 = next;
        }
    }
    plan! {
        pub fn two() -> (u32, u32) in Req, Got {
            let a = ask!(Next(1));
            let b = ask!(Next(2));
            (a, b)
        }
    }
}
#[derive(Default)]
struct Counter(std::cell::Cell<u32>);
impl Counter {
    fn bump(&self) -> u32 {
        self.0.set(self.0.get() + 1);
        self.0.get() - 1
    }
}
impl ordered::World for Counter {
    fn next(&self, _: ordered::Next) -> u32 {
        self.bump()
    }
    fn peek(&self, _: ordered::Peek) -> u32 {
        self.0.get()
    }
}
impl mislabelled::World for Counter {
    fn next(&self, _: mislabelled::Next) -> u32 {
        self.bump()
    }
}
fn run_one<P: Plan<Contract = machines::execution::Any, Races = Blind>>(
    p: P,
    world: Counter,
) -> P::Out
where
    P::Req: Request<Counter, Got = P::Got>,
    P::Out: Clone,
{
    let (plans, asks) = Plans::start([(0, p)]);
    let out = ended::<_, (Seq, P::Got)>(
        Effects::new(NewestFirst(world, Vec::new()), asks).pump_into(plans),
    );
    out[&0].as_ref().ok().cloned().expect("the plan finished")
}

#[test]
fn commands_reach_the_world_in_the_order_written_even_from_the_worst_bin() {
    assert_eq!(run_one(ordered::two::start(), Counter::default()), (0, 1));
    assert_eq!(
        run_one(ordered::bump_then_peek::start(), Counter::default()),
        (0, 1),
        "the query waited for the command"
    );
    assert_eq!(
        run_one(ordered::peek_then_bump::start(), Counter::default()),
        (0, 0),
        "the command waited for the query"
    );
}

#[test]
fn a_command_declared_a_query_is_reordered_and_the_test_of_both_orders_shows_it() {
    // The claim `query` makes is that order does not matter. Here it does, and the bin that
    // answers newest first shows it: the same plan, the other answer.
    assert_eq!(
        run_one(mislabelled::two::start(), Counter::default()),
        (1, 0)
    );
}

#[test]
fn every_plan_here_agrees_with_its_direct_form() {
    // The state machine and the body as written, on the same bin: newest first, and seeded.
    let skus = vec![3, 1, 4, 1, 5, 9, 2, 6];
    (0..200).for_each(|seed| {
        let lat = |_: &Req, r: &mut Rng| 1 + r.below(100);
        let (m, d) = (
            Sim::new(plans::Mock, seed, lat),
            Sim::new(plans::Mock, seed, lat),
        );
        let (dm, dd) = (
            traced(price_order::start(skus.clone()), m),
            direct(d, |cx, p| price_order::direct(cx, p, skus.clone())),
        );
        assert_eq!(dm, (Some(dd.0), dd.1), "seed {seed}");
        let (m, d) = (
            Sim::new(plans::Mock, seed, lat),
            Sim::new(plans::Mock, seed, lat),
        );
        let (dm, dd) = (
            traced(chained::start(seed as u32), m),
            direct(d, |cx, p| chained::direct(cx, p, seed as u32)),
        );
        assert_eq!(dm, (Some(dd.0), dd.1), "seed {seed}");
    });
    [
        (
            traced(
                ordered::two::start(),
                NewestFirst(Counter::default(), vec![]),
            ),
            direct(
                NewestFirst(Counter::default(), vec![]),
                ordered::two::direct,
            ),
        ),
        (
            traced(
                ordered::bump_then_peek::start(),
                NewestFirst(Counter::default(), vec![]),
            ),
            direct(
                NewestFirst(Counter::default(), vec![]),
                ordered::bump_then_peek::direct,
            ),
        ),
        (
            traced(
                ordered::peek_then_bump::start(),
                NewestFirst(Counter::default(), vec![]),
            ),
            direct(
                NewestFirst(Counter::default(), vec![]),
                ordered::peek_then_bump::direct,
            ),
        ),
    ]
    .into_iter()
    .for_each(|(m, d)| assert_eq!(m, (Some(d.0), d.1)));
    // A wrong tag reorders both the same way: the direct form is no oracle for the tags.
    let m = traced(
        mislabelled::two::start(),
        NewestFirst(Counter::default(), vec![]),
    );
    let d = direct(
        NewestFirst(Counter::default(), vec![]),
        mislabelled::two::direct,
    );
    assert_eq!(m, (Some(d.0), d.1));
    assert_eq!(m.0, Some((1, 0)));
}
