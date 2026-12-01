//! The plan interface's own laws: independence, commands in order, the product of `each!`.
// This file uses std's iterators and collections, not the crate's. The experimental module
// takes and gives the crate's lists, which carry their contracts. This file builds them with
// `machines::vec!`, and reads them in std with `into_std`.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]
// `mod drops` counts drops in a thread local: a `Drop` impl takes no argument.
#![allow(clippy::disallowed_macros)]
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
    let mut st = price_order::start(machines::vec![3, 1, 4]);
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
    let first = cx.requests().into_std();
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
    let skus = machines::vec![3, 1, 4, 1, 5, 9, 2, 6];
    let want: u64 = skus
        .clone()
        .into_std()
        .iter()
        .map(|&s| u64::from(s) * 100 + 99)
        .sum();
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
    let skus = machines::vec![3, 1, 4, 1, 5, 9, 2, 6];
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
        assert_eq!(
            (dm.0, dm.1.into_std()),
            (Some(dd.0), dd.1.into_std()),
            "seed {seed}"
        );
        let (m, d) = (
            Sim::new(plans::Mock, seed, lat),
            Sim::new(plans::Mock, seed, lat),
        );
        let (dm, dd) = (
            traced(chained::start(seed as u32), m),
            direct(d, |cx, p| chained::direct(cx, p, seed as u32)),
        );
        assert_eq!(
            (dm.0, dm.1.into_std()),
            (Some(dd.0), dd.1.into_std()),
            "seed {seed}"
        );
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
    .for_each(|(m, d)| assert_eq!((m.0, m.1.into_std()), (Some(d.0), d.1.into_std())));
    // A wrong tag reorders both the same way: the direct form is no oracle for the tags.
    let m = traced(
        mislabelled::two::start(),
        NewestFirst(Counter::default(), vec![]),
    );
    let d = direct(
        NewestFirst(Counter::default(), vec![]),
        mislabelled::two::direct,
    );
    assert_eq!(m.0, Some((1, 0)));
    assert_eq!((m.0, m.1.into_std()), (Some(d.0), d.1.into_std()));
}

/// User names that the macros once took for their own.
mod names {
    use machines::nonblocking::experimental::*;
    /// A user type named `W`. `protocol!` once named its world type `W` too.
    #[derive(Clone, Debug, PartialEq)]
    pub struct W(pub u32);
    /// A user type named `Out`. A plan's module once named its answer `Out` too, and a plan
    /// that answers `Out` named itself.
    #[derive(Clone, Debug, PartialEq)]
    pub struct Out(pub u32);
    protocol! {
        #[derive(Clone, Debug, PartialEq)] pub enum Req;
        #[derive(Clone, Debug)] pub enum Got;
        pub trait World { query W(W) -> W = w; }
    }
    plan! {
        /// A parameter whose name starts with `__`: the macro keeps it in a field of another
        /// name.
        pub fn echo(__n: u32) -> u32 in Req, Got {
            let w = ask!(W(__n));
            w.0 + __n
        }
        pub fn wrapped(value: Out) -> Out in Req, Got {
            let w = ask!(W(value.0));
            Out(w.0 + value.0)
        }
    }
    /// Answers twice what it is asked.
    pub struct Doubles;
    impl World for Doubles {
        fn w(&self, W(n): W) -> W {
            W(2 * n)
        }
    }
}

/// Run a plan by hand: each request answered at once, in the order asked.
fn by_hand<P: Plan>(mut st: P, answer: impl Fn(P::Req) -> P::Got) -> P::Out {
    let mut cx = Cx::<P::Req, P::Got>::default();
    // allow(loop): run, answer, run again, until the plan finishes.
    loop {
        if let Some(out) = st.run(&mut cx) {
            return out;
        }
        cx.requests()
            .into_std()
            .into_iter()
            .for_each(|(slot, r, _)| cx.file(slot, answer(r)));
    }
}

#[test]
fn the_macros_names_do_not_take_the_users_names() {
    use names::*;
    let answer = |r: Req| r.answered_by(&Doubles);
    assert_eq!(by_hand(echo::start(5), answer), 15, "`__n` is kept");
    assert_eq!(by_hand(wrapped::start(Out(4)), answer), Out(12));
    let out: wrapped::Out = Out(1);
    assert_eq!(out, Out(1), "the module's `Out` is the user's `Out`");
}

/// Drops, counted on this thread. A `Drop` impl takes no argument, so the count lives in a
/// thread local.
mod drops {
    use machines::nonblocking::experimental::*;
    use std::cell::Cell;
    std::thread_local!(static DROPPED: Cell<u32> = const { Cell::new(0) });
    pub fn dropped() -> u32 {
        DROPPED.with(Cell::get)
    }
    pub fn reset() {
        DROPPED.with(|d| d.set(0))
    }
    #[derive(Clone, Debug)]
    pub struct Guard;
    impl Drop for Guard {
        fn drop(&mut self) {
            DROPPED.with(|d| d.set(d.get() + 1))
        }
    }
    #[derive(Clone, Debug, PartialEq)]
    pub struct Ping;
    protocol! {
        #[derive(Clone, Debug, PartialEq)] pub enum Req;
        #[derive(Clone, Debug)] pub enum Got;
        pub trait World { query Ping(Ping) -> () = ping; }
    }
    pub struct Echo;
    impl World for Echo {
        fn ping(&self, _: Ping) {}
    }
    plan! {
        /// `kept` lives to the end of the body, and `scoped` to the end of its block. No later
        /// block reads either, so a plan that keeps only what it reads drops both early.
        pub fn timing(param: Guard) -> (u32, u32) in Req, Got {
            let kept: Guard = Guard;
            let inside: u32 = {
                let scoped: Guard = Guard;
                ask!(Ping);
                dropped()
            };
            ask!(Ping);
            let after: u32 = dropped();
            ask!(Ping);
            (inside, after)
        }
        /// A local that the code moves out of before a wait is not kept: it drops where the
        /// code drops it.
        pub fn moved() -> u32 in Req, Got {
            let early: Guard = Guard;
            drop(early);
            ask!(Ping);
            dropped()
        }
    }
}

#[test]
fn a_plan_local_drops_at_the_end_of_its_scope_as_in_the_body_as_written() {
    use drops::*;
    let answer = |r: Req| r.answered_by(&Echo);
    reset();
    let machine = by_hand(timing::start(Guard), answer);
    assert_eq!(
        dropped(),
        3,
        "the parameter, `kept` and `scoped`, each once"
    );
    reset();
    let (term, _) = direct(inline(Echo, Pick::Fifo), |cx, p| {
        timing::direct(cx, p, Guard)
    });
    assert_eq!(dropped(), 3);
    assert_eq!(
        machine, term,
        "the state machine drops where the body as written drops"
    );
    assert_eq!(
        machine,
        (0, 1),
        "`scoped` drops at the end of its block, and no sooner"
    );
    reset();
    assert_eq!(by_hand(moved::start(), answer), 1);
    assert_eq!(dropped(), 1, "a moved local drops once");
}

#[test]
fn the_answers_of_a_keyed_list_of_handles_forget_the_keys() {
    // An answer can be a pair with a key of its own. So an order per key of the handles does
    // not carry over to the answers. The answers claim the handles' contract, rekeyed.
    use core::marker::PhantomData;
    use machines::collections::Vec as List;
    use machines::execution::*;
    type PerKey = Provides<RepeatsMatter, Per<AnyOrder, ConsistentOrder>, AlwaysEnds, CanExitEarly>;
    type Flat = Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>;
    fn out<W: Waitable<ordered::Req, ordered::Got>>() -> PhantomData<W::Out> {
        PhantomData
    }
    type Peeks<G> = List<Handle<ordered::Peek>, G>;
    let _: PhantomData<List<u32, Rekeyed<PerKey>>> = out::<Peeks<PerKey>>();
    let _: PhantomData<List<u32, Flat>> = out::<Peeks<PerKey>>();
    let _: PhantomData<List<u32, Plain>> = out::<Peeks<Plain>>();
}
