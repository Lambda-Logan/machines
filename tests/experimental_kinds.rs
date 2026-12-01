//! The three kinds, the cache rule, and cancellation of orphans.
// This file uses std's iterators and collections, not the crate's. The experimental module
// takes and gives the crate's lists, which carry their contracts. This file builds them with
// `machines::vec!`, and reads them in std with `into_std`.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]
#![cfg(feature = "experimental")]
use machines::nonblocking::experimental::*;
use machines::push_based::{ended, Faucet};
use std::cell::RefCell;
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Peek(pub u32);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Hit(pub u32);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Next(pub u32);

protocol! {
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)] pub enum Req;
    #[derive(Clone, Debug, PartialEq)] pub enum Got;
    pub trait World {
        query Peek(Peek) -> u32 = peek;      // reads the counter
        commute Hit(Hit) -> () = hit;        // bumps a tally no query reads
        command Next(Next) -> u32 = next;    // bumps the counter, answers its old value
    }
}

/// A counter, a tally, and a record of every request that reached it.
#[derive(Default)]
struct Shop {
    count: RefCell<u32>,
    hits: RefCell<u32>,
    seen: RefCell<Vec<Req>>,
}
impl World for Shop {
    fn peek(&self, p: Peek) -> u32 {
        self.seen.borrow_mut().push(Req::Peek(p));
        *self.count.borrow()
    }
    fn hit(&self, h: Hit) {
        self.seen.borrow_mut().push(Req::Hit(h));
        *self.hits.borrow_mut() += 1;
    }
    fn next(&self, n: Next) -> u32 {
        self.seen.borrow_mut().push(Req::Next(n));
        let old = *self.count.borrow();
        *self.count.borrow_mut() = old + 1;
        old
    }
}

plan! {
    pub fn peek_next_peek(k: u32) -> (u32, u32, u32) in Req, Got {
        let a = ask!(Peek(k));
        let n = ask!(Next(k));
        let b = ask!(Peek(k));
        (a, n, b)
    }
    pub fn two_peeks(k: u32) -> (u32, u32) in Req, Got {
        let a = ask!(Peek(k));
        let b = ask!(Peek(k));
        (a, b)
    }
    pub fn two_hits(k: u32) -> () in Req, Got {
        let a = ask!(Hit(k));
        let b = ask!(Hit(k));
        let _ = (a, b);
    }
    /// Instance 0 asks three things and finishes at once: they are orphaned before they are
    /// sent. Instance 1 starts a slow query, then waits for a fast one: the slow one is in
    /// flight, orphaned, when it finishes.
    pub fn orphan(k: u32, kind: u32) -> u32 in Req, Got {
        if k == 0 {
            let _h0: Handle<Peek> = spawn!(Peek(100));
            let _h1: Handle<Hit> = spawn!(Hit(100));
            let _h2: Handle<Next> = spawn!(Next(100));
            return kind;
        }
        let _slow: Handle<Peek> = spawn!(Peek(100 + k));
        let a = ask!(Peek(k));
        a
    }
}

/// Up to 50 ms; a `Peek` of 100 or more takes 1000.
fn sim(shop: &Shop, seed: u64) -> Sim<&Shop, Req> {
    Sim::new(shop, seed, |r: &Req, rng: &mut Rng| {
        if matches!(r, Req::Peek(Peek(p)) if *p >= 100) {
            1000
        } else {
            1 + rng.below(50)
        }
    })
}
fn run<P: Plan<Req = Req, Got = Got, Contract = machines::execution::Any, Races = Blind>>(
    instances: machines::collections::Vec<(u32, P)>,
    bin: impl SinBin<(Seq, Req), (Seq, Got)>,
) -> BTreeMap<u32, P::Out>
where
    P::Out: Clone,
{
    let (plans, asks) = Plans::start(instances);
    let out = ended::<_, (Seq, Got)>(Effects::new(bin, asks).pump_into(plans));
    out.into_std()
        .into_iter()
        .map(|(k, r)| (k, r.ok().expect("finished")))
        .collect()
}

#[test]
fn a_cache_keeps_a_query_across_a_command_no_more() {
    // Uncached: (0, 0, 1). The old cache answered the second `Peek` from before the `Next`:
    // (0, 0, 0) (`agda-effects`, `Tuners.Stateful.cached-visible`).
    (0..100).for_each(|seed| {
        let direct = Shop::default();
        let want = run(
            machines::vec![(0, peek_next_peek::start(0))],
            sim(&direct, seed),
        );
        assert_eq!(want[&0], (0, 0, 1));
        let shop = Shop::default();
        let cached = Cached::new(
            sim(&shop, seed),
            "the counter changes only by `Next`, so a query of it may be shared",
        );
        assert_eq!(
            run(machines::vec![(0, peek_next_peek::start(0))], cached),
            want,
            "seed {seed}"
        );
    });
}

#[test]
fn across_instances_no_answer_from_before_a_command_is_given_after_it() {
    (0..300).for_each(|seed| {
        let shop = Shop::default();
        let cached = Cached::new(
            sim(&shop, seed),
            "the counter changes only by `Next`, so a query of it may be shared",
        );
        let got = run(
            machines::collections::Vec::from_stream(machines::iter::Iterator::map(0..4u32, |k| {
                (k, peek_next_peek::start(0))
            })),
            cached,
        );
        // Each instance sees its own `Next` take effect: its second `Peek` is above its `Next`.
        got.values()
            .for_each(|&(a, n, b)| assert!(a <= n && n < b, "seed {seed}: {got:?}"));
        let olds: Vec<u32> = got.values().map(|t| t.1).collect();
        let mut sorted = olds.clone();
        sorted.sort();
        assert_eq!(
            sorted,
            [0, 1, 2, 3],
            "seed {seed}: every `Next` reached the world once"
        );
    });
}

#[test]
fn queries_are_shared_and_commutes_are_not() {
    let shop = Shop::default();
    let cached = Cached::new(
        sim(&shop, 1),
        "the counter changes only by `Next`, so a query of it may be shared",
    );
    let ios = cached.ios();
    run(machines::vec![(0, two_peeks::start(0))], cached);
    assert_eq!(
        ios.get(),
        1,
        "two equal queries in flight together: one I/O"
    );

    let shop = Shop::default();
    let cached = Cached::new(
        sim(&shop, 1),
        "the counter changes only by `Next`, so a query of it may be shared",
    );
    let ios = cached.ios();
    let mut cx = Cx::<Req, Got>::default();
    let mut st = two_hits::start(0);
    assert_eq!(two_hits::run(&mut st, &mut cx), None);
    assert_eq!(
        cx.requests().len(),
        2,
        "two `commute` lines run side by side"
    );
    run(machines::vec![(0, two_hits::start(0))], cached);
    assert_eq!(ios.get(), 2, "and neither is merged into the other");
    assert_eq!(*shop.hits.borrow(), 2);
}

#[test]
fn an_orphaned_query_is_cancelled_and_what_changes_the_world_still_runs() {
    (0..100).for_each(|seed| {
        let shop = Shop::default();
        let got = run(
            machines::vec![(0, orphan::start(0, 7)), (1, orphan::start(1, 0))],
            sim(&shop, seed),
        );
        assert_eq!(got[&0], 7);
        let seen = shop.seen.borrow();
        assert!(
            !seen.contains(&Req::Peek(Peek(100))),
            "seed {seed}: the query orphaned before it was sent was not sent"
        );
        assert!(
            !seen.contains(&Req::Peek(Peek(101))),
            "seed {seed}: the query orphaned in flight was cancelled"
        );
        assert!(
            seen.contains(&Req::Hit(Hit(100))),
            "seed {seed}: the orphaned `commute` ran"
        );
        assert!(
            seen.contains(&Req::Next(Next(100))),
            "seed {seed}: the orphaned command ran"
        );
        assert!(
            seen.contains(&Req::Peek(Peek(1))),
            "seed {seed}: the other instance went on"
        );
        assert_eq!(*shop.count.borrow(), 1);
    });
}

#[test]
fn through_a_cache_and_a_cap_an_orphaned_query_is_still_cancelled() {
    (0..100).for_each(|seed| {
        let shop = Shop::default();
        let bin = Cached::new(
            Capped::new(sim(&shop, seed), 2),
            "the counter changes only by `Next`, so a query of it may be shared",
        );
        let got = run(
            machines::vec![(0, orphan::start(0, 7)), (1, orphan::start(1, 0))],
            bin,
        );
        assert_eq!(got[&0], 7);
        let seen = shop.seen.borrow();
        assert!(
            !seen.contains(&Req::Peek(Peek(100))) && !seen.contains(&Req::Peek(Peek(101))),
            "seed {seed}: {seen:?}"
        );
        assert!(
            seen.contains(&Req::Next(Next(100))) && seen.contains(&Req::Hit(Hit(100))),
            "seed {seed}: {seen:?}"
        );
    });
}

#[test]
fn a_bin_that_cannot_cancel_lets_an_orphaned_query_run_and_nothing_changes() {
    // `Inline` cannot cancel: the query orphaned in flight reaches the world, and its answer
    // is not given. One orphaned before it was sent is still never sent.
    [Pick::Fifo, Pick::Lifo].into_iter().for_each(|pick| {
        let shop = Shop::default();
        let got = run(
            machines::vec![(0, orphan::start(0, 7)), (1, orphan::start(1, 0))],
            inline(&shop, pick),
        );
        assert_eq!(got[&0], 7);
        let seen = shop.seen.borrow();
        assert!(!seen.contains(&Req::Peek(Peek(100))), "{seen:?}");
        assert_eq!(
            (*shop.count.borrow(), *shop.hits.borrow()),
            (1, 1),
            "{seen:?}"
        );
    });
}

// ------------------------------------------------------------------ losers of a live race

plan! {
    /// Both sides by value: the slow loser is let go, and the command does not wait for it.
    pub fn race_let_go(k: u32) -> u32 in Req, Got {
        let fast: Handle<Peek> = spawn!(Peek(k));
        let slow: Handle<Peek> = spawn!(Peek(100 + k));
        let _won = first!(fast, slow);
        let n = ask!(Next(k));
        n
    }
    /// Both sides lent: the loser is kept, so the command waits for it.
    pub fn race_kept(k: u32) -> u32 in Req, Got {
        let mut fast: Handle<Peek> = spawn!(Peek(k));
        let mut slow: Handle<Peek> = spawn!(Peek(100 + k));
        let _won = first!(&mut fast, &mut slow);
        let n = ask!(Next(k));
        n
    }
    /// A loser that changes the world is let go too, and still runs before the command.
    pub fn race_commute_let_go(k: u32) -> u32 in Req, Got {
        let fast: Handle<Peek> = spawn!(Peek(k));
        let slow: Handle<Hit> = spawn!(Hit(100 + k));
        let _won = first!(fast, slow);
        let n = ask!(Next(k));
        n
    }
}

/// As `sim`, and a `Hit` of 100 or more also takes 1000.
fn slow_sim(shop: &Shop, seed: u64) -> Sim<&Shop, Req> {
    Sim::new(shop, seed, |r: &Req, rng: &mut Rng| match r {
        Req::Peek(Peek(p)) | Req::Hit(Hit(p)) if *p >= 100 => 1000,
        _ => 1 + rng.below(50),
    })
}
/// One instance, recorded (it races); the answer and the clock when the loop stopped.
fn race<P: Plan<Req = Req, Got = Got, Contract = machines::execution::Any>>(
    p: P,
    shop: &Shop,
    seed: u64,
) -> (P::Out, u64)
where
    P::Out: Clone,
{
    let s = slow_sim(shop, seed);
    let clock = s.clock();
    let mut log = Log::new();
    let (plans, asks) = Plans::start([(0u32, p)]);
    let out = ended::<_, (Seq, Got)>(
        Effects::recorded(
            s,
            asks,
            &mut log,
            "this run has one instance, so its log holds that instance's arrivals alone",
        )
        .pump_into(plans),
    );
    (
        out[&0].as_ref().ok().cloned().expect("finished"),
        clock.get(),
    )
}

#[test]
fn a_race_loser_let_go_is_cancelled_and_no_longer_holds_back_a_command() {
    (0..100).for_each(|seed| {
        let shop = Shop::default();
        let (n, at) = race(race_let_go::start(1), &shop, seed);
        let seen = shop.seen.borrow();
        assert_eq!(n, 0);
        assert!(
            !seen.contains(&Req::Peek(Peek(101))),
            "seed {seed}: the loser was cancelled: {seen:?}"
        );
        assert!(
            at < 1000,
            "seed {seed}: the command did not wait for the loser: done at {at}"
        );
    });
}

#[test]
fn a_race_loser_kept_holds_back_the_command_as_before() {
    (0..100).for_each(|seed| {
        let shop = Shop::default();
        let (_, at) = race(race_kept::start(1), &shop, seed);
        let seen = shop.seen.borrow();
        let i = |r: Req| seen.iter().position(|x| *x == r);
        assert!(
            i(Req::Peek(Peek(101))) < i(Req::Next(Next(1))),
            "seed {seed}: {seen:?}"
        );
        assert!(at >= 1000, "seed {seed}: done at {at}");
    });
}

#[test]
fn a_race_loser_that_changes_the_world_still_runs_before_the_command() {
    (0..100).for_each(|seed| {
        let shop = Shop::default();
        let (_, at) = race(race_commute_let_go::start(1), &shop, seed);
        let seen = shop.seen.borrow();
        let i = |r: Req| seen.iter().position(|x| *x == r);
        assert!(
            i(Req::Hit(Hit(101))).is_some() && i(Req::Hit(Hit(101))) < i(Req::Next(Next(1))),
            "seed {seed}: {seen:?}"
        );
        assert!(at >= 1000, "seed {seed}: done at {at}");
    });
}

// ------------------------------------------------------------------ the term and the machine

/// A plan's state machine and its direct form (the body as written, each wait blocking) run
/// on the same seeded world. They give the same answer, requests, order, world and clock. What the macro's transform must preserve, checked here plan by plan.
fn agree<P>(
    start: impl Fn() -> P,
    run_direct: impl Fn(&mut Cx<Req, Got>, &mut dyn FnMut(&mut Cx<Req, Got>) -> bool) -> P::Out,
    bin: fn(&Shop, u64) -> Sim<&Shop, Req>,
) where
    P: Plan<Req = Req, Got = Got, Contract = machines::execution::Any>,
    P::Out: PartialEq + std::fmt::Debug,
{
    (0..200).for_each(|seed| {
        let (m, d) = (Shop::default(), Shop::default());
        let (bm, bd) = (bin(&m, seed), bin(&d, seed));
        let (cm, cd) = (bm.clock(), bd.clock());
        let (out_m, asked_m) = traced(start(), bm);
        let (out_d, asked_d) = direct(bd, &run_direct);
        assert_eq!(out_m, Some(out_d), "seed {seed}: the answer");
        // One deterministic runner: the two runs start the requests in one order.
        assert_eq!(
            asked_m.into_std(),
            asked_d.into_std(),
            "seed {seed}: the requests, in order"
        );
        assert_eq!(
            *m.seen.borrow(),
            *d.seen.borrow(),
            "seed {seed}: what the world saw"
        );
        assert_eq!(
            (*m.count.borrow(), *m.hits.borrow()),
            (*d.count.borrow(), *d.hits.borrow())
        );
        assert_eq!(cm.get(), cd.get(), "seed {seed}: the clock");
    });
}

#[test]
fn every_plan_here_agrees_with_its_direct_form() {
    agree(
        || peek_next_peek::start(3),
        |cx, p| peek_next_peek::direct(cx, p, 3),
        sim,
    );
    agree(
        || two_peeks::start(3),
        |cx, p| two_peeks::direct(cx, p, 3),
        sim,
    );
    agree(
        || two_hits::start(3),
        |cx, p| two_hits::direct(cx, p, 3),
        sim,
    );
    agree(
        || orphan::start(0, 7),
        |cx, p| orphan::direct(cx, p, 0, 7),
        sim,
    );
    agree(
        || orphan::start(1, 0),
        |cx, p| orphan::direct(cx, p, 1, 0),
        sim,
    );
    agree(
        || race_let_go::start(1),
        |cx, p| race_let_go::direct(cx, p, 1),
        slow_sim,
    );
    agree(
        || race_kept::start(1),
        |cx, p| race_kept::direct(cx, p, 1),
        slow_sim,
    );
    agree(
        || race_commute_let_go::start(1),
        |cx, p| race_commute_let_go::direct(cx, p, 1),
        slow_sim,
    );
}

// ------------------------------------------------------------------ a machine's kinds

mod machine {
    use super::*;
    use core::ops::ControlFlow::{self, Break, Continue};
    use machines::machines::BlackboxMachine;

    pub enum Ev {
        Go,
        Got,
    }
    impl From<Got> for Ev {
        fn from(_: Got) -> Ev {
            Ev::Got
        }
    }
    /// Asks a fast and a slow query, and stops at the first answer.
    pub struct OneAnswer;
    impl BlackboxMachine<Ev> for OneAnswer {
        type Yields = machines::collections::Vec<Req>;
        type Footnote = ();
        type Contract = machines::execution::Any;
        fn step(&mut self, ev: Ev) -> ControlFlow<(), Self::Yields> {
            match ev {
                Ev::Go => Continue(machines::vec![Req::Peek(Peek(1)), Req::Peek(Peek(100))]),
                Ev::Got => Break(()),
            }
        }
        fn end(self) {}
        fn end_boxed(self: Box<Self>) {}
    }
}

#[test]
fn a_plain_machine_that_stops_has_its_unwanted_query_cancelled() {
    // `Raced` and `Ordered` give a machine's requests the kinds of their protocol lines. So
    // the loop cancels a query that no one wants any more, and does not wait for it.
    (0..100).for_each(|seed| {
        let shop = Shop::default();
        let s = sim(&shop, seed);
        let clock = s.clock();
        let (logic, asks) =
            solo::<_, machine::Ev, _>(Raced::start(machine::OneAnswer, [machine::Ev::Go]));
        ended::<_, (Seq, Got)>(Effects::new(s, asks).pump_into(logic));
        assert!(clock.get() < 1000, "seed {seed}: done at {}", clock.get());
        assert!(
            !shop.seen.borrow().contains(&Req::Peek(Peek(100))),
            "seed {seed}"
        );
    });
}
