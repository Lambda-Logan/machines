//! This suite tests the race in `examples/experimental_quotes.rs`. A recorded run takes the
//! best price before the deadline, and a replay of the log gives the same answer. A changed
//! logic or a changed request diverges. The plan agrees with the machine.
// This file uses std's iterators and collections, not the crate's. The experimental module
// takes and gives the crate's lists, which carry their contracts. This file builds them with
// `machines::vec!`, and reads them in std with `into_std`.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]
#![cfg(feature = "experimental")]
#[path = "../examples/experimental_quotes.rs"]
mod quotes;
use machines::nonblocking::experimental::*;
use machines::push_based::{ended, Faucet};
use quotes::*;

fn ordered(t: &Table, logic: BestQuote) -> (Option<(Supplier, u64)>, u64) {
    let s = sim(t, 0);
    let clock = s.clock();
    let (app, asks) = solo::<_, Ev, _>(Ordered::start(logic, 64, [Ev::Begin]));
    (
        ended::<_, (Seq, Got)>(Effects::new(s, asks).pump_into(app)),
        clock.get(),
    )
}

#[test]
fn recorded_takes_the_best_before_the_deadline_and_stops_there() {
    (0..500).for_each(|seed| {
        let t = Table::new(seed);
        let mut log = Log::new();
        let (best, at) = recorded(&t, seed, &mut log);
        assert_eq!(best, t.expected(200), "seed {seed}");
        let slowest = t.latency[1..].iter().copied().max().unwrap();
        assert_eq!(
            at,
            slowest.min(200),
            "seed {seed}: decided at the deadline, or when all answered"
        );
    });
}

#[test]
fn a_replay_from_the_log_gives_the_same_answer_with_no_world() {
    (0..500).for_each(|seed| {
        let t = Table::new(seed);
        let mut log = Log::new();
        let (best, _) = recorded(&t, seed, &mut log);
        let again = replay(
            &log,
            solo::<_, Ev, _>(Racing::start(BestQuote::new(5, Ms(200)), [Ev::Begin])),
        );
        assert_eq!(again, Ok(best), "seed {seed}");
    });
}

#[test]
fn a_replay_with_changed_logic_says_where_it_diverged() {
    let t = Table::new(3);
    let mut log = Log::new();
    recorded(&t, 0, &mut log);
    // Four suppliers now: the logged timer answers a number this run gave to no request.
    let changed = replay(
        &log,
        solo::<_, Ev, _>(Racing::start(BestQuote::new(4, Ms(200)), [Ev::Begin])),
    );
    assert!(changed.is_err(), "{changed:?}");
}

#[test]
fn put_in_asking_order_it_compiles_and_means_something_else() {
    let (mut ignored_deadline, mut always_none) = (0, 0);
    (0..500).for_each(|seed| {
        let t = Table::new(seed);
        let slowest = t.latency[1..].iter().copied().max().unwrap();
        // Timer asked last: it is given last, so the deadline never cuts anything.
        let (best, at) = ordered(&t, BestQuote::new(5, Ms(200)));
        assert_eq!(best, t.expected(u64::MAX), "seed {seed}");
        // The logic stops at the last quote. The timer is a `query`, so the loop cancels it
        // rather than waiting: the clock ends at the slowest supplier, even before 200.
        assert_eq!(
            at, slowest,
            "seed {seed}: the unwanted timer was not waited for"
        );
        ignored_deadline += usize::from(best != t.expected(200));
        // Timer asked first: it is given first, so nothing is ever taken.
        let (best, _) = ordered(&t, BestQuote::new(5, Ms(200)).timer_first());
        assert_eq!(best, None, "seed {seed}");
        always_none += usize::from(t.expected(200).is_some());
    });
    assert!(
        ignored_deadline > 100 && always_none > 400,
        "{ignored_deadline} / {always_none}"
    );
}

#[test]
fn the_race_as_a_plan_gives_what_the_machine_gives_and_replays() {
    (0..500).for_each(|seed| {
        let t = Table::new(seed);
        let mut log = Log::new();
        let (machine, at) = recorded(&t, seed, &mut Log::new());
        let (plan, plan_at) = recorded_plan(&t, seed, &mut log);
        assert_eq!(plan, machine, "seed {seed}");
        assert_eq!(
            plan_at, at,
            "seed {seed}: the plan stops where the machine does"
        );
        let (plans, asks) = Plans::start([((), best_quote::start(5, Ms(200)))]);
        let again = replay(&log, (plans, asks)).map(|f| f[&()].as_ref().ok().copied().flatten());
        assert_eq!(again, Ok(plan), "seed {seed}");
    });
}

#[test]
fn replay_finds_a_changed_request_under_the_same_number() {
    // Same requests in the same order, but the timer is now 300 ms: the old check compared
    // numbers only and let it pass.
    let t = Table::new(3);
    let mut log = Log::new();
    recorded(&t, 0, &mut log);
    let changed = replay(
        &log,
        solo::<_, Ev, _>(Racing::start(BestQuote::new(5, Ms(300)), [Ev::Begin])),
    );
    let at = changed.expect_err("a changed timer is a divergence");
    // The log holds one run's arrivals, and `at` is a place in that run, so std reads it.
    let log = log.into_std();
    assert!(
        matches!(log[at], Event::Asked(_, Req::Timer(Ms(200)))),
        "{:?}",
        log[at]
    );
    let mut log = Log::new();
    recorded_plan(&t, 0, &mut log);
    let (plans, asks) = Plans::start([((), best_quote::start(5, Ms(300)))]);
    assert!(replay(&log, (plans, asks)).is_err());
}

/// A market that counts the quotes it gave.
struct Counting<'a>(&'a Table, std::cell::Cell<u32>);
impl Market for Counting<'_> {
    fn quote(&self, s: Supplier) -> (Supplier, Result<u64, Down>) {
        self.1.set(self.1.get() + 1);
        self.0.quote(s)
    }
    fn timer(&self, ms: Ms) -> Ms {
        ms
    }
}

#[test]
fn once_the_race_is_decided_the_losers_never_reach_the_world() {
    (0..500).for_each(|seed| {
        let t = Table::new(seed);
        let in_time = t.latency[1..].iter().filter(|&&l| l < 200).count() as u32;
        let world = Counting(&t, Default::default());
        let lat = t.latency.clone();
        let s = Sim::new(&world, seed, move |r: &Req, _| match r {
            Req::Quote(s) => lat[s.0 as usize],
            Req::Timer(Ms(ms)) => *ms,
        });
        let (plans, asks) = Plans::start([((), best_quote::start(5, Ms(200)))]);
        let out = ended::<_, (Seq, Got)>(
            Effects::recorded(
                s,
                asks,
                &mut Log::new(),
                "the log keeps each answer in its arrival order, so a replay gives the same answer",
            )
            .pump_into(plans),
        );
        assert_eq!(
            out[&()].as_ref().ok().copied().flatten(),
            t.expected(200),
            "seed {seed}"
        );
        assert_eq!(
            world.1.get(),
            in_time,
            "seed {seed}: only the quotes that came in time were run"
        );
    });
}

#[test]
fn the_race_plan_agrees_with_its_direct_form() {
    // `best_quote` calls `collect`, which calls itself and races with `first!`. The state
    // machine and the body as written run on the same table and seed. They agree on the
    // answer, on every request in order (losers included), and on the clock.
    (0..500).for_each(|seed| {
        let t = quotes::Table::new(seed);
        let (sm, sd) = (quotes::sim(&t, seed), quotes::sim(&t, seed));
        let (cm, cd) = (sm.clock(), sd.clock());
        let (out_m, asked_m) = traced(quotes::best_quote::start(5, quotes::Ms(200)), sm);
        let (out_d, asked_d) = direct(sd, |cx, p| {
            quotes::best_quote::direct(cx, p, 5, quotes::Ms(200))
        });
        assert_eq!(out_m, Some(out_d), "seed {seed}");
        assert_eq!(asked_m.into_std(), asked_d.into_std(), "seed {seed}");
        assert_eq!(cm.get(), cd.get(), "seed {seed}");
    });
}
