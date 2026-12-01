//! This suite tests the effect loops of `nonblocking::experimental`. Logic that requires an
//! order reads one order on every schedule. Logic that takes answers as they arrive reads
//! many. A repeat, a cap, a stall and real threads change no answer.
// This file uses std's iterators and collections, not the crate's. The experimental module
// takes and gives the crate's lists, which carry their contracts. This file builds them with
// `machines::vec!`, and reads them in std with `into_std`.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]
#![cfg(feature = "experimental")]
use core::ops::ControlFlow::{self, Continue};
use machines::execution::Strict;
use machines::machines::BlackboxMachine;
use machines::nonblocking::experimental::*;
use machines::push_based::{ended, Faucet};
use std::cell::Cell;
use std::collections::BTreeSet;
use std::rc::Rc;

#[path = "../examples/experimental_app.rs"]
mod app;

/// Order-needing logic with feedback: a journal of answers as they come; a small answer asks
/// two more.
struct Journal(Vec<u32>);
impl BlackboxMachine<u32> for Journal {
    type Yields = machines::collections::Vec<u32>;
    type Footnote = Vec<u32>;
    type Contract = Strict;
    fn step(&mut self, n: u32) -> ControlFlow<(), Self::Yields> {
        self.0.push(n);
        Continue(if n < 30 {
            machines::vec![2 * n + 1, 3 * n]
        } else {
            machines::vec![]
        })
    }
    fn end(self) -> Vec<u32> {
        self.0
    }
    fn end_boxed(self: Box<Self>) -> Vec<u32> {
        self.0
    }
}
type Echo = fn((Seq, u32)) -> (Seq, u32);
const ECHO: Echo = |r| r; // requests grow, so the run ends
fn journal(bin: impl SinBin<(Seq, u32), (Seq, u32)>, window: usize) -> Vec<u32> {
    let (logic, asks) = Ordered::start(Journal(vec![]), window, [1, 2, 3]);
    ended(Effects::new(bin, asks).pump_into(logic))
}

#[test]
fn logic_that_needs_order_sees_one_order_whatever_finishes_first() {
    let want = journal(Inline::new(ECHO, Pick::Fifo), 1);
    assert_eq!(want.len(), 65);
    [1, 2, 8, 64].into_iter().for_each(|window| {
        let mut most = 0;
        (0..300).for_each(|seed| {
            let gauge = Capped::new(Inline::new(ECHO, Pick::Seeded(seed)), usize::MAX);
            let peak = gauge.peak();
            assert_eq!(journal(gauge, window), want, "window {window}, seed {seed}");
            assert!(
                peak.get() <= window,
                "window {window} had {} in flight",
                peak.get()
            );
            most = most.max(peak.get());
        });
        assert!(
            most == window || (window == 64 && most > 8),
            "window {window}: only {most} side by side"
        );
    });
    assert_eq!(journal(Inline::new(ECHO, Pick::Lifo), 8), want);
}

#[test]
fn the_same_logic_given_answers_as_they_arrive_sees_many_orders() {
    // No loop of this module admits it: it requires order, and arrivals have none. So this
    // test drives it by hand, each answer as it arrives. The journal then depends on the race.
    let journals: BTreeSet<_> = (0..300)
        .map(|seed| {
            let mut bin = Inline::new(|r: u32| r, Pick::Seeded(seed));
            [1, 2, 3].into_iter().for_each(|n| bin.start(n));
            let mut logic = Journal(vec![]);
            // allow(loop): the unordered run the adapter exists to prevent, written out.
            while let Some(n) = bin.next() {
                if let Continue(more) = logic.step(n) {
                    more.into_std().into_iter().for_each(|m| bin.start(m));
                }
            }
            logic.end()
        })
        .collect();
    assert!(
        journals.len() > 100,
        "only {} distinct journals",
        journals.len()
    );
}

/// A world that delivers every answer twice, the second copy some time later.
struct Twice<B, A>(B, std::collections::VecDeque<A>, u32);
impl<B: SinBin<T, A>, T, A: Clone> SinBin<T, A> for Twice<B, A> {
    fn start(&mut self, t: T) {
        self.0.start(t)
    }
    fn next(&mut self) -> Option<A> {
        self.2 += 1;
        if self.2 % 3 == 0 {
            if let Some(again) = self.1.pop_front() {
                return Some(again);
            }
        }
        match self.0.next() {
            Some(a) => {
                self.1.push_back(a.clone());
                Some(a)
            }
            None => self.1.pop_front(),
        }
    }
}
#[test]
fn answers_delivered_twice_are_given_once() {
    let want = journal(Inline::new(ECHO, Pick::Fifo), 1);
    (0..100).for_each(|seed| {
        let twice = Twice(Inline::new(ECHO, Pick::Seeded(seed)), Default::default(), 0);
        assert_eq!(journal(twice, 8), want, "seed {seed}");
    });
}

#[test]
fn real_threads_with_sleeps_give_the_same_journal() {
    let want = journal(Inline::new(ECHO, Pick::Fifo), 1);
    (0..5u64).for_each(|round| {
        let bin = Threads::new(move |(seq, r): (Seq, u32)| {
            std::thread::sleep(std::time::Duration::from_millis(
                (seq * 2654435761 + round * 7919) % 6,
            ));
            (seq, r)
        });
        assert_eq!(journal(bin, 16), want, "round {round}");
    });
}

#[test]
fn a_cap_at_the_bin_does_not_change_the_answer() {
    // (A cache needs the kind of each request, which only a protocol gives: `Cached` over
    // these bare `u32` requests does not compile. It is tested in `tests/experimental_plans.rs`.)
    let want = journal(Inline::new(ECHO, Pick::Fifo), 1);
    (0..100).for_each(|seed| {
        let capped = Capped::new(Inline::new(ECHO, Pick::Seeded(seed)), 3);
        let running = capped.peak();
        assert_eq!(journal(capped, 32), want, "seed {seed}");
        assert_eq!(running.get(), 3, "the cap was reached and held");
    });
}

#[test]
fn an_answer_that_never_comes_stalls_and_nothing_overtakes_it() {
    struct Lossy(Inline<(Seq, u32), (Seq, u32), Echo>);
    impl SinBin<(Seq, u32), (Seq, u32)> for Lossy {
        fn start(&mut self, r: (Seq, u32)) {
            if r.0 != 1 {
                self.0.start(r)
            }
        }
        fn next(&mut self) -> Option<(Seq, u32)> {
            self.0.next()
        }
    }
    let want = journal(Inline::new(ECHO, Pick::Fifo), 1);
    let got = journal(Lossy(Inline::new(ECHO, Pick::Lifo)), 64);
    assert_eq!(
        got,
        want[..4],
        "the three first inputs and answer 0; answer 1 never comes"
    );
}

#[test]
fn an_app_of_two_machines_gives_one_answer_on_every_schedule() {
    let order = [3, 1, 4, 1, 5, 9, 2, 6];
    let want = app::run(&order, inline(app::Mock, Pick::Fifo));
    assert_eq!(
        want.0,
        order.iter().map(|&n| u64::from(n) * 100 + 99).sum::<u64>()
    );
    assert_eq!(want.1[..3], ["3 out, trying 4", "1 in stock", "4 in stock"]);
    (0..300).for_each(|seed| {
        assert_eq!(
            app::run(&order, inline(app::Mock, Pick::Seeded(seed))),
            want,
            "seed {seed}"
        );
        let tuned = Cached::new(
            Capped::new(inline(app::Mock, Pick::Seeded(seed)), 2),
            "the mock is a pure function, so two equal queries give one answer",
        );
        assert_eq!(app::run(&order, tuned), want, "tuned, seed {seed}");
    });
    assert_eq!(app::run(&order, threads(app::Shop)), want, "real threads");
}

#[test]
fn map_async_is_map() {
    let want: Vec<u32> = (1..=40u32).map(|x| x * x).collect();
    [1, 3, 40, 1000].into_iter().for_each(|window| {
        (0..100).for_each(|seed| {
            let pulled = Rc::new(Cell::new(0usize));
            let given = Rc::new(Cell::new(0usize));
            let (p, g) = (pulled.clone(), given.clone());
            let bin = Inline::new(|(s, x): (Seq, u32)| (s, x * x), Pick::Seeded(seed));
            // `map_async` reads the crate's streams, so this test names the crate's `Iterator`
            // here. It gives a std iterator.
            use machines::iter::Iterator as _;
            let xs = machines::collections::Vec::from_stream(1..=40u32);
            let got: Vec<u32> = map_async(
                machines::iter::IntoIterator::into_iter(xs).inspect(move |_| p.set(p.get() + 1)),
                bin,
                window,
            )
            .inspect(|_| {
                g.set(g.get() + 1);
                assert!(
                    pulled.get() <= given.get() + window,
                    "read further ahead than the window"
                );
            })
            .collect();
            assert_eq!(got, want, "window {window}, seed {seed}");
        });
    });
}
