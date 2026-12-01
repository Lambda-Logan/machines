//! `each!(xs, f, fold)`: a fold over many answers, which may stop early.
// This file uses std's iterators and collections, not the crate's. The experimental module
// takes and gives the crate's lists, which carry their contracts. This file builds them with
// `machines::vec!`, and reads them in std with `into_std`.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]
#![cfg(feature = "experimental")]
use machines::nonblocking::experimental::*;
use machines::push_based::{ended, Faucet};
use std::cell::RefCell;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Stock(pub u32);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Price(pub u32);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Note(pub u32);

protocol! {
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)] pub enum Req;
    #[derive(Clone, Debug, PartialEq)] pub enum Got;
    pub trait World {
        query Stock(Stock) -> bool = stock;
        query Price(Price) -> u64 = price;
        command Note(Note) -> () = note;
    }
}

/// Every third sku is in stock; a sku costs 100 a unit; every request that ran is kept.
#[derive(Default)]
struct Depot {
    seen: RefCell<Vec<Req>>,
}
impl World for Depot {
    fn stock(&self, s: Stock) -> bool {
        self.seen.borrow_mut().push(Req::Stock(s.clone()));
        s.0 % 3 == 0
    }
    fn price(&self, p: Price) -> u64 {
        self.seen.borrow_mut().push(Req::Price(p.clone()));
        u64::from(p.0) * 100
    }
    fn note(&self, n: Note) {
        self.seen.borrow_mut().push(Req::Note(n));
    }
}

plan! {
    pub fn any_in_stock(skus: machines::collections::Vec<u32>) -> bool in Req, Got {
        let found: bool = each!(skus, Stock, any(|b: &bool| *b));
        found
    }
    pub fn all_in_stock(skus: machines::collections::Vec<u32>) -> bool in Req, Got {
        let every: bool = each!(skus, Stock, all(|b: &bool| *b));
        every
    }
    /// The first sku, in the order given, under 300.
    pub fn first_cheap(skus: machines::collections::Vec<u32>) -> Option<u64> in Req, Got {
        let p: Option<u64> = each!(skus, Price, find(|p: &u64| *p < 300));
        p
    }
    /// A search, then a command: the search's losing queries do not hold it back.
    pub fn search_then_note(skus: machines::collections::Vec<u32>) -> bool in Req, Got {
        let found: bool = each!(skus, Stock, any(|b: &bool| *b));
        let _n = ask!(Note(1));
        found
    }
}

/// A stock check of sku `s` takes `10 s` ms; a price, `1000 - 10 s`; a note, 1.
fn timed(d: &Depot, seed: u64) -> Sim<&Depot, Req> {
    Sim::new(d, seed, |r: &Req, _: &mut Rng| match r {
        Req::Stock(Stock(s)) => 10 * u64::from(*s),
        Req::Price(Price(s)) => 1000 - 10 * u64::from(*s),
        Req::Note(_) => 1,
    })
}
/// Up to 100 ms, by the seed.
fn seeded(d: &Depot, seed: u64) -> Sim<&Depot, Req> {
    Sim::new(d, seed, |_: &Req, r: &mut Rng| 1 + r.below(100))
}
/// Run with the loop that refuses racing logic: these plans are blind to arrival order.
fn run<P: Plan<Req = Req, Got = Got, Contract = machines::execution::Any, Races = Blind>>(
    p: P,
    bin: impl SinBin<(Seq, Req), (Seq, Got)>,
) -> P::Out
where
    P::Out: Clone,
{
    let (plans, asks) = Plans::start([(0, p)]);
    let out = ended::<_, (Seq, Got)>(Effects::new(bin, asks).pump_into(plans));
    out[&0].as_ref().ok().cloned().expect("finished")
}

#[test]
fn any_reads_as_answers_arrive_and_stops_at_the_first_match() {
    // Skus 7, 3, 5, 6: 3 and 6 are in stock; the check of 3 answers first, at 30 ms.
    let d = Depot::default();
    let s = timed(&d, 0);
    let clock = s.clock();
    assert!(run(any_in_stock::start(machines::vec![7, 3, 5, 6]), s));
    assert_eq!(clock.get(), 30, "it did not wait for 7, asked before 3");
    assert_eq!(
        *d.seen.borrow(),
        vec![Req::Stock(Stock(3))],
        "the rest were cancelled, not run"
    );

    let d = Depot::default();
    let s = timed(&d, 0);
    let clock = s.clock();
    assert!(!run(any_in_stock::start(machines::vec![7, 4, 5]), s));
    assert_eq!(
        (clock.get(), d.seen.borrow().len()),
        (70, 3),
        "no match: every answer was read"
    );
}

#[test]
fn all_stops_at_the_first_counterexample() {
    let d = Depot::default();
    let s = timed(&d, 0);
    let clock = s.clock();
    assert!(!run(all_in_stock::start(machines::vec![9, 6, 2, 3]), s));
    assert_eq!(clock.get(), 20);
    assert!(run(
        all_in_stock::start(machines::vec![9, 6, 3]),
        timed(&Depot::default(), 0)
    ));
}

#[test]
fn find_reads_in_the_order_asked_and_waits_for_what_comes_before_its_match() {
    // Prices 500, 100, 200: the first under 300 in the order given is 100, whichever answers
    // first. It waits for the answer for 500 (950 ms). 200 answers at 980, and 100 at 990.
    (0..50).for_each(|seed| {
        let d = Depot::default();
        assert_eq!(
            run(
                first_cheap::start(machines::vec![5, 1, 2]),
                seeded(&d, seed)
            ),
            Some(100),
            "seed {seed}"
        );
    });
    let d = Depot::default();
    let s = timed(&d, 0);
    let clock = s.clock();
    assert_eq!(
        run(first_cheap::start(machines::vec![5, 1, 2]), s),
        Some(100)
    );
    assert_eq!(clock.get(), 990, "it read 5, then 1, and let 2 go");
}

#[test]
fn a_search_gives_one_answer_on_every_schedule() {
    use machines::vec as list;
    let sets: [machines::collections::Vec<u32>; 5] = [
        list![1, 2, 4],
        list![3, 1],
        list![2, 6, 9, 4],
        list![5],
        list![],
    ];
    sets.iter().for_each(|skus| {
        let want_any = skus.clone().into_std().iter().any(|s| s % 3 == 0);
        let want_all = skus.clone().into_std().iter().all(|s| s % 3 == 0);
        (0..200).for_each(|seed| {
            assert_eq!(
                run(
                    any_in_stock::start(skus.clone()),
                    seeded(&Depot::default(), seed)
                ),
                want_any,
                "{skus:?} seed {seed}"
            );
            assert_eq!(
                run(
                    all_in_stock::start(skus.clone()),
                    seeded(&Depot::default(), seed)
                ),
                want_all,
                "{skus:?} seed {seed}"
            );
        });
    });
}

#[test]
fn a_finished_search_lets_its_queries_go_and_the_next_command_does_not_wait() {
    let d = Depot::default();
    let s = timed(&d, 0);
    let clock = s.clock();
    assert!(run(search_then_note::start(machines::vec![90, 3, 60]), s));
    assert_eq!(
        clock.get(),
        31,
        "the note followed the match at 30, not the check of 90 at 900"
    );
    assert_eq!(
        *d.seen.borrow(),
        vec![Req::Stock(Stock(3)), Req::Note(Note(1))]
    );
}

#[test]
fn every_plan_here_agrees_with_its_direct_form() {
    (0..100).for_each(|seed| {
        use machines::vec as list;
        [
            list![7, 3, 5, 6],
            list![1, 2],
            list![9, 6, 3],
            list![5, 1, 2],
        ]
        .into_iter()
        .for_each(|skus| {
            macro_rules! agree {
                ($p:ident) => {{
                    let (m, d) = (Depot::default(), Depot::default());
                    let (sm, sd) = (seeded(&m, seed), seeded(&d, seed));
                    let (cm, cd) = (sm.clock(), sd.clock());
                    let (out, asked) = traced($p::start(skus.clone()), sm);
                    let (o, a) = direct(sd, |cx, p| $p::direct(cx, p, skus.clone()));
                    // One deterministic runner: the two runs start the requests in one order.
                    assert_eq!(
                        (out, asked.into_std()),
                        (Some(o), a.into_std()),
                        "{} {skus:?} seed {seed}",
                        stringify!($p)
                    );
                    assert_eq!(*m.seen.borrow(), *d.seen.borrow());
                    assert_eq!(cm.get(), cd.get());
                }};
            }
            agree!(any_in_stock);
            agree!(all_in_stock);
            agree!(first_cheap);
            agree!(search_then_note);
        });
    });
}

#[test]
fn a_plan_waiting_on_a_fold_says_so_and_its_state_is_a_copy() {
    let mut cx = Cx::<Req, Got>::default();
    let mut st = any_in_stock::start(machines::vec![7, 3]);
    assert_eq!(any_in_stock::run(&mut st, &mut cx), None);
    assert!(
        any_in_stock::at(&st).starts_with("found = each!(Stock) into a fold"),
        "{}",
        any_in_stock::at(&st)
    );
    let shown = format!("{st:?}");
    assert!(
        shown.contains("any(..) = false over 2 open, in arrival order"),
        "{shown}"
    );
    let mut copy = (st.clone(), cx.clone());
    // Both ask for one resource, so they come in the order asked.
    let asked = cx.requests().into_std();
    assert_eq!(copy.1.requests().into_std(), asked);
    // Answer the copy: 3 is in stock.
    copy.1.file(asked[1].0, Got::Stock(true));
    assert_eq!(any_in_stock::run(&mut copy.0, &mut copy.1), Some(true));
    assert_eq!(
        any_in_stock::run(&mut st, &mut cx),
        None,
        "the original still waits"
    );
}
