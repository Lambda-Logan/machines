//! Barriers per resource: a command orders only the lines on its own resource.
// This file uses std's iterators and collections, not the crate's. The experimental module
// takes and gives the crate's lists, which carry their contracts. This file builds them with
// `machines::vec!`, and reads them in std with `into_std`.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]
#![cfg(feature = "experimental")]
use machines::nonblocking::experimental::*;
use machines::push_based::{ended, Faucet};
use std::cell::RefCell;
use std::collections::{BTreeMap, VecDeque};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct NextLine;
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Price(pub u32);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Save(pub u32, pub u32);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Load(pub u32);

protocol! {
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)] pub enum Req;
    #[derive(Clone, Debug, PartialEq)] pub enum Got;
    pub trait World {
        command(stdin) NextLine(NextLine) -> u32 = next_line; // each read consumes a line
        query Price(Price) -> u64 = price;                    // the price list: on the world
        command(db) Save(Save) -> () = save;
        query(db) Load(Load) -> Option<u32> = load;
    }
}

/// A user who types lines, a price list, a table; and every request that reached it.
#[derive(Default)]
struct Shop {
    lines: RefCell<VecDeque<u32>>,
    db: RefCell<BTreeMap<u32, u32>>,
    seen: RefCell<Vec<Req>>,
}
impl Shop {
    fn typing(lines: &[u32]) -> Self {
        Shop {
            lines: RefCell::new(lines.iter().copied().collect()),
            ..Shop::default()
        }
    }
}
impl World for Shop {
    fn next_line(&self, r: NextLine) -> u32 {
        self.seen.borrow_mut().push(Req::NextLine(r));
        self.lines.borrow_mut().pop_front().unwrap_or(0)
    }
    fn price(&self, r: Price) -> u64 {
        self.seen.borrow_mut().push(Req::Price(r.clone()));
        u64::from(r.0) * 100
    }
    fn save(&self, r: Save) {
        self.seen.borrow_mut().push(Req::Save(r.clone()));
        self.db.borrow_mut().insert(r.0, r.1);
    }
    fn load(&self, r: Load) -> Option<u32> {
        self.seen.borrow_mut().push(Req::Load(r.clone()));
        self.db.borrow().get(&r.0).copied()
    }
}

plan! {
    /// Wait for the user's next line while pricing: the price does not use the line.
    pub fn read_and_price() -> (u32, u64) in Req, Got {
        let line: Handle<NextLine> = spawn!(NextLine);
        let p = ask!(Price(1));
        let l = wait!(line);
        (l, p)
    }
    /// Two reads of one source: in the order written, whatever answers first.
    pub fn two_lines() -> (u32, u32) in Req, Got {
        let a: Handle<NextLine> = spawn!(NextLine);
        let b: Handle<NextLine> = spawn!(NextLine);
        let x = wait!(a);
        let y = wait!(b);
        (x, y)
    }
    /// Save then load on one resource, with a read of another in between.
    pub fn save_read_load(k: u32) -> (Option<u32>, u32, Option<u32>) in Req, Got {
        let before: Handle<Load> = spawn!(Load(k));
        let saved: Handle<Save> = spawn!(Save(k, 7));
        let line: Handle<NextLine> = spawn!(NextLine);
        let after: Handle<Load> = spawn!(Load(k));
        let b = wait!(before);
        wait!(saved);
        let l = wait!(line);
        let a = wait!(after);
        (b, l, a)
    }
}

/// The user takes 1000 ms to type; everything else 1 to 50.
fn sim(shop: &Shop, seed: u64) -> Sim<&Shop, Req> {
    Sim::new(shop, seed, |r: &Req, rng: &mut Rng| {
        if matches!(r, Req::NextLine(_)) {
            1000
        } else {
            1 + rng.below(50)
        }
    })
}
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
fn a_read_of_an_outside_source_holds_back_nothing_on_another_resource() {
    let mut cx = Cx::<Req, Got>::default();
    let mut st = read_and_price::start();
    assert_eq!(read_and_price::run(&mut st, &mut cx), None);
    assert_eq!(
        cx.requests().len(),
        2,
        "the price starts while the user types"
    );
    assert_eq!(cx.held(), 0);
    (0..50).for_each(|seed| {
        let shop = Shop::typing(&[7]);
        let s = sim(&shop, seed);
        let clock = s.clock();
        assert_eq!(run(read_and_price::start(), s), (7, 100));
        assert_eq!(
            clock.get(),
            1000,
            "seed {seed}: side by side, not one after the other"
        );
    });
}

#[test]
fn reads_of_one_source_stay_in_the_order_written() {
    [Pick::Fifo, Pick::Lifo].into_iter().for_each(|pick| {
        let shop = Shop::typing(&[1, 2]);
        assert_eq!(run(two_lines::start(), inline(&shop, pick)), (1, 2));
    });
}

#[test]
fn on_one_resource_a_command_is_still_a_barrier_and_others_run_beside_it() {
    [Pick::Fifo, Pick::Lifo].into_iter().for_each(|pick| {
        let shop = Shop::typing(&[5]);
        assert_eq!(
            run(save_read_load::start(3), inline(&shop, pick)),
            (None, 5, Some(7))
        );
    });
    // At the start: the first load and the read; the save waits for the load, the second
    // load for the save. The read does not wait for either.
    let mut cx = Cx::<Req, Got>::default();
    let mut st = save_read_load::start(3);
    assert_eq!(save_read_load::run(&mut st, &mut cx), None);
    let started: Vec<Req> = cx
        .requests()
        .into_std()
        .into_iter()
        .map(|(_, r, _)| r)
        .collect();
    assert_eq!(started, vec![Req::Load(Load(3)), Req::NextLine(NextLine)]);
    assert_eq!(cx.held(), 2);
}

#[test]
fn a_cache_keeps_a_resource_across_another_resources_command() {
    plan! {
        pub fn load_read_load() -> (Option<u32>, u32, Option<u32>) in Req, Got {
            let a = ask!(Load(1));
            let l = ask!(NextLine);
            let b = ask!(Load(1));
            (a, l, b)
        }
        pub fn load_save_load() -> (Option<u32>, Option<u32>) in Req, Got {
            let a = ask!(Load(1));
            let _s = ask!(Save(1, 9));
            let b = ask!(Load(1));
            (a, b)
        }
    }
    let shop = Shop::typing(&[4]);
    let cached = Cached::new(
        sim(&shop, 0),
        "the table changes only by `Save`, so a query of it may be shared",
    );
    let ios = cached.ios();
    assert_eq!(run(load_read_load::start(), cached), (None, 4, None));
    assert_eq!(
        ios.get(),
        2,
        "the second load was the first's: a read of stdin changes no table"
    );

    let shop = Shop::default();
    let cached = Cached::new(
        sim(&shop, 0),
        "the table changes only by `Save`, so a query of it may be shared",
    );
    let ios = cached.ios();
    assert_eq!(run(load_save_load::start(), cached), (None, Some(9)));
    assert_eq!(
        ios.get(),
        3,
        "a save on the table empties what was read of it"
    );
}

/// A cell whose write is named on `db` and whose read is not: the claim says they touch
/// different things, which is false.
mod mislabelled {
    use machines::nonblocking::experimental::*;
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub struct Put(pub u32);
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub struct Get;
    protocol! {
        #[derive(Clone, Debug)] pub enum R;
        #[derive(Clone, Debug)] pub enum G;
        pub trait Cell {
            command(db) Put(Put) -> () = put;
            query Get(Get) -> u32 = get;
        }
    }
    pub struct C(pub std::cell::Cell<u32>);
    impl Cell for C {
        fn put(&self, Put(v): Put) {
            self.0.set(v)
        }
        fn get(&self, _: Get) -> u32 {
            self.0.get()
        }
    }
    plan! {
        /// Written one after the other.
        pub fn put_get() -> u32 in R, G {
            let _p = ask!(Put(5));
            let g = ask!(Get);
            g
        }
        pub fn spawn_put_get() -> u32 in R, G {
            let p: Handle<Put> = spawn!(Put(5));
            let g: Handle<Get> = spawn!(Get);
            wait!(p);
            let v = wait!(g);
            v
        }
    }
}

/// The same cell, named rightly: both on `db`.
mod labelled {
    use machines::nonblocking::experimental::*;
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub struct Put(pub u32);
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub struct Get;
    protocol! {
        #[derive(Clone, Debug)] pub enum R;
        #[derive(Clone, Debug)] pub enum G;
        pub trait Cell {
            command(db) Put(Put) -> () = put;
            query(db) Get(Get) -> u32 = get;
        }
    }
    pub struct C(pub std::cell::Cell<u32>);
    impl Cell for C {
        fn put(&self, Put(v): Put) {
            self.0.set(v)
        }
        fn get(&self, _: Get) -> u32 {
            self.0.get()
        }
    }
    plan! {
        /// Written one after the other.
        pub fn put_get() -> u32 in R, G {
            let _p = ask!(Put(5));
            let g = ask!(Get);
            g
        }
        pub fn spawn_put_get() -> u32 in R, G {
            let p: Handle<Put> = spawn!(Put(5));
            let g: Handle<Get> = spawn!(Get);
            wait!(p);
            let v = wait!(g);
            v
        }
    }
}

#[test]
fn a_resource_wrongly_named_reorders_and_the_reversing_bin_shows_it() {
    // A world that runs each request when it is answered, the put slow and the get fast: the
    // reversing bin for this pair.
    macro_rules! go {
        ($m:ident, $p:expr) => {{
            use $m::*;
            let (plans, asks) = Plans::start([(0, $p)]);
            let bin = Sim::new(C(std::cell::Cell::new(0)), 0, |r: &R, _| {
                if matches!(r, R::Put(_)) {
                    50
                } else {
                    1
                }
            });
            let out = ended::<_, (Seq, G)>(Effects::new(bin, asks).pump_into(plans));
            *out[&0].as_ref().ok().unwrap()
        }};
    }
    // Named rightly, the get waits for the put: written one after the other, or side by side.
    assert_eq!(go!(labelled, labelled::put_get::start()), 5);
    // Named wrongly, even code written one after the other is not ordered. The two asks use
    // no answer of each other's, so `plan!` trusts the claim and starts them together.
    assert_eq!(go!(mislabelled, mislabelled::put_get::start()), 0);
    assert_eq!(go!(labelled, labelled::spawn_put_get::start()), 5);
    assert_eq!(
        go!(mislabelled, mislabelled::spawn_put_get::start()),
        0,
        "the get ran before the put it was claimed not to touch"
    );
}

#[test]
fn every_plan_here_agrees_with_its_direct_form() {
    (0..100).for_each(|seed| {
        let (m, d) = (Shop::typing(&[1, 2]), Shop::typing(&[1, 2]));
        // One deterministic runner: the two runs start the requests in one order.
        let (o, a) = traced(read_and_price::start(), sim(&m, seed));
        let (want, b) = direct(sim(&d, seed), read_and_price::direct);
        assert_eq!((o, a.into_std()), (Some(want), b.into_std()), "seed {seed}");
        let (m, d) = (Shop::typing(&[1, 2]), Shop::typing(&[1, 2]));
        // One deterministic runner: the two runs start the requests in one order.
        let (o, a) = traced(two_lines::start(), sim(&m, seed));
        let (want, b) = direct(sim(&d, seed), two_lines::direct);
        assert_eq!((o, a.into_std()), (Some(want), b.into_std()), "seed {seed}");
        let (m, d) = (Shop::typing(&[1]), Shop::typing(&[1]));
        // One deterministic runner: the two runs start the requests in one order.
        let (o, a) = traced(save_read_load::start(3), sim(&m, seed));
        let (want, b) = direct(sim(&d, seed), |cx, p| save_read_load::direct(cx, p, 3));
        assert_eq!((o, a.into_std()), (Some(want), b.into_std()), "seed {seed}");
        assert_eq!(*m.seen.borrow(), *d.seen.borrow(), "seed {seed}");
    });
}
