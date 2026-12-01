//! The experimental macros compile and run in a module written against `machines::mtd`.
//!
//! This file starts with `#![no_implicit_prelude]` and imports only the `mtd` prelude and
//! `mtd::nonblocking::experimental`, as an application does. So a bare std name in the output
//! of `protocol!` or `plan!` fails to build here. A std crossing that the plans require also
//! fails here, because nothing below names std.
#![cfg(feature = "experimental")]
#![no_implicit_prelude]
use ::machines::mtd::nonblocking::experimental::*;
use ::machines::mtd::prelude::*;
use ::machines::mtd::push_based::{ended, Faucet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Sku(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Ms(pub u64);

protocol! {
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)] pub enum Req;
    #[derive(Clone, Debug, PartialEq)] pub enum Got;
    pub trait World {
        query Sku(Sku) -> u64 = price;
        query Ms(Ms) -> () = timer;
    }
}

/// A sku costs 100 a unit, and a timer answers at once.
struct Shop;
impl World for Shop {
    fn price(&self, Sku(s): Sku) -> u64 {
        u64::from(s) * 100
    }
    fn timer(&self, _: Ms) {}
}

plan! {
    /// The total of the prices of `skus`, asked all at once with `each!`.
    pub fn total(skus: Vec<u32>) -> u64 in Req, Got {
        let prices = each!(skus, Sku);
        prices.into_iter().sum()
    }
    /// Starts a timer and a price for each of `1..=n` (the `spawn!(xs, f)` form), then takes
    /// whichever answers first with `first!`.
    pub fn race(n: u32) -> bool in Req, Got {
        let timer: Handle<Ms> = spawn!(Ms(5));
        let quotes: Vec<Handle<Sku>> = spawn!(1..=n, Sku);
        match first!(timer, quotes) {
            Either::Left(_) => true,
            Either::Right(_) => false,
        }
    }
    /// Locals that live to the end of their scope. One is an untyped `Copy` local, and no
    /// later block reads `held`. A block ends after a wait.
    pub fn scoped(n: u32) -> u64 in Req, Got {
        let unit = 2u64;
        let held: u64 = 7;
        let kept: u64 = u64::from(n) * u64::from(unit == 2) * 2 + held - 7;
        let inner: u64 = {
            let scoped: u64 = 3;
            let p = ask!(Sku(n));
            p + scoped
        };
        ask!(Ms(1));
        inner + kept
    }
}

#[test]
fn locals_kept_to_the_end_of_their_scope() {
    let (plans, asks) = Plans::start([(0u32, scoped::start(2))]);
    let out = ended::<_, (Seq, Got)>(Effects::new(inline(Shop, Pick::Fifo), asks).pump_into(plans));
    assert_eq!(out[&0].as_ref().ok(), Some(&207));
}

#[test]
fn each_gives_the_crate_vec_of_answers() {
    let (plans, asks) = Plans::start([(0u32, total::start(vec![1, 2, 3]))]);
    let out = ended::<_, (Seq, Got)>(Effects::new(inline(Shop, Pick::Lifo), asks).pump_into(plans));
    assert_eq!(out[&0].as_ref().ok(), Some(&600));
}

#[test]
fn first_takes_the_answer_that_arrived_first() {
    let (plans, asks) = Plans::start([(0u32, race::start(3))]);
    let mut log = Log::new();
    let out = ended::<_, (Seq, Got)>(
        Effects::recorded(
            inline(Shop, Pick::Fifo),
            asks,
            &mut log,
            "the log is new, and only this loop writes it",
        )
        .pump_into(plans),
    );
    assert_eq!(
        out[&0].as_ref().ok(),
        Some(&true),
        "the timer was asked first, so it answers first"
    );
}
