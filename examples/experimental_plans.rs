//! Plans: straight-line code with waits, compiled to a state machine whose state is data.
//!
//! It runs two plans. `price_order` asks for every price at once, because no line reads
//! another line's answer. `chained` asks for the second price with the first answer, so the
//! two requests run in sequence. The file then prints `price_order`'s steps as a graph.
//!
//! A plan compiles to a Mealy machine: the machine takes one answer, changes its state, and
//! gives the next requests. A fold is a machine of the same kind (argued), so a plan's state
//! is data, and `experimental_show_state.rs` prints it.
//!
//! This file is written as an application is: against `machines::mtd`, in place of std. The
//! `#![no_implicit_prelude]` and `use` lines below do that, and `docs/mtd.md` explains them.
//!
//! Run it with `cargo run --example experimental_plans --features experimental`.
//!
//! Prerequisites: `experimental_fetch.rs`, and the `nonblocking::experimental` module
//! documentation.

#![no_implicit_prelude]
#![allow(dead_code)] // the test crate reads this file too, and not `main`
use ::machines::mtd::prelude::*;

use ::machines::mtd::nonblocking::experimental::*;
use ::machines::mtd::push_based::{ended, Faucet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Price(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Stock(pub u32);

protocol! {
    #[derive(Clone, Debug, PartialEq)] pub enum Req;
    #[derive(Clone, Debug, PartialEq)] pub enum Got;
    pub trait Shop {
        query Price(Price) -> u64 = price;
        query Stock(Stock) -> bool = stock;
    }
}
pub struct Mock;
impl Shop for Mock {
    fn price(&self, Price(sku): Price) -> u64 {
        u64::from(sku) * 100 + 99
    }
    fn stock(&self, Stock(sku): Stock) -> bool {
        sku % 3 != 0
    }
}

plan! {
    /// Price every line and check the first one's stock: no line uses another's answer,
    /// so every request is in flight at once. The answers come back in the order of the
    /// lines.
    pub fn price_order(skus: Vec<u32>) -> (u64, bool) in Req, Got {
        let in_stock = ask!(Stock(skus[0]));
        let prices = each!(skus, Price);
        (prices.into_iter().sum(), in_stock)
    }
}

plan! {
    /// The second price is asked of the first's answer, so the two are in sequence.
    pub fn chained(sku: u32) -> u64 in Req, Got {
        let first = ask!(Price(sku));
        let second = ask!(Price((first % 7) as u32));
        first + second
    }
}

fn main() {
    let skus = vec![3, 1, 4, 1, 5, 9, 2, 6];
    let want: u64 = skus.iter().map(|&s| u64::from(s) * 100 + 99).sum();
    // Every request takes 100 ms of virtual time; nine of them finish in 100 ms, not 900.
    let sim = Sim::new(Mock, 7, |_: &Req, _| 100);
    let clock = sim.clock();
    let (plans, asks) = Plans::start([(0, price_order::start(skus))]);
    println!("in flight at once: {}", asks.start.len());
    let out = ended::<_, (Seq, Got)>(Effects::new(sim, asks).pump_into(plans));
    println!("{:?} after {} ms", out[&0].as_ref().ok(), clock.get());
    assert_eq!(out[&0].as_ref().ok(), Some(&(want, false)));
    println!("{}", dot("price_order", price_order::STEPS));
}
