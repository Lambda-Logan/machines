//! A whole program in this style: a protocol, a world (real and mock), and the app, which is
//! two machines and a wiring.
//!
//! An order arrives, and the app prices each line with one request per line. Every request is
//! in flight at once. The app totals the prices, and it keeps an audit trail of each answer,
//! in the order it asked.
//!
//! The two machines declare different contracts, and the algebra names each one. A total does
//! not read the order of its lines, so `Total` declares `Counted`. Its items are in the bag
//! class (`Square.bag-corner`), and the bag is the free commutative monoid (argued, not
//! proved). The audit trail is a list, so `Audit` declares `Strict`. Its items are in the
//! list class (`Square.list-corner`), and the list is the free monoid (argued, not proved).
//! For the idempotence and order clauses, a state may claim a contract exactly when its step
//! keeps that contract's equations (`Square.Laws.exact`). The wiring takes the strictest
//! requirement of its ports.
//!
//! This file is written as an application is: against `machines::mtd`, in place of std. The
//! `#![no_implicit_prelude]` and `use` lines below do that, and `docs/mtd.md` explains them.
//!
//! Run it with `cargo run --example experimental_app --features experimental`.
//!
//! Prerequisites: `experimental_fetch.rs`, and the `nonblocking::experimental` module
//! documentation.

#![no_implicit_prelude]
#![allow(dead_code)] // the test crate reads this file too, and not `main`
use ::machines::mtd::prelude::*;

// mtd's `Seq`, a borrowed list that keeps its contract, under another name: the
// experimental module's `Seq` is a request's number.
use ::machines::mtd::collections::Seq as Borrowed;
use ::machines::mtd::execution::{Counted, Strict};
use ::machines::mtd::machines::BlackboxMachine;
use ::machines::mtd::nonblocking::experimental::*;
use ::machines::mtd::ops::ControlFlow::{self, Continue};
use ::machines::mtd::push_based::{ended, Faucet};
use ::machines::mtd::thread::sleep;
use ::machines::mtd::time::Duration;

// ── 1. the protocol: every effect of the app, one line each ──
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Sku(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Stock(pub Sku);

protocol! {
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)] pub enum Req;
    #[derive(Clone, Debug, PartialEq)] pub enum Got;
    pub trait World {
        query Price(Sku) -> u64 = price;
        query InStock(Stock) -> (Sku, bool) = in_stock;
    }
}

// ── 2. worlds: the real one is slow and racy; the mock is a pure function ──
pub struct Shop;
impl World for Shop {
    fn price(&self, Sku(n): Sku) -> u64 {
        sleep(Duration::from_millis(u64::from(n * 7919 % 23)));
        Mock.price(Sku(n))
    }
    fn in_stock(&self, s: Stock) -> (Sku, bool) {
        sleep(Duration::from_millis(u64::from(s.0 .0 * 104729 % 17)));
        Mock.in_stock(s)
    }
}
pub struct Mock;
impl World for Mock {
    fn price(&self, Sku(n): Sku) -> u64 {
        u64::from(n) * 100 + 99
    }
    fn in_stock(&self, Stock(sku): Stock) -> (Sku, bool) {
        (sku, sku.0 % 3 != 0)
    }
}

// ── 3. machines: plain business logic; each names what it requires of its input ──

/// Totals prices. A sum cannot see order: `Counted`.
pub struct Total(pub u64);
pub enum Line {
    Ordered(Sku),
    Priced(u64),
}
impl BlackboxMachine<Line> for Total {
    type Yields = Option<Sku>;
    type Footnote = u64;
    type Contract = Counted;
    fn step(&mut self, line: Line) -> ControlFlow<(), Option<Sku>> {
        Continue(match line {
            Line::Ordered(sku) => Some(sku),
            Line::Priced(cents) => {
                self.0 += cents;
                None
            }
        })
    }
    fn end(self) -> u64 {
        self.0
    }
    fn end_boxed(self: Box<Self>) -> u64 {
        self.0
    }
}

/// An audit trail: checks stock, and for an item out of stock checks its substitute. The
/// trail is a list, so order matters: `Strict`.
pub struct Audit(pub Vec<String>);
pub enum Check {
    Wanted(Sku),
    Told(Sku, bool),
}
impl BlackboxMachine<Check> for Audit {
    type Yields = Option<Stock>;
    type Footnote = Vec<String>;
    type Contract = Strict;
    fn step(&mut self, check: Check) -> ControlFlow<(), Option<Stock>> {
        Continue(match check {
            Check::Wanted(sku) => Some(Stock(sku)),
            Check::Told(sku, true) => {
                self.0.eat(format!("{} in stock", sku.0));
                None
            }
            Check::Told(sku, false) => {
                self.0.eat(format!("{} out, trying {}", sku.0, sku.0 + 1));
                Some(Stock(Sku(sku.0 + 1)))
            }
        })
    }
    fn end(self) -> Vec<String> {
        self.0
    }
    fn end_boxed(self: Box<Self>) -> Vec<String> {
        self.0
    }
}

// ── 4. the wiring: ports, and one total match from answers to ports ──
pub struct App {
    total: Port<Raced<Total>, Line>, // no order needed: no waiting
    audit: Port<Ordered<Audit, Check, Stock>, Check>, // order needed: put in order, at most 8 answers owed to it
}
impl Wiring for App {
    type Req = Req;
    type Got = Got;
    type Contract = Counted; // the strictest of its ports' needs
    type Footnote = (u64, Vec<String>);
    fn route(&mut self, seq: Seq, got: Got, out: &mut Outbox<Req, Counted>) {
        match got {
            Got::Price(cents) => self.total.give(seq, Line::Priced(cents), out),
            Got::InStock((sku, yes)) => self.audit.give(seq, Check::Told(sku, yes), out),
        }
    }
    fn finish(self) -> (u64, Vec<String>) {
        (self.total.finish(), self.audit.finish())
    }
}

/// Run the app over `order` in `bin`. An array (`&[u32; N]`) or mtd's `Seq` is an order:
/// each has the list contract.
pub fn run<'a>(
    order: impl Into<Borrowed<'a, u32>>,
    bin: impl SinBin<(Seq, Req), (Seq, Got)>,
) -> (u64, Vec<String>) {
    let order: Borrowed<'a, u32> = order.into();
    let lines: Vec<Line> = order.iter().map(|&n| Line::Ordered(Sku(n))).collect();
    let checks: Vec<Check> = order.iter().map(|&n| Check::Wanted(Sku(n))).collect();
    let (app, asks) = wire(|out| App {
        total: Port::new(Raced::start(Total(0), lines), out),
        audit: Port::new(Ordered::start(Audit(vec![]), 8, checks), out),
    });
    ended(Effects::new(bin, asks).pump_into(app))
}

fn main() {
    let order = [3, 1, 4, 1, 5, 9, 2, 6];
    // Real threads, racing; a cache in front of the world, since `1` is ordered twice.
    let live = run(
        &order,
        Cached::new(
            threads(Shop),
            "prices and stock do not change during an order",
        ),
    );
    println!("total: {}\naudit:\n  {}", live.0, live.1.join("\n  "));
    // The same logic on the mock, on one thread: the test double is one `impl World`.
    assert_eq!(live, run(&order, inline(Mock, Pick::Fifo)));
    println!("same answer on the mock world");
}
