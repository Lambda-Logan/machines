//! Where a suspended checkout plan is: its state, printed.
//!
//! A plan's state is data, so a reader can print it. This file runs the checkout plan of
//! `experimental_checkout.rs` against a mock whose charge answers slowly. It answers every
//! request for three turns, then runs the plan once more. It prints the step the plan sits
//! at, and the requests it waits on.
//!
//! This file is written as an application is: against `machines::mtd`, in place of std. The
//! `#![no_implicit_prelude]` and `use` lines below do that, and `docs/mtd.md` explains them.
//! The three turns are a fold: each turn is an item, and the state is the plan with its
//! ledger.
//!
//! Run it with `cargo run --example experimental_show_state --features experimental`.
//!
//! Prerequisites: `experimental_checkout.rs`, and the `nonblocking::experimental` module
//! documentation.

#![no_implicit_prelude]
use ::machines::mtd::prelude::*;

#[path = "experimental_checkout.rs"]
mod checkout;

use ::machines::mtd::convert::Infallible;
use ::machines::mtd::execution::{Counted, Strict};
use ::machines::mtd::machines::MutatedBy;
// Its `Kind` (a query or a command) is renamed: `checkout` has a `Kind` of its own (the step
// of a checkout).
use ::machines::mtd::nonblocking::experimental::{Cx, Kind as Asked, Request, Slot};
use checkout::*;

/// The plan, its ledger, and the shop that answers it. A turn runs the plan until it
/// waits, then answers every request it made.
struct Turns<'a> {
    st: checkout_plan::State,
    cx: Cx<Req, Got>,
    shop: &'a Mock,
}
impl MutatedBy<u32> for Turns<'_> {
    // A turn moves the plan, so the turns count and keep their order: `Strict`. A range
    // gives each turn once, in order.
    type Contract = Strict;
    type Error = Infallible;
    fn try_eat(&mut self, _turn: u32) -> Result<(), Infallible> {
        checkout_plan::run(&mut self.st, &mut self.cx);
        // The ledger gives each request once, in an order that this run chose.
        let asked = self.cx.requests();
        asked.into_iter().fold(Answers {
            cx: &mut self.cx,
            shop: self.shop,
        });
        Ok(())
    }
}

/// Answers each request from the shop, and files the answer in the ledger.
struct Answers<'a> {
    cx: &'a mut Cx<Req, Got>,
    shop: &'a Mock,
}
impl MutatedBy<(Slot, Req, Asked)> for Answers<'_> {
    // The ledger counts each answer it files as an arrival, so the order of filing is part of
    // what it holds. The checkout plan has no `first!`, so that order changes no answer. Each
    // answer must be filed once: `Counted`. The ledger gives its requests in no fixed order.
    type Contract = Counted;
    type Error = Infallible;
    fn try_eat(&mut self, (s, r, _): (Slot, Req, Asked)) -> Result<(), Infallible> {
        self.cx.file(s, r.answered_by(&self.shop));
        Ok(())
    }
}

fn main() {
    let shop = Mock::new(|_, k, t| {
        if k == Kind::Charge && t == 1 {
            Fault::Slow
        } else {
            Fault::Ok
        }
    });
    let o = Order {
        id: OrderId(7),
        sku: 7,
        cents: 700,
    };
    let start = Turns {
        st: checkout_plan::start(o),
        cx: Cx::<Req, Got>::default(),
        shop: &shop,
    };
    let Turns { mut st, mut cx, .. } = (0..3u32).fold(start);
    checkout_plan::run(&mut st, &mut cx);
    println!(
        "at: {}\nwaiting on: {:?}",
        checkout_plan::at(&st),
        cx.waiting_on()
    );
}
