//! Where a suspended checkout plan is: its state, printed.
//!
//! A plan's state is data, so a reader can print it. This file runs the checkout plan of
//! `experimental_checkout.rs` against a mock whose charge answers slowly. It answers every
//! request for three turns, runs the plan once more, and prints the step the plan sits at
//! and the requests it waits on.
//!
//! Prerequisites: `experimental_checkout.rs`, and `experimental_plans.rs`.
// This file uses std's iterators and collections, not the crate's.
// The experimental module puts its contracts on the loop that runs the
// requests, not on the iterators that feed it, so the iterators need none.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]
#[path = "experimental_checkout.rs"]
mod checkout;
use machines::nonblocking::experimental::{Cx, Request};
use checkout::*;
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
    let (mut st, mut cx) = (checkout_plan::start(o), Cx::<Req, Got>::default());
    (0..3).for_each(|_| {
        checkout_plan::run(&mut st, &mut cx);
        cx.requests()
            .into_iter()
            .for_each(|(s, r, _)| cx.file(s, r.answered_by(&&shop)));
    });
    checkout_plan::run(&mut st, &mut cx);
    println!(
        "at: {}\nwaiting on: {:?}",
        checkout_plan::at(&st),
        cx.waiting_on()
    );
}
