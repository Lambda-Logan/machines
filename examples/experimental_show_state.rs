//! Where a suspended checkout plan is: its state, printed.
// Written against std's iterators and collections, not the crate's: what these drive is the
// experimental module, whose contracts are on the loop, not on the iterators.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]
#[path = "experimental_checkout.rs"]
mod checkout;
use affine_cat::nonblocking::experimental::{Cx, Request};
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
