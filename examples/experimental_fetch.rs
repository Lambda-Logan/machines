//! The range 1..=5, one request per number, each answer mapped: a pipeline, so this file
//! requires no machine. The requests run side by side on threads that sleep a random time, and
//! `map_async` gives the answers back in the order of the range.
//!
//! `map_async` earns the contract the `declare` call records. Each answer arrives once, in
//! the order of the input, so the answers are in the list class (`Square.list-corner`). The
//! list is the free monoid (argued, not proved). The stream ends unless an answer never
//! comes, which is `EndsOrStalls`.
//!
//! This file is written as an application is: against `machines::mtd`, in place of std. The
//! `#![no_implicit_prelude]` and `use` lines below do that, and `docs/mtd.md` explains them.
//!
//! Run it with `cargo run --example experimental_fetch --features experimental`.
//!
//! Prerequisites: the `nonblocking::experimental` module documentation.

#![no_implicit_prelude]
use ::machines::mtd::prelude::*;

use ::machines::mtd::execution::{
    CanExitEarly, ConsistentOrder, EndsOrStalls, Provides, RepeatsMatter,
};
use ::machines::mtd::iter::declare;
use ::machines::mtd::nonblocking::experimental::{map_async, Seq, Threads};
use ::machines::mtd::time::{Duration, SystemTime};

/// The mock server: sleep a random time, answer `{"n":3,"square":9}`.
fn get((seq, n): (Seq, u32)) -> (Seq, String) {
    let nanos = SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .map_or(0, |d| d.subsec_nanos());
    ::machines::mtd::thread::sleep(Duration::from_millis(u64::from(nanos % 300)));
    println!("  answer for {n} came back");
    (seq, format!("{{\"n\":{n},\"square\":{}}}", n * n))
}
fn parse(body: String) -> Option<u32> {
    body.split_once("\"square\":")?
        .1
        .strip_suffix('}')?
        .parse()
        .ok()
}

fn main() {
    let answers = map_async(1..=5u32, Threads::new(get), 5);
    // The claim the adapter earns: every answer once, in the order of the range; it ends
    // unless an answer never comes.
    type InRangeOrder = Provides<RepeatsMatter, ConsistentOrder, EndsOrStalls, CanExitEarly>;
    let squares: Vec<Option<u32>> =
        declare::<InRangeOrder, _>(answers, "map_async gives answers in the order of its input")
            .map(parse)
            .collect();
    println!("{squares:?}");
    assert_eq!(squares, vec![Some(1), Some(4), Some(9), Some(16), Some(25)]);
}
