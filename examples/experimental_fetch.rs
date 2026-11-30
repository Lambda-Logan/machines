//! The range 1..=5, one request per number, each answer mapped: a pipeline, so no machine is
//! needed. The requests run side by side on threads that sleep a random time; `map_async`
//! gives the answers back in the order of the range.
// Written against std's iterators and collections, not the crate's: what these drive is the
// experimental module, whose contracts are on the loop, not on the iterators.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]
use affine_cat::execution::{CanExitEarly, ConsistentOrder, EndsOrStalls, Provides, RepeatsMatter};
use affine_cat::iter::{declare, Iterator};
use affine_cat::nonblocking::experimental::{map_async, Seq, Threads};
use std::time::{Duration, SystemTime};

/// The mock server: sleep a random time, answer `{"n":3,"square":9}`.
fn get((seq, n): (Seq, u32)) -> (Seq, String) {
    let nanos = SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .map_or(0, |d| d.subsec_nanos());
    std::thread::sleep(Duration::from_millis(u64::from(nanos % 300)));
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
    assert_eq!(squares, [Some(1), Some(4), Some(9), Some(16), Some(25)]);
}
