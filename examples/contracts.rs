//! The smallest statement of what this crate is for. The same numbers are
//! folded two ways. One fold is correct, and the other is a bug the compiler
//! catches.
//!
//! A total does not depend on the order of its items
//! (`FoldScan.total-ignores-order`, over ℕ). A running total does
//! (`FoldScan.tally-sees-order`). In std both compile, so a running total over
//! unordered data is a wrong answer that looks right. Here the second one does
//! not compile.
//!
//! Algebraically, a contract is a set of equations on sequences, and each
//! clause names a structure. Unordered arrivals with repeats form the bag. Two
//! blocks of a bag commute (`Square.bag-corner`); that the bag is the free
//! commutative monoid is argued, not proved. A fold cannot tell two orders
//! apart exactly when its steps commute (`Square.Laws.exact`). The total here
//! adds `u32` values and stops at the maximum. Its steps commute
//! (`Summaries.Saturating.exchange`), so it ignores the order.
//!
//! A running total reads the fold after every item, so it sees the order. The
//! compiler rejects the pair for that reason, and not as a matter of taste.
//!
//! This file is written as an application is: against `machines::mtd`, in
//! place of std. The first two lines below do that. `docs/mtd.md` explains
//! them.
//!
//! Run it with `cargo run --example contracts`.
//!
//! Prerequisites: none.

#![no_implicit_prelude]
use ::machines::mtd::prelude::*;

use ::machines::mtd::collections::HashSet;
use ::machines::mtd::execution::*;
use ::machines::mtd::fold::{sum, Sum};
use ::machines::mtd::iter::declare;
use ::machines::mtd::scan::Running;

/// The contract of readings from three sensors: each sensor reports once, and
/// nothing fixes the order the reports arrive in.
///
/// Use `declare` to claim a contract that a std value's type does not record.
/// Its second argument records why the claim holds, so a reader can audit it
/// and a test can check it. `HAZARDS.md` lists what to test at each claim.
type OneReadingPerSensor = Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>;

fn main() {
    // ---- the answer that does not depend on the order ----

    // A stand-in for sensor readings, which arrive in no fixed order. The claim
    // declares less than the array gives, so the reason is true of the array.
    let readings = declare::<OneReadingPerSensor, _>(
        [3u32, 1, 4],
        "a literal array: each item once, and it ends; AnyOrder is weaker than its written order",
    );
    let total = sum().fold_wrapped(readings);
    assert_eq!(total, Some(Sum(8)));

    // ---- the answer that does depend on the order ----

    // The same three numbers, as a stand-in for clock ticks, which arrive in a
    // fixed order. An array carries `Plain`, so it needs no claim.
    let ticks = [3u32, 1, 4];
    let running: Vec<Sum<u32>> = ticks.into_iter().through(Running(sum())).collect();
    assert_eq!(running.as_slice(), [Sum(3), Sum(4), Sum(8)]);

    // ---- the pair the compiler rejects ----

    // Apply `Running` to the readings instead of the ticks, and the program
    // does not build. The error names the clause that failed and what to do:
    //
    //   error[E0277]: this stream has no order that is the same on every run,
    //                 and this consumer needs one
    //      |
    //      |     readings.through(Running(sum()))
    //      |              ------- ^^^^^^^^^^^^^^ needs `ConsistentOrder`; the
    //      |                      stream gives `machines::execution::AnyOrder`
    //      |
    //      = note: a `HashSet`, `HashMap`, channel or environment has no order:
    //              sort it (`.sorted()`), collect a `BTreeSet`/`BTreeMap`, or
    //              keep it unordered (`Vec::from_stream`, a set, a total)
    //
    // The `scan` module documentation runs that rejection as a `compile_fail`
    // example. That example checks the error code, E0277, and not the text.

    // ---- the same shape, from a real unordered source ----

    // A `HashSet` gives its members in no fixed order, so it needs no claim.
    // The crate's own collections record the contract of what filled them. A
    // set keeps each value once, so the total is 8 only because 3, 1 and 4
    // differ.
    let distinct = HashSet::from([3u32, 1, 4]);
    assert_eq!(distinct.into_iter().fold(Sum(0)), Sum(8));

    println!("a total accepts both sources; a running total accepts only the ordered one");
}
