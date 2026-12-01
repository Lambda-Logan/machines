//! Reads a log once, and gives two answers from that one read.
//!
//! The first answer is the lines at or above a level, in log order. The
//! second answer is how many lines each level had.
//!
//! One pass is the point. A pair of two states is itself a state: each half
//! takes its own copy of every item. So one fold fills both halves. With std,
//! you write one closure for `Iterator::fold` that updates both states. This
//! crate composes the two states as a pair, and each half keeps its own step.
//!
//! Algebraically, a pair of states is the product of two monoid actions: its
//! step is the two steps, side by side. One fold of the pair gives the same
//! two answers as a separate fold of each half (`FinishPair.split`). Where
//! each half has a final step, `FinishPair.finish-split` proves the same
//! equation. So one pass gives the same two answers as two passes.
//!
//! The example also shows the claims that types of your own need:
//!
//! * `StableEq` and `StableOrd` on `Level`, so that `Level` can be the key of
//!   a `BTreeMap`;
//! * `Wysiwyg` on `Level`, which a pair of states asks of its item, and on
//!   `Tally`, which a map asks of its states;
//! * `HasUnit` on `Tally`, so that a map can make each key's first state;
//! * two states of your own (`impl MutatedBy`), each with the requirement it
//!   declares.
//!
//! `HAZARDS.md` lists what to test at each claim.
//!
//! This file is written as an application is: against `machines::mtd`, in
//! place of std. The first two lines below do that. The attribute removes
//! std's prelude. The import puts std's prelude back, with this crate's
//! `Iterator` and `Vec` in place of std's. `docs/mtd.md` explains them.
//!
//! Run it with `cargo run --example filter_a_log`.
//!
//! Prerequisites: `sum_a_column.rs`.

#![no_implicit_prelude]
use ::machines::mtd::prelude::*;

use ::machines::mtd::collections::BTreeMap;
use ::machines::mtd::convert::Infallible;
use ::machines::mtd::execution::{Counted, StableEq, StableOrd, Strict};

/// A log line's level, in order of severity.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Level {
    Debug,
    Info,
    Warn,
    Error,
}

// A `BTreeMap` keeps the first of two equal keys, and it orders its keys. So
// a key's equality must mean "cannot be told apart", and its order must come
// from the content and be the same in every run. That is `StableEq` and
// `StableOrd`. The compiler cannot see either fact, so each one is a claim,
// written by hand (`HAZARDS.md`, boundary 6).
//
// Both are true of `Level`. The derived `Eq` and `Ord` of an enum with no
// fields compare the variant, and the variant is all that a `Level` holds.
// Two equal levels are therefore the same value. The order is the order of
// declaration, so it does not depend on an address, a hash or a run.
impl StableEq for Level {}
impl StableOrd for Level {}

// A pair of states gives each half a copy of the item. The item must
// therefore be copyable: `Comonoid`, which every `Clone` type is. It must
// also be `Wysiwyg`: a `&` reference to it never shows a change. `Wysiwyg`
// is a claim too (`HAZARDS.md`, boundary 7). It is true of `Level`, which
// has no fields, so nothing can change behind it.
impl Wysiwyg for Level {}

fn level_of(line: &str) -> Level {
    match line.split_once(' ').map(|(head, _)| head) {
        Some("ERROR") => Level::Error,
        Some("WARN") => Level::Warn,
        Some("INFO") => Level::Info,
        _ => Level::Debug,
    }
}

/// The lines at or above `floor`, in the order the log gave them.
///
/// The crate has no state that keeps only some of its items, so this file
/// writes this one by hand. It takes one `(level, line)` pair at a time, and
/// it keeps the line when the level is at least `floor`.
struct AtLeast<'a> {
    floor: Level,
    lines: Vec<&'a str>,
}

impl<'a> MutatedBy<(Level, &'a str)> for AtLeast<'a> {
    // The kept lines are a list, in which the order and every repeat count.
    // So the state requires each item once, in order: `Strict`. This is a
    // claim (`HAZARDS.md`, boundary 3). `Strict` is the strongest
    // requirement on repeats and order. Under it, two streams are the same
    // only when they are the same list (`Square.list-corner`). So it has no
    // law to test.
    type Contract = Strict;
    type Error = Infallible;
    fn try_eat(&mut self, (level, line): (Level, &'a str)) -> Result<(), Infallible> {
        if level >= self.floor {
            self.lines.eat(line);
        }
        Ok(())
    }
}

/// How many lines a level had.
///
/// `fold::Count` counts, but it is a machine, and a map holds a state for
/// each key. So this count is a state of your own.
#[derive(Debug, PartialEq)]
struct Tally(usize);

/// The count before any line is zero. A map makes each key's first `Tally`
/// from this unit. That is a claim (`HAZARDS.md`, boundary 5): the unit is
/// the answer for no lines.
impl HasUnit for Tally {
    fn unit() -> Self {
        Tally(0)
    }
}

// A map shows each state through `&` (`by_level[&Level::Info]`), so the
// state must be `Wysiwyg` too. That is true of `Tally`: it holds a `usize`
// and nothing that can change behind a `&`.
impl Wysiwyg for Tally {}

impl<'a> MutatedBy<&'a str> for Tally {
    // A count does not depend on the order, and it counts every arrival. So
    // it requires each item once, in any order: `Counted`. The claim to test
    // is that two lines in either order give the same count.
    type Contract = Counted;
    type Error = Infallible;
    fn try_eat(&mut self, _line: &'a str) -> Result<(), Infallible> {
        self.0 += 1;
        Ok(())
    }
}

fn main() {
    // An array carries `Plain`: each line once, in written order, and it ends.
    // A log read from a file carries its own contract already, and needs no
    // claim either; see `sum_a_column.rs`.
    let log = [
        "INFO  started",
        "DEBUG opened the socket",
        "ERROR lost the socket",
        "WARN  retrying",
        "INFO  stopped",
    ];

    // ---- one pass, two answers ----

    // The state is a pair, and each half takes every `(level, line)` pair.
    // The left half keeps the lines at or above `Warn`. The right half is the
    // crate's map of states: it gives each line to the `Tally` of its level.
    // `fold` reads the log once, and fills both halves.
    let start = (
        AtLeast {
            floor: Level::Warn,
            lines: Vec::new(),
        },
        BTreeMap::<Level, Tally>::new(),
    );
    let (serious, by_level) = log
        .into_iter()
        .map(|line: &str| (level_of(line), line))
        .fold(start);

    // The serious lines keep the order of the log, across levels: the error
    // came before the warning. A map from each level to its lines does not
    // keep that order, so the pair holds both answers.
    assert_eq!(
        serious.lines,
        vec!["ERROR lost the socket", "WARN  retrying"]
    );
    println!("serious:  {:?}", serious.lines);

    assert_eq!(by_level.len(), 4);
    assert_eq!(by_level[&Level::Info], Tally(2));
    println!("by level: {by_level:?}");
}
