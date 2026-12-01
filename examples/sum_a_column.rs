//! Sum one column of a CSV file on disk.
//!
//! This is the shape of most first jobs: open a file, read it once, and reduce
//! it to one number. It uses four things, and nothing else: a contract, a
//! claim, a state, and a fold.
//!
//! The file's lines carry a contract already. `std_iters` gives
//! `io::Lines<BufReader<File>>` the strongest contract that is true of it. Each
//! line arrives once, in the order of the file, and the read either ends or
//! stalls. A read can stall, so the clause is `EndsOrStalls` and not
//! `AlwaysEnds`.
//!
//! Algebraically, under this contract two streams are the same exactly when
//! they are the same list (`Square.list-corner`). A fold is an action of the
//! list on the state. So a fold of the whole file equals a fold of its first
//! lines, continued over the rest (`Action.feed-++`). The fold is the only
//! such action from a given step (`Action.feed-unique`). That the list is the
//! free monoid is argued, not proved.
//!
//! That `Sum` is a monoid is argued, not proved; a test in `src/fold.rs`
//! checks its laws. Given those laws, its fold from zero is a homomorphism out
//! of the list (`Action.Monoidal.hom`). The fold of `xs ++ ys` is the fold of
//! `xs` plus the fold of `ys`.
//!
//! This file is written as an application is: against `machines::mtd`, in
//! place of std. The first two lines below do that. The attribute removes
//! std's prelude. The import puts std's prelude back, with this crate's
//! `Iterator` and `Vec` in place of std's. `docs/mtd.md` explains them.
//!
//! Run it with `cargo run --example sum_a_column`.
//!
//! Prerequisites: `contracts.rs`.

#![no_implicit_prelude]
use ::machines::mtd::prelude::*;

use ::machines::mtd::execution::*;
use ::machines::mtd::fold::{sum, Sum};
use ::machines::mtd::fs::{self, OpenOptions};
use ::machines::mtd::io::{self, BufRead, BufReader, Seek, Write};
use ::machines::mtd::iter::declare;

fn main() -> io::Result<()> {
    // A file to read. A real program already has one. `create_new` fails if
    // the path exists, so the example never writes through a link that is
    // already there. It writes the file, and reads it back through the same
    // handle.
    let path = ::machines::mtd::env::temp_dir().join(format!(
        "machines-sum-a-column-{}",
        ::machines::mtd::process::id()
    ));
    let mut file = OpenOptions::new()
        .read(true)
        .write(true)
        .create_new(true)
        .open(&path)?;
    file.write_all(b"widget,3\nsprocket,1\nflange,4\n")?;
    file.rewind()?;

    // ---- read it once, and total the second column ----

    let file = BufReader::new(file);

    // The lines of a file are read once, in file order. `std_iters` records
    // that contract on the type of `file.lines()`, so no claim is needed here.
    let counts = file
        .lines()
        .map(|line: io::Result<String>| line.expect("the file is readable"))
        // Each line is `name,count`. Take the count: the last field.
        .map(|line: String| {
            // `rsplit` is a stream of the fields, from the end of the line.
            // `first` reads one item and stops. `next` is sealed, so
            // `rsplit(',').next()` does not compile here (E0061).
            //
            // Only this crate's `Iterator` is in scope, so each method has
            // one meaning. A module that keeps std's prelude has std's
            // `Iterator` in scope too. There, a method that both traits
            // have (`next`, `nth`, `map`) is ambiguous on `str::RSplit`
            // (E0034).
            let count = line.rsplit(',').first().unwrap_or("0");
            count.trim().parse::<u32>().unwrap_or(0)
        });

    // `fold` runs a state over every item. `Sum` is the state; its answer is
    // the total. The fold reads the stream to its end, which the contract
    // allows.
    let total: Sum<u32> = counts.fold(Sum(0));
    assert_eq!(total, Sum(8));
    println!("total of the second column: {}", total.0);

    // ---- the same job, when the data is already in memory ----

    // An array carries `Plain`: each item once, in written order, and it
    // ends. The crate sees that, so the array needs no claim. `fold_wrapped`
    // makes its state from the first item, so it gives `None` for no items.
    assert_eq!(sum().fold_wrapped([3u32, 1, 4]), Some(Sum(8)));

    // A bare slice does not record what filled it, so it claims nothing, and
    // `sum` rejects it: a repeat changes a total. Where you know what filled
    // the slice, `declare` states that as a claim, with its reason. The
    // compiler does not check the reason, so a test must (`HAZARDS.md`,
    // boundary 1).
    let held: &[u32] = &[3, 1, 4];
    let claimed = declare::<Plain, _>(
        held,
        "a literal slice: each count once, in written order, and it ends",
    );
    assert_eq!(sum().fold_wrapped(claimed), Some(Sum(8)));

    fs::remove_file(&path)?;
    Ok(())
}
