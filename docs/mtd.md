# mtd

This module is std's module paths, with no loops. Every stream declares what it means.
Every consumer declares what it requires. The compiler checks one against the other.

## Start here

```text
Cargo.toml   machines = "0.4"                         // features = ["derive"] for the derives
every module #![no_implicit_prelude]
             use ::machines::mtd::prelude::*;          // std's prelude, with mtd's Iterator and Vec
nested mod   use ::machines::mtd::prelude::*;          // again: the parent's import does not reach it
imports      std::x  ->  ::machines::mtd::x            // same paths
lints        clippy.toml + machines-lint      // the Lints section
```

**Words this guide uses.** Each is defined here, before its first use.

* A **contract** is what a stream declares about its items. It has four clauses: repeats,
  order, ending and early exit. `Provides<..>` writes one, with one type for each clause.
* A **need** is what a consumer requires, in the same four clauses. A **given** value is
  what a stream provides for one clause.
* A **state** is a value that takes items one at a time. A **fold** runs a state over a
  stream: `xs.fold(state)`.
* A **machine** takes items and yields answers, and it keeps its state apart.
  `xs.through(machine)` runs it on each item. `machine.fold_wrapped(xs)` folds a stream
  with it, and gives `None` when the stream has no items.
* A **claim** is a declaration that the compiler cannot check. `declare` and
  `faucet_by_pull!` make claims, each with a reason string. A trait impl that names a
  contract or a law is a claim too.
* `Plain` is the list contract: `Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds,
  CanExitEarly>`. `Text` is the same contract, for a text's pieces and bytes.
* `ByHand` is the contract of a container that you fill by hand: `Idempotent` and
  `AnyOrder`, so it claims nothing about repeats or order.
* `G` is a container's contract parameter, as in `Vec<T, G>`. `Seq<'_, T, G>` is a
  borrowed slice that keeps its contract.
* `Per<A, W>` is a keyed order clause: `A` is the order across keys, and `W` is the order
  of one key's values.

**Do not convert a loop statement by statement. Name the algebra it computes.**

1. What does the input mean? That is its **contract**.
2. What is the answer? That is a **state**: a value that takes items one at a time.
3. **Fold.** The compiler checks 1 against 2.

```rust
#![no_implicit_prelude]
use ::machines::mtd::prelude::*;
use ::machines::mtd::fold::{Max, Sum};

// std: let mut t = 0; let mut m = 0; for c in &costs { t += c; m = m.max(*c); }
let costs = vec![3u32, 9, 4];
assert_eq!(costs.into_iter().fold((Sum(0), Max(0))), (Sum(16), Max(9)));
```

**Contracts.** Which streams are the same as `[2, 2, 87]`?

| contract | same as `[2, 2, 87]` | think of |
|---|---|---|
| list contract (`RepeatsMatter`, `ConsistentOrder`) | only itself | a file's lines; a text; an array; `vec![..]` |
| `Stutters` (`Idempotent`, `ConsistentOrder`) | `[2, 87]`, `[2, 87, 87]`; not `[87, 2]` | a retried step (the same event delivered again at once) |
| bag (`RepeatsMatter`, `AnyOrder`) | `[87, 2, 2]`; not `[2, 87]` | costs to total; a `HashSet`'s members |
| set (`Idempotent`, `AnyOrder`) | `[87, 2]`, `[2, 87, 2, 2]` | user IDs that opted out |

Algebraically, each row is a monoid of streams. The list is the free monoid, the bag the
free commutative monoid, and the set the free semilattice. In `Stutters`, each item is
idempotent, and the order stays. That each structure is free is argued, not proved. For
the list, `Action.feed-unique` proves the universal property in the form of an action.

`Square.list-corner` and `Square.set-exact` prove exactly which streams the list and the
set count as the same. `Square.bag-corner` proves only that two blocks commute under the
bag. `Square.stutter-exact` proves the classes of `Stutters` for lists of naturals. For
other items, they are argued.

A state may claim a contract exactly when its step keeps that contract's equations. This
holds for the idempotence and order clauses (`Square.Laws.exact`; per key,
`Square.Keyed.keyed-sound` and `Square.Keyed.keyed-complete`).

Block replay is at-least-once redelivery after a crash. It repeats a block:
`[2, 87, 2, 87]`. `Stutters` does not equate that with `[2, 87]`, so block replay is not
this contract. No named contract covers it yet.

Two more clauses complete a contract. The conversion guide holds every value of both.

**Does it end?** The finiteness clause is the set of what a stream may do. A stream may
end, stall (a call that never returns), or go on for ever. `AlwaysEnds` is {ends}, and
`NeverEnds` is {never}. A source the crate cannot see gives `EndsOrStalls`, which is what a
fold accepts.

Algebraically, the finiteness clause is the powerset lattice of the three atoms. A stream
meets a need exactly when its set is a subset of the need's. The compiler decides that
inclusion with a type, `execution::lattice::Subset`, and the decision is exact
(`Lattice.sub?-sound`, `Lattice.sub?-complete`).

**Is a prefix an answer?** These are the main given values of the exit clause:

* `CanExitEarly`: `[2, 2]` is a valid answer of `[2, 2, 87]`.
* `MustFinish`: only the whole is an answer.
* `SoFar`: the answer is what has arrived so far, a part that an arrival chose.

Algebraically, the clause is two bits: a prefix is an answer, and the stream is whole. A
meet of two needs requires what either need requires (`Lattice.needMeet-exact`).

**When stuck:** what is the answer, as a value that takes items one at a time? Write that
type. Fold.

Next: the conversion guide
([`machines::mtd::rewriting`](https://docs.rs/machines/latest/machines/mtd/rewriting/index.html)) states the
install steps, the replacements for std's code, and the compiler errors with their fixes.
`HAZARDS.md` lists what to test.

## Sources

| source | contract |
|---|---|
| arrays, `vec![..]`, `str` pieces (`chars`, `split`, `lines`, `bytes`), finite ranges (`0..n`), `Option`, `env::args` | the list contract: use freely |
| `HashSet`, `BTreeSet` | each member once; `HashSet` in any order, `BTreeSet` sorted |
| `HashMap`, `BTreeMap` | one value per key |
| `env::vars`, `net::Incoming` | any order |
| `fs::read_dir` | may repeat, any order, may end |
| a file's or socket's `lines()` | in order, may end |
| `fs::read`, `io::read_to_end` (a file, stdin, a socket, a pipe) | `Vec<u8, Text>`: the list contract |
| `&[T]` | **claims nothing**: reads for `max`, `any`, a set, `sorted()` |
| a std `Vec` | **no contract**: every fold rejects it. `iter::from_std(v.iter())` gives it the contract of a slice's iterator: it ends, and it claims nothing else |
| `iter::from_std(it)`: a std iterator | the contract of its type: a range's, a container's (it ends), `0..`'s (never ends) |
| `iter::from_unseen(it)`: another crate's | may repeat, in any order; with no reason string, it declares `EndsOrStalls` (an endless one counts as a stall) and `CanExitEarly` |

**An array records what filled it; a bare slice does not.** An array carries the list
contract: its order is written in the source. A bare `&[T]` (or a std `Vec`) records
nothing of what filled it: a std `Vec` filled from a `HashSet` looks ordered and is not. So
a slice still reads, but claims nothing. Three ways keep more than that:

* keep the contract while borrowing: `Seq<'_, T, G>`, from `vec.as_seq()` or `Seq::from(&array)`.
  A public function takes a `Seq` where it took `&[T]`;
* copy: `Vec::from(&array)` or `Vec::from(b"..")` (list contract), `seq.to_vec()` (the `Seq`'s),
  `Vec::<T, ByHand>::from(slice)` (nothing);
* a buffer whose order is its content (a message's bytes): claim it, once, at the boundary:
  `Seq::<u8, Plain>::declare(buf, "a message: its order is its content")`.

## What changes from std

* **`fold` takes a state.** `xs.fold(Sum(0))`, not `xs.fold(0, |a, b| a + b)`.
* **`next` is sealed.** Read with `first`, `nth(0)`, `find`, or a fold.
* **No `for` over this module's containers.** A fold, a `map`, or a `collect`.
* **The compiler rejects std's methods that hide a loop:** `for_each`, `try_for_each`, `reduce`, `scan`,
  `max_by`, `min_by`, `is_sorted_by`, `rposition`. Fold into a state, run a machine, or give a
  key (`max_by_key`).
* **Closures are `Fn`.** State lives in the state, not in the closure.
* **No `Extend`.** Add an item or a run with `eat`. Fold a stream into the collection with
  `xs.fold(&mut v)`. For a map whose last value wins, fold with
  `pairs.fold(map.overwrites())`.
* **A fold reads to the end.** So only a machine that stops can fold a stream that never
  ends (`forever`). One example is `take_first().fold_wrapped(forever(..))`. Another is a
  server: it requires `NeverEnds`, and it stops (`Break`) on a shutdown item.
* **`collect` means what std's means, or does not compile.** A map keeps the last value per
  key, so it requires each key's values in order. `Option<Vec<T>>` is `None` if any item is.
* **Merging is a fold: `FoldFrom`.** A map of totals is
  `FoldFrom(HashMap::<K, Sum<u32>>::new()).fold(pairs)`.
* **Containers carry what filled them.** `Vec<T, G>` records the contract of its source. It
  offers a method only where the method's answer is true: a `Vec` built from a `HashSet` has
  a length and no first item. Hand-written `Vec`s (`push`, `retain`, `sort`) are `Vec<T, ByHand>`, which
  claim nothing until `sorted()`. They have no method that reads a position or an end
  (`pop`, `remove`, `truncate`, `split_off`).
* **A map's entries keep their keys.** `map` over pairs may change keys, so the compiler rejects it.
  Use `map_values`, `rekey`, or `values()`.
* **A total is the same in every order.** `Sum` of unsigned integers saturates, and `Sum` of
  `Result<_, Overflow>` checks. `Sum` of signed integers wraps, because an overflow report there
  depends on the order. For a signed total, use a type wide enough for the data.
* **Refused std items** each name their replacement: `iter::from_fn`, `successors`,
  `repeat_with` (use `iter::unfold`, `iter::forever`: a claim); `iter::Sum`,
  `iter::Product` (use `fold::Plus`, `fold::Times`); `DoubleEndedIterator`,
  `ExactSizeIterator` (use `rev()`, `count()`).

```rust
#![no_implicit_prelude]
use ::machines::mtd::prelude::*;
use ::machines::mtd::collections::HashMap;
use ::machines::mtd::execution::ByHand;
use ::machines::mtd::fold::{FoldFrom, Sum};

let text = "the cat saw the other cat";
let counts = FoldFrom(HashMap::<&str, Sum<u32>>::new()).fold(text.split_whitespace().map(|w| (w, 1)));
assert_eq!((counts[&"the"], counts[&"saw"], counts.len()), (Sum(2), Sum(1), 4));
assert_eq!(text.split(' ').first(), Some("the"));

let mut picked: Vec<u32, ByHand> = Vec::new();
picked.push(3);
picked.push(1);
assert_eq!(picked.sorted().first(), Some(&1));
```

Code that keeps std's prelude imports this module's names one by one. Pass a std source to
a machine whole. Do not chain a method on it: rustc finds that method in both `Iterator`
traits (E0034).

```rust
use machines::mtd::fold::count;
use machines::mtd::machines::Machine;
assert_eq!(count().fold_wrapped("one two three".split(' ')), Some(3));
```

## Cost

The converted crates took 1.0x to 3x the time of the original loops. Each figure is one
run on a shared computer, in a release build. A checksum took 1.0x, the parsers about 2x,
and the edit-distance tables 1.5x to 3x. A CSV reader took 2x without its `memchr` fast
path.

The conversion guide's "Making converted code faster" gives three lawful fixes:

* Take runs, not items. `chunks` keeps the contract. The action law makes the change exact:
  `feed (xs ++ ys) = feed ys . feed xs` (`Action.feed-++`).
* Tabulate dispatch with `DfaMachine`. On one lexer, the table ran 2.5x faster than the
  `match`.
* Fold by value, not into `&mut held`. In one conversion, a fold into `&mut held` stopped
  vectorisation, and the fold took 1.3x to 1.7x the time.

## Paths

| path | what it is |
|---|---|
| `machines::mtd::vec::{Vec, IntoIter, Drain}`, `machines::mtd::vec!` | the crate's `Vec`, its iterators, its literal |
| `Vec::from(array)`, `Vec::from(&array)`, `Vec::<u8, Text>::from(string)` | an array or a text's bytes: list contract (std: `to_vec`, `into_bytes`) |
| `Vec::<T, ByHand>::from(slice)` | a bare slice: claims nothing |
| `a.eat(x)`, `a.eat(b)`, `a.eat(&array)` | std's `push`, `append`, `extend_from_slice`. `a` takes an item, or a run (`Vec`, `Seq`, array) that claims at least `a`'s `G`. Only a `Vec` by hand takes a bare slice. |
| `xs.fold(&mut a)`, `pairs.fold(map.overwrites())` | std's `extend`: there is no `Extend`; the fold requires what `collect` requires |
| `a.split_off(i)`, `vs.concat()` | std's, keeping `G`; `split_off` requires positions |
| `machines::mtd::io::read_to_end(reader)`, `machines::mtd::fs::read(path)` | a reader's or a file's bytes: `Vec<u8, Text>`; only readers of the system (std only) |
| `machines::mtd::collections::{Seq, HashMap, HashSet, BTreeMap, BTreeSet, VecDeque, BinaryHeap, LinkedList}` | the crate's collections, and their modules with std's other items (`Entry`, and so on) |
| `machines::mtd::collections::{Counts, Splits, Writable}` | the traits that a collection's methods require of a contract: a length, a split, a write by hand |
| `machines::mtd::sync::mpsc` | channels whose receiver is a stream |
| `machines::mtd::array::from_fn` | std's, taking `Fn` |
| `machines::mtd::iter` | the crate's iterator traits and combinators, with std's sources and adapter types, and std's redundant items as refusals (`from_fn`, `successors`, `repeat_with`, `Sum`, `Product`, `Extend`) |
| `machines::mtd::faucet_by_pull!` | the macro that gives a source of your own a contract, before its `Iterator` impl |
| `machines::mtd::cata::deref_holes!` | the macro that makes a pointer of your own a child of a tree fold, through its `Deref` |
| `::machines::Recursive`, `::machines::recursive_family`, `::machines::Wysiwyg`, `::machines::Finite` | the derive macros, at the crate root, with the `derive` feature: write `#[derive(::machines::Recursive)]` |
| `machines::mtd::{base, cata, data, execution, fold, machines, push_based, scan, sealing, slots, std_iters}` | every module of the `machines` crate, at the same path |
| `machines::mtd::rewriting` | the conversion guide |
| `machines::mtd::prelude` | std's prelude (`Option`, `Some`, `Ok`, `String`, `Box`, and so on), with the crate's traits and `Vec` in place of std's; [its page](https://docs.rs/machines/latest/machines/mtd/prelude/index.html) lists each change |
| everything else | std's, at the same path |

Without std, depend on the `machines` crate with `default-features = false`, from a
`no_std` crate that writes `extern crate alloc;`. The paths are then core's and alloc's. The
prelude is core's, with alloc's `Box`, `String`, `ToString` and `ToOwned`, and the same
swaps.

Without std, these items are missing, because each one requires std:

* `HashMap` and `HashSet`;
* `sync::mpsc`, `fs`, `io`, `env` and `thread`;
* `time::{Instant, SystemTime}`, `println!` and `iter::Join`;
* std's I/O sources, and the hashing machines.

`net` keeps core's addresses.

## Lints

Two tools. Use both.

* **Clippy with `clippy.toml`.** Clippy rejects these items:
  * every method of std's `Iterator`, with what to use instead;
  * std's sources driven by a closure;
  * std's methods outside `Iterator` that run an `FnMut` per item: `array::from_fn`,
    `fill_with`, `sort_by`, `binary_search_by`, `retain`, `dedup_by`, and so on;
  * std's ways to a std `Vec` that drop a contract: `to_vec`, `concat`, `join`,
    `into_bytes`, `fs::read` and `read_to_end`;
  * std's collections: `Vec`, `VecDeque`, `LinkedList`, `BinaryHeap`, `BTreeMap`,
    `BTreeSet`, `HashMap` and `HashSet`. Use this module's, which carry what filled them;
  * interior mutability: `Cell`, `RefCell`, `Mutex`, the atomics, `thread_local!`, and so
    on.

  Clippy matches by path, so it does not catch this module's types under std's names.
* **A crossing to std.** Where an API requires std's collection, cross with `into_std()`
  (out) or `From` (in). Mark the site with `#[allow(clippy::disallowed_types, reason = "..")]`.
  The reason states why std's type is required there. The `reason` field requires Rust 1.81
  or later. Before 1.81, write the reason in a comment above the site.
* **`machines-lint`** finds every `for`, `while`, `while let` and `loop`: in code, in macros, and
  in the Rust examples of doc comments and Markdown files.

To set up clippy, copy `clippy.toml` to the crate root. Or set `CLIPPY_CONF_DIR` in
`.cargo/config.toml`:

```toml
[env]
CLIPPY_CONF_DIR = { value = "path/to/machines", relative = true }
```

Run:

```text
cargo clippy --all-targets -- -D clippy::disallowed_methods -D clippy::disallowed_types -D clippy::disallowed_macros
cargo run --manifest-path path/to/machines/Cargo.toml --features lint --bin machines-lint -- path/to/crate
```

**Check the setup once.** A silent run may mean clippy never read `clippy.toml`. Add
`let _ = std::iter::once(1).count();` and a `for` loop to one file. Run both tools: both
must fail, and then delete the two added lines.

A loop that must stay records its reason, on its line or the line above it:

```text
// allow(loop): the one driver of the crate; every fold reads through it.
```

Four cases need care:

* **Markdown.** `machines-lint` reads the fences that rustdoc compiles. A `.rs` file may
  include a `.md` file as docs (`#[doc = include_str!("README.md")]`). In such a file, a
  fence with no language is Rust, so tag pasted errors and shell output there as `text`. In
  any other `.md` file, only a fence tagged `rust` (or `no_run`, `ignore`, `compile_fail`,
  and so on) is Rust.
* **Dependencies' macros.** A `macro_rules!` from another crate expands into yours and is
  linted as yours (`bencher::benchmark_main!` is one).
* **Doc examples.** Clippy does not lint doctests; `machines-lint` does.
* **`#[allow]`.** `#[allow(clippy::disallowed_methods)]` lifts the lint with no reason
  required. Write one anyway. For `thread_local!`, only a crate-root `#![allow]` works.

What neither tool catches:

* recursion: a loop on the stack;
* `map(effect).collect::<()>()` and `all(|x| { effect; true })`: they run a closure per item;
* std's other methods that run an `FnMut` per item, and those of other crates. Examples are
  `<[T; N]>::map`, a slice's `split` and `chunk_by`, and a `str` pattern that is a closure.
  Add them to `disallowed-methods`;
* loops in other crates, and their own interior mutability (`parking_lot::Mutex`): add those
  types to `disallowed-types`;
* a loop a proc-macro emits;
* a std collection behind an allowed crossing, or behind a type alias. Clippy catches the
  alias, and not its uses. A std `Vec` takes any stream, and `declare` then claims whatever
  you write. Keep crossings at API boundaries, each with its reason.
