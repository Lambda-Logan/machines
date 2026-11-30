# mtd

This module is std's module paths, with no loops. Every stream declares what it means.
Every consumer declares what it requires. The compiler checks one against the other.

## Start here

```text
Cargo.toml   machines = { path = ".../machines" }
every module #![no_implicit_prelude]
             use ::machines::mtd::prelude::*;          // std's prelude, with mtd's Iterator and Vec
imports      std::x  ->  ::machines::mtd::x            // same paths
lints        clippy.toml + machines-lint      // the Lints section
```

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

Block replay (at-least-once redelivery after a crash) repeats a block, `[2, 87, 2, 87]`,
which stuttering does not equate with `[2, 87]`: it is not this contract, and has no named
contract yet.

Plus two more. **Does it end?** The set of what it may do: end (`AlwaysEnds` = {ends}),
stall (a call that never returns), go on for ever (`NeverEnds` = {never}); a source the
crate cannot see gives `EndsOrStalls`, which is what a fold accepts. **Is a prefix an
answer?** `CanExitEarly`: `[2, 2]` is a valid answer of `[2, 2, 87]`; `MustFinish`: only the
whole is; `SoFar`: what has arrived so far, a part an arrival chose. The conversion guide
holds every value of both clauses.

**When stuck:** what is the answer, as a value that takes items one at a time? Write that
type. Fold.

Next: the conversion guide ([`machines::mtd::rewriting`](crate::mtd::rewriting)) states the
install steps, the replacements for std's code, and the compiler errors with their fixes.
`HAZARDS.md` lists what to test.

## Sources

| source | contract |
|---|---|
| arrays, `vec![..]`, `str` pieces (`chars`, `split`, `lines`, `bytes`), ranges, `Option`, `env::args` | the list contract: use freely |
| `HashSet`, `BTreeSet` | each member once; `HashSet` in any order, `BTreeSet` sorted |
| `HashMap`, `BTreeMap` | one value per key |
| `env::vars`, `net::Incoming` | any order |
| `fs::read_dir` | may repeat, any order, may end |
| a file's or socket's `lines()` | in order, may end |
| `fs::read`, `io::read_to_end` (a file, stdin, a socket, a pipe) | `Vec<u8, Text>`: the list contract |
| `&[T]`, a std `Vec` | **claims nothing**: reads for `max`, `any`, a set, `sorted()` |
| `iter::from_std(it)`: a std iterator | the contract of its type: a range's, a container's (it ends), `0..`'s (never ends) |
| `iter::from_unseen(it)`: another crate's | claims nothing; it ends or stalls |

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
* **std's methods that hide a loop are refused:** `for_each`, `try_for_each`, `reduce`, `scan`,
  `max_by`, `min_by`, `is_sorted_by`, `rposition`. Fold into a state, run a machine, or give a
  key (`max_by_key`).
* **Closures are `Fn`.** State lives in the state, not in the closure.
* **No `Extend`.** Add an item or a run with `eat`; fold a stream into the collection:
  `xs.fold(&mut v)`, or for a map whose last value wins, `pairs.fold(map.overwrites())`.
* **A fold reads to the end.** So a stream that never ends (`forever`) is folded only by a
  machine that stops: `take_first().fold_wrapped(forever(..))`, or a server, whose need is
  `NeverEnds` and which stops (`Break`) on a shutdown item.
* **`collect` means what std's means, or does not compile.** A map keeps the last value per
  key, so it needs each key's values in order. `Option<Vec<T>>` is `None` if any item is.
* **Merging is a fold: `FoldFrom`.** A map of totals is
  `FoldFrom(HashMap::<K, Sum<u32>>::new()).fold(pairs)`.
* **Containers carry what filled them.** `Vec<T, G>` records the contract of its source and
  offers a method only where its answer is true: a `Vec` built from a `HashSet` has a length
  and no first item. Hand-written `Vec`s (`push`, `insert`, `sort`) are `Vec<T, ByHand>`, which
  claim nothing until `sorted()`.
* **A map's entries keep their keys.** `map` over pairs may change keys, so it is refused:
  `map_values`, `rekey`, or `values()`.
* **Totals do not overflow silently.** `Sum` saturates or checks, the same in every order.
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
a machine whole, and do not chain on it: a method on it is found in both `Iterator`s
(E0034).

```rust
use machines::mtd::fold::count;
use machines::mtd::machines::Machine;
assert_eq!(count().fold_wrapped("one two three".split(' ')), Some(3));
```

## Cost

The converted crates measured 1.0x to 3x the time of the original loops (one run each, a
shared box, release builds): a checksum 1.0x, parsers about 2x, edit-distance tables 1.5x
to 3x, a CSV reader 2x without its `memchr` fast path. The lawful fixes, from the
conversion guide's "Making converted code faster": take runs, not items (`chunks` keeps the
contract; the action law makes it exact); tabulate dispatch with `DfaMachine` (2.5x over a
`match`); fold by value, not into `&mut held` (which stopped vectorisation in one
conversion: 1.3x to 1.7x).

## Paths

| path | what it is |
|---|---|
| `machines::mtd::vec::{Vec, IntoIter, Drain}`, `machines::mtd::vec!` | the crate's `Vec`, its iterators, its literal |
| `Vec::from(array)`, `Vec::from(&array)`, `Vec::<u8, Text>::from(string)` | an array or a text's bytes: list contract (std: `to_vec`, `into_bytes`) |
| `Vec::<T, ByHand>::from(slice)` | a bare slice: claims nothing |
| `a.eat(x)`, `a.eat(b)`, `a.eat(&array)` | std's `push`, `append`, `extend_from_slice`: an item, or a run (`Vec`, `Seq`, array) that claims at least `a`'s `G`; a bare slice only into a `Vec` by hand |
| `xs.fold(&mut a)`, `pairs.fold(map.overwrites())` | std's `extend`: there is no `Extend`; the fold needs what `collect` needs |
| `a.split_off(i)`, `vs.concat()` | std's, keeping `G`; `split_off` needs positions or a `Vec` by hand |
| `machines::mtd::io::read_to_end(reader)`, `machines::mtd::fs::read(path)` | a reader's or a file's bytes: `Vec<u8, Text>`; only readers of the system (std only) |
| `machines::mtd::collections::{Seq, HashMap, HashSet, BTreeMap, BTreeSet, VecDeque, BinaryHeap, LinkedList}` | the crate's collections, and their modules with std's other items (`Entry`, ...); beside them `Counts`, `Splits` and `Writable`, the traits a collection's methods require of a contract (a length, a split, a write by hand) |
| `machines::mtd::sync::mpsc` | channels whose receiver is a stream |
| `machines::mtd::array::from_fn` | std's, taking `Fn` |
| `machines::mtd::iter` | the crate's iterator traits and combinators, with std's sources and adapter types, and std's redundant items as refusals (`from_fn`, `successors`, `repeat_with`, `Sum`, `Product`, `Extend`) |
| `machines::mtd::faucet_by_pull!` | the macro that gives a source of your own a contract, before its `Iterator` impl |
| `machines::mtd::{base, cata, data, execution, fold, machines, push_based, scan, sealing, slots, std_iters}` | every module of the `machines` crate, at the same path |
| `machines::mtd::rewriting` | the conversion guide |
| `machines::mtd::prelude` | std's prelude (`Option`, `Some`, `Ok`, `String`, `Box`, ...) with the crate's `Iterator`, `IntoIterator`, `FromIterator`, `Vec`, `vec!`, `Sealed`, `Comonoid`, `Wysiwyg` and the traits for machines (`Machine`, `MutatedBy`, `InfalliblyMutatedBy`, `Compose`, `HasUnit`); std's `Extend`, `DoubleEndedIterator` and `ExactSizeIterator` refused |
| everything else | std's, at the same path |

Without std, depend on the `machines` crate with `default-features = false` from a `no_std`
crate with `extern crate alloc;`: the paths are core's and alloc's, and the prelude is
core's with alloc's `Box`, `String`, `ToString`, `ToOwned` and the same swaps. Missing then
is what needs std: `HashMap`, `HashSet`, `sync::mpsc`, `fs`, `io`, `env`, `thread`,
`time::{Instant, SystemTime}`, `println!`, `iter::Join`, std's I/O sources and the hashing
machines (`net` keeps core's addresses).

## Lints

Two tools. Use both.

* **Clippy with `clippy.toml`.** Refuses every method of std's `Iterator` (with what to
  use instead), std's closure-driven sources, std's methods outside `Iterator` that run an
  `FnMut` per item (`array::from_fn`, `fill_with`, `sort_by`, `binary_search_by`, `retain`,
  `dedup_by`, ...), std's ways to a std `Vec` that drop a contract (`to_vec`, `concat`,
  `join`, `into_bytes`, `fs::read`, `read_to_end`), std's collections (`Vec`, `VecDeque`,
  `LinkedList`, `BinaryHeap`, `BTreeMap`, `BTreeSet`, `HashMap`, `HashSet`: use this
  module's, which carry what filled them), and interior mutability (`Cell`, `RefCell`,
  `Mutex`, atomics, `thread_local!`, ...). This module's types under std's names are not
  caught: clippy matches by path.
* **Crossing to std.** Where an API needs std's collection, cross with `into_std()` (out) or
  `From` (in), and mark the site: `#[allow(clippy::disallowed_types, reason = "..")]`, the
  reason stating why std's type is needed there (Rust 1.81+; before, a comment above it).
* **`machines-lint`** finds every `for`, `while`, `while let` and `loop`: in code, in macros, and
  in the Rust examples of doc comments and Markdown files.

Set up: copy `clippy.toml` to the crate root, or in `.cargo/config.toml`:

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

* **Markdown.** `machines-lint` reads the fences rustdoc compiles. In a `.md` file that a `.rs`
  file includes as docs (`#[doc = include_str!("README.md")]`), a fence with no language is
  Rust, so tag pasted errors and shell output there as `text`; in any other `.md` file, only a
  fence tagged `rust` (or `no_run`, `ignore`, `compile_fail`, ...) is.
* **Dependencies' macros.** A `macro_rules!` from another crate expands into yours and is
  linted as yours (`bencher::benchmark_main!` is one).
* **Doc examples.** Clippy does not lint doctests; `machines-lint` does.
* **`#[allow]`.** `#[allow(clippy::disallowed_methods)]` lifts the lint with no reason
  required. Write one anyway. For `thread_local!`, only a crate-root `#![allow]` works.

What neither tool catches:

* recursion: a loop on the stack;
* `map(effect).collect::<()>()` and `all(|x| { effect; true })`: they run a closure per item;
* std's other methods that run an `FnMut` per item, such as `<[T; N]>::map`, a slice's
  `split` and `chunk_by`, or a `str` pattern that is a closure; and those of other crates. Add
  them to `disallowed-methods`;
* loops in other crates, and their own interior mutability (`parking_lot::Mutex`): add those
  types to `disallowed-types`;
* a loop a proc-macro emits;
* a std collection behind an allowed crossing, or behind a type alias (the alias is caught,
  its uses are not): a std `Vec` takes any stream, and `declare` then claims whatever you
  write. Keep crossings at API boundaries, each with its reason.
