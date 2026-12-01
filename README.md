# machines

A Rust library that replaces loops with folds, and checks at compile time that a
fold's requirements match the contract of its stream.

It prevents a wrong answer that looks right. Such an answer depends on the
arrival order, on an item that arrived twice, or on a stream that ended early.
Each stream declares a contract of four clauses. Each consumer declares what it
requires. The compiler compares the two, and rejects a pair that does not match.

This is version 0.4.0, a pre-release. Expect breaking changes in every minor
release.

## Install

```toml
[dependencies]
machines = { version = "0.4", features = ["derive"] }
```

The `derive` feature adds `#[derive(Recursive)]`, `#[recursive_family]`,
`#[derive(Wysiwyg)]` and `#[derive(Finite)]`. Leave it out if you derive none
of these. The `machines-derive` crate holds the macros, because Rust requires a
procedural macro to be its own crate. Do not depend on it directly. Depend on
`machines` with the `derive` feature, and name each macro through it, as
`machines::Recursive`.

This crate starts at 0.4.0, and it has no 0.1, 0.2 or 0.3. Those versions were
published under the crate's earlier name, `affine-cat`. The numbering continues
that sequence rather than restarting it, so a reader comparing the two can see
which came first. `CHANGELOG.md` records the rename.

To convert an existing application, do not import these modules directly. Use the
`mtd` module instead. It gives this library's types at std's own module paths, so
you convert one module at a time. Read [`docs/rewriting.md`](docs/rewriting.md)
before you start.

## The problem

You total a set of sensor readings, and later you want a running total. In std,
both compile:

```rust
use std::collections::HashSet;

let readings: HashSet<u32> = HashSet::from([3, 1, 4]);
let total: u32 = readings.iter().sum();             // correct: 8 on every run
let running: Vec<u32> = readings.iter()             // silently wrong: a HashSet's
    .scan(0, |a, x| { *a += x; Some(*a) })          // order changes between runs
    .collect();
assert_eq!(total, 8);
assert_eq!(running.last(), Some(&8));               // only the last value is fixed
```

A total does not depend on the order of its items. A running total does. Here
`readings` is a `HashSet`, so the second answer changes between runs. A channel
or the environment gives the same problem, and no test reliably catches it.

## Quick start

Every example starts with the same two lines. The attribute removes std's
prelude. The import puts std's prelude back, with this crate's `Iterator`, `Vec`
and traits in place of std's. [`docs/mtd.md`](docs/mtd.md) explains the two lines.

```rust
#![no_implicit_prelude]
use ::machines::mtd::prelude::*;
use ::machines::mtd::collections::HashSet;
use ::machines::mtd::fold::{sum, Sum};
use ::machines::mtd::scan::Running;

// Sensor readings: each sensor reports once, in no fixed order.
let readings = HashSet::from([3u32, 1, 4]);
// A total does not depend on the order, so a fold of the set compiles.
assert_eq!(readings.clone().into_iter().fold(Sum(0)), Sum(8));
assert_eq!(sum().fold_wrapped(readings), Some(Sum(8)));

// Clock ticks arrive in a fixed order, so a running total of them compiles.
let ticks = vec![3u32, 1, 4];
let running: Vec<Sum<u32>> = ticks.into_iter().through(Running(sum())).collect();
assert_eq!(running, [Sum(3), Sum(4), Sum(8)]);
```

`items.fold(Sum(0))` starts from the value that you give it. `fold_wrapped`
starts from no value, and it gives `None` when the stream has no items.

Use `declare` to claim a contract that a value's type does not record. The second
argument records why the claim is true of the value, so you can find and test
every claim.

```rust
#![no_implicit_prelude]
use ::machines::mtd::prelude::*;
use ::machines::mtd::execution::*;
use ::machines::mtd::fold::{sum, Sum};
use ::machines::mtd::iter::declare;

let readings = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>(
    [3u32, 1, 4],
    "a literal array: each item once, and it ends; AnyOrder is weaker than its written order",
);
assert_eq!(sum().fold_wrapped(readings), Some(Sum(8)));
```

The claim is weaker than the truth: the array has an order, and the claim says
only that it may have none. A weaker claim is still a true claim.

## The error the compiler gives

Apply `Running` to the `readings` of the quick start. The compiler rejects the
pair:

```rust,compile_fail,E0277
#![no_implicit_prelude]
use ::machines::mtd::prelude::*;
use ::machines::mtd::collections::HashSet;
use ::machines::mtd::fold::sum;
use ::machines::mtd::scan::Running;

let readings = HashSet::from([3u32, 1, 4]);
let _: Vec<_> = readings.into_iter().through(Running(sum())).collect();
```

This is part of the message, with its long note broken over lines:

```text
error[E0277]: this stream has no order that is the same on every run, and this consumer needs one
  --> src/main.rs:9:50
   |
 9 |     let _: Vec<_> = readings.into_iter().through(Running(sum())).collect();
   |                                          ------- ^^^^^^^^^^^^^^ needs `ConsistentOrder`; the stream gives `AnyOrder`
   |
   = note: a `HashSet`, `HashMap`, channel or environment has no order: sort it
           (`.sorted()`), collect a `BTreeSet`/`BTreeMap`, or keep it unordered
           (`Vec::from_stream`, a set, a total)
```

rustc gives the same error a second time, at `collect`. Each rejection names the
clause that failed and lists the ways to fix it. Read the `note` lines first.

The crate also has [`machines::prelude`](https://docs.rs/machines/latest/machines/prelude/),
for a module that keeps std's prelude: it holds the same traits and collections
for a glob import.

## The four clauses

A contract answers four questions about a stream. `Provides` has one type
parameter for each question.

| Question | Types | An example |
|---|---|---|
| Does a repeat mean anything? | `RepeatsMatter`, `Idempotent` | a queue that redelivers gives `Idempotent` |
| Is the order the same on every run? | `ConsistentOrder`, `AnyOrder`, `Per` | a `HashSet` gives `AnyOrder` |
| Does it end? | `AlwaysEnds`, `NeverEnds`, `EndsOrStalls` | an array `AlwaysEnds`; a file's lines give `EndsOrStalls`, because a read can stall |
| Is a prefix a valid answer? | `CanExitEarly`, `MustFinish`, `SoFar` | a total requires `MustFinish` |

`Plain` is the contract of a literal: `Provides<RepeatsMatter, ConsistentOrder,
AlwaysEnds, CanExitEarly>`.

## Learn it in this order

These are the five ideas, in the order to learn them:

1. **Contract** — [the four clauses](#the-four-clauses), in `execution`.
2. **State** — a value that takes one item at a time, in `machines`.
3. **Fold** — run a state over a stream, in `fold` and `iter`.
4. **Claim** — `declare`, and the reason string it records.
5. **Machine** — behaviour with no state of its own, in `machines`.

The table below teaches them with documents and examples, in the same order.
Each example names its prerequisites in its first lines, and this order meets
every one of them. Run each command from the root of the repository.

| Step | Read or run | What it shows |
|---|---|---|
| 1 | [`docs/mtd.md`](docs/mtd.md), section "Start here" | The two lines at the top of every example, which put the `mtd` module in place of std. |
| 2 | `cargo run --example contracts` | The same numbers folded two ways, and the pair that the compiler rejects. |
| 3 | `cargo run --example sum_a_column` | One column of a file totalled with a contract, a claim, a state and a fold. |
| 4 | `cargo run --example filter_a_log` | Two answers from one read of a log, and the claims that types of your own need. |
| 5 | [`HAZARDS.md`](HAZARDS.md) | What to test at each claim, because the compiler does not check a claim. Skim it now, and come back to it at each claim you write. |
| 6 | [`push_based`](https://docs.rs/machines/latest/machines/push_based/) module documentation | Sources that drive the fold: a `Faucet` gives each item to a `Sink`. |
| 7 | `cargo run --example xml_filters` | The XML filters of HXT, the Haskell XML Toolbox, pushed into a `Sink` that can stop early. |
| 8 | [`docs/rewriting.md`](docs/rewriting.md) | How to convert an existing crate to the `mtd` module, one module at a time. |
| 9 | `cargo run --example calc` | A fold over an expression tree, with the code of the derive written by hand. |
| 10 | `cargo run --example calc2 --features derive` | The same tree with `#[derive(Recursive)]`, and a fold that borrows the tree. |
| 11 | [`cata`](https://docs.rs/machines/latest/machines/cata/) module documentation | Folds over your own trees, and the scopes and guards that the next examples use. |
| 12 | `cargo run --example hylo --features derive` | A fold that consumes a tree of thunks, so the whole tree never exists at once. |
| 13 | `cargo run --example rewrite --features derive` | Constant folding as a rewrite that moves each payload and copies none. |
| 14 | `cargo run --example mutual --features derive` | Two mutually recursive types, and the scopes of name resolution. |
| 15 | `cargo run --example arena` | A fold over a hash-consed arena, through handles that do not own their children. |
| 16 | `cargo run --example walls --features derive` | The limits of `cata`, with the working alternative beside each one. |
| 17 | [`docs/known-limits.md`](docs/known-limits.md) | The limits of the whole library, and what to do at each one. |
| 18 | [`nonblocking::experimental`](https://docs.rs/machines/latest/machines/nonblocking/experimental/) module documentation | Effects on machines, many requests in flight, and the `plan!` macro. |
| 19 | `cargo run --example experimental_fetch --features experimental` | Requests that run side by side, with the answers in the order of the input. |
| 20 | `cargo run --example experimental_app --features experimental` | A whole program: a protocol, a real world and a mock world, and two machines. |
| 21 | `cargo run --example experimental_plans --features experimental` | Straight-line code with waits, compiled by `plan!` to a state machine. |
| 22 | `cargo run --example experimental_quotes --features experimental` | Logic about a race against a timer, recorded as a log and replayed. |
| 23 | `cargo run --example experimental_checkout --features experimental` | One checkout written as a machine, as an `async fn` and as a `plan!`. |
| 24 | `cargo run --example experimental_show_state --features experimental` | The state of a suspended checkout plan, printed as data. |

Steps 18 to 24 use the `experimental` feature, which requires Rust 1.88. The
section [Requirements and features](#requirements-and-features) describes it.

## Coming from std

| std | here |
|---|---|
| `for x in xs { acc += x }` | `xs.fold(Sum(0))` |
| `.iter().max()` | `fold::max()` |
| `.scan(..)` | `scan::Running(..)` |
| iterating a `HashMap` | sort it, or keep the answer order-free |
| hand-written tree recursion | `#[derive(Recursive)]` and `cata` |

## The five modules to learn first

| Module | What it is |
|---|---|
| `execution` | The contracts: the four clauses, and what satisfies what. |
| `iter` | Streams with contracts, and their combinators. `items.fold(state)`. |
| `fold` / `scan` | The summaries (`Max`, `Min`, `Sum`, `Product`, `First`, `Last`) and the folds that run them. `Running` reads a fold after every item. |
| `collections` | std's collections, read as streams. A `Vec` offers a method only where its contract makes that method's answer correct. |
| `machines` | States and machines, and the combinators that compose them: `Map`, `Then`, `Pair`, `EachSide`. |

The other modules are `base`, `std_iters`, `push_based`, `cata`, `data`, `slots`,
`sealing` and `nonblocking`. The crate documentation lists each one.

## When not to use this library

- You require a stable API. This is version 0.4.0, and it is a pre-release.
- You require `async` or `tokio` interoperation. The effects module,
  `nonblocking::experimental`, is experimental.
- Your code must keep its `for` loops. This library replaces them with folds.
- You rely on a check of `Wysiwyg`. `Wysiwyg` is a claim. `#[derive(Wysiwyg)]`
  supports the claim, because it checks each field.

## What to test

The compiler cannot check a claim. It accepts the reason string as written, so a
false claim compiles and gives a wrong answer. [`HAZARDS.md`](HAZARDS.md) lists
every place a claim is unchecked, and what to test at each one.

## The algebra

A contract is not a convention. It is a set of equations on sequences, and each
clause names a known structure. That is what makes a rejection sound rather than
a matter of taste.

The compiler compares declared contracts. It rejects a pair exactly when the
stream's contract does not satisfy the consumer's declared requirement. A
consumer may declare a requirement only when its step keeps that requirement's
equations. This holds for the idempotence and order clauses (`Square.Laws.exact`;
per key, `Square.Keyed.keyed-sound` and `Square.Keyed.keyed-complete`).

| In plain words | The structure | What is proved, and where |
|---|---|---|
| Order and repeats both count. | The free monoid: the list. | Two streams are equal only when they are the same list: `Square.list-corner`. |
| Order does not count; repeats do. | The free commutative monoid: the bag. | `xs ++ ys` equals `ys ++ xs`: `Square.bag-corner`. That the classes are exactly the multisets is argued. |
| Neither counts. | The free semilattice: the set. | Two streams are equal exactly when they have the same members: `Square.set-exact`. |
| Order counts; a run of equal items counts once. | Words with each run cut to one. It is not a band. | For lists of naturals, two streams are equal exactly when they agree with each run cut to one: `Square.stutter-exact`. For other items, this is argued. Not a band: `Square.not-a-band`. |

The third column states what each theorem proves, and no more. The list, set and
stutter rows say exactly which streams are equal. The bag row proves one
equation, that two blocks commute.

That each structure is free is argued, not proved. For the list,
`Action.feed-unique` proves the universal property in the form of an action.
Take any map that reads one item as the step does. If it reads no items as no
change, and a chain as its parts in turn, it is the fold.

A band is a semigroup in which `x·x = x` for every `x`. The last row merges `1 1`
into `1`, but it does not merge `1 2 1 2` into `1 2`. So a repeat counts once only
when it is next to its copy, and the structure is not a band (`Square.not-a-band`).

Four more statements hold the rest together.

- **Rust is affine**: a value may be dropped, and it may not be copied for free.
  Copying is therefore a capability, named by `base::Comonoid`. A lawful copy, one
  that keeps the counit laws, is unique where it exists (`Comonoid.dup-unique`).
- **A state is a monoid action.** Folding two streams in turn equals folding
  their chain (`Action.feed-++`). A state may claim a contract exactly when
  its step keeps that contract's equations. This holds for the idempotence and
  order clauses (`Square.Laws.exact`; per key, `Square.Keyed.keyed-sound` and
  `Square.Keyed.keyed-complete`).
- **A machine is a Mealy machine**: it takes one item, changes its state, and
  gives one output. A fold is a machine whose output is its state (argued, not
  proved). `Machine.M.machine≡fold` proves a narrower fact: the token machine of
  the `cata` tests computes the scoped tree fold.
- **An adapter's two sides determine each other.** The compiler computes what an
  adapter requires from what its consumer requires, so nobody writes both. For
  the ending clause, the two sides form a Galois connection (`Lattice.galois`).
  For the exit clause of a fold's yields, the two sides form one too
  (`Lattice.folded-galois`).

The ending clause lists what a stream may do: end, stall, or go on for ever. A
stream meets a requirement when it may do nothing outside the requirement's list.
Algebraically, the clause is the powerset of {ends, stalls, never} under inclusion
(`Lattice.Fin` defines it). A stream meets two requirements exactly when it meets
their intersection (`Lattice.meet-exact`).

The exit clause records two facts: whether every prefix is a valid answer, and
whether the whole stream is. Algebraically, it is two bits (`Lattice.Given`
defines them). A requirement either refuses every stream (`Refused`), or it names
the bits that it requires. A stream meets a requirement of the second kind when
it gives each named bit (`Lattice.SatE` defines this).

A tree fold is a catamorphism: each node's value comes from its children's
values. `Hylo.foldT` defines it on a model tree. Its uniqueness (initiality) is
argued, not proved. Two algebras in one pass give what two folds give
(`Hylo.banana`, the banana-split law).

A running fold reads the fold after every item. Algebraically, a machine with a
readout is a Moore machine, and the running fold is read as the extend of the
Moore comonad (argued). In the model, the comonad laws hold
(`MooreComonad.counit-l`, `MooreComonad.counit-r`, `MooreComonad.coassoc`). After
any items, the extract of the duplicated machine reads what the machine itself
reads (`MooreComonad.scan-last`). That the comonad is cofree is not proved.

The crate documentation gives each of these beside the type it governs, and
[`agda/README.md`](https://github.com/Lambda-Logan/machines/blob/main/agda/README.md)
maps every theorem to the API it supports.

## Evidence

The [`agda/`](https://github.com/Lambda-Logan/machines/tree/main/agda) directory
proves each law that the documentation cites by name. Agda checks every file with `--safe`, with
no postulates, and with termination and positivity checking on.
[`agda/check.sh`](https://github.com/Lambda-Logan/machines/blob/main/agda/check.sh)
reproduces the check, and
[`agda/README.md`](https://github.com/Lambda-Logan/machines/blob/main/agda/README.md)
maps each theorem to the API it supports. Four kinds of claim are outside the
proofs, and `agda/README.md` names them.

The author converted six crates from crates.io to this library. Their converted
test suites pass: adler2 21 tests, semver 45, strsim 120, shlex 21, humantime 51, and
csv-core 111. That is 369 tests over 9,364 lines of converted source, with no
loops. These counts date from 2026-11-30. The conversions are not in this
repository, so you cannot run their tests from here.

`examples/walls.rs` demonstrates the limits of `cata`. The `reports/` directory
holds the project's development reports as a historical record. It is in the
repository, and not in the published package, because `Cargo.toml` excludes it.
The `agda/` directory is excluded in the same way.

## Requirements and features

The library requires Rust 1.80 or later. It is `no_std`, and it requires `alloc`.

The `std` feature is on by default. It adds the machines that hash, `join`,
`collections::HashMap`, `collections::HashSet`, and contracts for std's paths,
environment variables, files, readers and listeners.

The `derive` feature adds the derive macros (see [Install](#install)).

The `lint` feature builds the `machines-lint` binary, the loop finder. It finds
each `for`, `while`, `while let` and `loop` in a crate, in code, in macros and in
doc examples. Install it with `cargo install machines --features lint`, and run
`machines-lint` at the root of your crate. It fails when it finds a loop that is
not marked as allowed.

The `experimental` feature adds `nonblocking::experimental`: effects on machines,
many requests in flight, and the `plan!` macro. It requires `std` and Rust 1.88.
The library's version rules do not apply to it.

## Licence

MPL-2.0. The terms are in [`LICENSE`](LICENSE).
