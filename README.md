# machines

A Rust library that replaces loops with folds, and checks at compile time that a
fold's requirements match what its input promises.

The failure it prevents is a wrong answer that looks right: an answer that
quietly depended on the arrival order, on an item that was sent twice, or on a
stream that ended early. Each stream declares four properties of its items. Each
consumer declares what it requires. The compiler compares the two and rejects the
pair that does not match.

Version 0.3.0. Pre-release: expect breaking changes in every minor release.

## Install

Version 0.3.0 is not released yet. Until it is, clone this repository and
depend on it by path:

```toml
[dependencies]
machines = { path = "../machines" }

# Only for `#[derive(Recursive)]` and `#[derive(Wysiwyg)]`:
machines-derive = { path = "../machines/derive" }
```

After the release, the same two lines read `machines = "0.3"` and
`machines-derive = "0.3"`.

To rewrite an existing application, use `machines::mtd` instead. `machines::mtd` gives this library's
types at std's own module paths. Read [`docs/rewriting.md`](docs/rewriting.md)
before you start.

## The problem

You total a set of sensor readings, and later you want a running total. In std,
both compile:

```rust,ignore
let total: u32 = readings.iter().sum();            // correct
let running: Vec<u32> = readings.iter()            // silently wrong, if the
    .scan(0, |a, x| { *a += x; Some(*a) })         // readings have no fixed order
    .collect();
```

A total does not depend on the order of its items. A running total does. If
`readings` came from a `HashSet`, a channel or the environment, the second answer
changes between runs, and no test reliably catches it.

## Quick start

A total does not depend on order. A running total depends on the order.

```rust
use machines::execution::*;
use machines::fold::{sum, Sum};
use machines::iter::{declare, Iterator};
use machines::machines::Machine;
use machines::scan::Running;

// Each sensor reports once. The order is not fixed. A total needs no order.
let readings = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([3u32, 1, 4], "one reading per sensor");
assert_eq!(sum().fold_wrapped(readings), Some(Sum(8)));
// A running total depends on the order, so `Running` rejects these readings.

// These ticks arrive in a fixed order, so a running total is correct.
let ticks = declare::<Plain, _>([3u32, 1, 4], "in arrival order");
let running: Vec<Sum<u32>> = ticks.through(Running(sum())).collect();
assert_eq!(running, [Sum(3), Sum(4), Sum(8)]);
```

A std iterator carries no contract. `declare` gives it one. The second argument
records why the claim is true, so you can find and test every claim.

## The error you will see

Apply `Running` to the unordered readings above, and the compiler refuses it:

```text
error[E0277]: this stream has no order that is the same on every run, and this consumer needs one
  --> src/main.rs:11:48
   |
11 |     let _: Vec<_> = readings.through(Running(sum())).collect();
   |                              ------- ^^^^^^^^^^^^^^ needs `ConsistentOrder`; the stream gives `AnyOrder`
   |
   = note: a `HashSet`, `HashMap`, channel or environment has no order: sort it
           (`.sorted()`), collect a `BTreeSet`/`BTreeMap`, or keep it unordered
           (`Vec::from_stream`, a set, a total)
```

Each refusal names the clause that failed and lists the ways to fix it. Read the
`note` lines first.

## The four clauses

A contract answers four questions about a stream, one type for each.

| Question | Types | An example |
|---|---|---|
| Does every item arrive once? | `RepeatsMatter`, `Idempotent` | a redelivered message is `Idempotent` |
| Is the order the same on every run? | `ConsistentOrder`, `AnyOrder`, `Per` | a `HashSet` gives `AnyOrder` |
| Does it end? | `AlwaysEnds`, `NeverEnds`, `EndsOrStalls` | an array `AlwaysEnds`; a file's lines give `EndsOrStalls`, because a read can stall |
| Is a prefix a valid answer? | `CanExitEarly`, `MustFinish`, `SoFar` | a total needs `MustFinish` |

`Plain` is the contract of a literal: `Provides<RepeatsMatter, ConsistentOrder,
AlwaysEnds, CanExitEarly>`.

## Learn it in this order

1. **Contract** — the four clauses above, in `execution`.
2. **State** — a value that takes one item at a time, in `machines`.
3. **Fold** — run a state over a stream, in `fold` and `iter`.
4. **Claim** — `declare`, and the reason string it records. See [`HAZARDS.md`](HAZARDS.md).
5. **Machine** — behaviour with no state of its own, in `machines`.

## Coming from std

| std | here |
|---|---|
| `for x in xs { acc += x }` | `xs.fold(Sum(0))` |
| `.iter().max()` | `fold::max()` |
| `.scan(..)` | `scan::Running(..)` |
| iterating a `HashMap` | sort it, or keep the answer order-free |
| hand-written tree recursion | `#[derive(Recursive)]` and `cata` |

## The five modules you need first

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

- You need a stable API. This is version 0.3.0 and it is pre-release.
- You need `async` or `tokio` interoperation. The effects module is experimental.
- Your code must keep using `for` loops. Adopting this library means folding instead.
- You rely on `Wysiwyg` being checked. Nothing checks it but the type's structure.

## What to test

The compiler cannot check a claim. It accepts the reason string as written, so a
false claim compiles and gives a wrong answer. [`HAZARDS.md`](HAZARDS.md) lists
every place a claim is unchecked, and what to test at each one.

## Evidence

The `agda/` directory proves the laws the contracts rely on. Agda checks every
file with `--safe`, with no postulates, and with termination and positivity
checking on. `agda/check.sh` reproduces the result, and `agda/README.md` maps each
theorem to the API it supports. Four kinds of claim are outside the proofs, and
`agda/README.md` names them.

Six crates from crates.io were rebuilt on this library, and their ported test
suites pass: adler2 21 tests, semver 45, strsim 120, shlex 21, humantime 51,
csv-core 111. That is 369 tests over 9,364 lines of ported source, with no loops.
Measured on 2026-11-30. The ports are not in this repository.

`examples/walls.rs` runs the limits of `cata`, and the `reports/` directory holds
the project's development reports as a historical record.

## Requirements and features

The library requires Rust 1.80 or later. It is `no_std` and needs `alloc`.

The `std` feature is on by default. It adds the machines that hash, `join`,
`collections::HashMap`, `collections::HashSet`, and contracts for std's paths,
environment variables, files, readers and listeners.

The `experimental` feature adds `nonblocking::experimental`: effects on machines,
and the `plan!` macro. It needs `std` and Rust 1.88. It is not covered by the
library's version guarantee.

## Licence

MPL-2.0. See [`LICENSE`](LICENSE).
