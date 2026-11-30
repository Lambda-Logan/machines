# affine-cat

No loops. A stream says what it means. An answer says what it needs. The compiler checks
one against the other.

**Rewriting an application?** Use `ztd` (std's paths, this crate's types) and read
[`ztd/REWRITING.md`](ztd/REWRITING.md) first. [`HAZARDS.md`](HAZARDS.md) says what to test.

A stream states four things: does a repeat mean anything, does order mean anything, does it
end, is a prefix a valid answer. An answer is a state that eats one item, and states what it
needs. A `for` loop states nothing, so application code folds instead.

## Quick start

A total does not depend on order; a running total does:

```rust
use affine_cat::execution::*;
use affine_cat::fold::{sum, Sum};
use affine_cat::iter::{declare, Iterator};
use affine_cat::machines::Machine;
use affine_cat::scan::Running;

// One reading per sensor, in no particular order: enough for a total.
let readings = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([3u32, 1, 4], "one reading per sensor");
assert_eq!(sum().fold_wrapped(readings), Some(Sum(8)));
// A running total would see the order, so `Running` refuses these readings at compile time.

// Ticks in arrival order: a running total is fine.
let ticks = declare::<Plain, _>([3u32, 1, 4], "in arrival order");
let running: Vec<Sum<u32>> = ticks.through(Running(sum())).collect();
assert_eq!(running, [Sum(3), Sum(4), Sum(8)]);
```

A std iterator gets a contract only through a claim (`declare` and its kin), which says
why in its `lawful_reasoning`, so every claim is easy to find.

One pass over a byte stream, two answers:

```rust
use affine_cat::iter::{from_std, Iterator};
use std::collections::BTreeSet;

let text = b"mississippi";
let bigrams = from_std(text.windows(2)).map(|w: &[u8]| [w[0], w[1]]);
let (all, distinct): (Vec<[u8; 2]>, BTreeSet<[u8; 2]>) = bigrams.fold((Vec::new(), BTreeSet::new()));
assert_eq!((all.len(), distinct.len()), (10, 7));
```

A closure is a machine, and machines compose into zero-sized values:

```rust
use affine_cat::execution::*;
use affine_cat::iter::{declare, Iterator};
use affine_cat::machines::{Compose, Map};

let classify = Map(|status: u16| status / 100).then(Map(|class: u16| matches!(class, 4 | 5)));
assert_eq!(core::mem::size_of_val(&classify), 0); // fused away
let statuses = declare::<Plain, _>([200u16, 404], "responses");
let flags: Vec<bool> = statuses.through(classify).collect();
assert_eq!(flags, [false, true]);
```

Recursion schemes over your own trees: one traversal, two algebras, no `Clone`:

```rust
use affine_cat::cata::{pair, FoldAlg};
use affine_cat_derive::Recursive;

#[derive(Recursive)]
enum Expr {
    Lit(i64),
    Add(Box<Expr>, Box<Expr>),
}

struct Eval;
impl FoldAlg<Expr, ()> for Eval {
    type Out = i64;
    fn reduce<'a>(&self, _: &(), l: ExprLayer<'a, i64>) -> i64
    where
        Expr: 'a,
    {
        match l {
            ExprLayer::Lit(n) => *n,
            ExprLayer::Add(a, b) => a + b,
        }
    }
}

struct Depth;
impl FoldAlg<Expr, ()> for Depth {
    type Out = usize;
    fn reduce<'a>(&self, _: &(), l: ExprLayer<'a, usize>) -> usize
    where
        Expr: 'a,
    {
        match l {
            ExprLayer::Lit(_) => 0,
            ExprLayer::Add(a, b) => a.max(b) + 1,
        }
    }
}

let e = Expr::Add(
    Box::new(Expr::Lit(2)),
    Box::new(Expr::Add(Box::new(Expr::Lit(3)), Box::new(Expr::Lit(4)))),
);
let (val, depth) = e.fold(&(), &pair(&Eval, &Depth));
assert_eq!((val, depth), (9, 2));
```

Every fenced block above is a test in `tests/readme.rs`.

## Modules

| Module | What it is |
|---|---|
| `base` | `Comonoid`, `Wysiwyg`, `Arc`/`Rc` (shared `Wysiwyg` values); two-way maps and their laws; `lens` |
| `execution` | Contracts: idempotence, consistency, finiteness, exit policy |
| `iter` | Iterators with contracts, and their combinators; `items.fold(state)` |
| `collections` | `Vec`, `VecDeque`, `LinkedList`, `BinaryHeap`, `BTreeMap`, `BTreeSet`, `HashMap`, `HashSet` and `vec!`, read as streams with contracts; a `Vec` offers only the methods its contract makes true |
| `std_iters` | std's iterators over values (`str::split`, paths, ranges, `Option`), its I/O sources and its adapters, each with the strongest contract true of it |
| `machines` | States (`MutatedBy`, which may refuse; `InfalliblyMutatedBy`; `HasUnit`, `Monoid`) and `Machine` (steps that can stop, and a footnote), the machines built on them, and the arrow vocabulary (`Map`, `Then`, `Pair`, `EachSide`) |
| `push_based` | A faucet pumps its items into a sink: `BlackboxMachine` (a machine with its state inside), the sealed `Sink`, `Faucet`; every iterator is a faucet |
| `fold` / `scan` | Summaries (`Max`, `Min`, `First`, `Last`, `Sum`, `Product`) and the folds that run them (`FoldFrom`, `Reduce`, `Count`, `TakeFirst`); `Running`, a fold read after every item |
| `data` | Graded functors and `Zip` |
| `nonblocking` | Two-part I/O handlers (plans are commented out: not yet used) |
| `nonblocking::experimental` | Behind the `experimental` feature: effects on machines (a protocol per app, worlds, bins, the in-order adapter, one loop), and `plan!`, straight-line code with waits compiled to a state machine whose state is data. Its design, proofs and prior work are in `src/nonblocking/experimental/docs/` |
| `cata` | Recursion schemes via `#[derive(Recursive)]` |
| `slots` | Positions as names: a table written by index |
| `sealing` | The seal on `Iterator::next` |
| `affine-cat-derive` | `#[derive(Recursive)]`, `#[recursive_family]`, `#[derive(Wysiwyg)]` |

## ztd: std's paths

The `ztd` crate in this workspace lays the crate out at std's paths:
`ztd::collections::HashMap`, `ztd::vec!`, `ztd::sync::mpsc::channel`, `ztd::iter::FromIterator`,
and a `ztd::prelude` that replaces std's. A module that writes `#![no_implicit_prelude]` and
`use ::ztd::prelude::*;` replaces `std::` with `ztd::` in its imports, and `text.split(' ')`
is then a stream with a contract. See `ztd/README.md`, whose examples are its doctests. Its
lints, `ztd/clippy.toml` and the `ztd-lint` package, refuse loops, std's `Iterator` methods and
interior mutability in application code; this workspace runs them on itself.

## The algebra

After the rest works. Rust's values may be dropped, not copied: copying is a capability
(`Comonoid`, `Wysiwyg`). A contract is a set of equations on sequences; its four corners are the
free monoid (list contract), the free commutative monoid (bag), the free semilattice (set), and words
with runs squashed (`Stutters`; not a band). Finiteness is the powerset lattice of {ends, stalls, never}
under inclusion, and the exit clause two bits (a prefix is an answer; it is whole); an
adapter's effect is a relation on atoms, whose image (what it provides) and universal
preimage (what it requires) are a Galois connection. A state is a monoid action; a state may take a stream
exactly when its step keeps that stream's equations. A machine is a Mealy machine; a tree
fold is a catamorphism. The crate docs list each claim with its proof in `agda/`.

## Evidence

- **Proved** (`agda/`, all `--safe`): fold disciplines; over ℕ, which
  summaries ignore order and repeats; which answers survive stopping early;
  and when two plans may run together. The README there maps each theorem to the
  code it licenses. Lemma names in the source that are not listed there belong
  to a proof corpus that is not in this repository.
- **Tested** (`tests/`, `examples/`): what types can express runs as tests;
  what they cannot runs in `examples/walls.rs`.
- **Measured** (`benches/`): `benches/dyn_fence.rs` shows the `dyn` closure in
  the fold hot path is an inlining fence worth keeping. Re-run it on your
  toolchain.

## MSRV and features

MSRV 1.80. `no_std` with `alloc`; the `std` feature (on by default) adds the
machines that hash, `join`, `collections::HashMap` and `HashSet`, and the
contracts of std's paths, environment, files, readers and listeners.

Pre-release: breaking changes are expected.
