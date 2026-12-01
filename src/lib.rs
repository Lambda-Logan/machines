#![no_std]
#![warn(missing_docs)]
// The library gives contracts to std's iterators and containers, so it reads them directly;
// what it exposes is checked. Application code is linted with clippy.toml, and so are
// the tests in each module.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]
#![cfg_attr(docsrs, feature(doc_cfg))]
//! # machines
//!
//! This crate replaces loops with folds, and checks at compile time that a fold's
//! requirements match the contract of its stream.
//!
//! The failure it prevents is a wrong answer that looks right. Such an answer depends on
//! the arrival order, on an item that arrived twice, or on a stream that ended early. Each
//! stream declares a contract of four clauses. Each consumer declares what it requires.
//! The compiler compares the two and rejects the pair that does not match.
//!
//! Start with [`mtd`]. It puts this crate's types at std's module paths, so you convert
//! one module at a time. Read the [`mtd::rewriting`] guide before you convert a crate. This
//! page documents the library underneath.
//!
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::collections::HashSet;
//! use ::machines::mtd::fold::{Last, Sum};
//!
//! // `vec!` carries the list contract: it has an order, so it has a last item.
//! assert_eq!(vec![2u32, 2, 87].into_iter().fold(Last(0)), Last(87));
//! // A set's members come in any order. A total does not depend on the order.
//! assert_eq!(HashSet::from([2u32, 87]).into_iter().fold(Sum(0)), Sum(89));
//! ```
//!
//! The two lines at the top put [`mtd`] in place of std, as every example does.
//! [`prelude`] gathers the same traits and collections for a module that keeps std's
//! prelude.
//!
//! ## The four clauses
//! A contract answers four questions about a stream. [`execution::Provides`] has one type
//! parameter for each question. [`execution`] works them through on `[2, 2, 87]`.
//! * Does a repeat mean anything? The answer is [`execution::RepeatsMatter`] or
//!   [`execution::Idempotent`].
//! * Does order mean anything? The answer is [`execution::ConsistentOrder`],
//!   [`execution::AnyOrder`], or [`execution::Per`] key.
//! * Does it end? The answer is a set of what the stream may do: end, stall, or go on for
//!   ever ([`execution::Fin`]). A stall is a call that never returns. The named sets are
//!   [`execution::AlwaysEnds`], [`execution::NeverEnds`], [`execution::EndsOrStalls`] (a
//!   source the crate cannot see) and [`execution::AnyEnding`].
//! * Is a prefix a valid answer? The answer is [`execution::CanExitEarly`] or
//!   [`execution::MustFinish`]. An unordered stream cut at its first `Err` is
//!   [`execution::SoFar`]: what has arrived so far, a part that the arrival order chose.
//!   Algebraically, for every arrival order of a bag, the cut is a part of that bag
//!   (`Couplings.Cut.cut-is-a-part`).
//!
//! A running total can be cut short, and it requires order. A total requires the whole
//! stream, and it ignores order.
//!
//! ## Modules
//! * [`mtd`] — start here. std's module paths, with this crate's types at them, and the
//!   conversion guide ([`mtd::rewriting`]).
//! * [`base`] — duplication ([`base::Comonoid`], [`base::Wysiwyg`], and the shared,
//!   read-only [`base::Arc`] and [`base::Rc`]), two-way maps and their laws, lenses.
//! * [`execution`] — contracts: what a stream provides and what a consumer requires.
//! * [`iter`] — iterators with contracts, and their combinators; `items.fold(state)`.
//! * [`collections`] — std's collections read as streams with contracts, and `vec!`. A
//!   `Vec` carries the contract of the stream it holds. It offers each method only where
//!   that contract makes the method's answer true. With std, the channels are in [`mtd::sync`].
//! * [`std_iters`] — std's iterators over values (texts, paths, ranges, `Option`), std's I/O
//!   sources, and std's adapters over them. Each has the strongest contract true of it.
//!   The [`mtd`] module lays all of this out at std's paths.
//! * [`machines`] — states and machines, and the arrow vocabulary that composes them. A
//!   state is a [`machines::MutatedBy`], which may reject an item, or a
//!   [`machines::InfalliblyMutatedBy`], which does not. [`machines::HasUnit`] gives a state
//!   a value for no items, and a [`machines::Monoid`] takes another state of its kind. A
//!   machine ([`machines::Machine`]) keeps its behaviour behind `&self` and its state apart.
//!   Its steps can stop, and it gives a final value. [`machines::Machine::fold_wrapped`] and
//!   [`machines::Machine::fold`] run it.
//! * [`push_based`] — the source drives the fold. A [`push_based::Faucet`] gives each
//!   item to a [`push_based::Sink`], and [`machines::BlackboxMachine`] is a machine that
//!   holds its own state. A machine that does not stop gives the same final state, or the
//!   same rejection, in front of a sink as on the stream
//!   (`PushFeed.Transducer.through-is-pull`).
//! * [`fold`] and [`scan`] — summaries and the folds that run them; [`scan::Running`] reads
//!   a fold after every item.
//! * [`data`] — graded functors and `Zip`.
//! * [`nonblocking`] — the `Handler` trait: I/O in two parts, a start and a finish. Behind
//!   the `experimental` feature, `nonblocking::experimental` adds effects on machines, many
//!   requests in flight, and the `plan!` macro.
//! * [`cata`] — recursion schemes over your own trees, with `#[derive(Recursive)]`.
//! * [`slots`] — positions as names: a table written by index.
//! * [`sealing`] — the seal on `Iterator::next`.
//! * [`hazards`] — where your code makes a claim that the compiler cannot check, and what
//!   to test there.
//! * [`known_limits`] — what the crate cannot do yet, or does awkwardly, and what to do
//!   instead.
//!
//! ## The algebra
//! Read this after the rest works. Each line names the structure. Then it names where
//! [`agda/`](https://github.com/Lambda-Logan/machines/tree/main/agda) proves it (every file
//! is `--safe`), or it marks the structure as argued.
//! * **Rust is affine**: a value may be dropped, and it may not be copied for free. Copying
//!   is a capability: [`base::Comonoid`]. A lawful copy, one that keeps the counit laws, is
//!   unique where it exists (`Comonoid.dup-unique`). [`base::Wysiwyg`] marks the copies
//!   that stay independent.
//! * **A contract is a set of equations on sequences.** The repeat and order clauses decide
//!   which streams count as equal. Under the list contract, two streams are equal only when
//!   they are the same list (`Square.list-corner`). Under the bag contract, `xs ++ ys` equals
//!   `ys ++ xs` (`Square.bag-corner`). Under the set contract, two streams are equal exactly
//!   when they have the same members (`Square.set-exact`).
//!
//!   Algebraically, these classes are the free monoid (Haskell's `[a]`), the free
//!   commutative monoid (a multiset) and the free semilattice. That each one is free is
//!   argued, not proved. For the list, `Action.feed-unique` proves the universal property
//!   in the form of an action. Take any map that reads one item as the step does. If it
//!   reads no items as no change, and a chain as its parts in turn, it is the fold.
//! * **"In order, repeats squashed" is not a band.** [`execution::Stutters`] counts a run of
//!   equal items once. Its classes are the words with each run cut to one
//!   (`Square.stutter-exact`, proved over lists of naturals; the generic reading is
//!   argued). A band is a semigroup in which `x·x = x` for every `x`.
//!   `Stutters` merges `1 1` into `1`, but it does not merge `1 2 1 2` into `1 2`. So it is
//!   not a band (`Square.not-a-band`).
//! * **A stream meets a requirement when each clause is at least as strong.**
//!   [`execution::Satisfies`] is this refinement order, clause by clause (`Meet.Sat` defines
//!   it). That it is a preorder is argued, not proved.
//! * **The ending clause is a set.** It lists what a stream may do: end, stall, or go on for
//!   ever. A stream meets a requirement when it may do nothing outside the requirement's
//!   set. Algebraically, the clause is the powerset of {ends, stalls, never} under
//!   inclusion (`Lattice.Fin` defines it). A stream meets two requirements exactly when it
//!   meets their intersection (`Lattice.meet-exact`).
//! * **The exit clause is two bits that a stream gives.** One bit is "every prefix is a
//!   valid answer", and the other is "the whole stream is" (`Lattice.Given` defines them).
//!   A requirement either refuses every stream (`Refused`), or it names the bits that it
//!   requires. A stream meets a requirement of the second kind when it gives each named bit
//!   (`Lattice.SatE` defines this).
//! * **An adapter's output contract and its input requirement determine each other.** The
//!   compiler computes one from the other, so nobody writes both. For the ending clause, an
//!   adapter's image and its universal preimage form a Galois connection
//!   (`Lattice.galois`). For the exit clause of a fold's yields, they form one too
//!   (`Lattice.folded-galois`).
//! * **A requirement met by two streams is met by their chain** (`Meet.each⇒chained-meets`).
//!   So a check of each part of a chain checks the chain. The converse holds for
//!   idempotence, order and the exit clause (`Meet.chained-meets⇒each`). It fails for the
//!   ending clause, because a first stream that stalls hides the second
//!   (`Meet.chained-not-meet`).
//! * **A state is a monoid action**: folding two streams in turn equals folding their
//!   chain. [`machines::MutatedBy`] takes items. `items.fold(state)` twice is the fold of
//!   the two streams chained (`Action.feed-++`). A state may claim a contract exactly
//!   when its step keeps that contract's equations. This holds for the idempotence and
//!   order clauses (`Square.Laws.exact`; per key, `Square.Keyed.keyed-sound` and
//!   `Square.Keyed.keyed-complete`).
//! * **A fold is a fold of updates.** Each item can become one update of the state, and
//!   [`machines::Endo`] folds a stream of updates. Every fold equals [`machines::Endo`]
//!   after a `map` of its items to updates (`Cayley.endo-hom`). The step is the only such
//!   `map` that gives the same fold (`Cayley.endo-unique`). So you can store a segment of a
//!   stream as one update, and apply it later.
//! * **A machine is a Mealy machine**: it takes one item, changes its state, and gives one
//!   output. Its behaviour is behind `&self`, and its state is apart. A fold is a machine
//!   whose output is its state (argued, not proved). `Machine.M.machine≡fold` proves a
//!   narrower fact: the token machine of the `cata` tests computes the scoped tree fold.
//!
//!   `then` composes; `Map` embeds a function; `Pair` is a product, gated by copying;
//!   `EachSide` is a coproduct. Their category and arrow laws are argued, not proved here.
//!   A pair state folds in one pass what two passes give (`FinishPair.finish-split`).
//! * **`Option` is the free unit.** `fold_wrapped` answers `None` for no items. `fold` uses
//!   the machine's own answer for no items. Algebraically, `Option<S>` adjoins a unit to a
//!   semigroup `S`: a state that merges. A map of `S` into a monoid that keeps the merge
//!   extends to `Option<S>` in exactly one way (`Unit.FreeUnit.Universal.lift-hom`,
//!   `Unit.FreeUnit.Universal.lift-unique`).
//! * **A running fold reads the fold after every item**: [`scan::Running`]. Algebraically,
//!   a machine with a readout is a Moore machine, and `Running` is read as the extend of
//!   the Moore comonad (argued). In the model, the comonad laws hold
//!   (`MooreComonad.counit-l`, `MooreComonad.counit-r`, `MooreComonad.coassoc`). After any
//!   items, the extract of the duplicated machine reads what the machine itself reads
//!   (`MooreComonad.scan-last`). That the comonad is cofree is not proved.
//! * **A tree fold is a catamorphism**: each node's value comes from its children's values.
//!   `#[derive(Recursive)]` derives the base functor, and an algebra folds it ([`cata`]).
//!   `Hylo.foldT` defines the fold on a model tree. Its uniqueness (initiality) is argued,
//!   not proved. Two algebras in one pass give what two folds give (`Hylo.banana`, the
//!   banana-split law). [`cata::Holes`] is `traverse` with a state and early exit.
//! * **A graded functor carries a count: how many times it calls the closure.** A
//!   container with at most one slot calls it at most once, so [`data::MapOnce`] takes a
//!   `FnOnce`. A container with many slots takes a `Fn`, through [`data::MapFn`]. This
//!   grading is argued, not proved.
//!
//! ## The grid
//! One shape recurs whichever end drives the stream.
//! [`docs/design-grid.md`](https://github.com/Lambda-Logan/machines/blob/main/docs/design-grid.md)
//! gives the grid, and the reason each empty cell is empty.
//!
//! ## Laws
//! A law on a trait is a contract that the compiler does not check, as with `Ord`. A break
//! of a law is a logic error, not undefined behaviour. The std iterators that have a
//! contract get it from an impl in [`std_iters`], and that module argues each one. Any
//! other std iterator gets a contract only through a claim (`iter::declare` and its kin).
//!
//! A claim declares its contract in full, and its `lawful_reasoning` as a string, so every
//! claim is easy to find. An impl of the crate's `iter::Iterator`, `machines::Machine` or
//! `machines::MutatedBy` declares a contract, as a law of that trait. The proofs are in
//! [`agda/`](https://github.com/Lambda-Logan/machines/tree/main/agda), and
//! [its README](https://github.com/Lambda-Logan/machines/blob/main/agda/README.md) maps each
//! one to the API. Facts about Rust itself are tests.
//!
//! ## Limits — what this crate cannot express, and why
//! [`known_limits`] lists what the crate cannot do yet, or does awkwardly, with what to do
//! at each one. These are the limits of the design itself.
//! * **The crate has no HKT tower**, that is, no hierarchy of traits over higher-kinded
//!   types. Expressibility is not the limit: brands (defunctionalised constructors) encode
//!   it. The limit is the cost to the trait solver. A concrete type has several brand
//!   decompositions, and the trait solver cannot see brands. So every use site requires an
//!   annotation for every decomposition.
//!
//!   A tower is worth having only when use sites need no annotations. When they need them,
//!   std-style duplication costs less. Arrow, the Kotlin library, removed its `Kind`
//!   emulation for this reason. A tower for Rust also requires a grading by closure
//!   multiplicity.
//! * **Zip does not exist over push-based streams ([`push_based`]).** A zip of two pushed
//!   streams must suspend a producer, and internal iteration cannot do that. Zip exists on
//!   the stepped side only. A gap pair over one stream, `(x[t], x[t-k])`, requires no zip: a
//!   delay register and a product give it in one pass (`GapClock.gap-pair`).
//! * **`Wysiwyg` is a claim, not a check.** std's `Freeze` is shallow and private. Nothing
//!   in the compiler sees the deep condition. So `Wysiwyg` rests on the structure of its
//!   impls, and on `#[derive(Wysiwyg)]`, which checks every field.
//! * **Affine types cannot force a protocol to complete.** Rust always allows a drop, so
//!   the types cannot see that a typestate protocol was abandoned. The exit clause
//!   declares whether an early stop gives a valid answer. It cannot prevent the stop.
//! * **The compiler checks the ending clause only as far as the crate knows it.**
//!   `fold_wrapped` and `fold` read to the end, so they reject a stream that may go on for
//!   ever. They accept a stream that ends or may stall. A source whose code the crate
//!   cannot see gives `EndsOrStalls`. Examples are `from_unseen`, `unfold`, stdin, a channel
//!   and a directory.
//!
//!   If such a source gives items for ever, the crate counts that as a stall. So a fold
//!   accepts the source, and the fold does not return. The crate gives `NeverEnds` only
//!   where it knows it: `forever`, `0..`, `iter::repeat` and a listener's connections. The
//!   adapters keep that knowledge. A filtered endless stream never ends: it stalls or goes
//!   on. So the compiler rejects a fold of it.
//! * **Weakening is free only up to `Drop` effects.** Weakening is the typing rule that
//!   lets a value go unused. At run time, `Drop::drop` is user code. [`cata::ScopeGuard`]
//!   does its balancing in `Drop`, so its panic-path law depends on that code running.
//!   The pipeline laws claim that "discarding is free" about values only. They are exact
//!   for types with trivial drop glue.
//! * **In-place allocation reuse is behaviour, not contract.** It depends on unstable std
//!   specialisation internals. The crate gives the value-level law, and only a canary test
//!   pins the reuse.
//!
//! ## Deferred
//! [`docs/roadmap.md`](https://github.com/Lambda-Logan/machines/blob/main/docs/roadmap.md)
//! lists the features that are named and scoped but not built yet.
//!
//! ## Features
//! The crate is `no_std`, and it requires `alloc`. The minimum supported Rust version is
//! 1.80.
//!
//! The `std` feature is on by default. It adds the machines that hash
//! (`machines::EachKey`, `FirstSeen`, `PerKey`), `join`, `collections::HashMap` and
//! `HashSet`. It also adds the contracts of std's paths, environment, files, readers and
//! listeners in [`std_iters`], and the IP-address `Wysiwyg` leaves.
//!
//! The `derive` feature re-exports the derive macros at the crate root, as
//! `machines::Recursive` and its kin. The `lint` feature builds the `machines-lint`
//! binary, the loop finder, and adds the `lint` module that it runs. The `experimental`
//! feature adds `nonblocking::experimental`, and it requires `std` and Rust 1.88.

extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

pub mod base;
pub mod cata;
pub mod collections;
pub mod data;
pub mod execution;
pub mod fold;
#[doc = include_str!("../HAZARDS.md")]
pub mod hazards {}
// The Rust blocks of `README.md`, run as doctests, so that the README and the crate agree.
// Only `cargo test --doc` compiles this item.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
pub struct ReadmeDoctests;
#[doc = include_str!("../docs/known-limits.md")]
pub mod known_limits {}
pub mod iter;
/// Finds the loops in a crate: `for`, `while`, `while let` and `loop`, in code, in
/// macros and in doc examples. The `machines-lint` binary runs it.
#[cfg(feature = "lint")]
#[cfg_attr(docsrs, doc(cfg(feature = "lint")))]
pub mod lint;
pub mod machines;
/// Puts this crate's types at std's module paths. Start here.
pub mod mtd;
pub mod nonblocking;
pub mod push_based;
pub mod scan;
pub mod sealing;
pub mod slots;
pub mod std_iters;

// The derive macros, behind the `derive` feature. The `machines-derive` crate holds them,
// because Rust requires a procedural macro to be its own crate. rustdoc shows each one with
// the summary line here above the macro's own docs.

/// Derives the pattern functors and fold drivers of two mutually recursive types, for
/// [`cata`].
#[cfg(feature = "derive")]
#[cfg_attr(docsrs, doc(cfg(feature = "derive")))]
pub use machines_derive::recursive_family;
/// Derives [`base::Finite`] for an enum whose variants have no fields.
#[cfg(feature = "derive")]
#[cfg_attr(docsrs, doc(cfg(feature = "derive")))]
pub use machines_derive::Finite;
/// Derives a tree's pattern functor and its fold driver, for [`cata`].
#[cfg(feature = "derive")]
#[cfg_attr(docsrs, doc(cfg(feature = "derive")))]
pub use machines_derive::Recursive;
/// Derives [`base::Wysiwyg`], and checks at compile time that every field is `Wysiwyg`.
#[cfg(feature = "derive")]
#[cfg_attr(docsrs, doc(cfg(feature = "derive")))]
pub use machines_derive::Wysiwyg;

/// Re-exports the traits of [`machines`] at the crate root.
///
/// A state and a machine are the two things application code writes, so their traits are
/// reachable as `machines::Machine` as well as `machines::machines::Machine`. The structs
/// stay in [`machines`], because names such as `Map` and `Take` belong beside the module's
/// other items.
pub use machines::{
    BlackboxMachine, Compose, ContractMorphism, HasUnit, InfalliblyMutatedBy, Machine, Monoid,
    MutatedBy,
};

/// Gathers the traits and the collections for glob import. The collections take the place of
/// std's. `vec!` is not here: a macro from a glob import is ambiguous with std's, so you
/// import it by name (`use machines::vec;`).
pub mod prelude {
    pub use crate::base::{Comonoid, Wysiwyg};
    pub use crate::collections::{BTreeMap, BTreeSet, BinaryHeap, LinkedList, Vec, VecDeque};
    #[cfg(feature = "std")]
    pub use crate::collections::{HashMap, HashSet};
    pub use crate::iter::{IntoIterator, Iterator};
    pub use crate::machines::{Compose, HasUnit, InfalliblyMutatedBy, Machine, MutatedBy};
}
