#![no_std]
#![warn(missing_docs)]
// The library gives contracts to std's iterators and containers, so it reads them directly;
// what it exposes is checked. Application code is linted with clippy.toml, and so are
// the tests in each module.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]
#![cfg_attr(docsrs, feature(doc_cfg))]
//! # machines
//!
//! No loops. A stream says what it means. An answer says what it needs. The compiler checks
//! one against the other.
//!
//! Rewriting an application? Use `machines::mtd`: std's paths, this crate's types. Read its
//! `rewriting` guide first. This page is the library underneath.
//!
//! ```
//! use machines::{collections::HashSet, fold::{Last, Sum}, prelude::*, vec};
//! // `vec!` carries the list contract: it has an order, so it has a last item.
//! assert_eq!(vec![2u32, 2, 87].into_iter().fold(Last(0)), Last(87));
//! // A set's members come in any order. A total does not care.
//! assert_eq!(HashSet::from([2u32, 87]).into_iter().fold(Sum(0)), Sum(89));
//! ```
//!
//! ## The four clauses
//! A contract answers four questions about a stream, one type each. [`execution`] works
//! them through on `[2, 2, 87]`.
//! * Does a repeat mean anything? [`execution::RepeatsMatter`] or [`execution::Idempotent`].
//! * Does order mean anything? [`execution::ConsistentOrder`], [`execution::AnyOrder`], or
//!   [`execution::Per`] key.
//! * Does it end? A set of what it may do: end, stall (a call that never returns), go on for
//!   ever ([`execution::Fin`]): [`execution::AlwaysEnds`], [`execution::NeverEnds`],
//!   [`execution::EndsOrStalls`] (a source the crate cannot see), [`execution::AnyEnding`].
//! * Is a prefix a valid answer? [`execution::CanExitEarly`] or [`execution::MustFinish`]; an
//!   unordered stream cut at its first `Err` is [`execution::SoFar`]: what has arrived so far, a
//!   part an arrival chose.
//!
//! A running total can be cut short and needs order. A total needs the whole stream and
//! ignores order.
//!
//! ## Modules
//! * [`base`] — duplication ([`base::Comonoid`], [`base::Wysiwyg`], and the shared,
//!   read-only [`base::Arc`] and [`base::Rc`]), two-way maps and their laws, lenses.
//! * [`execution`] — contracts: what a stream provides and a consumer needs.
//! * [`iter`] — iterators with contracts, and their combinators; `items.fold(state)`.
//! * [`collections`] — std's collections read as streams with contracts, and `vec!`. A
//!   `Vec` carries the contract of the stream it holds, and offers each method only where
//!   that contract makes its answer true. std's channels are mtd's (`machines::mtd::sync::mpsc`).
//! * [`std_iters`] — std's iterators over values (texts, paths, ranges, `Option`), std's I/O
//!   sources, and std's adapters over them, each with the strongest contract true of it.
//!   The `machines::mtd` crate lays all of this out at std's paths.
//! * [`machines`] — states ([`machines::MutatedBy`], which may refuse an item, and
//!   [`machines::InfalliblyMutatedBy`], which does not; [`machines::HasUnit`],
//!   [`machines::Monoid`]), machines ([`machines::Machine`]: behaviour through `&self`, a
//!   state apart, steps that can stop, and a footnote), run by [`machines::Machine::fold_wrapped`]
//!   and [`machines::Machine::fold`], and the arrow vocabulary that composes them.
//! * [`push_based`] — a faucet pumps its items into a sink: a machine with its state inside
//!   ([`machines::BlackboxMachine`]).
//! * [`fold`] and [`scan`] — summaries and the folds that run them; [`scan::Running`] reads
//!   a fold after every item.
//! * [`data`] — graded functors and `Zip`.
//! * [`nonblocking`] — two-part I/O handlers (plans are commented out: not yet used). Behind
//!   the `experimental` feature, `nonblocking::experimental`: effects on machines, many
//!   requests in flight, and `plan!`.
//! * [`cata`] — recursion schemes over your own trees, with `#[derive(Recursive)]`.
//! * [`slots`] — positions as names: a table written by index.
//! * [`sealing`] — the seal on `Iterator::next`.
//! * [`hazards`] — where your code makes a claim the compiler takes on trust: what to test.
//!
//! ## The algebra
//! Read this after the rest works. Each line names the structure and where it is proved
//! (`agda/`, all `--safe`) or says it is argued.
//! * **Rust is affine.** Values may be dropped, not copied. Copying is a capability:
//!   [`base::Comonoid`], unique when it exists (`Comonoid.dup-unique`), and
//!   [`base::Wysiwyg`] for copies that stay independent.
//! * **A contract is a set of equations on sequences.** The four corners are free algebras:
//!   the list contract is the free monoid (Haskell's `[a]`), the bag the free commutative
//!   monoid (a multiset), the set the free
//!   semilattice, and "in order, repeats squashed" ([`execution::Stutters`]) the words with each run cut to one,
//!   which is not a band (`Square.list-corner`, `bag-corner`, `set-corner`,
//!   `stutter-exact`, `not-a-band`). [`execution::Satisfies`] is the refinement order.
//!   Finiteness is the powerset of {ends, stalls, never} under inclusion, and the exit clause
//!   two bits; each adapter's image and universal preimage are a Galois connection. A need
//!   met by two streams is met by their chain (`Meet.chained-is-meet` proves the converse
//!   for every clause but finiteness).
//! * **A state is a monoid action.** [`machines::MutatedBy`] eats items. `items.fold(state)`
//!   twice is the fold of the two streams chained (`Action.feed-++`). A state may claim a
//!   contract exactly when its step keeps that contract's equations (`Square.exact`).
//!   Every fold factors through [`machines::Endo`] (`Cayley.endo-unique`).
//! * **A machine is a Mealy machine** with its behaviour behind `&self` and its state
//!   apart. A fold is a machine (`Machine.machine≡fold`). `then` composes; `Map` embeds a
//!   function; `Pair` is a product, gated by copying; `EachSide` is a coproduct. Their
//!   category and arrow laws are argued, not proved here. A pair state folds in one pass
//!   what two passes give (`FinishPair.finish-split`).
//! * **`Option` is the free unit.** `fold_wrapped` answers `None` for no items; `fold`
//!   uses the machine's own answer (`Unit.lift-unique`).
//! * **A running fold is the Moore comonad's extend.** [`scan::Running`]
//!   (`MooreComonad.scan-last`).
//! * **A tree fold is a catamorphism.** `#[derive(Recursive)]` derives the base functor;
//!   an algebra folds it ([`cata`]; `Hylo.banana`). [`cata::Holes`] is `traverse` with a
//!   state and early exit.
//! * **Functors are graded** by how often they call the closure: [`data::MapOnce`]
//!   (`FnOnce`), [`data::MapFn`] (`Fn`).
//!
//! ## The grid — shapes × drivers
//! One shape recurs whichever end drives the stream; the crate is that grid, filled where a
//! use exists, with the reason stated where empty. Columns: pulled (a [`machines::Machine`]
//! over an [`iter::Iterator`]) and pushed (a [`push_based::Faucet`] into a
//! [`push_based::Sink`]). The machines are the same in both: pushing into a machine put in
//! front of a sink is pulling through it[^p1].
//!
//! | shape | pulled | pushed |
//! |---|---|---|
//! | source | `from_std`, `from_unseen`, `declare`, `unfold`, `forever`; `std_iters`; `collections`; mtd's `sync::mpsc` | every iterator; a faucet of one's own (a walk that reads the sink's heartbeat) |
//! | map | `Map` (a closure is a machine), `Values`, `Filter`, `Each` (a fold per item) | the same machines, in front of a sink |
//! | step with memory | `Mealy`, `Enumerate`, `FirstSeen`, `PerKey` | a [`machines::BlackboxMachine`] |
//! | compose | `then` | `then`, started (`start_at`) |
//! | product (fanout) | `Pair` (comonoid-gated; yields `These`); a gap is a shift, not a zip[^p2] | `Pair`, started |
//! | choice (fanin) | `EachSide`, `EachKey` | the same |
//! | failure | `until_err` (stop at the first; a machine or a stream), `errors_into` (collect them), `try_fold` | `try_folding(state)` |
//! | eliminators | `fold_wrapped`, `fold` (a machine's), `items.fold(state)`, `collect`, `Through::end`; `scan::Running` reads at every step | `pump_into`, `ended`, `finish` |
//! | zip (two producers) | `zip`, `merge`, `merge_sorted`, `join`, and any `Tee` | **walled**: pairing two pushed streams suspends a producer |
//!
//! Cells left empty, each with its reason, so the refusals are argued with rather than
//! re-proposed:
//! * **pushed→pulled bridge** (drive a faucet as an `Iterator`): requires suspending the
//!   producer — the zip wall itself. The cheap direction (every iterator is a faucet) is
//!   shipped; the expensive one is the wall.
//! * **raw comonadic `duplicate` on machines**: a state copy at every step, an
//!   allocation the signature would not admit to. The useful part is [`scan::Running`],
//!   which asks for `State: Wysiwyg + Clone` and says so; the full map is `MooreComonad.agda`,
//!   where duplication costs nothing.
//! * **`premap` on a state**: subsumed. Sources carry `map`, and a map before a machine
//!   is [`machines::Map`] followed by [`machines::Compose::then`].
//! * **a reified applicative `Fold` struct**: its combine is already the pair state
//!   `(A, B)`, folded in one pass (`items.fold((a, b))`; `finish-split` in
//!   `FinishPair.agda`), or [`machines::Pair`] for machines; a struct would add ergonomics,
//!   not power.
//!
//! ## Laws
//! Laws on traits are promises, as with `Ord`: breaking one is a logic error, not
//! undefined behaviour. The std iterators that have a contract get it from an impl in
//! [`std_iters`], where each is argued; any other std iterator gets one only through a
//! claim (`iter::declare` and its kin), which states its contract in full and its
//! `lawful_reasoning` as a string, so every claim is easy to find. Implementing the crate's
//! `iter::Iterator`, `machines::Machine` or `machines::MutatedBy` states a contract, as a
//! law of that trait. Proofs are in `agda/` (see its README);
//! facts about Rust itself are tests.
//!
//! ## Walls — what this crate cannot say, and why
//! * **No HKT tower.** Expressibility is not the wall — brands (defunctionalized
//!   constructors) encode it. The wall is solver economics: a concrete type has several
//!   brand decompositions and the trait solver cannot see brands, so every
//!   decomposition is annotated at every use site. A tower's value is being cheap at use
//!   sites; inverted, it is worth less than std-style duplication (arrow-kt removed its
//!   `Kind` emulation for this reason). Rust would also need the tower graded by closure
//!   multiplicity.
//! * **Zip does not exist over the visitor encoding.** Pairing two pushed streams
//!   requires suspending a producer; internal iteration forfeits exactly that. Zip lives
//!   on the stepped side only.
//! * **`Wysiwyg` is a promise, not a check.** std's `Freeze` is shallow and private, and
//!   nothing in the compiler sees the deep property, so it rests on the impls' structure
//!   and on `#[derive(Wysiwyg)]`, which checks every field.
//! * **Affine cannot force protocol completion.** Dropping is always legal, so
//!   abandoning a typestate protocol is invisible to the types. The exit policy says
//!   whether stopping early gives a valid answer; it cannot stop anyone from stopping.
//! * **Finiteness is checked only as far as it is known.** `fold_wrapped` and `fold` refuse a
//!   stream that may go on for ever, and accept one that ends or may stall. A source the crate
//!   cannot see (`from_unseen`, `unfold`, stdin, a channel, a directory) gives `EndsOrStalls`:
//!   whether it goes on for ever after its last item is counted as a stall, so a fold reads it.
//!   What is known to go on for ever is refused, and so is all it leaves: a filtered endless
//!   stream never ends (it stalls or goes on), and a fold of it is refused.
//! * **Weakening is free only up to `Drop` effects.** Dropping is a typing rule;
//!   operationally `Drop::drop` is user code. [`cata::ScopeGuard`] does its balancing in
//!   `Drop`, so the panic-path law depends on the effect firing, while the pipeline laws'
//!   "discarding is free" claims are about values, exact for types with trivial drop
//!   glue.
//! * **In-place allocation reuse is behaviour, not contract** — it rides on unstable std
//!   specialization internals; the crate states the value-level law and pins the reuse
//!   with a canary test only.
//!
//! ## Deferred — named, scoped, and additive
//! Each item is a pure addition when taken up; none constrains today's API.
//! * **Plans, and two requests in flight**: `Plan`s, and a `Together` schedule for two of
//!   them built only by an `unsafe fn apart` that claims their requests independent. Both
//!   are commented out at the end of `nonblocking`'s source, with their docs. A different
//!   design of both, with many requests in flight, is `nonblocking::experimental` (feature
//!   `experimental`).
//! * **A contract for tree folds**: the folds of [`cata`] read children in declaration
//!   order and check nothing (a TODO in the source of `cata::run`).
//! * **Lending machines**: yields that borrow the state (`type Yields<'s>`). Behaviour is
//!   `&self` and the state is apart, so the borrow is of the state, not the machine;
//!   viable today at an HRTB-ceremony tax (rust-lang/rust#87479).
//! * **Async-machine tier** (`Pin<&mut State>` stepping): a future is a machine whose
//!   step needs pinning. [`nonblocking::Handler`] covers I/O without it.
//! * **Plan/builder surface**: a macro compiling await/yield-style code to plans (see the
//!   first item). `plan!`, in `nonblocking::experimental`, is one.
//! * **`traverse`**: a concrete `try_map` family and/or brand-generic `traverse`.
//! * **`fold_with(alg: impl Fn(Layer<B>) -> B)`** as the fold signature: it cannot carry an
//!   environment to the algebra (the banana-as-signature argument in [`cata`]'s docs).
//! * **Generic `lift_a2`/`zip_with`**: blocked only on map-bound plumbing over `Zipped`.
//! * **`brands` module**: functor composition on stable via defunctionalized
//!   constructors; opt-in, annotation-taxed.
//! * **`Protocol`** (typestate fragment): inherits the protocol-completion wall.
//! * **Creusot/Pearlite annotations**: laws are kept in one greppable doc format so
//!   mechanization stays mechanical.
//! * **std's iterators that are not stable at the MSRV (1.80)**, each to take a contract
//!   from [`std_iters`] or a doppelgänger when the MSRV reaches it: `iter::repeat_n` and
//!   `RepeatN` (1.82); `Vec::extract_if` and `LinkedList::extract_if` (1.87);
//!   `HashMap::extract_if` and `HashSet::extract_if` (1.88); `BTreeMap::extract_if`,
//!   `BTreeSet::extract_if` and the free function `iter::chain` (1.91); the iterators of
//!   the `core::range` types (1.95 and later). Unstable
//!   still: `sync::mpmc`, `iter::{FromCoroutine, Intersperse, IntersperseWith, ArrayChunks,
//!   MapWindows, ByRefSized}`, `binary_heap::{IntoIterSorted, DrainSorted}`, B-tree cursors,
//!   `String::into_chars`, `net::IntoIncoming`, `CStr::bytes`, `os::unix::net::{Messages,
//!   ScmRights, ScmCredentials}`, `ascii::Char`, `ByteStr`, `error::Source` and
//!   `async_iter`. `os::windows::ffi::EncodeWide` is Windows-only and untested here;
//!   `str::LinesAny` is deprecated (use `Lines`).
//!
//! Out of scope: running machines on several threads. If it comes, it belongs behind a
//! handler, where the state is already apart from the behaviour.
//!
//! ## Features
//! `no_std` with `alloc`. The `std` feature (on by default) adds the machines that hash
//! (`machines::EachKey`, `FirstSeen`, `PerKey`), `join`, `collections::HashMap` and
//! `HashSet`, the contracts of std's paths, environment, files, readers and
//! listeners in [`std_iters`], and the IP-address `Wysiwyg` leaves. MSRV 1.80.
//!
//! [^p1]: Proved in `agda/`: `PushFeed.through-is-pull`.
//! [^p2]: Proved in `agda/`: `GapClock.agda`.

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
pub mod iter;
/// Finds the loops in a crate: `for`, `while`, `while let` and `loop`, in code, in
/// macros and in doc examples. The `machines-lint` binary runs it.
#[cfg(feature = "lint")]
pub mod lint;
pub mod machines;
/// std's module paths, carrying this crate's types. See [`mtd`].
pub mod mtd;
pub mod nonblocking;
pub mod push_based;
pub mod scan;
pub mod sealing;
pub mod slots;
pub mod std_iters;

/// The traits of [`machines`], at the crate root.
///
/// A state and a machine are the two things application code writes, so their traits are
/// reachable as `machines::Machine` as well as `machines::machines::Machine`. The structs
/// stay in [`machines`], because names such as `Map` and `Take` belong beside the module's
/// other items.
pub use machines::{
    BlackboxMachine, Compose, ContractMorphism, HasUnit, InfalliblyMutatedBy, Machine, Monoid,
    MutatedBy,
};

/// The traits and the collections, for glob import. The collections take the place of std's.
/// `vec!` is not here: a macro from a glob import is ambiguous with std's, so it is imported
/// by name (`use machines::vec;`).
pub mod prelude {
    pub use crate::base::{Comonoid, Wysiwyg};
    pub use crate::collections::{BTreeMap, BTreeSet, BinaryHeap, LinkedList, Vec, VecDeque};
    #[cfg(feature = "std")]
    pub use crate::collections::{HashMap, HashSet};
    pub use crate::iter::{IntoIterator, Iterator};
    pub use crate::machines::{Compose, HasUnit, InfalliblyMutatedBy, Machine, MutatedBy};
}
