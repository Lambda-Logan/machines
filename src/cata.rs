//! # `cata` — fold your own trees without writing the recursion
//!
//! Derive `Recursive` on a tree type. Write an algebra: what one node gives, from what its
//! children gave. `fold` walks the tree.
//!
//! ```
//! #![no_implicit_prelude]
//! # #[cfg(feature = "derive")]
//! # fn main() {
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::cata::{pair, FoldAlg};
//!
//! #[derive(::machines::Recursive)]
//! enum Expr {
//!     Lit(i64),
//!     Add(Box<Expr>, Box<Expr>),
//! }
//!
//! struct Eval;
//! impl FoldAlg<Expr, ()> for Eval {
//!     type Out = i64;
//!     fn reduce<'a>(&self, _: &(), l: ExprLayer<'a, i64>) -> i64 where Expr: 'a {
//!         match l {
//!             ExprLayer::Lit(n) => *n,
//!             ExprLayer::Add(a, b) => a + b,
//!         }
//!     }
//! }
//!
//! struct Depth;
//! impl FoldAlg<Expr, ()> for Depth {
//!     type Out = usize;
//!     fn reduce<'a>(&self, _: &(), l: ExprLayer<'a, usize>) -> usize where Expr: 'a {
//!         match l {
//!             ExprLayer::Lit(_) => 0,
//!             ExprLayer::Add(a, b) => a.max(b) + 1,
//!         }
//!     }
//! }
//!
//! let e = Expr::Add(Box::new(Expr::Lit(2)), Box::new(Expr::Lit(3)));
//! assert_eq!(e.fold(&(), &Eval), 5);
//! assert_eq!(e.fold(&(), &pair(&Eval, &Depth)), (5, 1)); // two algebras, one walk
//! # }
//! # #[cfg(not(feature = "derive"))]
//! # fn main() {}
//! ```
//!
//! * One answer: an algebra, `tree.fold(&env, &alg)`.
//! * Two answers in one walk: `pair(&a, &b)`.
//! * Stop early (a found item, an error): an algebra that absorbs (`FoldAlg::absorbing`).
//! * An environment changed on the way down (scopes, binders): `#[recursive(scope)]`, or
//!   [`Recursor`].
//! * A family of mutually recursive types: `#[recursive_family]`.
//! * Many children: the crate's [`Vec`](crate::collections::Vec) (`machines::mtd::vec::Vec`), not std's.
//!   The algebra gets the children's answers in a `Vec` with the contract the field was
//!   written with, since a map keeps every guarantee. `Vec<Box<Self>>` is the list contract,
//!   so the answers read in order (`sum().fold(xs)`, `xs.join(", ")`) with no claim.
//!
//! ```
//! #![no_implicit_prelude]
//! # #[cfg(feature = "derive")]
//! # fn main() {
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{cata::FoldAlg, fold::sum};
//!
//! #[derive(::machines::Recursive)]
//! enum Expr {
//!     Lit(i64),
//!     Sum(Vec<Expr>),
//! }
//! struct Eval;
//! impl FoldAlg<Expr, ()> for Eval {
//!     type Out = i64;
//!     fn reduce<'a>(&self, _: &(), l: ExprLayer<'a, i64>) -> i64 where Expr: 'a {
//!         match l {
//!             ExprLayer::Lit(n) => *n,
//!             ExprLayer::Sum(xs) => sum().fold(xs).0, // `Vec<i64>`: the list contract
//!         }
//!     }
//! }
//! let e = Expr::Sum(vec![Expr::Lit(2), Expr::Sum(vec![Expr::Lit(3), Expr::Lit(4)])]);
//! assert_eq!(e.fold(&(), &Eval), 9);
//! # }
//! # #[cfg(not(feature = "derive"))]
//! # fn main() {}
//! ```
//!
//! A tree fold is a catamorphism: one fold over a whole tree, where each node's value comes
//! from its children's values. The derive makes the pattern functor — `ExprLayer`, the
//! one-level shape of the type with each child position replaced by a type parameter. An
//! algebra folds one layer, and the fold applies it at every node, children first
//! (`Hylo.foldT` defines this fold for a binary tree). The fold is the unique map out of the
//! initial algebra. That uniqueness (initiality) is argued, not proved in `agda/`. [`Pair`],
//! built by `pair`, runs two algebras in one traversal and gives what the two separate folds
//! give (`Hylo.banana`, the banana-split law).
//!
//! # The three faces
//! * [`FoldAlg`] — the bottom-up algebra over a [`Recursive`] pattern functor. It takes one
//!   layer of folded children and a read-only `&Env`, and it pairs with a second algebra
//!   ([`Pair`]: two algebras, one traversal).
//! * [`Recursor`] and [`Recursor2`] — the general face. The algebra takes the node, a
//!   `&mut Env`, and the recursion itself as a continuation, so it owns every descent
//!   decision.
//! * The bracketed pattern — per-IR code that enters a scope on the way down and leaves it
//!   on the way out. It wraps a bottom-up [`FoldAlg`], and `#[recursive(scope)]` generates
//!   it, over [`ScopedEnv`] and [`ScopeGuard`].
//!
//! [`Pair`] needs [`Recursive::unzip`]. The implementor gates the payload duplication that
//! `unzip` performs on [`crate::base::Comonoid`], so the price of a copy stays in a bound.
//!
//! # Analyses and transformations
//! A borrowed layer suits an analysis: resolve, typecheck, size, search. A rewrite is a fold
//! whose output is the tree type itself. A rewrite rebuilds every node, and a borrowed payload
//! costs one clone for each payload the rewrite keeps. A rewriting fold therefore uses the
//! consuming `into_fold` over [`RecursiveOwned`] and [`IntoFoldAlg`]: payloads move, no clone
//! happens, and the missing [`HolesMove`] impl rejects shared structure.
//!
//! `embed` is [`RecursiveOwned::embed`] over [`HolesWrap`], and `Hylo.reflection` is its
//! theorem.
//! The owned [`Pair`] is [`PairOwned`], where owned unzip meets its
//! [`crate::base::Comonoid`] price again. The consuming path short-circuits too:
//! [`IntoFoldAlg::absorbing`] stops `into_fold` at an absorbing answer. The
//! `hylo` example stops a fallible fold at its first error that way.
//!
//! # Traversal order
//! Children fold in declaration order. Field order is part of each tree type's meaning. A
//! pure algebra cannot observe the order, and three things do observe it:
//!
//! * absorption priority: the first absorbing value in declaration order wins;
//! * scope motion: a binder's siblings must be declared in scoping order;
//! * codata forcing: finite work must be declared before an infinite tail, or the fold does
//!   not terminate.
//!
//! That order is a law of each tree type, stated in prose. No fold in this module checks a
//! contract, as a stream's fold does. That check is not built yet: `docs/roadmap.md`, in
//! the repository, lists it.
//!
//! # What the derive refuses
//! The derive refuses a field that holds the type itself where the derive sees no hole,
//! because every fold skips such a field. A map's children come in no order, which a tree
//! fold needs and does not check yet:
//! ```compile_fail
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::collections::HashMap;
//! #[derive(::machines::Recursive)]
//! enum Dir {
//!     File(u64),
//!     Folder(HashMap<String, Dir>),
//! }
//! ```
//!
//! # Laws
//! The accompanying Agda corpus mechanises the laws of the fold (`FoldEnv.agda`, `--safe`, no
//! postulates). The names below are its theorem names.
//!
//! * **recurrence**: `fold(node) = ascend . reduce(Layer(fold)) . descend` per edge. This is
//!   a definition, not a theorem: `FoldEnv.foldV`/`FoldEnv.foldR` with an environment, and
//!   `Hylo.foldT` without one. That `fold` is the unique such map (initiality) is argued, not
//!   proved in `agda/`. The argument holds for a strictly positive `Layer`.
//!   Rust has no positivity checker. That an impl's `Layer` is a pattern functor of its tree
//!   is checked per impl, and a `Box<dyn Fn(T) -> T>` field breaks it with no diagnostic.
//! * **balance** (`FoldEnv.balV`, `FoldEnv.balR`): the bracketed driver owns the context
//!   motion, and `reduce` is context-silent. Context evolution is therefore a function of the
//!   term alone, for every algebra.
//! * **banana** (`FoldEnv.bananaV`, `FoldEnv.bananaR`): under the same condition, [`Pair`] in
//!   one traversal equals the two independent folds. It holds as long as nothing seen through
//!   the shared environment changes; a `Cell` memo breaks it.
//! * **reflection**[^p2]: a fold with `embed` as its algebra is the identity ([`Rebuild`]).
//!   Paired with any analysis, it gives a copy and an answer in one traversal.
//! * **absorption**[^p3]: the short-circuiting driver equals the plain fold, given the
//!   annihilation law. One short-circuiting [`Pair`] pass equals the two counterfactual plain
//!   folds. That equation is what gives the single runnable pass over affine codata its
//!   meaning: today, a [`PairOwned`] consuming pass. [`Pair`] inherits annihilation under the
//!   both-components predicate (`Hylo.pair-annihilates`).
//! * **absorption and motion** is a theorem pair[^p4]. `AbsorbEnv.naive-leaks` is a
//!   counterexample: a `Break` that skips the restore corrupts the environment. The guarded
//!   driver restores the frame on the bubble path. `AbsorbEnv.balG` and `AbsorbEnv.agree` show
//!   that it keeps balance on every path, and that it equals the strict fold under
//!   annihilation.
//! * **guarded restoration**: that theorem pair is a hard constraint on future `#[scope]`
//!   codegen, and on every hand-written bracketed driver. [`ScopeGuard`] states the
//!   obligation it puts on a driver, in that type's `# Hazard` section. The face for it is
//!   `#[recursive(scope)]` over [`ScopedEnv`] and [`ScopeGuard`]. The generated `fold_in`
//!   brackets a marked hole with a `Drop` guard, witnessed balanced on all three exits
//!   (normal, `Break`, panic) in `tests/witnesses.rs`. Field order is scoping order, so the
//!   order is contract.
//! * **two-sorted absorption**: mutual recursion has its own face (`#[recursive_family]`,
//!   `examples/mutual.rs`). It has two-hole layers, a family algebra trait, and scoped
//!   drivers balanced across the sort boundary and through a panic. Two-sorted absorption is
//!   an either-bubble plus a generated `Absorb` trait. It equals the plain mutual fold under
//!   bubble-form annihilation (`TwoAbsorb.Fold.Agree.agreeV`, `TwoAbsorb.Fold.Agree.agreeR`).
//!   The hypothesis, `TwoAbsorb.Fold.Laws`, requires its laws for every bubble, not only for
//!   the bubbles that the driver absorbs. At each hole, the reduce of a bubble's reading at that sort
//!   gives the bubble's reading at the node's sort. So across sorts, each promote acts as a
//!   section on every bubble. A version for absorbed bubbles only is argued, not proved.
//! * **frame content**: content from a sibling fold reaches a frame through `scope_prev` with
//!   [`ScopedEnvWith`], chosen over interior mutability. Absent from the two-sorted face, by
//!   promotion doctrine: owned mutual drivers, single-sort `scope_prev`, and the family
//!   positivity lint.
//! * **context silence** (`FoldEnv.collapseV`, `FoldEnv.balance-fails`,
//!   `FoldEnv.pair-not-banana`): a `reduce` that mutates the environment is legal, and it
//!   forfeits balance and breaks [`Pair`]. The first algebra's mutation reaches the second
//!   algebra's reads. Witnessed both ways: a context-silent state algebra collapses to the
//!   pure model and transports every law; a one-frame mutation is a counterexample to both
//!   laws.
//! * **well-scopedness** (`FoldEnv.safeV`, `FoldEnv.safeR`): a resolution-style algebra that
//!   looks a name up with a default gives a junk answer on ill-scoped input. On well-scoped
//!   input a checked (`Option`-valued) algebra never fails, and it agrees with the total one.
//!   State the hypothesis, or ship the check.
//!
// ste-exception(20): rule 20's heading list has no place for design justification, and this
// module's decisions must stay on the page, below the practical text, under a marked heading.
//! # Design
//! This section records why the faces have the shapes they have. A reader with a tree to fold
//! does not need it.
//!
//! ## Why there are two faces
//! A plain `fold_with(alg: impl Fn(Layer<B>) -> B)` is not enough. A catamorphism's algebra is
//! bottom-up: by the time it takes `Layer<B>`, the children are folded. No algebra of that
//! type can change the environment on the way down into a binder. A binder-crossing pass —
//! resolve, typecheck, evaluate — needs exactly that.
//!
//! The escape is carrier enrichment: fold into `Env -> B`. That is the exponential this crate
//! declines to port. What ships instead is its defunctionalisation, in two faces.
//!
//! * [`Recursor`] and [`Recursor2`] — the general face: the algebra takes the unfolded node,
//!   the recurse-continuations, the environment and the borrowed node together. The
//!   continuation descends into the tree, where a stream's continuation reads the next item.
//!   The face is object-safe and has no GATs, so `dyn` costs nothing extra here.
//! * The bracketed pattern (per-IR code; the module example shows it) — the lawful view. It
//!   is a scope discipline for one (IR, Env) pair, wrapped around a bottom-up [`FoldAlg`].
//!   The driver descends and ascends with a moved frame, so an unbalanced scope is
//!   unrepresentable. Edge identity lives where per-IR code already sees it for free, in a
//!   match over the type's own constructors. No edge-tag API is needed, and the generic face
//!   stays this small.
//!
//! The [`Recursive::unzip`] bound is where this crate differs from a port of the
//! construction out of a cartesian closed category. The port hides a `Clone`, and the bound
//! names the [`crate::base::Comonoid`] price. This comparison is argued, not proved.
//!
//! ## Coming from recursion-schemes
//! This module's names, against Kmett's `recursion-schemes`:
//!
//! * `fold` = `cata`; his `fold` alias agrees on the verb.
//! * `into_fold` = `cata` over the owned base functor.
//! * [`Recursor`] is close to the Mendler-style `mcata`/`mpara`, promoted from his Advanced
//!   section to the foundation. Subterm access is native, so `para` needs no scheme of its
//!   own, and the face works over a foreign type that no `Base` instance covers.
//! * `Base t` = [`Recursive::Layer`].
//! * `makeBaseFunctor` = `#[derive(Recursive)]`, with the `F`-suffix convention traded for a
//!   `Layer` namespace.
//! * Two algebras in one traversal is [`Pair`] as the combinator, and `Hylo.banana` as the
//!   theorem.
//! * `cataA` = carrier enrichment, which is what the `Env` parameter defunctionalises. For the
//!   resolution pass, `FoldEnv.agreeV`/`FoldEnv.agreeR` prove the two pointwise equal. For
//!   other algebras the equality is argued, not proved.
//! * `hylo` and `refold` = [`Thunk`] holes: the coalgebra lives in the data. The saving is
//!   that the intermediate tree is never built in full, and it is measured, not assumed.
//! * `embed` = [`RecursiveOwned`], with `cata embed = id` as `Hylo.reflection` and [`Rebuild`].
//! * `zygo` = [`Zygo`], named because a consumer (a regex compiler) named it first.
//!
//! What he ships that this module does not attempt: the rest of the distributive-law tower
//! (`gcata` to `histo`, `prepro`). It is reachable here as user code over [`Recursor`], and it
//! takes a name when a consumer names one first.
//!
//! The list's own fold, `foldl`, is the catamorphism of the list into state
//! transformers[^p1]. [`crate::machines::Machine::fold`] and [`crate::iter::Iterator::fold`]
//! are this module's `fold` at the list.
//!
//! ## The `dyn` taxonomy
//! A `dyn` closure appears in two roles here.
//!
//! In [`Recursor`] and [`Recursor2`] (`&dyn Fn`) and in [`Thunk`] (`Box<dyn FnOnce>`) it
//! carries the design: the erased pass-manager face, and heterogeneous closure storage. Keep
//! it.
//!
//! In the [`Holes`] family and the generated CPS drivers the `dyn` is incidental. Those traits
//! are already not object-safe, from their method generics. The recursion knot does not form,
//! since there is one closure instantiation per fold. An erased algebra flows through a
//! generic-`F` hole unchanged, and rustc accepts the HRTB-over-GAT bound that the un-`dyn`ed
//! drivers need. A generic-`F` version is therefore possible, and it is slower.
//!
//! `benches/dyn_fence.rs` measured the two at one machine, one tree shape, min-of-7. On a
//! 4M-node tree the `dyn` fold ran a cheap algebra faster than the generic one, and the two
//! tied on a heavier algebra. This page quotes no figures. The probes ran when these closures
//! were `&mut dyn FnMut`. They are `&dyn Fn` now, and nobody has run the probes or the
//! measurements again.
//!
//! A generic variant with a hand-written `#[inline(never)]` fence matched `dyn`, so the
//! mechanism is the call fence. The virtual call stops LLVM from unrolling part of the
//! recursion into instruction-cache bloat. The `dyn` in the [`Holes`] family is a performance
//! requirement, not debt.
//!
//! ## The limit of the derive's family face
//! The derive's family face is shaped for analysis: an algebra takes `&Env`, which is what
//! makes [`Pair`] unconditional and frame balance a theorem. A transformation that builds into
//! an arena needs `&mut` effects. That is [`Recursor2`]'s face (`&mut Env`), not the
//! derive's.
//!
//! Past two sorts, hand-write the `RecursorN` trait, and know the cost first. A hand-written
//! trait inherits neither the generated laws nor the mechanised balance and agreement
//! theorems. The other route is an interning effect run through interior mutability inside a
//! [`FoldAlg`] environment. That route hides an affine effect behind a shared borrow, and the
//! crate declines to make it convenient.
//!
//! ## Limits and deferred
//! * [`Recursor2`] fixes the arity at 2. Arity-*n* is indexed families, the first step up the
//!   HKT tower, and out of scope with the crate-level evidence. A third mutually recursive
//!   sort costs one more trait, written by hand, when a use brings one.
//! * An unfold as explicit API (`ana : Coalg -> Seed -> Tree`) stays deferred. The
//!   hylomorphism itself is internal. A hylomorphism is an unfold followed by a fold, with no
//!   finished tree in between, and a [`Thunk`]-holed tree is a bundled (seed, coalgebra). The
//!   plain fold over such a tree is that refold, and `examples/hylo.rs` measures it. Absent is
//!   the seed-first presentation, and its dual on the `machines` module's side, one `wrap`
//!   away given [`RecursiveOwned::embed`].
//!
//! [^p1]: Proved in `agda/`: `TreeFold.ListFold.foldl-is-cata`.
//! [^p2]: Proved in `agda/`: `Hylo.reflection`, `Hylo.copy-and-analyze`.
//! [^p3]: Proved in `agda/`: `Hylo.absorb-sound`, `Hylo.pair-short`.
//! [^p4]: Proved in `agda/`: `AbsorbEnv.naive-leaks`, `AbsorbEnv.balG`, `AbsorbEnv.agree`.

/// Single-sorted recursor: the general fold face over a tree type `N`
/// with ambient environment `Env`.
///
/// The algebra takes the environment, the unfolded node, and the
/// recursion itself as a continuation. Every descent decision, including
/// an environment update at a binder edge, happens inside `step`, where
/// the node's constructors are visible. The trait is object-safe:
/// `Box<dyn Recursor<..>>` is the runtime-composed pass-manager face, and
/// it pays no GAT tax.
///
/// # Laws
/// Mutation and borrowing stay exclusive by the signature: `rec` takes
/// `&mut Env` beside a borrowed node, so an output that borrows the
/// environment is unrepresentable.
///
/// A recursor does not pair. A [`FoldAlg`] pairs with another one
/// ([`Pair`]): the driver owns the descent, and both algebras see the same
/// children in the same order. One traversal serves both. A recursor
/// owns its descent, and the order in which it visits the children shows
/// in what it writes to the environment. Two recursors that visit them in
/// opposite orders leave different states, so no one traversal serves
/// both[^p1].
///
/// Two algebras that each have an environment of their own do
/// pair[^p2]. Two writers that share one environment pair when their writes
/// commute[^p3]. Writes that do not commute can fail to pair[^p4]. That is
/// the rule a tuple of states follows when it takes the stricter of two
/// contracts ([`crate::machines::MutatedBy`] for `(A, B)`).
///
/// [^p1]: Proved in `agda/`: `TreeFold.descent-order-observable`.
/// [^p2]: Proved in `agda/`: `TreeFold.banana-apart`.
/// [^p3]: Proved in `agda/`: `TreeFold.Commutative.shared-commutative`, for writers that only
/// add to a commutative monoid.
/// [^p4]: Proved in `agda/`: `TreeFold.shared-not-banana`.
pub trait Recursor<N: ?Sized, Env: ?Sized> {
    /// The fold's result type at each node.
    type Out;
    /// One step: inspect `node`, recurse via `rec` as needed (bracketing
    /// any environment motion around the calls), and produce the result.
    fn step(&self, env: &mut Env, node: &N, rec: &dyn Fn(&mut Env, &N) -> Self::Out) -> Self::Out;
}

/// Tie the knot for a [`Recursor`]: the generic driver, written once.
///
/// # Hazard
/// The fold does not terminate on a cyclic structure, and a shared
/// subtree costs one fold per path to it. Keep the reachable structure
/// finite and acyclic. Otherwise, put a fuel check or a visited check in
/// `step`, on the descent side. `examples/walls.rs` runs the fuel check. Test a
/// shared structure for the fold count, and a cyclic one under a fuel
/// bound.
///
/// Recursion is structural only if the reachable structure is finite and
/// acyclic. An `Rc` or `Arc` child can form a knot in safe Rust, with no
/// warning. A cycle has no leaves, so no algebra result ever forms, and
/// absorption cannot fire. Shared nodes in a directed acyclic graph are
/// re-folded once per parent: the worst case is O(paths), which is
/// exponential in the depth.
///
/// Memoise by node identity in `Env` if that bites. That advice is
/// specific to this face, whose `Env` is `&mut`.
/// The bracketed [`FoldAlg`] face hands an algebra `&Env`, which is what
/// makes [`Pair`] unconditional. A memo there requires interior mutability
/// inside `Env`, so the cost is relocated, not retired. If you need a
/// memo, you want this face.
// No contract covers a tree fold. Every fold of a tree (`run`, `run1` and `run2`, and the
// folds over a `Recursive` type by `FoldAlg`, `IntoFoldAlg` and `Pair`) reads the children in
// the order the type declares them. Nothing checks what an algebra requires of that order,
// or of each child arriving once. `docs/roadmap.md` records the open work.
pub fn run<N: ?Sized, Env: ?Sized, A>(alg: &A, env: &mut Env, node: &N) -> A::Out
where
    A: Recursor<N, Env> + ?Sized,
{
    alg.step(env, node, &|e, n| run(alg, e, n))
}

/// Two-sorted recursor: mutually recursive node types `N1` and `N2`.
///
/// Both continuations are available at each step, so one fold crosses the
/// sort boundary and threads the same environment across it.
///
/// # Laws
/// The algebra is read as an algebra for an endofunctor on the product category. That
/// reading is argued, not proved.
///
/// # Design
/// One limit is open: absorption is single-sorted. A bubbled value has one
/// type, and crossing the `Out1`/`Out2` boundary needs either one unified
/// output type or an `Either`-shaped break channel. The design waits for a
/// two-sorted consumer that needs it.
pub trait Recursor2<N1: ?Sized, N2: ?Sized, Env: ?Sized> {
    /// The fold's result at sort 1.
    type Out1;
    /// The fold's result at sort 2.
    type Out2;
    /// One step at sort 1; both sorts' recursions are available.
    fn step1(
        &self,
        env: &mut Env,
        node: &N1,
        rec1: &dyn Fn(&mut Env, &N1) -> Self::Out1,
        rec2: &dyn Fn(&mut Env, &N2) -> Self::Out2,
    ) -> Self::Out1;
    /// One step at sort 2; both sorts' recursions are available.
    fn step2(
        &self,
        env: &mut Env,
        node: &N2,
        rec1: &dyn Fn(&mut Env, &N1) -> Self::Out1,
        rec2: &dyn Fn(&mut Env, &N2) -> Self::Out2,
    ) -> Self::Out2;
}

/// Tie the knot for a [`Recursor2`] starting at sort 1.
///
/// # Hazard
/// The hazard is [`run`]'s: keep the reachable structure finite and
/// acyclic, or put descent-side control in the steps.
pub fn run1<N1: ?Sized, N2: ?Sized, Env: ?Sized, A>(alg: &A, env: &mut Env, node: &N1) -> A::Out1
where
    A: Recursor2<N1, N2, Env> + ?Sized,
{
    alg.step1(
        env,
        node,
        &|e, n| run1::<N1, N2, Env, A>(alg, e, n),
        &|e, n| run2::<N1, N2, Env, A>(alg, e, n),
    )
}

/// Tie the knot for a [`Recursor2`] starting at sort 2.
pub fn run2<N1: ?Sized, N2: ?Sized, Env: ?Sized, A>(alg: &A, env: &mut Env, node: &N2) -> A::Out2
where
    A: Recursor2<N1, N2, Env> + ?Sized,
{
    alg.step2(
        env,
        node,
        &|e, n| run1::<N1, N2, Env, A>(alg, e, n),
        &|e, n| run2::<N1, N2, Env, A>(alg, e, n),
    )
}

use core::ops::ControlFlow;

/// A tree type presented by its pattern functor: `Layer<T>` is the one-
/// level shape with recursive positions replaced by `T`.
///
/// # Laws
/// Lambek's lemma says the initial algebra is an isomorphism, so the tree
/// is `Layer<Tree>`. The lemma is a standard result, argued here and not
/// proved in `agda/`. `Hylo.reflection` proves one consequence: a fold
/// with the constructors as its algebra is the identity. Only the
/// destructor side of that isomorphism is needed here, and it lives in
/// the per-IR bracketed driver.
///
/// # Design
/// The GAT appears on this face only, and [`Recursor`] does not pay it.
pub trait Recursive {
    /// The pattern functor at this sort. Borrows the node's payloads
    /// (`'a` is the tree borrow); recursive positions are `T`.
    type Layer<'a, T>
    where
        Self: 'a;
    /// Split a paired layer. Payloads are shared references, so this
    /// method carries no bound: a `&P` duplicates for nothing. Owned
    /// duplication, and its [`crate::base::Comonoid`] price, moves to the
    /// leaves, where an algebra pays it when it decides to keep a
    /// payload.
    ///
    /// # Hand-implementing
    /// Restate `where Self: 'a` on your impl's `unzip` (and on
    /// `FoldAlg::reduce`). Omitting it fails with `E0195: lifetime
    /// parameters or bounds ... do not match the trait declaration`,
    /// which does not name the missing bound — this note is that error's
    /// missing sentence.
    fn unzip<'a, A, B>(layer: Self::Layer<'a, (A, B)>) -> (Self::Layer<'a, A>, Self::Layer<'a, B>)
    where
        Self: 'a;
}

/// Holds a node's recursive children, and says what shape their results
/// come back in.
///
/// The crate implements it for `Box`, the crate's
/// [`Vec`](crate::collections::Vec), `Option`, `Rc`, `Arc`, `LazyCell` and
/// `LazyLock`. A `Vec` of children keeps its contract through every map,
/// because each child maps once, in order, and a map keeps every
/// guarantee. `Vec<Box<Self>>` is the list contract, so the algebra takes
/// its children in order, with their positions. std's `Vec` is not a hole
/// container.
///
/// `#[recursive(hole)]` is for the remaining case: an opaque field type
/// that does not name the enum, such as a newtyped id or a handle.
/// The derive's classifier cannot infer its `Hole` impl.
///
/// # Examples
/// std's `Vec` is not a hole container; the crate's is:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// // error: `Vec<Expr>` does not hold recursive children of `Expr`: import the crate's `Vec`
/// #[derive(::machines::Recursive)]
/// enum Expr { Lit(i64), Sum(::std::vec::Vec<Expr>) }
/// ```
///
/// # Design
/// ## What the derive classifies
/// The derive's classifier chains any single-argument wrapper that
/// terminates in `Self`. A custom owning pointer with a user-side `Holes`
/// impl therefore works as a plain field, with no attribute
/// (probe-witnessed). The `{Box, Vec, Option, Thunk}` list gates the
/// consuming face only. Another wrapper — `Rc`, `Arc`, a custom pointer —
/// folds on the borrowed face until the `#[recursive(movable)]` escape
/// hatch exists. A shared pointer and a lazy pointer get the borrowed
/// family only. The orphan rule means only this crate can provide the std
/// impls at all.
///
/// ## Owning and denoting
/// A pointer owns its child, and `&self` reaches it. A handle, such as an
/// arena index or an interner id, denotes its child. Reaching that child
/// needs the arena, and no method here takes one. `HolesWrap::wrap` is
/// worse. For a hash-consed IR, `wrap` is interning, which needs
/// `&mut Arena` inside a pure associated function. These obligations are
/// unrepresentable for a handle, not merely awkward: an impl can only
/// panic, or reach the arena through ambient state.
///
/// Do not implement this family for a handle type. An index-based or
/// handle-based IR uses the bracketed pattern instead: hand-write
/// [`Recursive`] with `Layer<'a, T>` borrowing its payloads from the
/// arena. That works with [`Pair`], [`ScopeGuard`] and the whole borrowed
/// face. The hand-implementation note on [`Recursive::unzip`] states what
/// such an impl must restate.
///
/// ## Arena access: what exists, and the named remainder
/// The vocabulary is [`HolesIn<T, Ar>`](HolesIn), which grants access
/// only, with the terminal-object blanket impl that makes a plain
/// container the `Ar = ()` fiber. That trait's documentation records the
/// probe-witnessed limits which shaped it. `E0050` rules out retrofitting
/// `Holes`. A blanket impl over every `Ar` collides with every other impl
/// (`E0119`). Only the `()` fiber is safe to make literal.
/// `examples/arena.rs` drives a hash-consed IR through it.
///
/// The remainder waits for its consumer: derive support that threads
/// `&Ar` through the generated drivers. A handle IR then gets
/// `#[derive(Recursive)]` instead of the ten-line hand driver.
/// Consumption stays out, because a shared node cannot be consumed, and
/// the forced-hole gate already restricts those types to the borrowed
/// face. Construction stays out, because interning takes `&mut Ar`, and
/// the reflection law becomes interning's fixed point: that is a rebuild
/// design for [`Recursor2`], not a `wrap`. The promotion trigger is a
/// consumer for whom the hand-written bracketed pattern costs real per-IR
/// boilerplate.
///
/// ## The shape of a hole container
/// A shape says how results sit once the children are folded, and how a
/// shape of pairs splits. A single-child pointer collapses `Mapped<U>` to
/// a bare `U`, because the fold result needs no box, and a sequence keeps
/// its shape. The shape is capability-free by decision: `unzip_with`
/// consumes a `Mapped`, never a container, so every container has a shape
/// even when it grants no access. That is what lets [`Thunk`] take part in
/// layers and pairs with no borrowed forcing in existence at all.
#[diagnostic::on_unimplemented(
    message = "`{Self}` does not hold recursive children of `{T}`",
    label = "a field that holds children must be a hole container",
    note = "children sit in a `Box`, the crate's `Vec` (`machines::collections::Vec`, `machines::mtd::vec::Vec`), an `Option`, `Rc`, `Arc` or `Thunk`; std's `Vec` is not one: import the crate's `Vec` where the tree is declared (`use machines::collections::Vec;`, or `machines::mtd::prelude`)",
    note = "a container of your own implements `cata::Hole` and `cata::Holes` (`deref_holes!` for a pointer)"
)]
pub trait Hole<T> {
    /// The container's shape with children replaced by results.
    type Mapped<U>;
    /// Split a shape of pairs into two shapes, via a per-element splitter
    /// (compositional: nested containers nest their splitters).
    fn unzip_with<P, A, B>(
        m: Self::Mapped<P>,
        split: &dyn Fn(P) -> (A, B),
    ) -> (Self::Mapped<A>, Self::Mapped<B>);
}

/// Reads a node's children by reference: the analysis family's
/// capability.
///
/// [`Thunk`] does not implement this. `&self` cannot speak an affine
/// effect, so a borrowed fold over thunks leaves emptied cells behind.
/// Such a cell type-checks as reusable and panics on a refold. A codata
/// fold lives on the consuming path, where a second fold is `E0382`.
#[diagnostic::on_unimplemented(
    message = "`{Self}` does not hold recursive children of `{T}`",
    label = "a field that holds children must be a hole container",
    note = "children sit in a `Box`, the crate's `Vec` (`machines::collections::Vec`, `machines::mtd::vec::Vec`), an `Option`, `Rc`, `Arc` or `Thunk`; std's `Vec` is not one: import the crate's `Vec` where the tree is declared (`use machines::collections::Vec;`, or `machines::mtd::prelude`)",
    note = "a container of your own implements `cata::Hole` and `cata::Holes` (`deref_holes!` for a pointer)"
)]
pub trait Holes<T>: Hole<T> {
    /// The one primitive: each child once, in order, with a state `s` handed to every call
    /// and early exit. `f` is `Fn`, so what changes from child to child is `s`, not the
    /// closure; the scoped fold threads its environment this way.
    ///
    /// It is `traverse` for the applicative of early exit
    /// (`ControlFlow<B, _>`, `Either B` in Haskell), with a state threaded through it
    /// (`mapAccumL`). It takes each child in order. The first `Break` is the answer, and the
    /// shape is rebuilt when no child breaks. A `Break` abandons the remaining children, and
    /// the partial results drop; affine weakening makes that abandonment free.
    fn map_ref_until_with<S: ?Sized, B, U>(
        &self,
        s: &mut S,
        f: &dyn Fn(&mut S, &T) -> ControlFlow<B, U>,
    ) -> ControlFlow<B, Self::Mapped<U>>;

    /// [`Holes::map_ref_until_with`] with no exit.
    fn map_ref_with<S: ?Sized, U>(
        &self,
        s: &mut S,
        f: &dyn Fn(&mut S, &T) -> U,
    ) -> Self::Mapped<U> {
        match self.map_ref_until_with::<S, core::convert::Infallible, U>(s, &|s, t| {
            ControlFlow::Continue(f(s, t))
        }) {
            ControlFlow::Continue(m) => m,
            ControlFlow::Break(never) => match never {},
        }
    }
    /// Fold every child by reference, rebuilding the result shape.
    fn map_ref<U>(&self, f: &dyn Fn(&T) -> U) -> Self::Mapped<U> {
        self.map_ref_with(&mut (), &|_, t| f(t))
    }
    /// `map_ref` with early exit: `map_ref_until` at `B = U`.
    fn try_map_ref<U>(
        &self,
        f: &dyn Fn(&T) -> ControlFlow<U, U>,
    ) -> ControlFlow<U, Self::Mapped<U>> {
        self.map_ref_until(f)
    }
    /// The general early-exit map: the break type is independent of the
    /// element type — what a cross-sort bubble needs.
    fn map_ref_until<B, U>(
        &self,
        f: &dyn Fn(&T) -> ControlFlow<B, U>,
    ) -> ControlFlow<B, Self::Mapped<U>> {
        self.map_ref_until_with(&mut (), &|_, t| f(t))
    }
}

/// Reads a node's children through an arena: [`Holes`] fibered over an
/// environment.
///
/// A handle denotes its child, and reaching the child needs the arena, so
/// every method takes one. A plain container is the fiber over the
/// terminal object. The blanket impl on this page makes `Ar = ()` literal.
/// Generic code therefore binds `HolesIn<T, Ar>` the same way for a
/// container that owns its children and for a handle that denotes one.
/// `Ar = ()` is the default, because the stateless case names no
/// environment.
///
/// `try_map_ref_in` is absent. It is `map_ref_until_in` at `B = U`, and
/// this trait ships the general primitive only.
///
/// # Laws
/// * exactly once, in order, shape-preserving: the [`Holes`] access laws,
///   fibered. They must hold at every `Ar`.
/// * fiber coherence: at `Ar = ()` the blanket impl makes `map_ref_in`
///   equal `map_ref` definitionally. That impl is the law.
/// * the arena is read-only here (`&Ar`), and an impl must not observe a
///   mutation it cannot see.
///
/// # Design
/// This trait grants access only. Consumption is impossible for a shared
/// node whatever the arena access, because sharedness is the obstruction,
/// not the absence of an arena. Construction is interning, which takes
/// `&mut Ar`: that is a rebuild design belonging to [`Recursor2`], not a
/// `wrap`.
pub trait HolesIn<T, Ar: ?Sized = ()>: Hole<T> {
    /// Visit each child once, in order, reaching through the arena.
    fn map_ref_in<U>(&self, ar: &Ar, f: &dyn Fn(&T) -> U) -> Self::Mapped<U>;
    /// The break-typed early-exit map, arena-threaded.
    fn map_ref_until_in<B, U>(
        &self,
        ar: &Ar,
        f: &dyn Fn(&T) -> ControlFlow<B, U>,
    ) -> ControlFlow<B, Self::Mapped<U>>;
}

/// The fiber over the terminal object, made literal. Probe-witnessed as
/// legal, and compatible with a hybrid: one type may hold this impl and an
/// arena-specific impl. A blanket impl over every `Ar` cannot, since it
/// collides with every other impl (`E0119`).
impl<T, W: Holes<T>> HolesIn<T, ()> for W {
    fn map_ref_in<U>(&self, _: &(), f: &dyn Fn(&T) -> U) -> Self::Mapped<U> {
        self.map_ref(f)
    }
    fn map_ref_until_in<B, U>(
        &self,
        _: &(),
        f: &dyn Fn(&T) -> ControlFlow<B, U>,
    ) -> ControlFlow<B, Self::Mapped<U>> {
        self.map_ref_until(f)
    }
}

// # Laws (Holes) — the extension-point contract
// * shape: `map_ref` preserves the container's shape; it calls `f` exactly
//   once per child, in order.
// * state: `map_ref_until_with` hands `s` to the calls in the order of the
//   children, so what one call leaves in `s` the next one sees.
// * try/plain coherence holds by definition: `map_ref`, `try_map_ref` and
//   `map_ref_until` are `map_ref_until_with` with no state.
// * unzip/map coherence: `unzip_with(map_ref(|c| (f(c), g(c))), id)` must
//   equal `(map_ref(f), map_ref(g))` up to shape.
// Third-party impls are trusted on these; they are what the fold's own
// laws (balance, banana, absorption) quantify over.
/// Implements [`Holes`] for a collapsing pointer, through its `Deref`.
///
/// The impl builds on `Deref<Target = T>`: `map_ref` is a dereference,
/// `Mapped<U>` collapses to `U`, and splitting is the identity. Coherence
/// rules out a blanket impl, which conflicts with the shaped containers.
/// The laws therefore live here, stated once, and each pointer costs one
/// invocation: `deref_holes! { [T] MyPtr<T> }`.
///
/// # Design
/// The scope of this macro is structural, not incidental: `Deref` is the
/// interface of call-by-need. A shaped container (`Vec`, `Option`) falls
/// outside it, because `Deref` says nothing about shape. Call-by-name
/// ([`Thunk`](crate::cata::Thunk)) falls outside it too, because
/// `&self -> &Target` has nowhere for an unmemoised value to live.
/// `LazyCell` memoises for that reason: `Deref` forces it to.
///
/// # Examples
/// The macro's own names start with `__Machines`, so a pointer's parameters can use any
/// other names. Here they are `A`, `B`, `P`, `S` and `U`.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::cata::deref_holes;
/// use ::machines::mtd::marker::PhantomData;
/// use ::machines::mtd::ops::Deref;
/// struct Tagged<T, A, B, P, S, U>(T, PhantomData<(A, B, P, S, U)>);
/// impl<T, A, B, P, S, U> Deref for Tagged<T, A, B, P, S, U> {
///     type Target = T;
///     fn deref(&self) -> &T {
///         &self.0
///     }
/// }
/// deref_holes! { [T, A, B, P, S, U] Tagged<T, A, B, P, S, U> }
/// ```
#[macro_export]
macro_rules! deref_holes {
    ([$($g:tt)*] $ty:ty) => {
        impl<$($g)*> $crate::cata::Hole<T> for $ty {
            type Mapped<__MachinesU> = __MachinesU;
            fn unzip_with<__MachinesP, __MachinesA, __MachinesB>(
                m: __MachinesP,
                split: &dyn ::core::ops::Fn(__MachinesP) -> (__MachinesA, __MachinesB),
            ) -> (__MachinesA, __MachinesB) {
                split(m)
            }
        }
        impl<$($g)*> $crate::cata::Holes<T> for $ty {
            fn map_ref_until_with<__MachinesS: ?::core::marker::Sized, __MachinesB, __MachinesU>(
                &self,
                s: &mut __MachinesS,
                f: &dyn ::core::ops::Fn(&mut __MachinesS, &T) -> ::core::ops::ControlFlow<__MachinesB, __MachinesU>,
            ) -> ::core::ops::ControlFlow<__MachinesB, __MachinesU> {
                f(s, self)
            }
        }
    };
}

/// [`deref_holes!`] is exported at the crate's root, as every exported `macro_rules!` is; it
/// is here too, beside [`Holes`], so `machines::mtd::cata::deref_holes` names it.
pub use crate::deref_holes;

// Boxed child: the canonical single-child pointer.
deref_holes! { [T] alloc::boxed::Box<T> }
// A child made on demand: the first fold makes it, and the cell keeps it (a deref makes it).
// `LazyCell` came in Rust 1.80, which is the crate's lowest supported version.
deref_holes! { [T, F: FnOnce() -> T] core::cell::LazyCell<T, F> }
// A shared child, on one thread. The fold folds it again for each parent; to fold it once,
// keep its answer in the `Env`, keyed by the node's address. The structure that a fold can
// reach must be finite and have no cycle: on a cycle, the fold does not end.
deref_holes! { [T] alloc::rc::Rc<T> }
// A shared child, across threads. The same two limits apply.
#[cfg(target_has_atomic = "ptr")]
deref_holes! { [T] alloc::sync::Arc<T> }
// Thread-safe call-by-need (std + lazy).
#[cfg(feature = "std")]
deref_holes! { [T, F: FnOnce() -> T] std::sync::LazyLock<T, F> }

/// Moves a node's children out: the capability a rewrite needs, and a
/// shared pointer cannot grant it.
///
/// `Rc`, `Arc` and `LazyCell` do not implement this. The type system, not
/// a doc note, is what rejects a fold that consumes shared structure. For
/// [`Thunk`] this makes single forcing static: `map_move` takes the thunk
/// by value, and with no borrowed forcing, no double-force path exists at
/// all.
// # Laws (Hole) — the shape contract
// * unzip preserves shape: `unzip_with(m, split)` yields two shapes each
//   congruent to `m`; `split` is called exactly once per element, in order.
// * identity coherence: `unzip_with(m, |p| (f(p), g(p)))` must equal the
//   pair of elementwise images — no element invented, dropped, or reused.
// # Laws (HolesMove) — the consuming contract
// * exactly-once, in order: `map_move` calls `f` once per child, in
//   declaration order; the result has the container's shape.
// * try/plain coherence: if `f` never breaks, `try_map_move(f)` equals
//   `Continue(map_move(f'))` for the unwrapped `f'`.
// * abandonment: on `Break`, the remaining children drop unconsumed, and
//   over codata, unforced. Affine weakening makes this free; no partial
//   results escape.
// * move/borrow agreement (when `Holes` is also implemented): for pure
//   `f`, `c.map_move(f)` and `c.map_ref(|t| f-by-ref)` observe the same
//   children in the same order.
#[diagnostic::on_unimplemented(
    message = "`{Self}` does not hold recursive children of `{T}` that can be moved out (a consuming fold)",
    label = "a field that holds children must be a hole container",
    note = "children sit in a `Box`, the crate's `Vec` (`machines::collections::Vec`, `machines::mtd::vec::Vec`), an `Option` or a `Thunk`; std's `Vec` is not one: import the crate's `Vec` where the tree is declared (`use machines::collections::Vec;`, or `machines::mtd::prelude`)"
)]
pub trait HolesMove<T>: Hole<T> {
    /// Fold every child by value, consuming the container.
    fn map_move<U>(self, f: &dyn Fn(T) -> U) -> Self::Mapped<U>;
    /// `map_move` with early exit. On `Break`, the remaining children drop
    /// unconsumed. Over codata, a remaining thunk is never forced, so an
    /// error costs one path, not a tree.
    fn try_map_move<U>(self, f: &dyn Fn(T) -> ControlFlow<U, U>)
        -> ControlFlow<U, Self::Mapped<U>>;
}

// # Laws (HolesMove) — the consuming contract
// * shape: `map_move` visits each child exactly once, in order, preserving
//   the container's shape; where a `Holes` impl also exists, `map_move`
//   over a container must agree with `map_ref` up to ownership (same
//   values, same order). The tests check that `fold` and `into_fold`
//   agree; no proof in `agda/` covers it.
// * try/plain coherence: a never-breaking `f` makes `try_map_move` equal
//   `Continue(map_move(f'))`.
// * abandonment: on `Break`, the remaining children drop unconsumed, and
//   over codata, unforced. Affine weakening makes this free; an impl must
//   not force or visit past the break point.
impl<T> HolesMove<T> for alloc::boxed::Box<T> {
    fn map_move<U>(self, f: &dyn Fn(T) -> U) -> U {
        f(*self)
    }
    fn try_map_move<U>(self, f: &dyn Fn(T) -> ControlFlow<U, U>) -> ControlFlow<U, U> {
        f(*self)
    }
}
/// Children mapped in order, back in the crate's `Vec` with the contract they had.
fn into_vec<B, U, G>(
    c: ControlFlow<B, alloc::vec::Vec<U>>,
) -> ControlFlow<B, crate::collections::Vec<U, G>> {
    match c {
        ControlFlow::Continue(v) => {
            ControlFlow::Continue(crate::collections::Vec::<U, G>::remapped(v))
        }
        ControlFlow::Break(b) => ControlFlow::Break(b),
    }
}

/// What a `Vec` of children must give: each child once, in an order, and a stop allowed.
type InPositions =
    crate::execution::MayStop<crate::execution::RepeatsMatter, crate::execution::ConsistentOrder>;
/// A node's children in a `Vec`, each moved once, in order; the mapped `Vec` claims what this
/// one did. The children are positions, so `G` must give each once, in an order, and allow
/// a stop ([`Holes`] for a `Vec` gives the reason).
impl<T, G: crate::execution::Satisfies<InPositions>> HolesMove<T>
    for crate::collections::Vec<T, G>
{
    fn map_move<U>(self, f: &dyn Fn(T) -> U) -> crate::collections::Vec<U, G> {
        crate::collections::Vec::<T, G>::remapped(self.into_items().into_iter().map(f).collect())
    }
    fn try_map_move<U>(
        self,
        f: &dyn Fn(T) -> ControlFlow<U, U>,
    ) -> ControlFlow<U, crate::collections::Vec<U, G>> {
        let items = self.into_items();
        let out = alloc::vec::Vec::with_capacity(items.len());
        into_vec(items.into_iter().try_fold(out, |mut out, t| {
            out.push(f(t)?);
            ControlFlow::Continue(out)
        }))
    }
}
impl<T> HolesMove<T> for Option<T> {
    fn map_move<U>(self, f: &dyn Fn(T) -> U) -> Option<U> {
        self.map(f)
    }
    fn try_map_move<U>(self, f: &dyn Fn(T) -> ControlFlow<U, U>) -> ControlFlow<U, Option<U>> {
        match self {
            None => ControlFlow::Continue(None),
            Some(t) => match f(t) {
                ControlFlow::Continue(u) => ControlFlow::Continue(Some(u)),
                ControlFlow::Break(u) => ControlFlow::Break(u),
            },
        }
    }
}
impl<T> HolesMove<T> for Thunk<T> {
    // Both takes are infallible: with no borrowed forcing, the only way to
    // empty the cell is a by-value move that consumed self.
    fn map_move<U>(mut self, f: &dyn Fn(T) -> U) -> U {
        let thunk = self
            .0
            .get_mut()
            .take()
            .expect("unreachable: Thunk consumed by value");
        f(thunk())
    }
    fn try_map_move<U>(mut self, f: &dyn Fn(T) -> ControlFlow<U, U>) -> ControlFlow<U, U> {
        let thunk = self
            .0
            .get_mut()
            .take()
            .expect("unreachable: Thunk consumed by value");
        f(thunk())
    }
}

/// Builds the container around a finished child: what `embed` needs, and
/// what `ana` needs when it arrives.
///
/// # Design
/// This capability completes a lattice, and its asymmetries are
/// principled. `Rc` and `Arc` wrap, and they cannot move, because shared
/// structure is constructible and not consumable. [`Thunk`] moves, and it
/// wraps only at `'static`, because a forced value in a thunk's place must
/// own its captures. `LazyCell` does neither, because no pre-forced
/// constructor exists for it: that is `Deref`'s memoisation contract
/// again. `Deref` implies none of this. Reading says nothing about
/// building, so `deref_holes!` does not generate an impl of this trait.
// # Laws (HolesWrap) — the construction contract
// * shape faithfulness: `wrap(m)` produces a container whose shape is
//   `m`'s; when `Holes` is also implemented, `wrap(m).map_ref(f)` equals
//   mapping `f` over `m` directly (elements preserved, in order); when
//   `HolesMove` is implemented, `wrap(m).map_move(f)` likewise.
// * with `unzip_with`: `wrap` distributes — wrapping then splitting
//   equals splitting then wrapping each side.
// * reflection is the composite law: these are what `cata embed = id`
//   (`Hylo.reflection`) quantifies over per container.
#[diagnostic::on_unimplemented(
    message = "`{Self}` does not hold recursive children of `{T}` that can be built (`embed`, a rewrite)",
    label = "a field that holds children must be a hole container",
    note = "children sit in a `Box`, the crate's `Vec` (`machines::collections::Vec`, `machines::mtd::vec::Vec`), an `Option` or a `Thunk`; std's `Vec` is not one: import the crate's `Vec` where the tree is declared (`use machines::collections::Vec;`, or `machines::mtd::prelude`)"
)]
pub trait HolesWrap<T>: Hole<T> {
    /// Wrap a finished child (or shaped collection of children).
    fn wrap(m: Self::Mapped<T>) -> Self;
}

// # Laws (HolesWrap) — the constructing contract
// * section: `wrap(m).map_ref(f)` must equal the elementwise image of `m`
//   under `f` (wrapping then reading is reading) — for collapsing
//   pointers this is `f(&t)`; for shaped containers, shape-congruent.
// * reflection: composed through a full layer, wrap chains are exactly
//   what makes `cata embed = id` (`Hylo.reflection`; [`Rebuild`]).
// * codata caveat: `Thunk::wrap` produces a value that is forced already,
//   behind a `Thunk` type. That is lawful, and it does not preserve
//   laziness; `Rebuild` states the two caveats.
impl<T> HolesWrap<T> for alloc::boxed::Box<T> {
    fn wrap(m: T) -> Self {
        alloc::boxed::Box::new(m)
    }
}
impl<T, G: crate::execution::Satisfies<InPositions>> HolesWrap<T>
    for crate::collections::Vec<T, G>
{
    fn wrap(m: crate::collections::Vec<T, G>) -> Self {
        m
    }
}
impl<T> HolesWrap<T> for Option<T> {
    fn wrap(m: Option<T>) -> Self {
        m
    }
}
impl<T> HolesWrap<T> for alloc::rc::Rc<T> {
    fn wrap(m: T) -> Self {
        alloc::rc::Rc::new(m)
    }
}
#[cfg(target_has_atomic = "ptr")]
impl<T> HolesWrap<T> for alloc::sync::Arc<T> {
    fn wrap(m: T) -> Self {
        alloc::sync::Arc::new(m)
    }
}
impl<T: 'static> HolesWrap<T> for Thunk<T> {
    fn wrap(m: T) -> Self {
        Thunk::new(move || m)
    }
}

/// The owned pattern functor: payloads by value, for consuming folds.
/// Separate from [`Recursive`] so existing borrowed-only impls stand.
pub trait RecursiveOwned: Recursive {
    /// One level with owned payloads and recursive positions as `T`.
    type LayerOwned<T>;
    /// Lambek's constructor half: rebuild one node from a filled layer.
    fn embed(layer: Self::LayerOwned<Self>) -> Self
    where
        Self: Sized;
    /// Biased split for a mixed pair: the children's pairs separate for
    /// free. The split lends the payloads to the continuation, which is
    /// the analysis side. It then moves them into the returned owned
    /// layer, which is the transformation side. Nothing is duplicated. The
    /// `Comonoid` bound this signature seems to need never materialises,
    /// because the pair is biased instead of symmetric. A pair of two
    /// transformations does need real payload duplication, and that stays
    /// user-level, with the copy at the leaf that wants it.
    ///
    /// This is machinery, not API: it exists to serve [`PairOwned`], so
    /// call that instead. It is hidden from the documentation, because a
    /// public generic that carries an HRTB is a compatibility commitment
    /// nobody asked for. A user who reads `for<'x>` in an error message is
    /// reading a design defect.
    #[doc(hidden)]
    /// The `'static` bounds come from the continuation's layer, which
    /// borrows locals inside the split. The closure is therefore
    /// lifetime-polymorphic, and under the GAT's implied bounds the tree
    /// and the analysis output must outlive every lifetime. An IR that
    /// borrows from an arena is excluded here, as it is from the derive
    /// already. That is a named limit, not an accident.
    fn split_with<A, B, O>(
        layer: Self::LayerOwned<(A, B)>,
        k: &dyn for<'x> Fn(Self::Layer<'x, B>) -> O,
    ) -> (Self::LayerOwned<A>, O)
    where
        Self: Sized + 'static,
        B: 'static;
}

/// Gives an environment its scope structure: the driver calls `enter`
/// before it descends into a hole marked `#[recursive(scope)]`, and `exit`
/// on the way out.
///
/// The `Frame` is a restoration token. It is a snapshot, such as a saved
/// depth or a saved length that `exit` truncates to.
///
/// # Laws
/// `AbsorbEnv.agda` mechanises this token: its environment is a depth, and
/// its frame is the saved depth that the driver restores on the way out.
pub trait ScopedEnv {
    /// Restoration token captured on entry.
    type Frame;
    /// Descend into a binder: push/extend, return the restore token.
    fn enter(&mut self) -> Self::Frame;
    /// Leave the binder: restore from the token. [`ScopeGuard`] calls this
    /// on every exit: a normal return, an absorption `Break`, and a panic.
    fn exit(&mut self, frame: Self::Frame);
}

/// The snapshot model, stated here so that no newtype is needed to reach
/// it: hand-written, it is an `E0117` orphan wrapper every time.
///
/// A scope stack is a `Vec`, and a frame is a length snapshot: the saved
/// depth that `AbsorbEnv.agda` mechanises. You write such a stack by hand, with
/// a `push` on entry and a cut on exit. It is therefore a `Vec` that
/// claims nothing about the arrival ([`crate::collections::Writable`]:
/// `Vec<T, ByHand>`).
impl<T, G: crate::collections::Writable> ScopedEnv for crate::collections::Vec<T, G> {
    type Frame = usize;
    fn enter(&mut self) -> usize {
        self.by_hand().len()
    }
    fn exit(&mut self, saved: usize) {
        self.by_hand().truncate(saved);
    }
}

impl<T, G: crate::collections::Writable> ScopedEnv for crate::collections::VecDeque<T, G> {
    type Frame = usize;
    fn enter(&mut self) -> usize {
        self.by_hand().len()
    }
    fn exit(&mut self, saved: usize) {
        self.by_hand().truncate(saved);
    }
}

/// Enters a scope whose frame carries content. The frame comes from a
/// sibling binding: the preceding field's folded value, such as a
/// relation's columns, or that field's payload.
///
/// This is the resolver pattern. In a family, `#[recursive(scope_prev)]`
/// marks a hole that takes its frame from what came just before it in
/// declaration order, so the order is contract.
///
/// # Design
/// The crate chose this over an interior-mutable environment, so that an
/// algebra keeps reading `&Env` and no affine effect hides behind a shared
/// borrow. [`Holes`] states what a borrowed force leaves behind.
pub trait ScopedEnvWith<I: ?Sized>: ScopedEnv {
    /// Enter a scope whose frame is built from `info`.
    fn enter_with(&mut self, info: &I) -> Self::Frame;
}

/// Restores a scope's frame on every exit path, the unwind path included.
///
/// # Laws
/// `AbsorbEnv.naive-leaks` shows that a `Break` which skips the restore
/// corrupts the environment. `AbsorbEnv.balG` and `AbsorbEnv.agree` show
/// that the guarded driver is balanced on a normal exit and on `Break`,
/// and equal to the strict fold under annihilation. The model has no
/// panic. On a panic, `tests/witnesses.rs` tests the restore, and nothing
/// proves it. A `Drop` guard covers all three exits (normal, `Break`,
/// panic) with one code path (argued).
///
/// # Hazard
/// A driver that leaves a scope without restoring its frame corrupts the
/// environment for every later sibling. The fold then gives a wrong
/// answer instead of failing. Enter every scope through a `ScopeGuard`,
/// and let the guard restore the frame when it drops. A restore sequenced
/// after the child is not enough, because an early exit includes a panic.
/// Test the environment for balance on all three exits: a normal return,
/// an absorbing `Break`, and a panic. `tests/witnesses.rs` tests the
/// generated drivers that way.
pub struct ScopeGuard<'e, E: ScopedEnv + ?Sized> {
    env: &'e mut E,
    frame: Option<E::Frame>,
}

impl<'e, E: ScopedEnv + ?Sized> ScopeGuard<'e, E> {
    /// Enter a scope, arming restoration.
    pub fn new(env: &'e mut E) -> Self {
        let frame = env.enter();
        ScopeGuard {
            env,
            frame: Some(frame),
        }
    }
    /// Arm restoration for a frame that is entered already: the
    /// content-carrying path calls `enter_with` first, then this.
    ///
    /// # Hazard
    /// A frame taken after a push records the grown stack. The push then
    /// leaks on exit, and the environment keeps a binding it must not
    /// keep.
    /// Take the frame before you mutate the environment. The guard
    /// restores whatever frame it is handed, which is what `AbsorbEnv.brkAb` proves;
    /// which frame that is stays your obligation. Use
    /// [`ScopedEnvWith::enter_with`] where the frame carries content,
    /// because it packages the ordering as one step.
    pub fn from_frame(env: &'e mut E, frame: E::Frame) -> Self {
        ScopeGuard {
            env,
            frame: Some(frame),
        }
    }
    /// Access the environment while the scope is open.
    pub fn env(&mut self) -> &mut E {
        self.env
    }
}

impl<'e, E: ScopedEnv + ?Sized> Drop for ScopeGuard<'e, E> {
    fn drop(&mut self) {
        if let Some(f) = self.frame.take() {
            self.env.exit(f);
        }
    }
}

/// Mixed pair: one consuming transformation and one borrowed analysis, in
/// one traversal.
///
/// The analysis sees the input tree, with the payloads and the structure
/// it had before the rewrite. The transformation consumes that tree.
///
/// # Laws
/// `t.into_fold(&e, &PairOwned(Rebuild, g)) == (t, t.fold(&e, &g))`: the
/// `Hylo.copy-and-analyze` law[^p1]. The identity rewrite, paired with any
/// analysis, gives the tree back beside the analysis, in one pass. Every
/// pair of a rewrite and an analysis is a perturbation of it.
///
/// # Design
/// A pair of two consuming algebras, two transformations in one pass, is
/// absent by decision. Both algebras want the owned payloads, so the pair
/// must duplicate them, which is the [`crate::base::Comonoid`] price this
/// module exists to avoid. Pay it in the open instead: clone the tree, or
/// run two passes. The consistent future shape, if a consumer names it,
/// is a pair gated on payload `Comonoid`. The duplication is priced in
/// the bound, as the crate prices it elsewhere, so this is not a
/// refusal.
///
/// [^p1]: Proved in `agda/`: `Hylo.copy-and-analyze`.
#[must_use = "an algebra does nothing until a tree is folded with it"]
#[derive(Debug, Clone, Copy, Default)]
pub struct PairOwned<F, G>(F, G);

/// Free-function form of [`PairOwned`]: unbounded, unlike
/// [`IntoFoldAlg::pair_owned`], so it stays transparent to inference.
///
/// A tree-polymorphic algebra such as [`Rebuild`] pairs here with no
/// `R` or `Env` pinned at the construction site. The method form must
/// select an impl to be called at all, and the fold pins the types later
/// either way.
pub fn pair_owned<F, G>(f: F, g: G) -> PairOwned<F, G> {
    PairOwned(f, g)
}

impl<R, Env, F, G> IntoFoldAlg<R, Env> for PairOwned<F, G>
where
    R: RecursiveOwned + 'static,
    Env: ?Sized,
    F: IntoFoldAlg<R, Env>,
    G: FoldAlg<R, Env>,
    G::Out: 'static,
{
    type Out = (F::Out, G::Out);
    fn reduce(&self, env: &Env, layer: R::LayerOwned<(F::Out, G::Out)>) -> Self::Out {
        let (la, g) = R::split_with(layer, &|lb| self.1.reduce(env, lb));
        (self.0.reduce(env, la), g)
    }
    fn absorbing(&self, out: &Self::Out) -> bool {
        // forced, not conservative: same argument as `Pair::absorbing`
        self.0.absorbing(&out.0) && self.1.absorbing(&out.1)
    }
}

/// The identity rewrite: a fold with `embed` as its algebra.
///
/// # Laws
/// `t.into_fold(&env, &Rebuild) == t`. The fold that rebuilds every node
/// is the identity[^p1], and that is the zero point every rewrite is a
/// perturbation of.
///
/// Two caveats hold over codata. The law is denotational. Over [`Thunk`]
/// holes, `Rebuild` forces every child and wraps each value in a trivial
/// thunk, so the identity keeps the tree and loses its laziness. Over an
/// infinite codata tree, `Rebuild` never absorbs. A
/// `PairOwned(Rebuild, search)` therefore does not terminate where the
/// search alone does: a pair with the identity forfeits termination by
/// annihilation.
///
/// [^p1]: Proved in `agda/`: `Hylo.reflection`.
#[derive(Debug, Clone, Copy, Default)]
pub struct Rebuild;

impl<R: RecursiveOwned, Env: ?Sized> IntoFoldAlg<R, Env> for Rebuild {
    type Out = R;
    fn reduce(&self, _env: &Env, layer: R::LayerOwned<R>) -> R {
        R::embed(layer)
    }
}

/// Bottom-up algebra over owned layers: the transformation family.
///
/// Payloads arrive by value, so a rewrite, whose `Out` is the tree type
/// itself, reuses them with no clone. That is what closes the gap between
/// analyses and transformations for a consumer's rewrite passes.
pub trait IntoFoldAlg<R: RecursiveOwned + ?Sized, Env: ?Sized> {
    /// The synthesised result (for rewrites: the tree type itself).
    type Out;
    /// Reduce one owned layer of already-folded children.
    fn reduce(&self, env: &Env, layer: R::LayerOwned<Self::Out>) -> Self::Out;
    /// Absorbing element, as on [`FoldAlg::absorbing`], with the same
    /// annihilation law and the same theorems. Over codata, a `Break` on
    /// this path drops the remaining thunks unconsumed, and unforced.
    fn absorbing(&self, _out: &Self::Out) -> bool {
        false
    }

    /// Pair this algebra with a second one at the owned grade — build
    /// [`PairOwned`]. `self` consumes the payloads, and `g`, a borrowing
    /// [`FoldAlg`], reads them.
    fn pair_owned<G>(self, g: G) -> PairOwned<Self, G>
    where
        Self: Sized,
    {
        PairOwned(self, g)
    }
}

/// A node's children in a `Vec`: split each once, in order, both sides claiming what this
/// one did. The split may change a pair's key, so `G` must be in order, as for [`Holes`].
impl<T, G: crate::execution::Satisfies<InPositions>> Hole<T> for crate::collections::Vec<T, G> {
    type Mapped<U> = crate::collections::Vec<U, G>;
    fn unzip_with<P, A, B>(
        m: crate::collections::Vec<P, G>,
        split: &dyn Fn(P) -> (A, B),
    ) -> (crate::collections::Vec<A, G>, crate::collections::Vec<B, G>) {
        let (a, b): (alloc::vec::Vec<A>, alloc::vec::Vec<B>) =
            m.into_items().into_iter().map(split).unzip();
        (
            crate::collections::Vec::<P, G>::remapped(a),
            crate::collections::Vec::<P, G>::remapped(b),
        )
    }
}

/// A node's children in a `Vec`, each read once, in order, with a state and a stop. A call
/// counts its children, reads them in order and may stop at one. So `G` must give each
/// child once (`RepeatsMatter`), in an order (`ConsistentOrder`), and allow a stop. A map
/// keeps such a `G`, keys and all. The default `Vec<T>` is one:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::cata::Holes;
/// let kids = vec![1u32, 2, 3];
/// let mut seen = 0;
/// let doubled = kids.map_ref_with(&mut seen, &|n, x| { *n += 1; x * 2 });
/// assert_eq!((seen, doubled), (3, vec![2, 4, 6]));
/// ```
/// A `Vec` that may hold a retry is not one:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{cata::Holes, execution::Stutters};
/// let kids: Vec<u32, Stutters> = vec![2u32, 87].into_iter().collect();
/// // error: items of this stream may arrive more than once, and this consumer sees each arrival
/// let _ = Holes::map_ref(&kids, &|x| *x);
/// ```
/// nor a bag, whose first child depends on the arrival:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{cata::Holes, collections::HashSet, execution::*};
/// use ::machines::mtd::ops::ControlFlow;
/// let kids: Vec<u32, Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>> = HashSet::from([1u32, 2]).into_iter().collect();
/// // error: this stream has no order that is the same on every run, and this consumer needs one
/// let _ = Holes::try_map_ref(&kids, &|x| ControlFlow::<u32, u32>::Break(*x));
/// ```
/// nor a `Vec` of which only the whole is an answer:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{cata::HolesMove, execution::*, fold::sum};
/// use ::machines::mtd::ops::ControlFlow;
/// let ys: Vec<_, Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds, MustFinish>> = vec![3u32, 1].into_iter().through(sum::<u32>()).collect();
/// // error: only the whole of this stream is an answer, and this consumer reads part of it
/// let _ = HolesMove::try_map_move(ys, &|_| ControlFlow::<u32, u32>::Break(0));
/// ```
/// nor a `Vec` whose order is stated per key, since a map may change the keys:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{cata::HolesMove, execution::*};
/// type KeyedList = Provides<RepeatsMatter, Per<AnyOrder, ConsistentOrder>, AlwaysEnds, CanExitEarly>;
/// let xs: Vec<(u8, u32), KeyedList> = vec![(1u8, 10u32), (2, 20)].into_iter().collect();
/// // error: this stream has no order that is the same on every run, and this consumer needs one
/// let _ = HolesMove::map_move(xs, &|(_, v)| (0u8, v));
/// ```
impl<T, G: crate::execution::Satisfies<InPositions>> Holes<T> for crate::collections::Vec<T, G> {
    fn map_ref_until_with<S: ?Sized, B, U>(
        &self,
        s: &mut S,
        f: &dyn Fn(&mut S, &T) -> ControlFlow<B, U>,
    ) -> ControlFlow<B, crate::collections::Vec<U, G>> {
        let items = self.items();
        let out = alloc::vec::Vec::with_capacity(items.len());
        // A break drops the partial results.
        into_vec(items.iter().try_fold(out, |mut out, t| {
            out.push(f(s, t)?);
            ControlFlow::Continue(out)
        }))
    }
}

impl<T> Hole<T> for Option<T> {
    type Mapped<U> = Option<U>;
    fn unzip_with<P, A, B>(m: Option<P>, split: &dyn Fn(P) -> (A, B)) -> (Option<A>, Option<B>) {
        match m {
            None => (None, None),
            Some(p) => {
                let (a, b) = split(p);
                (Some(a), Some(b))
            }
        }
    }
}

impl<T> Holes<T> for Option<T> {
    fn map_ref_until_with<S: ?Sized, B, U>(
        &self,
        s: &mut S,
        f: &dyn Fn(&mut S, &T) -> ControlFlow<B, U>,
    ) -> ControlFlow<B, Option<U>> {
        match self.as_ref() {
            None => ControlFlow::Continue(None),
            Some(t) => match f(s, t) {
                ControlFlow::Continue(u) => ControlFlow::Continue(Some(u)),
                ControlFlow::Break(b) => ControlFlow::Break(b),
            },
        }
    }
}

/// Holds a child that a one-shot closure produces on demand.
///
/// The fold runs the closure, folds the child it gives, and drops that
/// child before the parent continues. A tree whose recursive positions are
/// `Thunk`s is a bundled (seed, coalgebra).
///
/// A force is affine: each thunk runs once, and the type system enforces
/// it, because a force happens only through a by-value move. Two passes
/// over the same codata must therefore fuse, and [`PairOwned`] is the
/// combinator that fuses them. Fusion is not an optimisation here. After
/// the first pass the tree no longer exists, so fusion is the only way to
/// run a second pass.
///
/// For call-by-need, where the value is memoised and the subtree is
/// retained, use a `LazyCell` or `LazyLock` hole instead.
///
/// # Laws
/// The generated `fold` over a `Thunk`-holed tree is a hylomorphism: an
/// unfold followed by a fold, with no finished tree in between. The
/// intermediate tree never exists in full, and peak liveness is one
/// root-to-leaf path.
///
/// # Design
/// This hole is consuming-only. `Thunk` implements [`HolesMove`] and not
/// [`Holes`]. `&self` cannot speak an affine effect, so borrowed forcing
/// produces emptied cells that type-check as reusable and panic on a
/// refold, at a runtime `take`. On the consuming path a force is by value:
/// a second fold is `E0382`, so the checker enforces the affine protocol,
/// and no panic does. A codata fold therefore goes through `into_fold`,
/// and two passes over the same codata fuse through [`PairOwned`].
///
/// # Hazard
/// A foreign type named `Thunk` folds as codata. The derive gives it the
/// consuming face alone, so a borrowed fold over it does not compile.
/// Rename the type, or use the via-form, where that bites. The cause is
/// inherent to the macro: a proc-macro cannot resolve a path, so the
/// derive matches the bare identifier `Thunk`.
pub struct Thunk<T>(core::cell::Cell<Option<alloc::boxed::Box<dyn FnOnce() -> T>>>);

impl<T> core::fmt::Debug for Thunk<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        // opaque by design: a peek forces the thunk, or reveals that it is gone
        f.write_str("Thunk(..)")
    }
}

impl<T> Thunk<T> {
    /// Wrap a one-shot producer.
    pub fn new(f: impl FnOnce() -> T + 'static) -> Self {
        Thunk(core::cell::Cell::new(Some(alloc::boxed::Box::new(f))))
    }
}

impl<T> Hole<T> for Thunk<T> {
    type Mapped<U> = U;
    fn unzip_with<P, A, B>(m: P, split: &dyn ::core::ops::Fn(P) -> (A, B)) -> (A, B) {
        split(m)
    }
}

// Absent: a `Send`-producer codata cell. Threading a codata tree across
// threads is the use that calls for it, and it is additive when
// one exists: `Cell<Option<Box<dyn FnOnce() -> T + Send>>>`,
// consuming-only like `Thunk`, `HolesWrap` at
// `T: Send + 'static`.

/// A memoisation slot with no producer stored in it. It folds as a child
/// that may be absent (`Mapped<U> = Option<U>`), because a cell with no
/// thunk in it cannot be forced.
impl<T> Hole<T> for core::cell::OnceCell<T> {
    type Mapped<U> = Option<U>;
    fn unzip_with<P, A, B>(m: Option<P>, split: &dyn Fn(P) -> (A, B)) -> (Option<A>, Option<B>) {
        match m {
            None => (None, None),
            Some(p) => {
                let (a, b) = split(p);
                (Some(a), Some(b))
            }
        }
    }
}

impl<T> Holes<T> for core::cell::OnceCell<T> {
    fn map_ref_until_with<S: ?Sized, B, U>(
        &self,
        s: &mut S,
        f: &dyn Fn(&mut S, &T) -> ControlFlow<B, U>,
    ) -> ControlFlow<B, Option<U>> {
        match self.get() {
            None => ControlFlow::Continue(None),
            Some(t) => match f(s, t) {
                ControlFlow::Continue(u) => ControlFlow::Continue(Some(u)),
                ControlFlow::Break(b) => ControlFlow::Break(b),
            },
        }
    }
}

/// Bottom-up algebra over a [`Recursive`]'s layers, with read-only access
/// to the environment.
///
/// # Laws
/// A read-only `&Env` is the context silence condition, and balance and
/// banana (`FoldEnv.bananaV`, `FoldEnv.bananaR`) hold under it. The
/// module's `# Laws` section states both. An algebra that must mutate the
/// environment belongs in a [`Recursor`] step instead, and it forfeits
/// [`Pair`] knowingly.
pub trait FoldAlg<R: Recursive + ?Sized, Env: ?Sized> {
    /// The synthesised result.
    type Out;
    /// Reduce one layer of already-folded children. Payloads arrive
    /// borrowed, and to keep one is the algebra's decision and the
    /// algebra's price. The method is lifetime-generic, so the erased
    /// `dyn FoldAlg` face survives.
    fn reduce<'a>(&self, env: &Env, layer: R::Layer<'a, Self::Out>) -> Self::Out
    where
        R: 'a;
    /// Is this value the carrier's absorbing element?
    ///
    /// An absorbing child bubbles to the fold's answer at once, and the
    /// remaining children are not folded. Over codata they are not even
    /// forced. An `Err`, a `None` or a lattice top all work, because
    /// fallibility is a property of the carrier, not a second trait.
    ///
    /// The word names the annihilator here. For a semiring carrier the
    /// canonical instance is `|x| *x == zero`, since zero annihilates
    /// `⊗`, and a feasibility algebra over such a carrier has exactly
    /// this shape. The sense is unrelated to
    /// [`crate::machines::MutatedBy`], which is a sink. A sink is read as
    /// the algebra action of the free–forgetful adjunction; that reading is
    /// argued, not proved.
    ///
    /// # Laws
    /// Annihilation: if `absorbing(x)`, then for any layer that holds `x`
    /// in a hole, the intended `reduce` equals `x`, so skipping it is
    /// sound[^p1].
    ///
    /// [^p1]: Proved in `agda/`: `Hylo.absorb-sound`, `Hylo.pair-short`.
    fn absorbing(&self, _out: &Self::Out) -> bool {
        false
    }

    /// Pair this algebra with a second one — build [`Pair`]: one
    /// traversal, both answers.
    fn pair<G>(self, g: G) -> Pair<Self, G>
    where
        Self: Sized,
    {
        Pair(self, g)
    }

    /// Weaken to any environment — build [`AtAny`] (defined when this
    /// algebra's `Env = ()`).
    fn at_any(self) -> AtAny<Self>
    where
        Self: Sized,
    {
        AtAny(self)
    }
}

/// A shared reference to an algebra is an algebra. Reuse one algebra
/// across folds and [`Pair`]s with no move and no clone: `(&a).pair(&b)`
/// composes borrowed. Every method already took `&self`, and only this
/// blanket impl was missing.
impl<R: Recursive + ?Sized, Env: ?Sized, A: FoldAlg<R, Env>> FoldAlg<R, Env> for &A {
    type Out = A::Out;
    fn reduce<'a>(&self, env: &Env, layer: R::Layer<'a, Self::Out>) -> Self::Out
    where
        R: 'a,
    {
        (*self).reduce(env, layer)
    }
    fn absorbing(&self, out: &Self::Out) -> bool {
        (*self).absorbing(out)
    }
}

/// The consuming mirror of the `&A` [`FoldAlg`] blanket.
impl<R: RecursiveOwned + ?Sized, Env: ?Sized, A: IntoFoldAlg<R, Env>> IntoFoldAlg<R, Env> for &A {
    type Out = A::Out;
    fn reduce(&self, env: &Env, layer: R::LayerOwned<Self::Out>) -> Self::Out {
        (*self).reduce(env, layer)
    }
    fn absorbing(&self, out: &Self::Out) -> bool {
        (*self).absorbing(out)
    }
}

/// Weakening: runs an environment-free algebra at any environment.
///
/// `Pair(env_using, AtAny(env_free))` is the common one-traversal shape.
///
/// # Laws
/// Affine weakening is free at the value level, since a drop of the
/// environment costs nothing. This adapter is the same fact at the trait
/// level. It is a newtype, because a blanket impl collides with the direct
/// impls under coherence.
#[must_use = "an algebra does nothing until a tree is folded with it"]
#[derive(Debug, Clone, Copy, Default)]
pub struct AtAny<F>(F);

/// Free-function form of [`AtAny`]: unbounded, and transparent to
/// inference, for the reason [`pair_owned`] states.
pub fn at_any<F>(f: F) -> AtAny<F> {
    AtAny(f)
}

impl<R, Env, F> FoldAlg<R, Env> for AtAny<F>
where
    R: Recursive + ?Sized,
    Env: ?Sized,
    F: FoldAlg<R, ()>,
{
    type Out = F::Out;
    fn reduce<'a>(&self, _env: &Env, layer: R::Layer<'a, Self::Out>) -> Self::Out
    where
        R: 'a,
    {
        self.0.reduce(&(), layer)
    }
    fn absorbing(&self, out: &Self::Out) -> bool {
        self.0.absorbing(out)
    }
}

/// The product of two algebras: runs both in one traversal.
///
/// # Laws
/// `fold(Pair(f, g)) = (fold(f), fold(g))`, because a [`FoldAlg`] cannot
/// change the environment (Agda: `FoldEnv.bananaV`, `FoldEnv.bananaR`,
/// and `FoldEnv.pair-not-banana` for why the restriction is required).
/// Both algebras see the same `&Env` and the same payloads, so the law
/// holds when nothing seen through them changes. An environment with
/// interior mutability, such as a `Cell` memo that one algebra writes,
/// breaks it.
///
/// # Design
/// The product exists at two grades in this crate, and each grade carries
/// the duplication price where it is real. [`crate::machines::Pair`], the
/// machine product, duplicates the token and pays
/// [`crate::base::Comonoid`]. This `Pair` is the fold grade. The layer is
/// lent by reference, so no duplication happens, and the price sits in
/// [`Recursive::unzip`]'s signature instead. Same product, two prices.
#[must_use = "an algebra does nothing until a tree is folded with it"]
#[derive(Debug, Clone, Copy, Default)]
pub struct Pair<F, G>(F, G);

/// Free-function form of [`Pair`]: unbounded. [`pair_owned`] states why
/// the free forms exist beside the methods: a tree-polymorphic algebra
/// keeps its inference, and the two arguments read symmetrically.
pub fn pair<F, G>(f: F, g: G) -> Pair<F, G> {
    Pair(f, g)
}

impl<R, Env, F, G> FoldAlg<R, Env> for Pair<F, G>
where
    R: Recursive + ?Sized,
    Env: ?Sized,
    F: FoldAlg<R, Env>,
    G: FoldAlg<R, Env>,
{
    type Out = (F::Out, G::Out);
    fn reduce<'a>(&self, env: &Env, layer: R::Layer<'a, (F::Out, G::Out)>) -> Self::Out
    where
        R: 'a,
    {
        let (lf, lg) = R::unzip(layer);
        (self.0.reduce(env, lf), self.1.reduce(env, lg))
    }
}

/// Reduces a layer for a zygomorphism ([`Zygo`]): each child carries a
/// helper algebra's answer beside this algebra's own.
pub trait ZygoAlg<R: Recursive + ?Sized, Env: ?Sized, A> {
    /// The synthesised result.
    type Out;
    /// Reduce one layer: each child is the helper's result and this algebra's.
    fn reduce<'a>(&self, env: &Env, layer: R::Layer<'a, (A, Self::Out)>) -> Self::Out
    where
        R: 'a;
    /// As [`FoldAlg::absorbing`]: a value that bubbles to the root (an error).
    fn absorbing(&self, _out: &Self::Out) -> bool {
        false
    }
}

/// A zygomorphism: a helper [`FoldAlg`] `H`, and a main algebra
/// ([`ZygoAlg`]) that sees the helper's answer beside its own at every
/// child.
///
/// [`Pair`] runs two algebras that each see their own answers only. A
/// zygomorphism is the one-sided case, where the main algebra reads the
/// helper's answers too. It is built from [`Recursive::unzip`] alone. The
/// carrier is `(h, (h, m))`: one copy of the helper's answer for the
/// helper, and one beside the main answer. The price is therefore
/// `H::Out: Clone`, paid once per node, and the answer is `.1 .1`.
///
/// # Examples
/// A printer writes an expression with only the parentheses it needs, so
/// it must know each child's precedence, which is the answer of another
/// fold. A regex compiler meets the same shape: at a repetition it asks
/// whether the child matches the empty string.
/// ```
/// #![no_implicit_prelude]
/// # #[cfg(feature = "derive")]
/// # fn main() {
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::cata::{FoldAlg, Zygo, ZygoAlg};
///
/// #[derive(::machines::Recursive)]
/// enum Expr {
///     Lit(i64),
///     Add(Box<Expr>, Box<Expr>),
///     Mul(Box<Expr>, Box<Expr>),
/// }
///
/// /// How tightly a node binds: the helper.
/// struct Precedence;
/// impl FoldAlg<Expr, ()> for Precedence {
///     type Out = u8;
///     fn reduce<'a>(&self, _: &(), l: ExprLayer<'a, u8>) -> u8
///     where
///         Expr: 'a,
///     {
///         match l {
///             ExprLayer::Lit(_) => 3,
///             ExprLayer::Mul(..) => 2,
///             ExprLayer::Add(..) => 1,
///         }
///     }
/// }
///
/// /// The text, with a child in parentheses where it binds looser than its parent.
/// struct Show;
/// impl ZygoAlg<Expr, (), u8> for Show {
///     type Out = String;
///     fn reduce<'a>(&self, _: &(), l: ExprLayer<'a, (u8, String)>) -> String
///     where
///         Expr: 'a,
///     {
///         let wrap = |(p, s): (u8, String), at: u8| if p < at { format!("({s})") } else { s };
///         match l {
///             ExprLayer::Lit(n) => n.to_string(),
///             ExprLayer::Add(a, b) => format!("{} + {}", wrap(a, 1), wrap(b, 1)),
///             ExprLayer::Mul(a, b) => format!("{} * {}", wrap(a, 2), wrap(b, 2)),
///         }
///     }
/// }
///
/// let lit = |n| Box::new(Expr::Lit(n));
/// let e = Expr::Add(Box::new(Expr::Mul(Box::new(Expr::Add(lit(1), lit(2))), lit(3))), lit(4));
/// let (_, (_, text)) = e.fold(&(), &Zygo(Precedence, Show));
/// assert_eq!(text, "(1 + 2) * 3 + 4");
/// # }
/// # #[cfg(not(feature = "derive"))]
/// # fn main() {}
/// ```
#[must_use = "an algebra does nothing until a tree is folded with it"]
#[derive(Debug, Clone, Copy, Default)]
pub struct Zygo<H, M>(pub H, pub M);
impl<R, Env, H, M> FoldAlg<R, Env> for Zygo<H, M>
where
    R: Recursive + ?Sized,
    Env: ?Sized,
    H: FoldAlg<R, Env>,
    H::Out: Clone,
    M: ZygoAlg<R, Env, H::Out>,
{
    type Out = (H::Out, (H::Out, M::Out));
    fn reduce<'a>(&self, env: &Env, layer: R::Layer<'a, Self::Out>) -> Self::Out
    where
        R: 'a,
    {
        let (helper_layer, main_layer) = R::unzip(layer);
        let a = self.0.reduce(env, helper_layer);
        let b = self.1.reduce(env, main_layer);
        (a.clone(), (a, b))
    }
    fn absorbing(&self, out: &Self::Out) -> bool {
        self.1.absorbing(&out.1 .1)
    }
}

// The tests are application code: the lints the library is exempt from apply to them.
#[cfg(test)]
#[warn(clippy::disallowed_methods, clippy::disallowed_types)]
mod tests {
    use super::*;
    // A crossing to std: these tests read what a run gives into std's `Vec`, whatever its
    // contract, to compare it with a literal.
    #[allow(clippy::disallowed_types)]
    type Vec<T> = alloc::vec::Vec<T>;
    use alloc::boxed::Box;

    // Single-sorted smoke tree; payload bound shows where Comonoid bites.
    enum Tree {
        Leaf(u32),
        Node(Box<Tree>, Box<Tree>),
    }
    enum TreeLayer<'a, T> {
        Leaf(&'a u32),
        Node(T, T),
    }
    impl Recursive for Tree {
        type Layer<'a, T> = TreeLayer<'a, T>;
        fn unzip<'a, A, B>(l: TreeLayer<'a, (A, B)>) -> (TreeLayer<'a, A>, TreeLayer<'a, B>)
        where
            Self: 'a,
        {
            match l {
                // payload is a shared reference: duplication is free
                TreeLayer::Leaf(p) => (TreeLayer::Leaf(p), TreeLayer::Leaf(p)),
                TreeLayer::Node((a1, a2), (b1, b2)) => {
                    (TreeLayer::Node(a1, b1), TreeLayer::Node(a2, b2))
                }
            }
        }
    }

    // per-IR bracketed driver over a FoldAlg (env: max-depth budget check)
    fn fold<Env: ?Sized, A: FoldAlg<Tree, Env> + ?Sized>(a: &A, env: &Env, t: &Tree) -> A::Out {
        match t {
            Tree::Leaf(p) => a.reduce(env, TreeLayer::Leaf(p)),
            Tree::Node(l, r) => {
                let l = fold(a, env, l);
                let r = fold(a, env, r);
                a.reduce(env, TreeLayer::Node(l, r))
            }
        }
    }

    struct Sum;
    impl FoldAlg<Tree, ()> for Sum {
        type Out = u32;
        fn reduce<'a>(&self, _: &(), l: TreeLayer<'a, u32>) -> u32
        where
            Tree: 'a,
        {
            match l {
                TreeLayer::Leaf(p) => *p,
                TreeLayer::Node(a, b) => a + b,
            }
        }
    }
    struct Depth;
    impl FoldAlg<Tree, ()> for Depth {
        type Out = u32;
        fn reduce<'a>(&self, _: &(), l: TreeLayer<'a, u32>) -> u32
        where
            Tree: 'a,
        {
            match l {
                TreeLayer::Leaf(_) => 0,
                TreeLayer::Node(a, b) => 1 + a.max(b),
            }
        }
    }

    // env-carrying single-sorted recursor: depth-indexed leaf weighting
    struct Weighted;
    impl Recursor<Tree, u32> for Weighted {
        type Out = u32;
        fn step(&self, env: &mut u32, n: &Tree, rec: &dyn Fn(&mut u32, &Tree) -> u32) -> u32 {
            match n {
                Tree::Leaf(p) => *p + *env,
                Tree::Node(a, b) => {
                    *env += 1; // descend
                    let s = rec(env, a) + rec(env, b);
                    *env -= 1; // ascend
                    s
                }
            }
        }
    }

    // ---- the scoped fold as a machine (`agda/Machine.agda`) ----
    // State: depth, a stack of pending results, the number of open brackets. Tokens:
    // Open (descend, before the children), Leaf(payload), Close (ascend and reduce).
    // After each token it gives Some(fold) iff the tokens so far are one complete tree.
    #[derive(Clone, Copy)]
    enum Tok {
        Open,
        Leaf(u32),
        Close,
    }
    // A token is plain data: a copy shows what the original shows.
    impl crate::base::Wysiwyg for Tok {}
    /// The state: what is pending, and how deep the stream is.
    struct Scope {
        depth: u32,
        stack: Vec<u32>,
        open: usize,
        wedged: bool, // an ill-formed stream was seen
    }
    impl Scope {
        fn readout(&self) -> Option<u32> {
            (!self.wedged && self.open == 0 && self.stack.len() == 1).then(|| self.stack[0])
        }
        fn update(&mut self, t: Tok) {
            match t {
                _ if self.wedged => {}
                Tok::Open => {
                    self.depth += 1;
                    self.open += 1;
                }
                Tok::Leaf(p) => self.stack.push(p + self.depth),
                Tok::Close => match (self.stack.pop(), self.stack.pop()) {
                    (Some(b), Some(a)) => {
                        self.depth -= 1;
                        self.open -= 1;
                        self.stack.push(a + b);
                    }
                    _ => self.wedged = true,
                },
            }
        }
    }
    struct FoldMachine;
    impl crate::machines::Machine<Tok> for FoldMachine {
        type State = Scope;
        type Yields = Option<u32>;
        type InputContract = crate::execution::Strict;
        type YieldContract = crate::machines::Keeps;
        fn first_step(&self, t: Tok) -> (Scope, core::ops::ControlFlow<(), Option<u32>>) {
            let mut s = Scope {
                depth: 0,
                stack: Vec::new(),
                open: 0,
                wedged: false,
            };
            let y = self.next_step(&mut s, t);
            (s, y)
        }
        fn next_step(&self, s: &mut Scope, t: Tok) -> core::ops::ControlFlow<(), Option<u32>> {
            s.update(t);
            core::ops::ControlFlow::Continue(s.readout())
        }
        fn end(&self, _: Scope) {}
    }
    fn tokens(t: &Tree) -> crate::collections::Vec<Tok> {
        match t {
            Tree::Leaf(p) => crate::vec![Tok::Leaf(*p)],
            Tree::Node(a, b) => crate::collections::Seq::from(&[
                crate::vec![Tok::Open],
                tokens(a),
                tokens(b),
                crate::vec![Tok::Close],
            ])
            .concat(),
        }
    }
    fn in_order(
        toks: crate::collections::Vec<Tok>,
    ) -> impl crate::iter::Iterator<
        Item = Tok,
        Contract = crate::execution::Provides<
            crate::execution::RepeatsMatter,
            crate::execution::ConsistentOrder,
            crate::execution::AlwaysEnds,
            crate::execution::CanExitEarly,
        >,
    > {
        crate::iter::IntoIterator::into_iter(toks)
    }

    #[test]
    fn machine_agrees_with_recursive_fold() {
        use crate::iter::Iterator;
        use crate::machines::Machine;
        let t = Tree::Node(
            Box::new(Tree::Leaf(1)),
            Box::new(Tree::Node(Box::new(Tree::Leaf(2)), Box::new(Tree::Leaf(3)))),
        );
        let readouts = crate::fold::FoldFrom(Vec::<Option<u32>>::new())
            .fold(in_order(tokens(&t)).through(FoldMachine));
        let (last, before) = readouts.split_last().expect("some tokens");
        assert_eq!(
            before,
            alloc::vec![None; before.len()],
            "no readout mid-tree"
        );
        assert_eq!(*last, Some(run(&Weighted, &mut 0, &t)));
    }

    #[test]
    fn machine_is_stack_safe_where_recursion_is_not() {
        use crate::iter::Iterator;
        use crate::machines::Machine;
        // A left spine 50_000 deep, generated as tokens: the recursive `run` needs
        // 50k frames; the machine's stack is a Vec.
        const N: u32 = 50_000;
        let closes = crate::vec![crate::vec![Tok::Leaf(1), Tok::Close]; N as usize].concat();
        let toks = crate::collections::Seq::from(&[
            crate::vec![Tok::Open; N as usize],
            crate::vec![Tok::Leaf(1)],
            closes,
        ])
        .concat();
        let last = crate::fold::Reduce::<crate::fold::Last<Option<u32>>>::new()
            .fold_wrapped(in_order(toks).through(FoldMachine));
        assert_eq!(
            last,
            Some(crate::fold::Last(Some((1 + N) + N + N * (N + 1) / 2)))
        );
    }

    // Two-sorted recursor: public surface with no other in-crate
    // exercise. A minimal mutually-recursive pair
    // (statements/expressions) exercises the cross-sort continuation
    // threading and the dyn face.
    enum Stmt {
        // The algebra counts a `Say` and does not read its number.
        Say(#[allow(dead_code)] u32),
        If(Box<Ex>, Box<Stmt>),
    }
    enum Ex {
        // The test builds no `Lit`: the algebra's arm for it stays, to cover every variant.
        #[allow(dead_code)]
        Lit(u32),
        Block(Box<Stmt>),
    }
    struct CountBoth;
    impl Recursor2<Stmt, Ex, u32> for CountBoth {
        type Out1 = u32;
        type Out2 = u32;
        fn step1(
            &self,
            env: &mut u32,
            n: &Stmt,
            rec1: &dyn Fn(&mut u32, &Stmt) -> u32,
            rec2: &dyn Fn(&mut u32, &Ex) -> u32,
        ) -> u32 {
            *env += 1;
            match n {
                Stmt::Say(_) => 1,
                Stmt::If(c, b) => 1 + rec2(env, c) + rec1(env, b),
            }
        }
        fn step2(
            &self,
            env: &mut u32,
            n: &Ex,
            rec1: &dyn Fn(&mut u32, &Stmt) -> u32,
            _rec2: &dyn Fn(&mut u32, &Ex) -> u32,
        ) -> u32 {
            *env += 1;
            match n {
                Ex::Lit(_) => 1,
                Ex::Block(s) => 1 + rec1(env, s),
            }
        }
    }

    #[test]
    fn recursor2_crosses_sorts_and_threads_env() {
        // if (block { say 1 }) { say 2 }
        let s = Stmt::If(
            Box::new(Ex::Block(Box::new(Stmt::Say(1)))),
            Box::new(Stmt::Say(2)),
        );
        let mut visits = 0u32;
        assert_eq!(run1(&CountBoth, &mut visits, &s), 4);
        assert_eq!(visits, 4, "env threaded across the sort boundary");
        let b: alloc::boxed::Box<dyn Recursor2<Stmt, Ex, u32, Out1 = u32, Out2 = u32>> =
            alloc::boxed::Box::new(CountBoth);
        let mut v2 = 0u32;
        assert_eq!(run1(b.as_ref(), &mut v2, &s), 4);
    }

    #[test]
    fn banana_split_one_traversal() {
        let t = Tree::Node(
            Box::new(Tree::Leaf(1)),
            Box::new(Tree::Node(Box::new(Tree::Leaf(2)), Box::new(Tree::Leaf(3)))),
        );
        assert_eq!(fold(&Pair(Sum, Depth), &(), &t), (6, 2));
        // weakening: the same env-free algebras at a non-unit Env
        assert_eq!(fold(&Pair(AtAny(Sum), AtAny(Depth)), &7u32, &t), (6, 2));
        // dyn face on the FoldAlg side
        let b: Box<dyn FoldAlg<Tree, (), Out = u32>> = Box::new(Sum);
        assert_eq!(fold(b.as_ref(), &(), &t), 6);
    }

    #[test]
    fn recursor_threads_and_restores_env() {
        let t = Tree::Node(
            Box::new(Tree::Leaf(1)),
            Box::new(Tree::Node(Box::new(Tree::Leaf(2)), Box::new(Tree::Leaf(3)))),
        );
        let mut depth = 0u32;
        assert_eq!(run(&Weighted, &mut depth, &t), 11);
        assert_eq!(depth, 0, "ascend restored the environment");
        // dyn face on the Recursor side
        let b: Box<dyn Recursor<Tree, u32, Out = u32>> = Box::new(Weighted);
        let mut d2 = 0u32;
        assert_eq!(run(b.as_ref(), &mut d2, &t), 11);
    }
}
