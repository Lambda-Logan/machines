//! The documented numbers, re-earned on every `cargo test`.
//!
//! A number stated in the documentation and never measured again becomes
//! false, and nothing reports it. State each documented number here, as an
//! assertion. `cargo test` then re-earns every one of them, and a number
//! that stops holding fails the suite.

// Written against machines with std's prelude: its `Vec`s are std's, filled from streams
// with contracts, where the contract ends (a crossing to std).
#![allow(clippy::disallowed_types)]
use machines::cata::{pair_owned, FoldAlg, IntoFoldAlg, Rebuild, Thunk};
use machines_derive::Recursive;
use counters::{Relaxed, FORCED, LIVE, PEAK};

/// What the witnesses count, from `Drop` and from inside thunks, where no machine's state
/// reaches: a static counter is the only observer there, so the lints' refusal of
/// interior mutability is lifted for these.
#[allow(clippy::disallowed_types)]
mod counters {
    pub use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    pub static LIVE: AtomicUsize = AtomicUsize::new(0);
    pub static PEAK: AtomicUsize = AtomicUsize::new(0);
    pub static FORCED: AtomicUsize = AtomicUsize::new(0);
}

pub struct Live;
impl Drop for Live {
    fn drop(&mut self) {
        LIVE.fetch_sub(1, Relaxed);
    }
}
fn live() -> Live {
    let l = LIVE.fetch_add(1, Relaxed) + 1;
    PEAK.fetch_max(l, Relaxed);
    Live
}

#[derive(Recursive)]
enum Expr {
    Lit(Live, i64),
    Add(Live, Thunk<Expr>, Thunk<Expr>),
}
fn range(lo: i64, hi: i64) -> Expr {
    FORCED.fetch_add(1, Relaxed);
    if lo == hi {
        Expr::Lit(live(), lo)
    } else {
        let mid = lo + (hi - lo) / 2;
        Expr::Add(
            live(),
            Thunk::new(move || range(lo, mid)),
            Thunk::new(move || range(mid + 1, hi)),
        )
    }
}
struct Sum;
impl IntoFoldAlg<Expr, ()> for Sum {
    type Out = i64;
    fn reduce(&self, _: &(), layer: ExprLayerOwned<i64>) -> i64 {
        match layer {
            ExprLayerOwned::Lit(_, n) => n,
            ExprLayerOwned::Add(_, a, b) => a + b,
        }
    }
}
struct Find(i64);
impl FoldAlg<Expr, ()> for Find {
    type Out = Option<i64>;
    fn reduce<'a>(&self, _: &(), layer: ExprLayer<'a, Self::Out>) -> Self::Out
    where
        Expr: 'a,
    {
        match layer {
            ExprLayer::Lit(_, n) if *n == self.0 => Some(*n),
            ExprLayer::Lit(_, _) => None,
            ExprLayer::Add(_, a, b) => a.or(b),
        }
    }
    fn absorbing(&self, o: &Self::Out) -> bool {
        o.is_some()
    }
}
struct FindOwned(i64);
impl IntoFoldAlg<Expr, ()> for FindOwned {
    type Out = Option<i64>;
    fn reduce(&self, _: &(), layer: ExprLayerOwned<Self::Out>) -> Self::Out {
        match layer {
            ExprLayerOwned::Lit(_, n) if n == self.0 => Some(n),
            ExprLayerOwned::Lit(_, _) => None,
            ExprLayerOwned::Add(_, a, b) => a.or(b),
        }
    }
    fn absorbing(&self, o: &Self::Out) -> bool {
        o.is_some()
    }
}

// single #[test]: the counters are process-global, so sequence the claims
#[test]
fn documented_numbers_still_hold() {
    // The claim about deforestation: over a tree of 2^14 leaves that never
    // exists, the live nodes at any moment stay within one path.
    const N: i64 = 1 << 14;
    let sum = range(1, N).into_fold(&(), &Sum);
    assert_eq!(sum, N * (N + 1) / 2);
    let peak = PEAK.load(Relaxed);
    assert!(peak <= 2 * 14 + 3, "peak {peak} exceeded path bound");
    assert_eq!(LIVE.load(Relaxed), 0);

    // The claim about a fallible fold: the search absorbs near the left
    // edge, so it forces one path and no more.
    FORCED.store(0, Relaxed);
    let found = range(1, N).into_fold(&(), &FindOwned(1));
    assert_eq!(found, Some(1));
    let forced = FORCED.load(Relaxed);
    assert!(forced as i64 <= 2 * 14 + 2, "absorbed fold forced {forced}");

    // The claim about `Rebuild` over codata: the identity rewrite gives up
    // the stop at the absorbing answer. A search paired with `Rebuild`
    // forces every node that the search alone skips.
    fn spine(k: i64, cap: i64) -> Expr {
        FORCED.fetch_add(1, Relaxed);
        if k == cap {
            Expr::Lit(live(), -1)
        } else {
            Expr::Add(
                live(),
                Thunk::new(move || Expr::Lit(live(), k)),
                Thunk::new(move || spine(k + 1, cap)),
            )
        }
    }
    FORCED.store(0, Relaxed);
    assert_eq!(spine(0, 500).into_fold(&(), &FindOwned(3)), Some(3));
    let alone = FORCED.load(Relaxed);
    FORCED.store(0, Relaxed);
    let (_copy, f) = spine(0, 500).into_fold(&(), &pair_owned(Rebuild, Find(3)));
    assert_eq!(f, Some(3));
    let paired = FORCED.load(Relaxed);
    assert!(alone < 10, "lone search forced {alone}");
    assert!(paired >= 500, "paired-with-identity forced {paired} (all)");
}

// ===== #[recursive(scope)]: the AbsorbEnv theorems, live =====
mod scoped {
    use machines::cata::{FoldAlg, ScopedEnv};
    use machines_derive::Recursive;

    /// de Bruijn depth with saved-snapshot frames — the exact model of
    /// AbsorbEnv.agda (enter = suc, exit = restore saved).
    pub struct Depth(pub u32);
    impl ScopedEnv for Depth {
        type Frame = u32;
        fn enter(&mut self) -> u32 {
            let saved = self.0;
            self.0 += 1;
            saved
        }
        fn exit(&mut self, saved: u32) {
            self.0 = saved;
        }
    }

    #[derive(Recursive)]
    pub enum E {
        Var,
        Add(Box<E>, Box<E>),
        Lam(#[recursive(scope)] Box<E>),
    }

    /// Each leaf reads the depth it sits at from `&Env`, and the driver owns
    /// the scope motion.
    pub struct DepthAtVar;
    impl FoldAlg<E, Depth> for DepthAtVar {
        type Out = u32;
        fn reduce<'a>(&self, env: &Depth, layer: ELayer<u32>) -> u32
        where
            E: 'a,
        {
            match layer {
                ELayer::Var => env.0,
                ELayer::Add(a, b) => a.max(b),
                ELayer::Lam(b) => b,
            }
        }
    }

    /// An absorbing algebra: the `Break` leaves from under two binders.
    pub struct FindDeep;
    impl FoldAlg<E, Depth> for FindDeep {
        type Out = Option<u32>;
        fn reduce<'a>(&self, env: &Depth, layer: ELayer<Option<u32>>) -> Option<u32>
        where
            E: 'a,
        {
            match layer {
                ELayer::Var if env.0 >= 2 => Some(env.0),
                ELayer::Var => None,
                ELayer::Add(a, b) => a.or(b),
                ELayer::Lam(b) => b,
            }
        }
        fn absorbing(&self, o: &Self::Out) -> bool {
            o.is_some()
        }
    }

    /// An algebra that panics under two binders, so the unwind starts there.
    pub struct PanicAtDepth;
    impl FoldAlg<E, Depth> for PanicAtDepth {
        type Out = u32;
        fn reduce<'a>(&self, env: &Depth, layer: ELayer<u32>) -> u32
        where
            E: 'a,
        {
            match layer {
                ELayer::Var if env.0 >= 2 => panic!("the algebra panics at depth 2"),
                ELayer::Var => env.0,
                ELayer::Add(a, b) => a.max(b),
                ELayer::Lam(b) => b,
            }
        }
    }

    fn lam(e: E) -> E {
        E::Lam(Box::new(e))
    }

    #[test]
    fn scope_depth_break_and_panic_all_balanced() {
        // λ. λ. (var + var)  — leaves sit under two binders
        let t = lam(lam(E::Add(Box::new(E::Var), Box::new(E::Var))));

        // The claim about correctness: the driver owns the scope motion, and
        // the term drives it.
        let mut env = Depth(0);
        assert_eq!(t.fold_in(&mut env, &DepthAtVar), 2);
        assert_eq!(env.0, 0, "balanced on the normal path");

        // The claim `balG`: a `Break` from under two binders restores both.
        let mut env = Depth(0);
        assert_eq!(t.fold_in(&mut env, &FindDeep), Some(2));
        assert_eq!(env.0, 0, "balanced on the absorption path (balG)");

        // The claim about the `Drop` guard: an unwind restores both frames.
        let mut env = Depth(0);
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            t.fold_in(&mut env, &PanicAtDepth)
        }));
        assert!(r.is_err());
        assert_eq!(env.0, 0, "balanced even through a panic");
    }
}

// ===== derive robustness: named fields, generics, via-form =====
mod robust {
    use machines::cata::{FoldAlg, IntoFoldAlg};
    use machines::collections::Vec;
    use machines::fold::sum;
    use machines::machines::Machine;
    use machines::vec;
    use machines_derive::Recursive;

    // named-field variants: patterns and layers in struct-variant syntax
    #[derive(Recursive)]
    enum Named {
        Leaf {
            tag: String,
        },
        Node {
            label: u32,
            left: Box<Named>,
            right: Box<Named>,
        },
    }
    struct Show;
    impl FoldAlg<Named, ()> for Show {
        type Out = String;
        fn reduce<'a>(&self, _: &(), layer: NamedLayer<'a, String>) -> String
        where
            Named: 'a,
        {
            match layer {
                NamedLayer::Leaf { tag } => tag.clone(),
                NamedLayer::Node { label, left, right } => {
                    format!("{label}({left},{right})")
                }
            }
        }
    }
    struct ShowOwned;
    impl IntoFoldAlg<Named, ()> for ShowOwned {
        type Out = String;
        fn reduce(&self, _: &(), layer: NamedLayerOwned<String>) -> String {
            match layer {
                NamedLayerOwned::Leaf { tag } => tag, // the payload moves
                NamedLayerOwned::Node { label, left, right } => {
                    format!("{label}({left},{right})")
                }
            }
        }
    }

    // generic enum: type param propagates through layers and impls
    #[derive(Recursive)]
    enum GTree<P: Clone> {
        Tip(P),
        Fork(Box<GTree<P>>, Box<GTree<P>>),
    }
    struct CountG;
    impl<P: Clone> FoldAlg<GTree<P>, ()> for CountG {
        type Out = usize;
        fn reduce<'a>(&self, _: &(), layer: GTreeLayer<'a, P, usize>) -> usize
        where
            GTree<P>: 'a,
        {
            match layer {
                GTreeLayer::Tip(_) => 1,
                GTreeLayer::Fork(a, b) => a + b,
            }
        }
    }

    // The via-form: an alias nested under a container, fixed by the claimed type.
    type BR = Box<Deep>;
    #[derive(Recursive)]
    enum Deep {
        End,
        Many(#[recursive(hole = "Vec<Box<Deep>>")] Vec<BR>),
    }
    struct CountD;
    impl FoldAlg<Deep, ()> for CountD {
        type Out = usize;
        fn reduce<'a>(&self, _: &(), layer: DeepLayer<usize>) -> usize
        where
            Deep: 'a,
        {
            match layer {
                DeepLayer::End => 1,
                DeepLayer::Many(xs) => {
                    1 + sum()
                        // the children, in order: the hole is the crate's `Vec`
                        .fold(xs)
                        .0
                }
            }
        }
    }

    #[test]
    fn named_generic_and_via_all_fold() {
        let t = Named::Node {
            label: 7,
            left: Box::new(Named::Leaf { tag: "a".into() }),
            right: Box::new(Named::Leaf { tag: "b".into() }),
        };
        assert_eq!(t.fold(&(), &Show), "7(a,b)");
        assert_eq!(t.into_fold(&(), &ShowOwned), "7(a,b)");

        let g = GTree::Fork(
            Box::new(GTree::Tip("x")),
            Box::new(GTree::Fork(
                Box::new(GTree::Tip("y")),
                Box::new(GTree::Tip("z")),
            )),
        );
        assert_eq!(g.fold(&(), &CountG), 3);

        let d = Deep::Many(vec![
            Box::new(Deep::End),
            Box::new(Deep::Many(vec![Box::new(Deep::End)])),
        ]);
        assert_eq!(d.fold(&(), &CountD), 4, "alias under Vec: every node seen");
    }
}

// ===== try_fold2: the non-scoped family drivers, first coverage =====
mod family_plain {
    use machines::vec;

    use machines::fold::sum;
    use machines::iter::{IntoIterator, Iterator};
    use machines::machines::{Compose, Machine};
    use machines_derive::recursive_family;

    #[recursive_family]
    mod ast {
        use machines::collections::Vec;
        pub enum Expr {
            Num(i64),
            Sum(Box<Expr>, Box<Expr>),
            First(Box<Stmt>),
        }
        pub enum Stmt {
            Skip,
            Eval(Box<Expr>),
            Seq(Vec<Stmt>),
        }
    }
    use ast::*;

    /// Evaluate the tree. A poisoned value absorbs at the `Expr` sort.
    struct Eval;
    impl ExprStmtFold<()> for Eval {
        type Out1 = Option<i64>;
        type Out2 = Option<i64>;
        fn reduce_expr<'a>(&self, _: &(), layer: ExprLayer<Self::Out1, Self::Out2>) -> Self::Out1 {
            match layer {
                ExprLayer::Num(n) => Some(*n),
                ExprLayer::Sum(a, b) => a?.checked_add(b?), // overflow: Expr-born None
                ExprLayer::First(s) => s,
            }
        }
        fn reduce_stmt<'a>(&self, _: &(), layer: StmtLayer<Self::Out1, Self::Out2>) -> Self::Out2 {
            match layer {
                StmtLayer::Skip => Some(0),
                StmtLayer::Eval(e) => e,
                // The sum of the statement values. It absorbs where any
                // child absorbs, as the law requires. A `last()` version
                // came first: it drops an absorbed child that is not the
                // last one, it breaks absorption, and `fold2` and
                // `try_fold2` then disagree. That is the law's necessity.
                StmtLayer::Seq(xs) => {
                    if xs.is_empty() {
                        return None; // empty: Stmt-born poison
                    }
                    let total = sum()
                        .until_err()
                        .fold(xs.into_iter().map(|x: Option<i64>| x.ok_or(())));
                    total.ok().map(|s| s.0)
                }
            }
        }
    }
    impl ExprStmtAbsorb<()> for Eval {
        fn absorbing1(&self, o: &Self::Out1) -> bool {
            o.is_none()
        }
        fn absorbing2(&self, o: &Self::Out2) -> bool {
            o.is_none()
        }
        // The two `Out` types are the same, so each promote is the identity.
        // The cross-sort laws then reduce to `TwoAbsorb`'s simplest case, and
        // the permission does not read the environment, which is what
        // `ScopedAbsorb` requires.
        fn promote_2_to_1(&self, o: Self::Out2) -> Self::Out1 {
            o
        }
        fn promote_1_to_2(&self, o: Self::Out1) -> Self::Out2 {
            o
        }
    }

    /// Stmt-born poison: the empty Seq
    fn stmt_poison() -> Expr {
        Expr::First(Box::new(Stmt::Seq(vec![])))
    }
    /// Expr-born poison: overflow
    fn expr_poison() -> Expr {
        Expr::Sum(Box::new(Expr::Num(i64::MAX)), Box::new(Expr::Num(1)))
    }

    #[test]
    fn try_fold2_agrees_at_both_entries_and_on_both_crossings() {
        // The two drivers agree where nothing absorbs (T-X's continue branch).
        let e = Expr::Sum(Box::new(Expr::Num(2)), Box::new(Expr::Num(3)));
        assert_eq!(e.fold2(&(), &Eval), Some(5));
        assert_eq!(e.try_fold2(&(), &Eval), Some(5));

        // An answer born at `Stmt` leaves at an `Expr` entry, so `promote_2_to_1` runs.
        let cross = Expr::Sum(
            Box::new(Expr::Num(1)),
            Box::new(Expr::First(Box::new(Stmt::Seq(vec![
                Stmt::Skip,
                Stmt::Eval(Box::new(stmt_poison())),
            ])))),
        );
        assert_eq!(cross.try_fold2(&(), &Eval), None);

        // An answer born at `Expr` leaves at a `Stmt` entry, so `promote_1_to_2` runs.
        let s = Stmt::Seq(vec![Stmt::Eval(Box::new(expr_poison())), Stmt::Skip]);
        assert_eq!(s.try_fold2(&(), &Eval), None);
        // and agreement with the plain driver on the same tree (T-X live)
        assert_eq!(s.fold2(&(), &Eval), s.try_fold2(&(), &Eval));
    }
}

// ===== zero-coverage sweep: shipped paths never executed =====
mod coverage_sweep {
    use machines::cata::{IntoFoldAlg, ScopedEnv, ScopedEnvWith, Thunk};
    use machines::collections::Vec;
    use machines::fold::sum;
    use machines::iter::{IntoIterator, Iterator};
    use machines::machines::Machine;
    use machines::vec;
    use machines_derive::{recursive_family, Recursive};

    // (1) codata under the consuming derive.
    #[derive(Recursive)]
    enum Lazy {
        Now(i64),
        Later(Thunk<Box<Lazy>>),
        Both(Box<Lazy>, Thunk<Box<Lazy>>),
    }
    struct Force;
    impl IntoFoldAlg<Lazy, ()> for Force {
        type Out = i64;
        fn reduce(&self, _: &(), layer: LazyLayerOwned<i64>) -> i64 {
            match layer {
                LazyLayerOwned::Now(n) => n,
                LazyLayerOwned::Later(x) => x,
                LazyLayerOwned::Both(a, b) => a + b,
            }
        }
    }

    // (2) A generic enum with a consuming fold. `RecursiveOwned<GTree<P>>`
    // compiled in the robustness witness, and no test called it, so the
    // `owned_where` `'static` path runs here. (3) The via-form with a
    // consuming fold had the same gap.
    #[derive(Recursive)]
    enum GT<P: Clone> {
        Tip(P),
        Fork(Box<GT<P>>, Box<GT<P>>),
    }
    struct JoinG;
    // The `'static` bound is the limit of the consuming driver's bounded
    // HRTB, and it reaches the consumer as the `RecursiveOwned` impl states.
    impl<P: Clone + Into<String> + 'static> IntoFoldAlg<GT<P>, ()> for JoinG {
        type Out = String;
        fn reduce(&self, _: &(), layer: GTLayerOwned<P, String>) -> String {
            match layer {
                GTLayerOwned::Tip(p) => p.into(),
                GTLayerOwned::Fork(a, b) => format!("({a}{b})"),
            }
        }
    }
    type BD = Box<Deep2>;
    #[derive(Recursive)]
    enum Deep2 {
        End,
        Many(#[recursive(hole = "Vec<Box<Deep2>>")] Vec<BD>),
    }
    struct CountD2;
    impl IntoFoldAlg<Deep2, ()> for CountD2 {
        type Out = usize;
        fn reduce(&self, _: &(), layer: Deep2LayerOwned<usize>) -> usize {
            match layer {
                Deep2LayerOwned::End => 1,
                Deep2LayerOwned::Many(xs) => {
                    1 + sum()
                        // the children, in order: the hole is the crate's `Vec`
                        .fold(xs)
                        .0
                }
            }
        }
    }

    // (4) A scoped try at the second sort's entry, and (5) a `scope_prev`
    // whose previous field is wrapped in a `Vec`. That is the mapped-chain
    // `ScopedEnvWith` bound, which no earlier test generated.
    #[recursive_family]
    mod q {
        use machines::collections::Vec;
        pub enum Cond {
            #[allow(dead_code)]
            T,
            Ref(usize),
        }
        pub enum Blk {
            Leaf(i64),
            // Vec-wrapped prev feeds the scoped hole's frame
            Group(Vec<Blk>, #[recursive(scope_prev)] Box<Cond>),
        }
    }
    use q::*;

    struct Depths {
        // frame: group sizes visible. A stack read by position (`last`), written by hand:
        // std's `Vec`, a crossing inside the test.
        stack: std::vec::Vec<usize>,
    }
    impl ScopedEnv for Depths {
        type Frame = usize;
        fn enter(&mut self) -> usize {
            self.stack.len()
        }
        fn exit(&mut self, saved: usize) {
            self.stack.truncate(saved);
        }
    }
    impl ScopedEnvWith<Vec<Option<i64>>> for Depths {
        fn enter_with(&mut self, kids: &Vec<Option<i64>>) -> usize {
            let saved = self.stack.len();
            self.stack.push(kids.len());
            saved
        }
    }
    struct Check;
    impl CondBlkFold<Depths> for Check {
        type Out1 = Option<i64>; // None = ill-formed condition
        type Out2 = Option<i64>;
        fn reduce_cond<'a>(
            &self,
            env: &Depths,
            layer: CondLayer, // hole-less sort: params pruned (E0392 fix)
        ) -> Self::Out1 {
            match layer {
                CondLayer::T => Some(1),
                CondLayer::Ref(i) => {
                    // It resolves against the sibling group's size, which is
                    // the content of the `Vec`-wrapped previous frame.
                    let n = *env.stack.last()?;
                    if *i < n {
                        Some(*i as i64)
                    } else {
                        None
                    }
                }
            }
        }
        fn reduce_blk<'a>(
            &self,
            _: &Depths,
            layer: BlkLayer<Self::Out1, Self::Out2>,
        ) -> Self::Out2 {
            match layer {
                BlkLayer::Leaf(n) => Some(*n),
                BlkLayer::Group(kids, cond) => {
                    Some(sum().fold(kids.into_iter().only_some()).0 + cond?)
                }
            }
        }
    }
    impl CondBlkAbsorb<Depths> for Check {
        fn absorbing1(&self, o: &Self::Out1) -> bool {
            o.is_none()
        }
        fn promote_2_to_1(&self, o: Self::Out2) -> Self::Out1 {
            o
        }
        fn promote_1_to_2(&self, o: Self::Out1) -> Self::Out2 {
            o
        }
    }

    #[test]
    fn sweep() {
        // (1) Thunk forces lazily under consuming fold
        let l = Lazy::Both(
            Box::new(Lazy::Now(2)),
            Thunk::new(|| Box::new(Lazy::Later(Thunk::new(|| Box::new(Lazy::Now(40)))))),
        );
        assert_eq!(l.into_fold(&(), &Force), 42);

        // (2) generic consuming: the 'static owned path runs
        let g: GT<&'static str> = GT::Fork(Box::new(GT::Tip("a")), Box::new(GT::Tip("b")));
        assert_eq!(g.into_fold(&(), &JoinG), "(ab)");

        // (3) via-form consuming
        let d = Deep2::Many(vec![Box::new(Deep2::End), Box::new(Deep2::End)]);
        assert_eq!(d.into_fold(&(), &CountD2), 3);

        // (4) and (5): the `Vec`-wrapped previous frame carries the
        // resolution, and the `Blk` entry is the second sort's scoped
        // try driver.
        let ok = Blk::Group(
            vec![Blk::Leaf(10), Blk::Leaf(20)],
            Box::new(Cond::Ref(1)), // 1 < 2: resolves
        );
        let mut env = Depths {
            stack: std::vec::Vec::new(),
        };
        assert_eq!(ok.try_fold_in2(&mut env, &Check), Some(31));
        assert!(env.stack.is_empty(), "balanced");

        // An answer that starts at `Cond` and leaves at the `Blk` entry:
        // `promote_1_to_2`, in the scoped configuration, run for the
        // first time.
        let bad = Blk::Group(vec![Blk::Leaf(1)], Box::new(Cond::Ref(5)));
        let mut env = Depths {
            stack: std::vec::Vec::new(),
        };
        assert_eq!(bad.try_fold_in2(&mut env, &Check), None);
        assert!(env.stack.is_empty(), "balanced through the scoped crossing");
    }
}

// ===== a forced hole gets the borrowed fold, and nothing else =====
mod forced_hole_gate {
    use machines::cata::{FoldAlg, Hole, Holes};
    use machines_derive::Recursive;
    use core::ops::ControlFlow;
    use std::rc::Rc;

    /// A shared handle. It is pointer-shaped, so the borrowed fold takes it,
    /// and it is shared, so it implements no `HolesMove`. Before the fix the
    /// derive required `HolesMove` anyway (E0277). This module compiles only
    /// where the fix holds.
    #[derive(Clone)]
    struct H(Rc<N>);

    #[derive(Recursive)]
    enum N {
        Leaf(i64),
        Chain(#[recursive(hole)] H),
    }

    impl Hole<N> for H {
        type Mapped<U> = U;
        fn unzip_with<P, A, B>(m: P, split: &dyn Fn(P) -> (A, B)) -> (A, B) {
            split(m)
        }
    }
    impl Holes<N> for H {
        fn map_ref_until_with<S: ?Sized, B, U>(
            &self,
            s: &mut S,
            f: &dyn Fn(&mut S, &N) -> ControlFlow<B, U>,
        ) -> ControlFlow<B, U> {
            f(s, &self.0)
        }
    }
    // deliberately NO HolesMove, NO HolesWrap

    struct Sum;
    impl FoldAlg<N, ()> for Sum {
        type Out = i64;
        fn reduce<'a>(&self, _: &(), layer: NLayer<'a, i64>) -> i64
        where
            N: 'a,
        {
            match layer {
                NLayer::Leaf(n) => *n,
                NLayer::Chain(x) => x + 1,
            }
        }
    }

    #[test]
    fn borrowed_face_without_consuming_machinery() {
        let t = N::Chain(H(Rc::new(N::Chain(H(Rc::new(N::Leaf(40)))))));
        assert_eq!(t.fold(&(), &Sum), 42);
    }
}

// ===== Vec IS a scope stack, no newtype =====
mod blanket_scoped_env {
    use machines::cata::FoldAlg;
    use machines::collections::Vec;
    use machines::execution::ByHand;
    use machines_derive::Recursive;

    /// This file writes the scope stack by hand, so the stack is the crate's `Vec` that
    /// claims nothing.
    type Stack = Vec<u32, ByHand>;

    #[derive(Recursive)]
    enum B {
        Leaf,
        Bind(#[recursive(scope)] Box<B>),
    }
    struct Depth;
    impl FoldAlg<B, Stack> for Depth {
        type Out = usize;
        fn reduce<'a>(&self, env: &Stack, layer: BLayer<usize>) -> usize
        where
            B: 'a,
        {
            match layer {
                BLayer::Leaf => usize::from(!env.is_empty()), // the frames, read raw
                BLayer::Bind(d) => d,
            }
        }
    }

    #[test]
    fn vec_is_the_env() {
        let t = B::Bind(Box::new(B::Bind(Box::new(B::Leaf))));
        let mut env: Stack = Vec::new();
        // `enter` pushes nothing, because a frame is a snapshot, so the
        // stack reads empty here. The type is the point: the crate's `Vec`
        // drives `fold_in` with no wrapper.
        assert_eq!(t.fold_in(&mut env, &Depth), 0);
        assert!(env.is_empty(), "balanced");
    }
}

// ===== composition-gap witnesses =====
mod composition_blankets {
    use machines::cata::{pair, FoldAlg};
    use machines_derive::Recursive;
    use std::rc::Rc;

    // shared pointers auto-classify as borrowed-face holes: plain field,
    // no attribute, in-crate Rc impls, movable gate excludes consuming
    #[derive(Recursive)]
    enum S {
        Leaf(i64),
        Shared(Rc<S>),
    }
    struct Count;
    impl FoldAlg<S, ()> for Count {
        type Out = usize;
        fn reduce<'a>(&self, _: &(), layer: SLayer<'a, usize>) -> usize
        where
            S: 'a,
        {
            match layer {
                SLayer::Leaf(_) => 1,
                SLayer::Shared(n) => n + 1,
            }
        }
    }
    struct Depth;
    impl FoldAlg<S, ()> for Depth {
        type Out = usize;
        fn reduce<'a>(&self, _: &(), layer: SLayer<'a, usize>) -> usize
        where
            S: 'a,
        {
            match layer {
                SLayer::Leaf(_) => 0,
                SLayer::Shared(d) => d + 1,
            }
        }
    }

    #[test]
    fn rc_is_a_borrowed_hole_and_algebras_pair_by_reference() {
        let t = S::Shared(Rc::new(S::Shared(Rc::new(S::Leaf(7)))));
        let (c, d) = t.fold(&(), &pair(&Count, &Depth)); // borrowed algebras
        assert_eq!((c, d), (3, 2));
        let c2 = t.fold(&(), &Count); // originals still owned — reused
        assert_eq!(c2, 3);
    }
}

// ===== a custom pointer in a plain field, with no attribute =====
mod custom_pointer_no_attr {
    use machines::cata::{FoldAlg, Hole, Holes};
    use machines_derive::Recursive;
    use core::ops::ControlFlow;

    struct P<T>(Box<T>);
    impl<T> Hole<T> for P<T> {
        type Mapped<U> = U;
        fn unzip_with<Pp, A, B>(m: Pp, split: &dyn Fn(Pp) -> (A, B)) -> (A, B) {
            split(m)
        }
    }
    impl<T> Holes<T> for P<T> {
        fn map_ref_until_with<S: ?Sized, B, U>(
            &self,
            s: &mut S,
            f: &dyn Fn(&mut S, &T) -> ControlFlow<B, U>,
        ) -> ControlFlow<B, U> {
            f(s, &self.0)
        }
    }

    #[derive(Recursive)]
    enum T2 {
        Leaf(i64),
        Own(P<T2>), // a plain field: the classifier chains any wrapper
    }
    struct Count;
    impl FoldAlg<T2, ()> for Count {
        type Out = usize;
        fn reduce<'a>(&self, _: &(), layer: T2Layer<'a, usize>) -> usize
        where
            T2: 'a,
        {
            match layer {
                T2Layer::Leaf(_) => 1,
                T2Layer::Own(n) => n + 1,
            }
        }
    }
    #[test]
    fn doc_claim_is_a_test_not_a_comment() {
        let t = T2::Own(P(Box::new(T2::Leaf(1))));
        assert_eq!(t.fold(&(), &Count), 2);
    }
}
