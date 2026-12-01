//! The documented numbers, re-earned on every `cargo test`.
//!
//! A number stated in the documentation and never measured again becomes
//! false, and nothing reports it. State each documented number here, as an
//! assertion. `cargo test` then re-earns every one of them, and a number
//! that stops holding fails the suite.

// Written against machines with std's prelude: its `Vec`s are std's, filled from streams
// with contracts, where the contract ends (a crossing to std).
#![allow(clippy::disallowed_types)]
use counters::{Relaxed, FORCED, LIVE, PEAK};
use machines::cata::{pair_owned, FoldAlg, IntoFoldAlg, Rebuild, Thunk};
use machines::Recursive;

/// Holds the counters that the witnesses read from `Drop` and from inside thunks.
///
/// No machine's state reaches there, so a static counter is the only observer. The lints
/// reject interior mutability, and the `allow` below lifts that rejection for this module.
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
    use machines::Recursive;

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

        // The claim `AbsorbEnv.balG`: a `Break` from under two binders restores both.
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
    use machines::Recursive;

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

    // The where clause ends in a comma, as rustfmt writes it. The derive adds its own
    // bounds after the user's, and the expansion still parses.
    #[derive(Recursive)]
    enum WTree<P>
    where
        P: Clone,
    {
        Tip(P),
        Fork(Box<WTree<P>>, Box<WTree<P>>),
    }
    struct CountW;
    impl<P: Clone> FoldAlg<WTree<P>, ()> for CountW {
        type Out = usize;
        fn reduce<'a>(&self, _: &(), layer: WTreeLayer<'a, P, usize>) -> usize
        where
            WTree<P>: 'a,
        {
            match layer {
                WTreeLayer::Tip(_) => 1,
                WTreeLayer::Fork(a, b) => a + b,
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
        let w = WTree::Fork(Box::new(WTree::Tip(1)), Box::new(WTree::Tip(2)));
        assert_eq!(w.fold(&(), &CountW), 2);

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
    use machines::recursive_family;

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
    use machines::{recursive_family, Recursive};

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

    /// An algebra that panics at a condition, which is inside a `scope_prev` frame.
    struct PanicAtCond;
    impl CondBlkFold<Depths> for PanicAtCond {
        // The frame of `Depths` reads a `Vec<Option<i64>>`, so the answers are options.
        type Out1 = Option<i64>;
        type Out2 = Option<i64>;
        fn reduce_cond<'a>(&self, _: &Depths, _: CondLayer) -> Option<i64> {
            panic!("the algebra panics inside the frame")
        }
        fn reduce_blk<'a>(
            &self,
            _: &Depths,
            layer: BlkLayer<Option<i64>, Option<i64>>,
        ) -> Option<i64> {
            match layer {
                BlkLayer::Leaf(n) => Some(*n),
                BlkLayer::Group(_, c) => c,
            }
        }
    }

    // The Agda model `AbsorbEnv.agda` covers the normal exit and the bubble only. This
    // test checks the third path of the family's guard: an unwind restores the frame.
    #[test]
    fn a_panic_in_a_family_restores_the_environment() {
        let t = Blk::Group(vec![Blk::Leaf(1)], Box::new(Cond::Ref(0)));
        let mut env = Depths {
            stack: std::vec::Vec::new(),
        };
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            t.fold_in2(&mut env, &PanicAtCond)
        }));
        assert!(r.is_err());
        assert!(env.stack.is_empty(), "balanced through a panic");
    }
}

// ===== a forced hole gets the borrowed fold, and nothing else =====
mod forced_hole_gate {
    use core::ops::ControlFlow;
    use machines::cata::{FoldAlg, Hole, Holes};
    use machines::Recursive;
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
    use machines::Recursive;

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
    use machines::Recursive;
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
    use core::ops::ControlFlow;
    use machines::cata::{FoldAlg, Hole, Holes};
    use machines::Recursive;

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

/// `#[recursive(payload)]` on the field silences the derive's positivity warning. The
/// `deny` turns the warning into an error, so this module compiles only without it.
#[deny(deprecated)]
mod a_marked_payload_gives_no_positivity_warning {
    #[derive(machines::Recursive)]
    #[allow(dead_code)]
    enum Layer {
        Fun(#[recursive(payload)] Box<dyn Fn(Layer) -> Layer>),
        Two(Box<Layer>, Box<Layer>),
        Leaf(u8),
    }
}

/// The generated code names no generic parameter, lifetime or local that a user can also
/// name. Each enum here uses the names that the generated code used before, and each one
/// folds.
mod generated_names_do_not_clash {
    use machines::cata::{FoldAlg, IntoFoldAlg};
    use machines::Recursive;

    // Every parameter has the name of a generated parameter.
    #[derive(Recursive)]
    enum Tree<T, A, B, Env, Alg, O> {
        Leaf(T, A, B, Env, Alg, O),
        Node(
            Box<Tree<T, A, B, Env, Alg, O>>,
            Box<Tree<T, A, B, Env, Alg, O>>,
        ),
    }
    struct Leaves;
    impl<T, A, B, Env, Alg, O> FoldAlg<Tree<T, A, B, Env, Alg, O>, ()> for Leaves {
        type Out = usize;
        fn reduce<'a>(&self, _: &(), layer: TreeLayer<'a, T, A, B, Env, Alg, O, usize>) -> usize
        where
            Tree<T, A, B, Env, Alg, O>: 'a,
        {
            match layer {
                TreeLayer::Leaf(..) => 1,
                TreeLayer::Node(l, r) => l + r,
            }
        }
    }
    impl<T: 'static, A: 'static, B: 'static, Env: 'static, Alg: 'static, O: 'static>
        IntoFoldAlg<Tree<T, A, B, Env, Alg, O>, ()> for Leaves
    {
        type Out = usize;
        fn reduce(&self, _: &(), layer: TreeLayerOwned<T, A, B, Env, Alg, O, usize>) -> usize {
            match layer {
                TreeLayerOwned::Leaf(..) => 1,
                TreeLayerOwned::Node(l, r) => l + r,
            }
        }
    }

    // A field has the name of a local of the generated driver.
    #[derive(Recursive)]
    enum Fields {
        Leaf { alg: u8, env: u8, k: u8 },
        Node { alg: Box<Fields>, env: Box<Fields> },
    }
    struct Total;
    impl FoldAlg<Fields, ()> for Total {
        type Out = u32;
        fn reduce<'a>(&self, _: &(), layer: FieldsLayer<'a, u32>) -> u32
        where
            Fields: 'a,
        {
            match layer {
                FieldsLayer::Leaf { alg, env, k } => u32::from(*alg + *env + *k),
                FieldsLayer::Node { alg, env } => alg + env,
            }
        }
    }

    // A payload type has the name of a parameter of the family's layers.
    #[machines::recursive_family]
    mod fam {
        pub struct S1(pub i64);
        pub enum Val {
            Lit(S1),
            Sub(Box<Rel>),
        }
        pub enum Rel {
            One(Box<Val>),
            Two(Box<Rel>, Box<Rel>),
        }
    }
    struct Sum;
    impl fam::ValRelFold<()> for Sum {
        type Out1 = i64;
        type Out2 = i64;
        fn reduce_val<'a>(&self, _: &(), layer: fam::ValLayer<'a, i64>) -> i64 {
            match layer {
                fam::ValLayer::Lit(s) => s.0,
                fam::ValLayer::Sub(r) => r,
            }
        }
        fn reduce_rel(&self, _: &(), layer: fam::RelLayer<i64, i64>) -> i64 {
            match layer {
                fam::RelLayer::One(v) => v,
                fam::RelLayer::Two(a, b) => a + b,
            }
        }
    }

    #[test]
    fn user_names_that_match_generated_names_fold() {
        let leaf = || Tree::Leaf(1u8, 'a', "b", (), 2u16, 3u32);
        let t = Tree::Node(
            Box::new(leaf()),
            Box::new(Tree::Node(Box::new(leaf()), Box::new(leaf()))),
        );
        assert_eq!(t.fold(&(), &Leaves), 3);
        assert_eq!(t.into_fold(&(), &Leaves), 3);

        let f = Fields::Node {
            alg: Box::new(Fields::Leaf {
                alg: 1,
                env: 2,
                k: 3,
            }),
            env: Box::new(Fields::Leaf {
                alg: 4,
                env: 5,
                k: 6,
            }),
        };
        assert_eq!(f.fold(&(), &Total), 21);

        let v = fam::Val::Sub(Box::new(fam::Rel::Two(
            Box::new(fam::Rel::One(Box::new(fam::Val::Lit(fam::S1(2))))),
            Box::new(fam::Rel::One(Box::new(fam::Val::Lit(fam::S1(5))))),
        )));
        assert_eq!(v.fold2(&(), &Sum), 7);
    }
}

/// Every public item that the macros generate has a doc. The `deny` turns a missing doc
/// into an error, so this module compiles only with the docs in place.
#[deny(missing_docs)]
pub mod generated_items_have_docs {
    use machines::collections::Vec;

    /// A tree with each kind of variant.
    #[derive(machines::Recursive)]
    pub enum Expr<P> {
        /// A payload.
        Lit(P),
        /// Two children.
        Add(Box<Expr<P>>, Box<Expr<P>>),
        /// Named fields.
        Named {
            /// A payload.
            name: String,
            /// A child.
            body: Box<Expr<P>>,
        },
        /// A list of children.
        Many(Vec<Expr<P>>),
        /// No fields.
        Nil,
    }

    /// A tree with a scoped hole.
    #[derive(machines::Recursive)]
    pub enum Scoped {
        /// A leaf.
        Var(u32),
        /// A binder.
        Lam {
            /// The scoped child.
            #[recursive(scope)]
            body: Box<Scoped>,
        },
    }

    /// A family of two sorts.
    #[machines::recursive_family]
    pub mod family {
        /// The first sort.
        pub enum Val {
            /// A payload.
            Lit(i64),
            /// A child of the other sort.
            Sub(Box<Rel>),
            /// No fields.
            Nil,
        }
        /// The second sort.
        pub enum Rel {
            /// A payload.
            Table(String),
            /// Children of both sorts.
            Filter(Box<Rel>, Box<Val>),
        }
    }

    /// A value that shows its fields.
    #[derive(machines::Wysiwyg)]
    pub struct Shown {
        /// A field.
        pub x: u8,
    }

    /// A finite enum.
    #[derive(Clone, Copy, PartialEq, Eq, machines::Finite)]
    pub enum Mode {
        /// The first.
        Start,
        /// The second.
        End,
    }
}

/// `derive(Wysiwyg)` accepts `Self` in a field type, and a bound in both places.
#[allow(dead_code)]
mod wysiwyg_shapes {
    use machines::base::Wysiwyg;

    #[derive(machines::Wysiwyg)]
    struct List(u8, Option<Box<Self>>);

    #[derive(machines::Wysiwyg)]
    enum Chain {
        End,
        Link { value: u8, next: Box<Self> },
    }

    // A bound inline and a bound in the `where` clause. The derive puts its own bound in
    // the `where` clause, so clippy's `multiple_bound_locations` finds nothing.
    #[derive(machines::Wysiwyg)]
    struct Both<T: Clone>
    where
        T: Copy,
    {
        t: T,
    }

    // The last field is unsized.
    #[derive(machines::Wysiwyg)]
    struct Tail<T: ?Sized>(u8, T);

    fn is_wysiwyg<X: Wysiwyg + ?Sized>() {}

    #[test]
    fn each_shape_is_wysiwyg() {
        is_wysiwyg::<List>();
        is_wysiwyg::<Chain>();
        is_wysiwyg::<Both<u8>>();
        is_wysiwyg::<Tail<[u8]>>();
    }
}

/// A type parameter with a default. The generated enums leave the default out, because a
/// defaulted parameter must be last, and each generated enum adds a parameter after it.
mod a_parameter_with_a_default {
    use machines::cata::{FoldAlg, IntoFoldAlg};
    use machines::Recursive;

    #[derive(Recursive)]
    enum Tree<T = u32> {
        Leaf(T),
        Node(Box<Tree<T>>, Box<Tree<T>>),
    }
    struct Leaves;
    impl<T> FoldAlg<Tree<T>, ()> for Leaves {
        type Out = usize;
        fn reduce<'a>(&self, _: &(), layer: TreeLayer<'a, T, usize>) -> usize
        where
            Tree<T>: 'a,
        {
            match layer {
                TreeLayer::Leaf(_) => 1,
                TreeLayer::Node(l, r) => l + r,
            }
        }
    }
    impl<T: 'static> IntoFoldAlg<Tree<T>, ()> for Leaves {
        type Out = usize;
        fn reduce(&self, _: &(), layer: TreeLayerOwned<T, usize>) -> usize {
            match layer {
                TreeLayerOwned::Leaf(_) => 1,
                TreeLayerOwned::Node(l, r) => l + r,
            }
        }
    }

    #[test]
    fn both_faces_fold_at_the_default() {
        // `Tree` with no argument is `Tree<u32>`.
        let t: Tree = Tree::Node(Box::new(Tree::Leaf(1)), Box::new(Tree::Leaf(2)));
        assert_eq!(t.fold(&(), &Leaves), 2);
        assert_eq!(t.into_fold(&(), &Leaves), 2);
    }
}

/// Raw names. A generated name drops the `r#` prefix: `r#type` gives `typeLayer` and
/// `reduce_type`.
#[allow(dead_code, non_camel_case_types)]
mod raw_names {
    use machines::cata::FoldAlg;
    use machines::Recursive;

    #[derive(Recursive)]
    enum r#type {
        r#loop(u32),
        r#struct { r#match: Box<r#type>, r#type: u32 },
    }
    struct Sum;
    impl FoldAlg<r#type, ()> for Sum {
        type Out = u32;
        fn reduce<'a>(&self, _: &(), layer: typeLayer<'a, u32>) -> u32
        where
            r#type: 'a,
        {
            match layer {
                typeLayer::r#loop(n) => *n,
                typeLayer::r#struct { r#match, r#type } => r#match + *r#type,
            }
        }
    }

    #[machines::recursive_family]
    mod fam {
        pub enum r#type {
            Leaf,
            Recur(Box<r#match>),
        }
        pub enum r#match {
            Leaf,
            Recur(Box<r#type>),
        }
    }
    struct Depth;
    impl fam::typematchFold<()> for Depth {
        type Out1 = u32;
        type Out2 = u32;
        fn reduce_type<'a>(&self, _: &(), l: fam::typeLayer<u32>) -> u32 {
            match l {
                fam::typeLayer::Leaf => 1,
                fam::typeLayer::Recur(d) => d + 1,
            }
        }
        fn reduce_match<'a>(&self, _: &(), l: fam::matchLayer<u32>) -> u32 {
            match l {
                fam::matchLayer::Leaf => 1,
                fam::matchLayer::Recur(d) => d + 1,
            }
        }
    }

    #[test]
    fn raw_names_fold() {
        let t = r#type::r#struct {
            r#match: Box::new(r#type::r#loop(2)),
            r#type: 3,
        };
        assert_eq!(t.fold(&(), &Sum), 5);
        let f = fam::r#type::Recur(Box::new(fam::r#match::Recur(Box::new(fam::r#type::Leaf))));
        assert_eq!(f.fold2(&(), &Depth), 3);
    }
}

/// A `#[cfg]` on a variant of a family. The macro copies it to the layer variant and to
/// each match arm, so a variant that the cfg removes leaves no arm behind.
#[allow(dead_code)]
mod conditional_family_variants {
    #[machines::recursive_family]
    mod fam {
        pub enum Val {
            Lit,
            #[cfg(any())]
            Gone(Box<Rel>),
            #[cfg(test)]
            Kept(Box<Rel>),
            Sub(Box<Rel>),
            #[cfg(any())]
            GoneUnit,
        }
        pub enum Rel {
            Nil,
            Val(Box<Val>),
        }
    }
    use fam::*;

    struct Count;
    impl ValRelFold<()> for Count {
        type Out1 = usize;
        type Out2 = usize;
        fn reduce_val<'a>(&self, _: &(), l: ValLayer<usize>) -> usize {
            match l {
                ValLayer::Lit => 1,
                ValLayer::Kept(n) | ValLayer::Sub(n) => n + 1,
            }
        }
        fn reduce_rel<'a>(&self, _: &(), l: RelLayer<usize>) -> usize {
            match l {
                RelLayer::Nil => 1,
                RelLayer::Val(n) => n + 1,
            }
        }
    }
    impl ValRelAbsorb<()> for Count {
        fn promote_2_to_1(&self, o: usize) -> usize {
            o
        }
        fn promote_1_to_2(&self, o: usize) -> usize {
            o
        }
    }

    #[test]
    fn the_kept_variant_folds_on_both_drivers() {
        let t = Val::Kept(Box::new(Rel::Val(Box::new(Val::Sub(Box::new(Rel::Nil))))));
        assert_eq!(t.fold2(&(), &Count), 4);
        assert_eq!(t.try_fold2(&(), &Count), 4);
    }
}

/// The holders that the refusal of an unseen child recommends. Keys and children in two
/// `Vec` fields fold every node. A map marked `#[recursive(payload)]` is data, and the fold
/// reads it as one value.
#[allow(dead_code)]
mod holders_for_keyed_children {
    use machines::cata::FoldAlg;
    use machines::collections::Vec;
    use machines::iter::{IntoIterator, Iterator};
    use machines::vec;
    use machines::Recursive;

    #[derive(Recursive)]
    enum Tree {
        Leaf,
        Keyed(Vec<u32>, Vec<Tree>),
    }
    struct Nodes;
    impl FoldAlg<Tree, ()> for Nodes {
        type Out = usize;
        fn reduce<'a>(&self, _: &(), l: TreeLayer<'a, usize>) -> usize
        where
            Tree: 'a,
        {
            match l {
                TreeLayer::Leaf => 1,
                TreeLayer::Keyed(_, kids) => 1 + kids.into_iter().sum::<usize>(),
            }
        }
    }

    #[machines::recursive_family]
    mod fam {
        use machines::collections::Vec;
        pub enum Val {
            Lit,
            Keyed(Vec<u32>, Vec<Val>),
            Data(#[recursive(payload)] std::collections::BTreeMap<u32, Box<Val>>),
            Sub(Box<Rel>),
        }
        pub enum Rel {
            Nil,
            Val(Box<Val>),
        }
    }
    struct Count;
    impl fam::ValRelFold<()> for Count {
        type Out1 = usize;
        type Out2 = usize;
        fn reduce_val<'a>(&self, _: &(), l: fam::ValLayer<'a, usize, usize>) -> usize {
            match l {
                fam::ValLayer::Lit | fam::ValLayer::Data(_) => 1,
                fam::ValLayer::Keyed(_, kids) => 1 + kids.into_iter().sum::<usize>(),
                fam::ValLayer::Sub(n) => n + 1,
            }
        }
        fn reduce_rel<'a>(&self, _: &(), l: fam::RelLayer<usize>) -> usize {
            match l {
                fam::RelLayer::Nil => 1,
                fam::RelLayer::Val(n) => n + 1,
            }
        }
    }

    #[test]
    fn every_keyed_child_is_seen() {
        let t = Tree::Keyed(
            vec![1, 2],
            vec![Tree::Leaf, Tree::Keyed(vec![3], vec![Tree::Leaf])],
        );
        assert_eq!(t.fold(&(), &Nodes), 4);
        let v = fam::Val::Keyed(vec![1, 2], vec![fam::Val::Lit, fam::Val::Lit]);
        assert_eq!(v.fold2(&(), &Count), 3);
        // The marked map is one payload: the fold does not enter it.
        let map = std::collections::BTreeMap::from([(0, Box::new(fam::Val::Lit))]);
        let data = fam::Val::Data(map);
        assert_eq!(data.fold2(&(), &Count), 1);
    }
}
