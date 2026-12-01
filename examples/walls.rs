//! What `cata` cannot do, with the working alternative beside each case.
//!
//! This file runs four limits. No change to the crate removes the first
//! three. In limit 1, a forced thunk holds nothing. In limit 3, a cycle
//! has no leaves, and a non-positive occurrence still derives. In limit 4,
//! `Rebuild` forces every thunk. The fourth is a limit of the derive
//! macro, and two attributes work around it.
//!
//! The numbering follows the limits as the development reports name them,
//! so limit 2 is absent here. The reports are in the `reports/` directory
//! of the repository, and not in the published package. Limit 2 is a limit
//! of the contract types, not of `cata`. A contract can state that an
//! order is the same on every run. It cannot state the order in which
//! answers arrived. The racing tests under `--features experimental` cover
//! that case, and this file does not use that feature.
//!
//! The `compile_fail` blocks of the `cata` module documentation hold the
//! limits that appear as compile errors.
//!
//! A fold over a tree is a catamorphism: each node's answer comes from its
//! children's answers. `Hylo.foldT` defines this fold on a model tree, and
//! it reads a node's children before the node. That it is the only such
//! fold, that is initiality, is argued, not proved. Each limit here follows
//! from that order: an algebra sees an answer, and never a descent. A
//! `Recursor` sees the descent: two of them that visit the children in
//! opposite orders give different states (`TreeFold.descent-order-observable`).
//! That limit 3 therefore requires a `Recursor` is argued, not proved.
//!
//! This file is written as an application is: against `machines::mtd`, in
//! place of std. The first two lines below do that. `docs/mtd.md` explains
//! them. The derive is not std's, so `mtd` does not hold it. It is at the
//! crate root, `::machines::Recursive`, behind the `derive` feature.
//!
//! Run it with `cargo run --example walls --features derive`.
//!
//! Prerequisites: `hylo.rs` for `Thunk`, `rewrite.rs` for `Rebuild`, and
//! the `cata` module documentation.

#![no_implicit_prelude]
use ::machines::mtd::prelude::*;

use ::machines::mtd::cata::{pair_owned, run, FoldAlg, IntoFoldAlg, Rebuild, Thunk};
use counters::{Relaxed, FORCED};
use ring::{knot, Hops};

/// Holds the counter that the example reads from inside thunks.
///
/// No machine's state reaches inside a thunk, so a static counter is the only observer
/// there. The lints reject interior mutability, and the `allow` below lifts that rejection
/// for this module.
#[allow(clippy::disallowed_types)]
mod counters {
    pub use ::machines::mtd::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    pub static FORCED: AtomicUsize = AtomicUsize::new(0);
}

#[derive(::machines::Recursive)]
enum Expr {
    Lit(i64),
    Add(Thunk<Expr>, Thunk<Expr>),
}
fn thunk(f: impl FnOnce() -> Expr + 'static) -> Thunk<Expr> {
    Thunk::new(move || {
        FORCED.fetch_add(1, Relaxed);
        f()
    })
}
struct SumOwned;
impl IntoFoldAlg<Expr, ()> for SumOwned {
    type Out = i64;
    fn reduce(&self, _: &(), layer: ExprLayerOwned<i64>) -> i64 {
        match layer {
            ExprLayerOwned::Lit(n) => n,
            ExprLayerOwned::Add(a, b) => a + b,
        }
    }
}
struct Find(i64);
// A borrowed algebra stays legal for a codata IR, because the `Layer` type
// exists. Only the borrowed driver on its own is absent. `PairOwned` runs a
// borrowed algebra inside a consuming fold.
impl FoldAlg<Expr, ()> for Find {
    type Out = Option<i64>;
    fn reduce<'a>(&self, _: &(), layer: ExprLayer<'a, Self::Out>) -> Self::Out
    where
        Expr: 'a,
    {
        match layer {
            ExprLayer::Lit(n) if *n == self.0 => Some(*n),
            ExprLayer::Lit(_) => None,
            ExprLayer::Add(a, b) => a.or(b),
        }
    }
    fn absorbing(&self, o: &Self::Out) -> bool {
        o.is_some()
    }
}
impl IntoFoldAlg<Expr, ()> for Find {
    type Out = Option<i64>;
    fn reduce(&self, _: &(), layer: ExprLayerOwned<Self::Out>) -> Self::Out {
        match layer {
            ExprLayerOwned::Lit(n) if n == self.0 => Some(n),
            ExprLayerOwned::Lit(_) => None,
            ExprLayerOwned::Add(a, b) => a.or(b),
        }
    }
    fn absorbing(&self, o: &Self::Out) -> bool {
        o.is_some()
    }
}

fn tree() -> Expr {
    Expr::Add(
        thunk(|| Expr::Lit(1)),
        thunk(|| Expr::Add(thunk(|| Expr::Lit(2)), thunk(|| Expr::Lit(3)))),
    )
}
fn spine(k: i64, cap: i64) -> Expr {
    if k == cap {
        Expr::Lit(-1)
    } else {
        Expr::Add(
            thunk(move || Expr::Lit(k)),
            thunk(move || spine(k + 1, cap)),
        )
    }
}

// ---- limit 3 support: a ring that points at itself, with no derive, folded by Recursor ----
/// Builds a ring that points at itself, which takes a cell in safe Rust.
///
/// The cell is the limit. The lints reject interior mutability in application code, and
/// the `allow` below lifts that rejection to show the case.
#[allow(clippy::disallowed_types)]
mod ring {
    // A module under `#![no_implicit_prelude]` starts with no prelude, so it
    // imports mtd's prelude again.
    use ::machines::mtd::prelude::*;

    use ::machines::mtd::cata::Recursor;
    use ::machines::mtd::cell::RefCell;
    use ::machines::mtd::rc::Rc;

    pub struct Ring {
        next: RefCell<Option<Rc<Ring>>>,
    }
    /// Two nodes, each the other's next: a cycle, in safe Rust, with no warning.
    pub fn knot() -> Rc<Ring> {
        let a = Rc::new(Ring {
            next: RefCell::new(None),
        });
        let b = Rc::new(Ring {
            next: RefCell::new(Some(a.clone())),
        });
        *a.next.borrow_mut() = Some(b);
        a
    }
    pub struct Hops;
    impl Recursor<Ring, u32> for Hops {
        type Out = u32;
        fn step(&self, fuel: &mut u32, node: &Ring, rec: &dyn Fn(&mut u32, &Ring) -> u32) -> u32 {
            if *fuel == 0 {
                return 0; // fuel on the descent: the one thing that stops a cycle
            }
            *fuel -= 1;
            match &*node.next.borrow() {
                Some(n) => 1 + rec(fuel, n),
                None => 0,
            }
        }
    }
}

// The positivity lint of limit 3 warns inside `main`. The derive emits its
// shim functions beside the enum, not in it, so the `allow` sits here.
#[allow(deprecated)]
fn main() {
    // ============ limit 1: a forced thunk holds nothing; the types close it ============
    // A borrowed fold over thunks leaves each thunk forced and empty, and a
    // second fold over it panics. `Thunk` implements no `Holes`, so the
    // derive generates no borrowed fold, and `tree().fold(..)` does not
    // compile. The consuming path remains, where a second fold is E0382:
    assert_eq!(tree().into_fold(&(), &SumOwned), 6);
    // t.into_fold(...); t.into_fold(...)  // <- use of moved value (probe)
    println!("limit 1 (a forced thunk): a second fold does not compile");

    // ============ limit 3: cycles and positivity ============
    let a = knot(); // the cycle: safe Rust, no warning
    let mut fuel = 10_000;
    let hops = run(&Hops, &mut fuel, &a);
    assert_eq!(hops, 10_000, "a 2-node cycle absorbs any budget");
    // An absorbing algebra does not stop this fold. Absorption reads a
    // child's answer, a cycle has no leaves, and `reduce` therefore never
    // runs. Only control on the descent stops it, which `Recursor` gives.
    println!("limit 3 (a cycle): 2 nodes, {hops} hops, stopped by fuel, not by data");

    // Positivity: nothing stops a non-positive occurrence from deriving.
    // The derive reads tokens, and it has no positivity checker. Its
    // token-level lint fires here, through a deprecation shim with spans in
    // user code. That is a warning, not an error, so the type still
    // derives. The `allow` on `main` silences the warning. Remove it, and
    // the build shows "use of deprecated function
    // `main::__machines_positivity_suspect`" at the `Fun` field. A field
    // marked `#[recursive(payload)]` gives no warning: the mark says it is
    // data.
    #[derive(::machines::Recursive)]
    // The example builds no value of this type: it shows only that the derive accepts it.
    #[allow(dead_code)]
    enum NonPositive {
        // `NonPositive` in a negative position, and the derive accepts it
        Fun(Box<dyn Fn(NonPositive) -> NonPositive>),
        Two(Box<NonPositive>, Box<NonPositive>),
    }
    println!("limit 3 (positivity): a non-positive `Layer` derives, with a warning and no error");

    // ============ limit 4: Rebuild over codata, closed by a theorem ============
    // `Rebuild` is the identity (`Hylo.reflection`). Over codata, the
    // identity makes every node, so it forces every thunk. A pair stops
    // only where both of its algebras absorb (`Hylo.pairAb`,
    // `Hylo.pair-annihilates`), and `Rebuild` never absorbs.
    FORCED.store(0, Relaxed);
    let copy = tree().into_fold(&(), &Rebuild);
    let forced_by_identity = FORCED.load(Relaxed);
    assert_eq!(forced_by_identity, 4, "the identity forced every thunk");
    assert_eq!(copy.into_fold(&(), &SumOwned), 6); // an equal tree, and no laziness left

    // `Rebuild` paired with a search gives up the stop at the absorbing answer:
    FORCED.store(0, Relaxed);
    assert_eq!(spine(0, 2_000).into_fold(&(), &Find(3)), Some(3));
    let search_alone = FORCED.load(Relaxed);
    FORCED.store(0, Relaxed);
    let (_copy, found) = spine(0, 2_000).into_fold(&(), &pair_owned(Rebuild, Find(3)));
    assert_eq!(found, Some(3));
    let paired = FORCED.load(Relaxed);
    println!(
        "limit 4 (Rebuild over codata): the search alone forced {search_alone}, \
         and paired with the identity rewrite it forced {paired}, which is all \
         of them. Over an infinite tree, that difference is a fold that never ends."
    );
    assert!(search_alone < 10 && paired >= 4_000);

    // ============ the derive's own limit: it reads tokens, and an alias hides a child ======
    // The loss: a child behind a type alias becomes a payload, the fold
    // never descends into it, and the answer is wrong with no error. The
    // action: mark the field `#[recursive(hole)]`, as `Marked` below does.
    // The test: count the nodes of a tree that holds the alias, and compare
    // the count against the tree you wrote.
    type BExpr = Box<Aliased>; // the derive reads tokens, and cannot see through this
    #[derive(::machines::Recursive)]
    enum Aliased {
        Leaf,
        Good(Box<Aliased>),
        // The derive reads this field as a payload, so the child under it
        // never reaches the fold.
        BehindAlias(BExpr),
    }
    struct Count;
    impl FoldAlg<Aliased, ()> for Count {
        type Out = usize;
        fn reduce<'a>(&self, _: &(), layer: AliasedLayer<'a, usize>) -> usize
        where
            Aliased: 'a,
        {
            match layer {
                AliasedLayer::Leaf => 1,
                AliasedLayer::Good(n) => 1 + n,
                AliasedLayer::BehindAlias(_) => 1, // the `&BExpr` payload hides a node
            }
        }
    }
    let t = Aliased::Good(Box::new(Aliased::BehindAlias(Box::new(Aliased::Leaf))));
    let n = t.fold(&(), &Count);
    assert_eq!(n, 2, "three nodes, counted as two, and nothing reports it");

    // The first way out: `#[recursive(hole)]` hands the alias to rustc,
    // which resolves it where the derive's tokens cannot.
    #[derive(::machines::Recursive)]
    enum Marked {
        Leaf,
        Good(Box<Marked>),
        BehindAlias(#[recursive(hole)] BMarked),
    }
    type BMarked = Box<Marked>;
    struct CountMarked;
    impl FoldAlg<Marked, ()> for CountMarked {
        type Out = usize;
        fn reduce<'a>(&self, _: &(), layer: MarkedLayer<usize>) -> usize
        where
            Marked: 'a,
        {
            match layer {
                MarkedLayer::Leaf => 1,
                MarkedLayer::Good(n) => 1 + n,
                MarkedLayer::BehindAlias(n) => 1 + n, // a hole now: `T`, not `&BMarked`
            }
        }
    }
    let t = Marked::Good(Box::new(Marked::BehindAlias(Box::new(Marked::Leaf))));
    assert_eq!(
        t.fold(&(), &CountMarked),
        3,
        "the attribute fixes the count"
    );

    // The second way out: `#[recursive(payload)]` turns a field the derive
    // reads as a hole into a payload. A quoted subtree is data, not
    // structure, so the fold does not descend into it.
    #[derive(::machines::Recursive)]
    enum Term {
        Leaf,
        Node(Box<Term>),
        Quote(#[recursive(payload)] Box<Term>),
    }
    struct CountTerm;
    impl FoldAlg<Term, ()> for CountTerm {
        type Out = usize;
        fn reduce<'a>(&self, _: &(), layer: TermLayer<'a, usize>) -> usize
        where
            Term: 'a,
        {
            match layer {
                TermLayer::Leaf => 1,
                TermLayer::Node(n) => 1 + n,
                TermLayer::Quote(_) => 1, // `&Box<Term>`: opaque by declaration
            }
        }
    }
    let q = Term::Node(Box::new(Term::Quote(Box::new(Term::Leaf))));
    assert_eq!(q.fold(&(), &CountTerm), 2, "the quote stays opaque");

    println!("the derive's limit (an alias): the miscount stands, and both attributes fix it");
}
