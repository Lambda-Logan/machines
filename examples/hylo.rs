//! A deforested hylomorphism that consumes its tree: no node of the tree
//! and its children exists at the same time.
//!
//! `Thunk` offers no borrowed forcing. A thunk holds its producer in a
//! `Cell<Option<..>>`, so a thunk that has been forced holds nothing, and a
//! second fold over it panics. A fold over codata therefore goes through
//! `into_fold`, which takes the tree by value. A second fold is then
//! E0382, and the borrow checker holds each thunk to one forcing. Two
//! passes fuse through `PairOwned`.
//!
//! One fold over a whole tree is a catamorphism: each node's answer comes
//! from its children's answers and from nothing else (`Hylo.banana`). An
//! algebra that declares an answer absorbing stops the fold at that
//! answer, and the stop is sound (`Hylo.absorb-sound`). That is what makes
//! the search over an infinite tree end.
//!
//! Prerequisites: `calc2.rs`, and the `cata` module documentation.
use machines::cata::{pair_owned, FoldAlg, IntoFoldAlg, Thunk};
use machines_derive::Recursive;
use counters::{Relaxed, FORCED, LIVE, PEAK, SEARCHED, TOTAL};

/// What the example counts, from `Drop` and from inside thunks, where no machine's state
/// reaches: a static counter is the only observer there, so the lints' refusal of
/// interior mutability is lifted for these.
#[allow(clippy::disallowed_types)]
mod counters {
    pub use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    pub static LIVE: AtomicUsize = AtomicUsize::new(0);
    pub static PEAK: AtomicUsize = AtomicUsize::new(0);
    pub static TOTAL: AtomicUsize = AtomicUsize::new(0);
    pub static FORCED: AtomicUsize = AtomicUsize::new(0);
    pub static SEARCHED: AtomicUsize = AtomicUsize::new(0);
}
fn born() {
    let l = LIVE.fetch_add(1, Relaxed) + 1;
    PEAK.fetch_max(l, Relaxed);
    TOTAL.fetch_add(1, Relaxed);
}

/// One token per live node. It is a payload, so `Expr` itself implements no
/// `Drop`, which `into_fold` requires.
pub struct Live;
impl Drop for Live {
    fn drop(&mut self) {
        LIVE.fetch_sub(1, Relaxed);
    }
}
fn live() -> Live {
    born();
    Live
}

#[derive(Recursive)]
enum Expr {
    Lit(Live, i64),
    Add(Live, Thunk<Expr>, Thunk<Expr>),
}

fn range(lo: i64, hi: i64) -> Expr {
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
/// A borrowed analysis alongside a consuming pass: `PairOwned` lends it the layer.
struct Depth;
impl FoldAlg<Expr, ()> for Depth {
    type Out = u32;
    fn reduce<'a>(&self, _: &(), layer: ExprLayer<'a, u32>) -> u32
    where
        Expr: 'a,
    {
        match layer {
            ExprLayer::Lit(_, _) => 0,
            ExprLayer::Add(_, a, b) => 1 + a.max(b),
        }
    }
}

/// Call-by-need, the contrast: `LazyCell` holes defer but retain, so this IR keeps the
/// borrowed fold and refolds freely. A `LazyCell` is interior mutability, which the lints
/// refuse in application code; here it is the hole being shown, forced through `Deref`,
/// which gives the same value every time.
#[allow(clippy::disallowed_types)]
fn call_by_need() {
    use std::cell::LazyCell;
    #[derive(Recursive)]
    enum L {
        Tip(i64),
        Node(LazyCell<Box<L>>, LazyCell<Box<L>>),
    }
    struct SumL;
    impl FoldAlg<L, ()> for SumL {
        type Out = i64;
        fn reduce<'a>(&self, _: &(), layer: LLayer<'a, i64>) -> i64
        where
            L: 'a,
        {
            match layer {
                LLayer::Tip(n) => *n,
                LLayer::Node(a, b) => a + b,
            }
        }
    }
    let t = L::Node(
        LazyCell::new(|| Box::new(L::Tip(2))),
        LazyCell::new(|| {
            Box::new(L::Node(
                LazyCell::new(|| Box::new(L::Tip(3))),
                LazyCell::new(|| Box::new(L::Tip(4))),
            ))
        }),
    );
    assert_eq!(t.fold(&(), &SumL), 9);
    assert_eq!(t.fold(&(), &SumL), 9); // memoised, so a second fold is correct here
}

fn main() {
    const N: i64 = 1 << 17; // 131072 leaves, and 262143 nodes in all

    // Codata is affine, now statically: the fusion of two passes is
    // PairOwned, and there is no second fold to mistakenly write.
    let (sum, depth) = range(1, N).into_fold(&(), &pair_owned(Sum, Depth));
    assert_eq!(sum, N * (N + 1) / 2);
    assert_eq!(depth, 17);
    let (total, peak, live_now) = (TOTAL.load(Relaxed), PEAK.load(Relaxed), LIVE.load(Relaxed));
    println!("nodes produced: {total}, peak live: {peak}, live now: {live_now}");
    assert_eq!(total as i64, 2 * N - 1, "the whole tree was produced...");
    assert!(peak <= 2 * 17 + 3, "...but never existed: peak ~ path");
    assert_eq!(live_now, 0);

    call_by_need();

    // A fallible fold over codata: an absorbing `Err` on the consuming path.
    fn poisoned(lo: i64, hi: i64, bad: i64) -> Expr {
        FORCED.fetch_add(1, Relaxed);
        if lo == hi {
            Expr::Lit(live(), if lo == bad { i64::MIN } else { lo })
        } else {
            let mid = lo + (hi - lo) / 2;
            Expr::Add(
                live(),
                Thunk::new(move || poisoned(lo, mid, bad)),
                Thunk::new(move || poisoned(mid + 1, hi, bad)),
            )
        }
    }
    struct TrySum;
    impl IntoFoldAlg<Expr, ()> for TrySum {
        type Out = Result<i64, String>;
        fn reduce(&self, _: &(), layer: ExprLayerOwned<Self::Out>) -> Self::Out {
            match layer {
                ExprLayerOwned::Lit(_, n) if n == i64::MIN => Err("poisoned leaf".into()),
                ExprLayerOwned::Lit(_, n) => Ok(n),
                ExprLayerOwned::Add(_, a, b) => Ok(a? + b?),
            }
        }
        fn absorbing(&self, out: &Self::Out) -> bool {
            out.is_err()
        }
    }
    let r = poisoned(1, N, 3).into_fold(&(), &TrySum);
    assert!(r.is_err());
    let forced = FORCED.load(Relaxed);
    println!(
        "fallible over codata: err after forcing {forced} of {} nodes",
        2 * N - 1
    );
    assert!(
        forced as i64 <= 2 * 17 + 2,
        "error forced a path, not the tree"
    );

    // A search over an infinite tree, on the consuming path. The order
    // still counts: declare the finite work before the infinite tail, or
    // the fold never ends.
    fn naturals(k: i64) -> Expr {
        SEARCHED.fetch_add(1, Relaxed);
        Expr::Add(
            live(),
            Thunk::new(move || Expr::Lit(live(), k)),
            Thunk::new(move || naturals(k + 1)),
        )
    }
    struct Find(i64);
    impl IntoFoldAlg<Expr, ()> for Find {
        type Out = Option<i64>;
        fn reduce(&self, _: &(), layer: ExprLayerOwned<Self::Out>) -> Self::Out {
            match layer {
                ExprLayerOwned::Lit(_, n) if n == self.0 => Some(n),
                ExprLayerOwned::Lit(_, _) => None,
                ExprLayerOwned::Add(_, a, b) => a.or(b),
            }
        }
        fn absorbing(&self, out: &Self::Out) -> bool {
            out.is_some()
        }
    }
    let found = naturals(0).into_fold(&(), &Find(40));
    assert_eq!(found, Some(40));
    let searched = SEARCHED.load(Relaxed);
    println!("infinite-tree search: found 40 after {searched} spine nodes");
    assert!(searched <= 42, "the absorbing answer ended the fold");

    println!("deforested hylo: ok  |  call-by-need: ok  |  fallible: ok  |  infinite search: ok");
}
