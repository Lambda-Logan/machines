//! The question: does the `dyn Fn` in the `Holes` family cost anything, or does it pay for
//! itself? `Holes::map_ref` can take `&dyn Fn` or a generic `F`, and this file folds the
//! same tree through both.
//!
//! It folds one binary tree of depth 21, which holds 2^22 - 1 nodes. It uses two algebras:
//! `Count`, which counts the nodes, and `Mix`, which hashes them. The `dyn` rows use
//! `HolesDyn`, whose `map_ref` takes `&dyn Fn`. The `gen` rows use `HolesGen`, whose
//! `map_ref` takes a generic `F`. The `gen / dyn-Alg Count` row prices an erased algebra
//! sent through the generic holes. A caller holds that algebra after a trait object erases
//! the algebra's type.
//!
//! One fold over a whole tree is a catamorphism: each node's value comes from its children's
//! values and from nothing else (the definition `Hylo.foldT`). Both rows of each pair run the same
//! catamorphism, so a difference between them is a difference in code generation.
//!
//! Each row prints two numbers: nanoseconds per node, and the whole fold in milliseconds.
//! Each row is the best of seven timed runs, after three warmup runs. The best run carries
//! the least interference from the rest of the machine.
//!
//! The `fence / Count` and `fence / Mix` rows test one explanation of a gap between `dyn`
//! and `gen`. They use the generic holes, and they put each recursive call behind an
//! `#[inline(never)]` fence. A virtual call is also a call the compiler cannot inline, so
//! the fence keeps that one property of `dyn` and drops the dispatch. Where the `fence` rows
//! meet the `dyn` rows, the call fence is the mechanism, and the virtual dispatch is not.
//!
//! A number taken from somebody else's run misstates your own build. Re-run this benchmark
//! on your own toolchain, with `cargo bench --bench dyn_fence`. Compare the `dyn`, `gen` and
//! `fence` rows of your own output, because the gap between them depends on the compiler
//! version.
//!
//! Prerequisites: `cata`'s module documentation, for `Holes` and for the algebra a tree
//! fold takes.
use machines::fold::{min, Min};
use machines::iter::from_std;
use machines::machines::Machine;
use std::hint::black_box;
use std::time::Instant;

// ===== the two Holes variants, same shapes as the crate =====
trait HolesDyn<T> {
    fn map_ref<U>(&self, f: &dyn Fn(&T) -> U) -> U;
}
trait HolesGen<T> {
    fn map_ref<U, F: Fn(&T) -> U>(&self, f: F) -> U;
}
impl<T> HolesDyn<T> for Box<T> {
    fn map_ref<U>(&self, f: &dyn Fn(&T) -> U) -> U {
        f(self)
    }
}
impl<T> HolesGen<T> for Box<T> {
    fn map_ref<U, F: Fn(&T) -> U>(&self, f: F) -> U {
        f(self)
    }
}

enum Tree {
    Leaf(i64),
    Node(Box<Tree>, Box<Tree>),
}

fn build(depth: u32) -> Tree {
    if depth == 0 {
        Tree::Leaf(1)
    } else {
        Tree::Node(Box::new(build(depth - 1)), Box::new(build(depth - 1)))
    }
}

// ===== algebras =====
trait Alg {
    fn leaf(&self, n: i64) -> i64;
    fn node(&self, a: i64, b: i64) -> i64;
}
struct Count;
impl Alg for Count {
    #[inline]
    fn leaf(&self, _: i64) -> i64 {
        1
    }
    #[inline]
    fn node(&self, a: i64, b: i64) -> i64 {
        a + b + 1
    }
}
struct Mix;
impl Alg for Mix {
    #[inline]
    fn leaf(&self, n: i64) -> i64 {
        n.wrapping_mul(0x9E3779B97F4A7C15u64 as i64) ^ 0x5bd1e995
    }
    #[inline]
    fn node(&self, a: i64, b: i64) -> i64 {
        (a ^ b.rotate_left(13))
            .wrapping_mul(5)
            .wrapping_add(0xe6546b64)
    }
}

// ===== drivers, same recursion shape as generated fold =====
fn fold_dyn<A: Alg>(t: &Tree, alg: &A) -> i64 {
    match t {
        Tree::Leaf(n) => alg.leaf(*n),
        Tree::Node(l, r) => {
            let a = HolesDyn::map_ref(l, &|c| fold_dyn(c, alg));
            let b = HolesDyn::map_ref(r, &|c| fold_dyn(c, alg));
            alg.node(a, b)
        }
    }
}
fn fold_gen<A: Alg>(t: &Tree, alg: &A) -> i64 {
    match t {
        Tree::Leaf(n) => alg.leaf(*n),
        Tree::Node(l, r) => {
            let a = HolesGen::map_ref(l, |c| fold_gen(c, alg));
            let b = HolesGen::map_ref(r, |c| fold_gen(c, alg));
            alg.node(a, b)
        }
    }
}

fn time<F: FnMut() -> i64>(label: &str, nodes: f64, mut f: F) {
    black_box([f(), f(), f()]); // warmup
    let mut run = || {
        let t0 = Instant::now();
        black_box(f());
        t0.elapsed().as_nanos()
    };
    // Seven runs, written out: each is an effect, in the order written.
    let runs: [u128; 7] = [run(), run(), run(), run(), run(), run(), run()];
    let Some(Min(nanos)) = min().fold_wrapped(from_std(runs)) else {
        unreachable!("seven runs")
    };
    let best = nanos as f64 / 1e9;
    println!(
        "{label:22} {:8.2} ns/node   ({:.1} ms total)",
        best * 1e9 / nodes,
        best * 1e3
    );
}

fn main() {
    let depth = 21; // 2^22 - 1 nodes ≈ 4.2M
    let nodes = (2f64.powi(depth as i32 + 1)) - 1.0;
    let t = build(depth);
    let t = black_box(&t);
    time("dyn / Count", nodes, || fold_dyn(t, &Count));
    time("gen / Count", nodes, || fold_gen(t, &Count));
    time("dyn / Mix", nodes, || fold_dyn(t, &Mix));
    time("gen / Mix", nodes, || fold_gen(t, &Mix));
    // An erased algebra sent through the generic holes: what a trait object costs here.
    let e: &dyn Alg = &Count;
    struct W<'a>(&'a dyn Alg);
    impl Alg for W<'_> {
        #[inline]
        fn leaf(&self, n: i64) -> i64 {
            self.0.leaf(n)
        }
        #[inline]
        fn node(&self, a: i64, b: i64) -> i64 {
            self.0.node(a, b)
        }
    }
    time("gen / dyn-Alg Count", nodes, || fold_gen(t, &W(e)));
    time("fence / Count", nodes, || fold_fence(t, &Count));
    time("fence / Mix", nodes, || fold_fence(t, &Mix));
}

// The call-fence explanation: generic holes, with each recursive call behind a fence.
#[inline(never)]
fn fence_call<A: Alg>(t: &Tree, alg: &A) -> i64 {
    fold_fence(t, alg)
}
fn fold_fence<A: Alg>(t: &Tree, alg: &A) -> i64 {
    match t {
        Tree::Leaf(n) => alg.leaf(*n),
        Tree::Node(l, r) => {
            let a = HolesGen::map_ref(l, |c| fence_call(c, alg));
            let b = HolesGen::map_ref(r, |c| fence_call(c, alg));
            alg.node(a, b)
        }
    }
}
