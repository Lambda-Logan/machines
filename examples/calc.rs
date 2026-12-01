//! The first `cata` example: fold an arithmetic expression tree.
//!
//! It runs four folds over one tree. The first evaluates it. The second
//! evaluates and prints it in one traversal. The third runs the same two
//! algebras at an environment neither reads. The fourth runs an algebra
//! chosen at run time, behind `Box<dyn FoldAlg>`.
//!
//! One fold over a whole tree is a catamorphism: each node's value comes
//! from its children's values and from nothing else. `Hylo.foldT` defines
//! this fold on a model tree. That it is the only such fold, that is
//! initiality, is argued, not proved.
//!
// ste-exception(10): "banana-split" is the law's name in the literature and in `agda/`; a paraphrase loses the citation.
//! Two algebras in one traversal is the banana-split law (`Hylo.banana`).
//! The law also holds for every pair of algebras that read `&Env`
//! (`FoldEnv.bananaV`, `FoldEnv.bananaR`).
//!
// ste-exception(15): `BOILERPLATE` names a marker written in this file, so the prose must match it.
//! This file writes by hand what `#[derive(Recursive)]` generates. The
//! section marked BOILERPLATE is the part the derive writes for you.
//! Read `calc2.rs` for the same tree with the derive. Read this file only
//! if you need a tree type the derive cannot handle.
//!
//! This file is written as an application is: against `machines::mtd`, in
//! place of std. The first two lines below do that. `docs/mtd.md` explains
//! them.
//!
//! Run it with `cargo run --example calc`.
//!
//! Prerequisites: none.

#![no_implicit_prelude]
use ::machines::mtd::prelude::*;

use ::machines::mtd::cata::{at_any, pair, FoldAlg, Recursive};

// ---- the consumer's IR ----
enum Expr {
    Lit(i64),
    Add(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
}

// readable constructors for the demo
fn lit(n: i64) -> Expr {
    Expr::Lit(n)
}
fn add(a: Expr, b: Expr) -> Expr {
    Expr::Add(Box::new(a), Box::new(b))
}
fn mul(a: Expr, b: Expr) -> Expr {
    Expr::Mul(Box::new(a), Box::new(b))
}

// ==== BOILERPLATE (derive-target): pattern functor + unzip + driver ====

/// One level of Expr with children replaced by `T`; payloads borrowed.
enum ExprLayer<'a, T> {
    Lit(&'a i64),
    Add(T, T),
    Mul(T, T),
}

impl Recursive for Expr {
    type Layer<'a, T> = ExprLayer<'a, T>;
    fn unzip<'a, A, B>(layer: ExprLayer<'a, (A, B)>) -> (ExprLayer<'a, A>, ExprLayer<'a, B>)
    where
        Self: 'a,
    {
        match layer {
            ExprLayer::Lit(n) => (ExprLayer::Lit(n), ExprLayer::Lit(n)),
            ExprLayer::Add((a1, a2), (b1, b2)) => (ExprLayer::Add(a1, b1), ExprLayer::Add(a2, b2)),
            ExprLayer::Mul((a1, a2), (b1, b2)) => (ExprLayer::Mul(a1, b1), ExprLayer::Mul(a2, b2)),
        }
    }
}

/// The per-IR driver. No binders in arithmetic, so no scope motion:
/// this is the whole bracketed skeleton for this IR.
fn fold<Env: ?Sized, A: FoldAlg<Expr, Env> + ?Sized>(a: &A, env: &Env, e: &Expr) -> A::Out {
    match e {
        Expr::Lit(n) => a.reduce(env, ExprLayer::Lit(n)),
        Expr::Add(x, y) => {
            let x = fold(a, env, x);
            let y = fold(a, env, y);
            a.reduce(env, ExprLayer::Add(x, y))
        }
        Expr::Mul(x, y) => {
            let x = fold(a, env, x);
            let y = fold(a, env, y);
            a.reduce(env, ExprLayer::Mul(x, y))
        }
    }
}

// ==== the passes themselves, one match each ====

struct Eval;
impl FoldAlg<Expr, ()> for Eval {
    type Out = i64;
    fn reduce<'a>(&self, _: &(), layer: ExprLayer<'a, i64>) -> i64
    where
        Expr: 'a,
    {
        match layer {
            ExprLayer::Lit(n) => *n,
            ExprLayer::Add(a, b) => a + b,
            ExprLayer::Mul(a, b) => a * b,
        }
    }
}

struct Show;
impl FoldAlg<Expr, ()> for Show {
    type Out = String;
    fn reduce<'a>(&self, _: &(), layer: ExprLayer<'a, String>) -> String
    where
        Expr: 'a,
    {
        match layer {
            ExprLayer::Lit(n) => n.to_string(),
            ExprLayer::Add(a, b) => format!("({a} + {b})"),
            ExprLayer::Mul(a, b) => format!("({a} * {b})"),
        }
    }
}

fn main() {
    // (1 + 2*3) * (4 + 5)
    let e = mul(add(lit(1), mul(lit(2), lit(3))), add(lit(4), lit(5)));

    // one pass:
    assert_eq!(fold(&Eval, &(), &e), 63);

    // ste-exception(10): "banana-split" is the law's name in the literature and in `agda/`; a paraphrase loses the citation.
    // Two passes in one traversal, by the banana-split law (`Hylo.banana`):
    let (v, s) = fold(&Eval.pair(Show), &(), &e);
    println!("{s} = {v}");

    // weakening: the same algebras run unchanged at any environment
    let (v2, _) = fold(&pair(at_any(Eval), at_any(Show)), &"unused env", &e);
    assert_eq!(v2, 63);

    // An algebra behind a trait object: the pass is chosen at run time.
    let pass: Box<dyn FoldAlg<Expr, (), Out = i64>> = Box::new(Eval);
    assert_eq!(fold(pass.as_ref(), &(), &e), 63);

    println!("ok");
}
