//! The transformation family: constant folding as a rewrite, through
//! `into_fold`.
//!
//! The rewrite moves each payload, and `Tag` implements no `Clone`, so the
//! compiler proves that no payload is duplicated. The identity rewrite
//! `Rebuild` gives the input tree back, which is the reflection law
//! (`Hylo.reflection`).
//!
//! A rewrite is a catamorphism into the tree type itself. Each node's
//! answer is a new node, built from its children's answers and from
//! nothing else. `Hylo.foldT` defines this fold on a model tree. That it
//! is the only such fold, that is initiality, is argued, not proved.
//! `pair_owned(Rebuild, g)` equals a copy beside the analysis `g`, by the
//! reflection law and `Hylo.banana` (`Hylo.copy-and-analyze`).
//!
//! This file is written as an application is: against `machines::mtd`, in
//! place of std. The first two lines below do that. `docs/mtd.md` explains
//! them. The derive is not std's, so `mtd` does not hold it: it is at the
//! crate root, `::machines::Recursive`, behind the `derive` feature.
//!
//! Run it with `cargo run --example rewrite --features derive`.
//!
//! Prerequisites: `calc2.rs`, and `hylo.rs` for the consuming fold.

#![no_implicit_prelude]
use ::machines::mtd::prelude::*;

use ::machines::mtd::cata::{pair, pair_owned, FoldAlg, IntoFoldAlg, Rebuild};

pub struct Tag(pub String); // deliberately not Clone

#[derive(::machines::Recursive)]
enum Expr {
    Lit(i64),
    Add(Box<Expr>, Box<Expr>),
    Note(Tag, Box<Expr>),
}

fn lit(n: i64) -> Expr {
    Expr::Lit(n)
}
fn add(a: Expr, b: Expr) -> Expr {
    Expr::Add(Box::new(a), Box::new(b))
}

/// Constant folding: Add(Lit, Lit) -> Lit; everything else rebuilt,
/// payloads reused by move.
struct ConstFold;
impl IntoFoldAlg<Expr, ()> for ConstFold {
    type Out = Expr;
    fn reduce(&self, _: &(), layer: ExprLayerOwned<Expr>) -> Expr {
        match layer {
            ExprLayerOwned::Lit(n) => Expr::Lit(n),
            ExprLayerOwned::Add(Expr::Lit(a), Expr::Lit(b)) => Expr::Lit(a + b),
            ExprLayerOwned::Add(a, b) => add(a, b),
            ExprLayerOwned::Note(t, e) => Expr::Note(t, Box::new(e)), // the `Tag` moves
        }
    }
}

struct Render;
impl IntoFoldAlg<Expr, ()> for Render {
    type Out = String;
    fn reduce(&self, _: &(), layer: ExprLayerOwned<String>) -> String {
        match layer {
            ExprLayerOwned::Lit(n) => n.to_string(),
            ExprLayerOwned::Add(a, b) => format!("({a} + {b})"),
            ExprLayerOwned::Note(Tag(t), e) => format!("{t}:{e}"),
        }
    }
}

fn expr() -> Expr {
    Expr::Note(
        Tag("k".into()),
        Box::new(add(add(lit(1), lit(2)), add(lit(3), lit(4)))),
    )
}

/// A borrowed analysis: the node count of the input tree.
struct Size;
impl FoldAlg<Expr, ()> for Size {
    type Out = usize;
    fn reduce<'a>(&self, _: &(), layer: ExprLayer<'a, usize>) -> usize
    where
        Expr: 'a,
    {
        match layer {
            ExprLayer::Lit(_) => 1,
            ExprLayer::Add(a, b) => 1 + a + b,
            ExprLayer::Note(_, e) => 1 + e,
        }
    }
}

fn main() {
    // The reflection law: the identity rewrite is the identity (`Hylo.reflection`).
    let same = expr().into_fold(&(), &Rebuild);
    assert_eq!(same.into_fold(&(), &Render), expr().into_fold(&(), &Render));

    // A mixed pair: a rewrite and an analysis in one consuming traversal,
    // with no duplication. The analysis reads the input tree, which holds
    // 8 nodes, and the rewrite consumes it.
    let (folded2, input_size) = expr().into_fold(&(), &pair_owned(ConstFold, Size));
    assert_eq!(input_size, 8);
    assert_eq!(folded2.into_fold(&(), &Render), "k:10");

    // A nested pair across the owned and borrowed boundary: one pass, one
    // rewrite, and two analyses.
    let (folded3, (n1, n2)) = expr().into_fold(&(), &pair_owned(ConstFold, pair(Size, Size)));
    assert_eq!((n1, n2), (8, 8));
    assert_eq!(folded3.into_fold(&(), &Render), "k:10");

    // The copy-and-analyse law at run time: `pair_owned(Rebuild, g)` gives a
    // copy of the tree beside `g`'s answer (`Hylo.copy-and-analyze`).
    let (copy, n) = expr().into_fold(&(), &pair_owned(Rebuild, Size));
    assert_eq!(
        (copy.into_fold(&(), &Render), n),
        (expr().into_fold(&(), &Render), 8)
    );

    let folded = expr().into_fold(&(), &ConstFold); // the tree is consumed, the `Tag` moves
    let shown = folded.into_fold(&(), &Render); // consumed a second time
    assert_eq!(shown, "k:10"); // one pass folds (1+2) to 3, (3+4) to 7, 3+7 to 10
    println!("rewrite: {shown}");
}
