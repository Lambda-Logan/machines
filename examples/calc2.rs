//! `#[derive(Recursive)]` generates a fold that borrows the tree.
//!
//! The fold lends each payload by reference (`ExprLayer::Lit` holds a
//! `&'a i64`), so a payload needs no `Clone` and no `Comonoid`. The tree is
//! still usable after the fold. `Pair` therefore works on a payload that no
//! code can duplicate.
//!
//! `deref_holes!` accepts your own pointer type as a child position. It
//! needs one `Deref` impl and one macro call.
//!
//! Rust is affine: a value may be dropped, and it may not be copied for
//! free. Copying is therefore a capability, and `base::Comonoid` names it.
//! A `Comonoid` type can copy a value on purpose. A lawful copy, one that
//! keeps the counit laws, is unique where it exists (`Comonoid.dup-unique`). A borrowed fold asks for no copy at
//! all, so it needs neither.
//!
// ste-exception(10): "banana-split" is the law's name in the literature and in `agda/`; a paraphrase loses the citation.
//! Two algebras also run in one traversal, by the banana-split law
//! (`Hylo.banana`). The law holds for every pair of algebras that read
//! `&Env` (`FoldEnv.bananaV`, `FoldEnv.bananaR`).
//!
//! This file is written as an application is: against `machines::mtd`, in
//! place of std. The first two lines below do that. `docs/mtd.md` explains
//! them. The derive is not std's, so `mtd` does not hold it. It is at the
//! crate root, behind the `derive` feature: `::machines::Recursive`.
//! `deref_holes!` is in `mtd::cata`, beside the `Holes` trait it implements.
//!
//! Run it with `cargo run --example calc2 --features derive`.
//!
//! Prerequisites: `calc.rs`.

#![no_implicit_prelude]
use ::machines::mtd::prelude::*;

use ::machines::mtd::cata::{deref_holes, FoldAlg};
use ::machines::mtd::fold::sum;
use ::machines::mtd::ops::Deref;

// A user's own pointer type: implement `Deref`, and invoke the macro once.
// The derive then accepts the type as a hole.
pub struct P<T>(Box<T>);
impl<T> Deref for P<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}
deref_holes! { [T] P<T> }

#[derive(::machines::Recursive)]
enum Expr {
    Lit(i64),
    Add(Box<Expr>, Box<Expr>),
    Neg(P<Expr>),                    // custom pointer hole
    Sum(Vec<Expr>),                  // n-ary hole
    Note(String, Option<Box<Expr>>), // borrowed payload + optional hole
}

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
            ExprLayer::Neg(a) => -a,
            // The operands, in order: the hole is the crate's `Vec`, the list contract.
            ExprLayer::Sum(xs) => sum().fold(xs).0,
            ExprLayer::Note(_, e) => e.unwrap_or(0),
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
            ExprLayer::Neg(a) => format!("-{a}"),
            ExprLayer::Sum(xs) => format!("sum[{}]", xs.join(", ")),
            // keeping the payload is the algebra's decision, paid here:
            ExprLayer::Note(s, e) => format!("{s}:{}", e.unwrap_or_default()),
        }
    }
}

// The `Comonoid` question, answered: a payload that implements no `Clone`,
// folded with `Pair`. Both algebras read `&Opaque`, and nothing is copied.
pub struct Opaque(pub u8);

#[derive(::machines::Recursive)]
enum Tagged {
    Tip(Opaque),
    Two(Box<Tagged>, Box<Tagged>),
}

struct Count;
impl FoldAlg<Tagged, ()> for Count {
    type Out = usize;
    fn reduce<'a>(&self, _: &(), layer: TaggedLayer<'a, usize>) -> usize
    where
        Tagged: 'a,
    {
        match layer {
            TaggedLayer::Tip(_) => 1,
            TaggedLayer::Two(a, b) => a + b,
        }
    }
}
struct MaxTag;
impl FoldAlg<Tagged, ()> for MaxTag {
    type Out = u8;
    fn reduce<'a>(&self, _: &(), layer: TaggedLayer<'a, u8>) -> u8
    where
        Tagged: 'a,
    {
        match layer {
            TaggedLayer::Tip(o) => o.0,
            TaggedLayer::Two(a, b) => a.max(b),
        }
    }
}

fn main() {
    let lit = |n| Expr::Lit(n);
    let add = |a, b| Expr::Add(Box::new(a), Box::new(b));

    // note:"x" (-(1 + 2) + sum[3, 4])
    let e = Expr::Note(
        "x".into(),
        Some(Box::new(add(
            Expr::Neg(P(Box::new(add(lit(1), lit(2))))),
            Expr::Sum(vec![lit(3), lit(4)]),
        ))),
    );

    let (v, s) = e.fold(&(), &Eval.pair(Show)); // tree still alive after
    println!("{s} = {v}");
    assert_eq!(v, 4);
    let v2 = e.fold(&(), &Eval); // fold again: it borrows
    assert_eq!(v2, 4);

    // a non-Clone payload works with Pair
    let t = Tagged::Two(
        Box::new(Tagged::Tip(Opaque(3))),
        Box::new(Tagged::Two(
            Box::new(Tagged::Tip(Opaque(9))),
            Box::new(Tagged::Tip(Opaque(5))),
        )),
    );
    assert_eq!(t.fold(&(), &Count.pair(MaxTag)), (3, 9));
    println!("ok: zero clones, zero Comonoid, tree survives, custom pointer works");
}
