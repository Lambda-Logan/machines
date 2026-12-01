//! Mutual recursion and the resolver pattern: the relation's own answer
//! scopes `Filter`'s predicate (`scope_prev`).
//!
//! Bindings flow from the sibling fold into the frame, and every algebra
//! still reads `&Env`. No algebra reaches a binding through interior
//! mutability. A `Cell` or a `RefCell` hides a write from the type that
//! declares the scope. This file therefore writes every frame through
//! `ScopedEnv`.
//!
//! A two-sorted fold over `Val` and `Rel` is a catamorphism on each sort.
//! A node's answer comes from its children's answers and from the
//! environment at that node, and from nothing else. `FoldEnv.foldV` and
//! `FoldEnv.foldR` define this fold on a model of the two sorts. Take the
//! resolver algebra (`FoldEnv.resolveAlg`). There, the fold that threads
//! the environment equals a plain catamorphism per sort, and its answer is
//! a function of the environment (`FoldEnv.agreeV`, `FoldEnv.agreeR`). For
//! any other algebra, that agreement is argued, not proved. So is that
//! each is the only such fold.
//! `FoldEnv.WSV` states when a value is well scoped, and `FoldEnv.safeV`
//! proves that a well-scoped value resolves.
//!
//! This file is written as an application is: against `machines::mtd`, in
//! place of std. The first two lines below do that. `docs/mtd.md` explains
//! them. The attribute reaches the nested module `ir`, and the import does
//! not, so `ir` imports the prelude again.
//!
//! Run it with `cargo run --example mutual --features derive`.
//!
//! Prerequisites: `calc2.rs`, and the `cata` module documentation.

#![no_implicit_prelude]
use ::machines::mtd::prelude::*;

use ::machines::mtd::cata::{ScopedEnv, ScopedEnvWith};
use ::machines::mtd::execution::ByHand;

#[::machines::recursive_family]
mod ir {
    use ::machines::mtd::prelude::*;
    pub enum Val {
        // The example builds no `Lit`, and its algebras keep an arm for one.
        #[allow(dead_code)]
        Lit(i64),
        Col(String),
        Add(Box<Val>, Box<Val>),
        Exists(#[recursive(scope)] Box<Rel>),
    }
    pub enum Rel {
        Table(String),
        // The relation comes first, and its answer scopes the predicate: the order is the contract.
        Filter(Box<Rel>, #[recursive(scope_prev)] Box<Val>),
        // The example builds no `Union`, and its algebras keep an arm for one.
        #[allow(dead_code)]
        Union(Vec<Rel>),
    }
}
use ir::*;

/// binding stack: frames are length snapshots (the AbsorbEnv model), written by hand
struct Scopes {
    stack: Vec<Vec<String>, ByHand>,
}
impl ScopedEnv for Scopes {
    type Frame = usize;
    fn enter(&mut self) -> usize {
        self.stack.enter() // plain scope: a marker frame, no bindings
    }
    fn exit(&mut self, saved: usize) {
        self.stack.exit(saved);
    }
}
/// The resolver's entry that carries content: the relation's columns.
/// `Out2` is a `Result`, so this code carries each error across the sort
/// boundary by hand. Two-sorted absorption removes that work, as the
/// contrast in `main` shows. A relation that errors adds an empty frame,
/// and its error travels on in `Out2`.
impl ScopedEnvWith<Result<Vec<String>, String>> for Scopes {
    fn enter_with(&mut self, cols: &Result<Vec<String>, String>) -> usize {
        let saved = self.stack.enter();
        if let Ok(c) = cols {
            self.stack.push(c.clone());
        }
        saved
    }
}
/// enter_with for a plain-Vec Out2 (the absorbing resolver below)
impl ScopedEnvWith<Vec<String>> for Scopes {
    fn enter_with(&mut self, cols: &Vec<String>) -> usize {
        let saved = self.stack.enter();
        self.stack.push(cols.clone());
        saved
    }
}
/// algebras whose Out2 carries no bindings delegate to plain enter
impl ScopedEnvWith<Option<String>> for Scopes {
    fn enter_with(&mut self, _: &Option<String>) -> usize {
        self.enter()
    }
}
impl ScopedEnvWith<String> for Scopes {
    fn enter_with(&mut self, _: &String) -> usize {
        self.enter()
    }
}

fn table_cols(t: &str) -> Vec<String> {
    match t {
        "t" => vec!["a".into(), "b".into()],
        "u" => vec!["c".into()],
        _ => vec![],
    }
}

/// Name resolution: `Out2` is the relation's columns, and `Out1` is a `Result`.
/// `Col` looks for its name across the visible stack. `FoldEnv.safeV` proves that
/// a value well scoped by `FoldEnv.WSV` always finds its name here.
struct Resolve;
impl ValRelFold<Scopes> for Resolve {
    type Out1 = Result<(), String>;
    type Out2 = Result<Vec<String>, String>;
    fn reduce_val<'a>(
        &self,
        env: &Scopes,
        layer: ValLayer<'a, Self::Out1, Self::Out2>,
    ) -> Self::Out1 {
        match layer {
            ValLayer::Lit(_) => Ok(()),
            ValLayer::Col(c) => {
                if env.stack.iter().any(|frame| frame.contains(c)) {
                    Ok(())
                } else {
                    Err(format!("unresolved column: {c}"))
                }
            }
            ValLayer::Add(a, b) => a.and(b),
            ValLayer::Exists(r) => r.map(|_| ()),
        }
    }
    fn reduce_rel<'a>(
        &self,
        _: &Scopes,
        layer: RelLayer<'a, Self::Out1, Self::Out2>,
    ) -> Self::Out2 {
        match layer {
            RelLayer::Table(t) => Ok(table_cols(t)),
            // The weave written by hand: this code carries the predicate's
            // error through the relation's own answer, or the error is lost.
            RelLayer::Filter(cols, pred) => {
                let cols = cols?;
                pred?;
                Ok(cols)
            }
            RelLayer::Union(rs) => {
                // The holes are the crate's `Vec`: the relations, in order (the list contract).
                // The first error stops it, as `collect` into a `Result` does.
                let all: Result<Vec<Vec<String>>, String> = rs.into_iter().collect();
                all.map(|cols| cols.into_iter().flatten().collect())
            }
        }
    }
}

/// render still works: its Out2 = String takes the delegating impl
struct Render;
impl ValRelFold<Scopes> for Render {
    type Out1 = String;
    type Out2 = String;
    fn reduce_val<'a>(&self, _: &Scopes, layer: ValLayer<'a, String, String>) -> String {
        match layer {
            ValLayer::Lit(n) => n.to_string(),
            ValLayer::Col(c) => c.clone(),
            ValLayer::Add(a, b) => format!("({a} + {b})"),
            ValLayer::Exists(r) => format!("exists[{r}]"),
        }
    }
    fn reduce_rel<'a>(&self, _: &Scopes, layer: RelLayer<'a, String, String>) -> String {
        match layer {
            RelLayer::Table(t) => t.clone(),
            RelLayer::Filter(r, p) => format!("{r} where {p}"),
            RelLayer::Union(rs) => rs.join(" union "),
        }
    }
}

fn col(c: &str) -> Val {
    Val::Col(c.into())
}
fn filter(t: &str, p: Val) -> Rel {
    Rel::Filter(Box::new(Rel::Table(t.into())), Box::new(p))
}

fn main() {
    // exists[t where (a + exists[u where (c + b)])]
    // - `a` resolves in t's frame, `c` in u's, and `b` in the outer t frame
    //   (a correlated subquery): the stack search across `scope_prev` frames
    let good = Val::Exists(Box::new(filter(
        "t",
        Val::Add(
            Box::new(col("a")),
            Box::new(Val::Exists(Box::new(filter(
                "u",
                Val::Add(Box::new(col("c")), Box::new(col("b"))),
            )))),
        ),
    )));
    let mut env = Scopes { stack: Vec::new() };
    assert_eq!(good.fold_in2(&mut env, &Resolve), Ok(()));
    assert!(env.stack.is_empty(), "balanced: every frame popped");

    // a column that exists nowhere: the error carries out, env balanced
    let bad = Val::Exists(Box::new(filter("t", col("zz"))));
    let mut env = Scopes { stack: Vec::new() };
    assert_eq!(
        bad.fold_in2(&mut env, &Resolve),
        Err("unresolved column: zz".into())
    );
    assert!(env.stack.is_empty(), "balanced on the error path too");

    // an out-of-scope reference: `c` lives in u's frame, not visible at t
    let leaky = Val::Exists(Box::new(filter("t", col("c"))));
    let mut env = Scopes { stack: Vec::new() };
    assert!(leaky.fold_in2(&mut env, &Resolve).is_err());

    // the delegating-impl path: render is oblivious to binding content
    let mut env = Scopes { stack: Vec::new() };
    let s = good.fold_in2(&mut env, &Render);
    assert_eq!(s, "exists[t where (a + exists[u where (c + b)])]");

    // ===== the contrast: the same resolver, unwoven, through absorption =====
    // `Out2` returns to a plain `Vec<String>`, and the driver carries the
    // predicate's error across the sorts. `Filter` ignores the error, the
    // `Union` collect disappears, and each promote is written once.
    struct ResolveAbs;
    impl ValRelFold<Scopes> for ResolveAbs {
        type Out1 = Result<(), String>;
        type Out2 = Vec<String>;
        fn reduce_val<'a>(
            &self,
            env: &Scopes,
            layer: ValLayer<'a, Self::Out1, Self::Out2>,
        ) -> Self::Out1 {
            match layer {
                ValLayer::Lit(_) => Ok(()),
                ValLayer::Col(c) => {
                    if env.stack.iter().any(|frame| frame.contains(c)) {
                        Ok(())
                    } else {
                        Err(format!("unresolved column: {c}"))
                    }
                }
                ValLayer::Add(a, b) => a.and(b),
                ValLayer::Exists(_) => Ok(()),
            }
        }
        fn reduce_rel<'a>(
            &self,
            _: &Scopes,
            layer: RelLayer<'a, Self::Out1, Self::Out2>,
        ) -> Self::Out2 {
            match layer {
                RelLayer::Table(t) => table_cols(t),
                RelLayer::Filter(cols, _pred) => cols, // errors bubbled already
                RelLayer::Union(rs) => rs.into_iter().flatten().collect(),
            }
        }
    }
    impl ValRelAbsorb<Scopes> for ResolveAbs {
        fn absorbing1(&self, o: &Self::Out1) -> bool {
            o.is_err()
        }
        fn promote_2_to_1(&self, _cols: Self::Out2) -> Self::Out1 {
            unreachable!("Out2 never absorbs (absorbing2 is false)")
        }
        fn promote_1_to_2(&self, _e: Self::Out1) -> Self::Out2 {
            unreachable!("second-sort entry unused in this pass")
        }
    }
    let mut env = Scopes { stack: Vec::new() };
    assert_eq!(good.try_fold_in2(&mut env, &ResolveAbs), Ok(()));
    assert!(env.stack.is_empty());

    let mut env = Scopes { stack: Vec::new() };
    let r = bad.try_fold_in2(&mut env, &ResolveAbs);
    assert_eq!(r, Err("unresolved column: zz".into()));
    assert!(
        env.stack.is_empty(),
        "balanced through the cross-sort bubble"
    );

    println!("resolver: {s}");
    // An answer that crosses the sorts: absorption at the `Rel` sort, and
    // entry at the `Val` sort, so `promote_2_to_1` runs.
    struct FindTable(&'static str);
    impl ValRelFold<Scopes> for FindTable {
        type Out1 = Option<String>;
        type Out2 = Option<String>;
        fn reduce_val<'a>(
            &self,
            _: &Scopes,
            layer: ValLayer<'a, Self::Out1, Self::Out2>,
        ) -> Self::Out1 {
            match layer {
                ValLayer::Lit(_) | ValLayer::Col(_) => None,
                ValLayer::Add(a, b) => a.or(b),
                ValLayer::Exists(r) => r,
            }
        }
        fn reduce_rel<'a>(
            &self,
            _: &Scopes,
            layer: RelLayer<'a, Self::Out1, Self::Out2>,
        ) -> Self::Out2 {
            match layer {
                RelLayer::Table(t) if t == self.0 => Some(t.clone()),
                RelLayer::Table(_) => None,
                RelLayer::Filter(r, p) => r.or(p),
                RelLayer::Union(rs) => rs.into_iter().only_some().first(),
            }
        }
    }
    impl ValRelAbsorb<Scopes> for FindTable {
        fn absorbing2(&self, o: &Self::Out2) -> bool {
            o.is_some() // it absorbs at the `Rel` sort
        }
        // The two `Out` types are the same, so each promote is the identity.
        // The cross-sort laws then reduce to `TwoAbsorb`'s simplest case.
        fn promote_2_to_1(&self, o: Self::Out2) -> Self::Out1 {
            o
        }
        fn promote_1_to_2(&self, o: Self::Out1) -> Self::Out2 {
            o
        }
    }
    let mut env = Scopes { stack: Vec::new() };
    // Entry at `Val`, and `u` sits deep inside a `Rel`. The `Rel` answer
    // leaves through the `Val` entry by `promote_2_to_1`, and `env` stays balanced.
    let found = good.try_fold_in2(&mut env, &FindTable("u"));
    assert_eq!(found, Some("u".to_string()));
    assert!(env.stack.is_empty(), "balanced through the promoted exit");

    println!(
        "mutual: ok  |  scope_prev: ok  |  correlated subquery: ok  |  \
         absorption across sorts: ok  |  promote path: ok  |  balanced: ok"
    );
}
