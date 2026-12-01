//! The crate's macros compile in a module that has no prelude and no glob import.
//!
//! Application code written against `machines::mtd` starts with
//! `#![no_implicit_prelude]`. A macro that writes a bare `Sized`, `Fn`, `From` or
//! `core::` into such a module does not compile there. Every name a macro writes
//! must be a full path. This file imports only the names its own types mention,
//! so a bare name in any macro's output fails to build here.
#![no_implicit_prelude]
#![allow(dead_code)]

use ::machines::mtd::boxed::Box;
use ::machines::mtd::clone::Clone;
use ::machines::mtd::cmp::{Eq, PartialEq};
use ::machines::mtd::marker::Copy;
use ::machines::mtd::string::String;
use ::machines::mtd::vec::Vec;

#[derive(::machines::Recursive)]
enum Expr {
    Lit(i64),
    Add(Box<Expr>, Box<Expr>),
    Many(Vec<Expr>),
    Named { name: String, body: Box<Expr> },
}

// The parameter `T` has the name that the layer's own parameter had once. The generated
// names start with `__Machines`, so the two names do not clash.
#[derive(::machines::Recursive)]
enum Tree<T> {
    Leaf(T),
    Node(Box<Tree<T>>, Box<Tree<T>>),
}

struct Leaves;
impl<T> ::machines::mtd::cata::FoldAlg<Tree<T>, ()> for Leaves {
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
impl<T: 'static> ::machines::mtd::cata::IntoFoldAlg<Tree<T>, ()> for Leaves {
    type Out = usize;
    fn reduce(&self, _: &(), layer: TreeLayerOwned<T, usize>) -> usize {
        match layer {
            TreeLayerOwned::Leaf(_) => 1,
            TreeLayerOwned::Node(l, r) => l + r,
        }
    }
}

#[::machines::recursive_family]
mod ir {
    use ::machines::mtd::boxed::Box;
    use ::machines::mtd::string::String;
    use ::machines::mtd::vec::Vec;
    pub enum Val {
        Lit(i64),
        Col(String),
        Add(Box<Val>, Box<Val>),
        Exists(#[recursive(scope)] Box<Rel>),
    }
    pub enum Rel {
        Table(String),
        Filter(Box<Rel>, #[recursive(scope_prev)] Box<Val>),
        Union(Vec<Rel>),
    }
}

// A parameter with a default, a conditional variant and raw names. Each one changes the
// generated code, and the changed code also names nothing that the prelude gives.
#[derive(::machines::Recursive)]
enum Defaulted<T = u32> {
    Leaf(T),
    Node(Box<Defaulted<T>>),
}

#[::machines::recursive_family]
#[allow(non_camel_case_types)]
mod conditional {
    use ::machines::mtd::boxed::Box;
    pub enum r#type {
        Lit(i64),
        #[cfg(any())]
        Gone(Box<r#match>),
        Sub(Box<r#match>),
    }
    pub enum r#match {
        Nil,
        Val(Box<r#type>),
    }
}

#[derive(::machines::Wysiwyg, Clone)]
struct Reading {
    sensor: u32,
    label: String,
}

#[derive(::machines::Finite, Clone, Copy, PartialEq, Eq)]
enum Level {
    Low,
    High,
}

struct Shared<T>(T);
impl<T> ::machines::mtd::ops::Deref for Shared<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}
::machines::mtd::cata::deref_holes! { [T] Shared<T> }

struct Countdown(u32);
::machines::mtd::faucet_by_pull! { [] Countdown => u32, ::machines::mtd::execution::Plain; }
impl ::machines::mtd::iter::Iterator for Countdown {
    fn next(
        &mut self,
        _: ::machines::mtd::sealing::Sealed,
    ) -> ::machines::mtd::option::Option<u32> {
        self.0 = self.0.checked_sub(1)?;
        ::machines::mtd::option::Option::Some(self.0)
    }
}

#[test]
fn the_macros_need_no_prelude() {
    let left: Vec<u32> = ::machines::mtd::iter::Iterator::collect(Countdown(3));
    ::core::assert_eq!(left, ::machines::vec![2, 1, 0]);
}

#[test]
fn a_generic_tree_folds_with_no_prelude() {
    let t = Tree::Node(
        Box::new(Tree::Leaf('a')),
        Box::new(Tree::Node(
            Box::new(Tree::Leaf('b')),
            Box::new(Tree::Leaf('c')),
        )),
    );
    ::core::assert_eq!(t.fold(&(), &Leaves), 3);
    ::core::assert_eq!(t.into_fold(&(), &Leaves), 3);
}
