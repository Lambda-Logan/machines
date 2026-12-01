//! The bracketed pattern over a hash-consed arena: a handle IR, with
//! `Recursive` written by hand.
//!
//! The `cata::Hole` documentation requires this form, in its section
//! "Owning and denoting".
//!
//! A handle denotes its child, and it does not own it. It therefore
//! implements the two traits a handle can implement: `Hole` for the shape,
//! and `HolesIn` for access through the arena. It implements none of the
//! owning family (`Holes`, `HolesMove`, `HolesWrap`), because no handle
//! meets those obligations. `Layer<'a, T>` borrows each payload from the
//! arena, `unzip` reads the shape alone, and [`Pair`] needs no extra code.
//!
//! A fold over the arena is still a catamorphism: each node's answer comes
//! from its children's answers. The handle states only where a child
//! lives. `Hylo.foldT` defines this fold on a model tree. That a fold over
//! shared handles equals `Hylo.foldT` over the tree they denote is argued,
//! not proved. `unzip` reads the shape alone, so two algebras pair in one
//! traversal with no condition on either one (`Hylo.banana`).
//!
//! This file is written as an application is: against `machines::mtd`, in
//! place of std. The first two lines below do that. `docs/mtd.md` explains
//! them.
//!
//! Run it with `cargo run --example arena`.
//!
//! Prerequisites: `calc.rs`, `mutual.rs` for `ScopedEnv`, and the `cata`
//! module documentation.

#![no_implicit_prelude]
use ::machines::mtd::prelude::*;

use ::machines::mtd::cata::{FoldAlg, Hole, HolesIn, Recursive, ScopeGuard, ScopedEnv};
use ::machines::mtd::execution::ByHand;
use ::machines::mtd::ops::ControlFlow;

/// the handle: a child is an index; the nodes live in the arena
#[derive(Clone, Copy)]
pub struct Rel(pub u32);

pub enum RelNode {
    Scan(u32),
    Filter(Rel, u32),
    Union(Rel, Rel),
    /// a binder: its child folds one scope deeper
    Exists(Rel),
}

pub struct Arena(pub Vec<RelNode>);

/// The binders in scope, as a stack written by hand.
///
/// A stack written by hand claims nothing about the arrival. Each binder holds its depth,
/// and the deepest is the largest.
pub type Binders = Vec<u32, ByHand>;

impl Arena {
    fn node(&self, r: Rel) -> &RelNode {
        &self.0[r.0 as usize]
    }
}

// The crate's own traits: the shape from `Hole`, and access through the
// arena from `HolesIn`. These are the two parts a handle can provide.
// `Holes`, `HolesMove` and `HolesWrap` stay unimplemented here, and no
// handle can implement them.
impl Hole<RelNode> for Rel {
    type Mapped<U> = U;
    fn unzip_with<P, A, B>(m: P, split: &dyn Fn(P) -> (A, B)) -> (A, B) {
        split(m)
    }
}
impl HolesIn<RelNode, Arena> for Rel {
    fn map_ref_in<U>(&self, ar: &Arena, f: &dyn Fn(&RelNode) -> U) -> U {
        f(ar.node(*self))
    }
    fn map_ref_until_in<B, U>(
        &self,
        ar: &Arena,
        f: &dyn Fn(&RelNode) -> ControlFlow<B, U>,
    ) -> ControlFlow<B, U> {
        f(ar.node(*self))
    }
}

/// the borrowed view the fold walks: arena + root, `Copy`-cheap
#[derive(Clone, Copy)]
pub struct At<'ar> {
    ar: &'ar Arena,
    root: Rel,
}

/// The layer written by hand: each payload is borrowed from the arena.
pub enum RelLayer<'a, T> {
    Scan(&'a u32),
    Filter(T, &'a u32),
    Union(T, T),
    Exists(T),
}

impl<'ar> Recursive for At<'ar> {
    type Layer<'a, T>
        = RelLayer<'a, T>
    where
        Self: 'a;
    // The shape alone, with no arena: this is the part of `Hole` that a
    // handle can provide.
    fn unzip<'a, A, B>(layer: RelLayer<'a, (A, B)>) -> (RelLayer<'a, A>, RelLayer<'a, B>)
    where
        Self: 'a, // the E0195 note on the trait: restate this bound
    {
        match layer {
            RelLayer::Scan(t) => (RelLayer::Scan(t), RelLayer::Scan(t)),
            RelLayer::Filter((a, b), p) => (RelLayer::Filter(a, p), RelLayer::Filter(b, p)),
            RelLayer::Union((a1, b1), (a2, b2)) => {
                (RelLayer::Union(a1, a2), RelLayer::Union(b1, b2))
            }
            RelLayer::Exists((a, b)) => (RelLayer::Exists(a), RelLayer::Exists(b)),
        }
    }
}

/// The hand-written driver. The arena is one of its parameters, so the
/// driver reads each child through the arena instead of owning it.
fn cata<'ar, A>(at: At<'ar>, alg: &A) -> A::Out
where
    A: FoldAlg<At<'ar>, ()>,
{
    // Access goes through the crate's own trait: the handle reaches its
    // node by `map_ref_in(ar, ..)`, with no ambient state and no `Holes`.
    at.root.map_ref_in(at.ar, &|node| {
        let layer = match node {
            RelNode::Scan(t) => RelLayer::Scan(t),
            RelNode::Filter(r, p) => RelLayer::Filter(
                cata(
                    At {
                        ar: at.ar,
                        root: *r,
                    },
                    alg,
                ),
                p,
            ),
            RelNode::Union(a, b) => RelLayer::Union(
                cata(
                    At {
                        ar: at.ar,
                        root: *a,
                    },
                    alg,
                ),
                cata(
                    At {
                        ar: at.ar,
                        root: *b,
                    },
                    alg,
                ),
            ),
            RelNode::Exists(r) => RelLayer::Exists(cata(
                At {
                    ar: at.ar,
                    root: *r,
                },
                alg,
            )),
        };
        alg.reduce(&(), layer)
    })
}

/// The scoped driver: the same shape, with `ScopeGuard` bracketing the
/// binder. This is the second part of the routing note's claim.
/// The env is a bare `Vec<u32, ByHand>` (a stack written by hand) via the crate's
/// [`ScopedEnv`] impl; each binder pushes its depth.
fn cata_in<'ar, A>(at: At<'ar>, env: &mut Binders, alg: &A) -> A::Out
where
    A: FoldAlg<At<'ar>, Binders>,
{
    let layer = match at.ar.node(at.root) {
        RelNode::Scan(t) => RelLayer::Scan(t),
        RelNode::Filter(r, p) => RelLayer::Filter(
            cata_in(
                At {
                    ar: at.ar,
                    root: *r,
                },
                env,
                alg,
            ),
            p,
        ),
        RelNode::Union(a, b) => RelLayer::Union(
            cata_in(
                At {
                    ar: at.ar,
                    root: *a,
                },
                env,
                alg,
            ),
            cata_in(
                At {
                    ar: at.ar,
                    root: *b,
                },
                env,
                alg,
            ),
        ),
        RelNode::Exists(r) => RelLayer::Exists({
            // The order here is the contract. A push before the snapshot
            // records the grown stack, so the binding outlives its frame
            // and an outer `Scan` reads a binder out of scope. Take the
            // snapshot first, and push the binding after it. The balance
            // assertion in `main` fails where the push comes first.
            // `ScopedEnvWith::enter_with` packages this order as one call.
            let saved = ScopedEnv::enter(env);
            let depth = env.iter().copied().max().unwrap_or(0) + 1;
            env.push(depth); // the binding enters inside the frame
            let mut g = ScopeGuard::from_frame(&mut *env, saved);
            cata_in(
                At {
                    ar: at.ar,
                    root: *r,
                },
                g.env(),
                alg,
            )
        }),
    };
    alg.reduce(&*env, layer)
}

struct Count;
impl<'ar> FoldAlg<At<'ar>, ()> for Count {
    type Out = usize;
    fn reduce<'a>(&self, _: &(), layer: RelLayer<'a, usize>) -> usize
    where
        At<'ar>: 'a,
    {
        match layer {
            RelLayer::Scan(_) => 1,
            RelLayer::Filter(n, _) | RelLayer::Exists(n) => n + 1,
            RelLayer::Union(a, b) => a + b + 1,
        }
    }
}

struct Depth;
impl<'ar> FoldAlg<At<'ar>, ()> for Depth {
    type Out = usize;
    fn reduce<'a>(&self, _: &(), layer: RelLayer<'a, usize>) -> usize
    where
        At<'ar>: 'a,
    {
        match layer {
            RelLayer::Scan(_) => 1,
            RelLayer::Filter(d, _) | RelLayer::Exists(d) => d + 1,
            RelLayer::Union(a, b) => a.max(b) + 1,
        }
    }
}

/// The binder depth at each `Scan`, read from the environment's scope stack.
struct MaxBinders;
impl<'ar> FoldAlg<At<'ar>, Binders> for MaxBinders {
    type Out = usize;
    fn reduce<'a>(&self, env: &Binders, layer: RelLayer<'a, usize>) -> usize
    where
        At<'ar>: 'a,
    {
        match layer {
            RelLayer::Scan(_) => env.iter().copied().max().unwrap_or(0) as usize,
            RelLayer::Filter(n, _) | RelLayer::Exists(n) => n,
            RelLayer::Union(a, b) => a.max(b),
        }
    }
}

fn main() {
    // hash-consed by hand: Scan shared by both Union arms
    let ar = Arena(vec![
        RelNode::Scan(0),               // 0
        RelNode::Filter(Rel(0), 7),     // 1  (shares node 0)
        RelNode::Union(Rel(1), Rel(0)), // 2 (shares node 0 again)
    ]);
    let at = At {
        ar: &ar,
        root: Rel(2),
    };

    // One pass, two algebras: `Pair` works because `unzip` reads the shape alone.
    let (count, depth) = cata(at, &Count.pair(Depth));
    assert_eq!(count, 4, "a shared node is counted once per path");
    assert_eq!(depth, 3);

    // The scoped driver: exists[ union(filter(scan), exists[scan]) ]
    let ar2 = Arena(vec![
        RelNode::Scan(0),               // 0
        RelNode::Filter(Rel(0), 7),     // 1
        RelNode::Exists(Rel(0)),        // 2  (inner binder, shares 0)
        RelNode::Union(Rel(1), Rel(2)), // 3
        RelNode::Exists(Rel(3)),        // 4  (outer binder)
    ]);
    let mut env: Binders = Vec::new();
    let deepest = cata_in(
        At {
            ar: &ar2,
            root: Rel(4),
        },
        &mut env,
        &MaxBinders,
    );
    assert_eq!(deepest, 2, "inner Scan sees two binders, outer path one");
    assert!(env.is_empty(), "balanced — the guard, over an arena");

    println!(
        "arena cata: count={count} depth={depth} binders={deepest}  |  \
         owning family absent, HolesIn present  |  guard balanced"
    );
}
