//! # `data` — map inside a container
//!
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::data::{map_in_place, MapFn, MapOnce};
//! assert_eq!(Some(2).fmap_once(|x| x + 1), Some(3)); // at most one call: FnOnce
//! assert_eq!(vec![1, 2].fmap(|x| x * 10), vec![10, 20]); // many calls: Fn
//! let mut xs = [1, 2, 3];
//! map_in_place(&mut xs, |x| *x *= 2);
//! assert_eq!(xs, [2, 4, 6]);
//! ```
//!
//! * [`MapOnce`]: a container with at most one slot (`Option`, `Result`, `Box`); the
//!   closure runs at most once, so it may be `FnOnce`.
//! * [`MapFn`]: a container with many slots (`Vec`, arrays); the closure is `Fn`.
//! * [`map_in_place`]: change each slot of a slice where it stands.
//!
//! # Laws
// ste-exception(4): the gloss for "graded functor" is quoted from docs/style.md, section 4.
//! [`MapOnce`] and [`MapFn`] are graded functors. A functor is graded by how many times it
//! calls the closure. That grading is argued, not proved. For a pure map of a container, the
//! identity and composition laws, and that a map keeps the shape, are proved (`Holes.map-id`,
//! `Holes.map-∘`, `Holes.map-shape`). [`Zip`] is read as the monoidal
//! presentation of an applicative, with no boxes. That reading is argued, not proved. The
//! tests `zip_associativity_and_bounds` and `pointed_units` check associativity and the unit
//! on a few values.
//!
//! # Limits
//! This module holds the graded consuming functors, the lawful in-place map, and the
//! box-free monoidal (`zip`) presentation of an applicative. The pushed encoding of a stream
//! that lived here (`Visit`, `FromIter`, `Promises`, `accumulate`) is now
//! [`crate::push_based`].
//!
//! One limit is the module's own reason to exist. A stream with a contract already iterates,
//! maps and collects. Whether the functors and [`Zip`] are redundant with that chain is an
//! open question. Nothing here is deleted until the question is ruled on.

extern crate alloc;
use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::base::Comonoid;

// ---- internal impl macros: collapse the mechanical functor families ----

/// Single-slot functor: one `.map`-style method yields MapFn + MapOnce.
/// Caller supplies the output type constructor as a closure over `B`.
macro_rules! functor1 {
    ($src:ty => $dst:ty, $map:ident, <$($p:ident),*>) => {
        impl<A $(, $p)*> MapFn<A> for $src {
            type Output<B> = $dst;
            fn fmap<B>(self, f: impl Fn(A) -> B) -> Self::Output<B> { self.$map(f) }
        }
        impl<A $(, $p)*> MapOnce<A> for $src {
            fn fmap_once<B>(self, f: impl FnOnce(A) -> B) -> Self::Output<B> { self.$map(f) }
        }
    };
}

/// Sequence functor: MapFn via `into_iter().map().collect()`.
macro_rules! functor_seq {
    ($src:ty => $dst:ty) => {
        impl<A> MapFn<A> for $src {
            type Output<B> = $dst;
            fn fmap<B>(self, f: impl Fn(A) -> B) -> Self::Output<B> {
                self.into_iter().map(f).collect()
            }
        }
    };
}

// ====================== Graded consuming functors ======================
//
// Foreclosed: one Functor trait with a uniform closure bound (the
// `higher`-crate design, `F: Fn(A) -> B` everywhere). The uniform bound
// requires too much: it makes `Option`'s fmap strictly weaker than
// `std::option::Option::map`, which takes `FnOnce`. The closure grade is
// the comonoid requirement on the mapping function's captures, and it
// varies per instance, so it must live per trait, not per method.
// Two grades: `FnOnce` where there is at most one slot, `Fn` where there
// may be many. `FnMut` is not a grade here: a closure with state of its
// own is a step with memory, which is a machine's (`machines::Mealy`).
// Two traits, ratified over a single grade-indexed trait for simplicity;
// a grade-generic bridge is additive later.

/// Refines [`MapFn`] for a container with one element slot at most.
///
/// The map runs at most once, so the strongest caller interface is sound:
/// `FnOnce`, a closure that consumes its captures.
///
/// # Laws
/// * identity and composition, as in [`MapFn`], for `fmap_once`.
/// * coherence with the supertrait: `x.fmap_once(f) == x.fmap(f)` whenever
///   `f` is `Fn`. The grades agree where both apply.
///
// ste-exception(20): rule 20's heading list has no place for design justification, and the
// reason for the method's name belongs with the method, below its laws.
/// # Design
/// The method is `fmap`, not `map`. An extension trait's `map` loses to an
/// inherent method (`Option::map`, `Iterator::map`) during method
/// resolution. The call then runs code the caller did not intend, with no
/// diagnostic.
pub trait MapOnce<A>: MapFn<A> {
    /// Map with a closure that may consume its captures.
    ///
    /// The name differs from `fmap` by the precedent of the `Fn` hierarchy
    /// (`call_once`, `call_mut`): one name across the grades makes every
    /// call site ambiguous. Coherence rules out subsumption by a blanket
    /// impl. With `A` as a trait parameter, a downstream crate can
    /// instantiate it with a local type over a foreign carrier. The
    /// overlap is real.
    ///
    /// Subsumption is therefore a supertrait bound: every `MapOnce`
    /// carrier is a `MapFn` carrier (`Fn: FnOnce`). The bound enforces it,
    /// and one small manual impl per type discharges it. The only impls
    /// this forecloses are the unlawful ones. On a carrier with one slot
    /// at most, the two graded behaviours are extensionally equal.
    fn fmap_once<B>(self, f: impl FnOnce(A) -> B) -> Self::Output<B>;
}

/// Functor whose map runs in sequence, and may run many times.
///
/// The `Fn` grade requires that the captures survive repeated calls, which
/// is a comonoid condition on the environment. `Fn` calls the closure
/// through a shared reference, and it does not prevent interior
/// mutability: a closure that owns a `Cell` can count its calls. So the
/// laws hold only for a closure whose answer depends on its argument
/// alone. The crate requires that separately, and the compiler does not
/// check it.
///
/// # Laws
/// Identity and composition, as in [`MapOnce`].
///
/// # Design
/// The trait is not object-safe: `fmap<B>` is generic and `Output<B>` is a
/// GAT, so there is no `dyn MapFn`. That is inherent to a functor which
/// changes the shape of its carrier. Runtime polymorphism needs a
/// monomorphic erasing wrapper instead. `Machine`, `BlackboxMachine` and
/// `MutatedBy` are object-safe.
pub trait MapFn<A> {
    /// The type family `F<B>`: same carrier, new parameter.
    type Output<B>;
    /// Map, consuming `self`; the closure may run many times.
    fn fmap<B>(self, f: impl Fn(A) -> B) -> Self::Output<B>;
}

functor1!(Option<A> => Option<B>, map, <>);
functor1!(Result<A, E> => Result<B, E>, map, <E>);
/// An array maps through `core::array::map`, which keeps its length. It is
/// the one functor here whose type fixes the output length, so
/// `into_iter().collect()` is the wrong tool: a collect cannot target
/// `[U; N]`.
impl<A, const N: usize> MapFn<A> for [A; N] {
    type Output<B> = [B; N];
    fn fmap<B>(self, f: impl Fn(A) -> B) -> [B; N] {
        self.map(f)
    }
}

// Box maps through deref, not a `.map` method — one line either way.
// No `functor1!(core::task::Poll<A> => ...)`: an instance for the async
// tier, which is deferred at the Pin limit, is an instance ahead of its
// own design. It arrives with the async-machine tier, additively.
impl<A> MapFn<A> for Box<A> {
    type Output<B> = Box<B>;
    fn fmap<B>(self, f: impl Fn(A) -> B) -> Box<B> {
        Box::new(f(*self))
    }
}
impl<A> MapOnce<A> for Box<A> {
    fn fmap_once<B>(self, f: impl FnOnce(A) -> B) -> Box<B> {
        Box::new(f(*self))
    }
}
functor_seq!(alloc::collections::VecDeque<A> => alloc::collections::VecDeque<B>);
/// The crate's `Vec`: each item mapped once, in order. The result claims what this one did,
/// with the keys forgotten ([`Rekeyed`](crate::execution::Rekeyed)), as the crate's `map`
/// does. `f` may change a pair's key, and an order per key spoke of the old keys.
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::{BTreeMap, HashMap}, data::MapFn};
/// let pairs = Vec::from_stream(HashMap::from([(1u32, 10u32), (2, 20)]));
/// let one_key = pairs.fmap(|(_, v)| (0u32, v));
/// // error: this stream has no order that is the same on every run, and this consumer needs one
/// let last: BTreeMap<u32, u32> = one_key.into_iter().collect();
/// ```
impl<A, G: crate::execution::Clauses> MapFn<A> for crate::collections::Vec<A, G> {
    type Output<B> = crate::collections::Vec<B, crate::execution::Rekeyed<G>>;
    fn fmap<B>(self, f: impl Fn(A) -> B) -> Self::Output<B> {
        crate::collections::Vec::<A, G>::rekeyed(self.into_items().into_iter().map(f).collect())
    }
}
impl<A> MapFn<A> for Vec<A> {
    type Output<B> = Vec<B>;
    /// # Hazard
    /// This map may reuse the allocation, and the crate does not declare
    /// that it does. `self` is owned, so it is unique, and where the
    /// source and target layouts match, the call compiles to std's
    /// in-place collect. That reuse depends on unstable std internals
    /// (the `specialization` feature), so it is observed behaviour, not a contract. Do
    /// not write code that needs it. A canary test pins the observation,
    /// and a failure on a future toolchain is information, not a bug.
    /// A pointer comparison across a transfer of ownership raises a
    /// provenance question of its own, so the canary is an early warning,
    /// not a law.
    fn fmap<B>(self, f: impl Fn(A) -> B) -> Vec<B> {
        self.into_iter().map(f).collect()
    }
}

/// Maps a slice in place: the endo-map transport of a pure `fmap`, for an
/// `f` that reads no other state.
///
/// # Laws
/// `map_in_place(&mut xs, f)` ≡
/// `xs = take(xs).fmap(|mut a| { f(&mut a); a })`, where `f` reads no
/// state but its argument and lets nothing escape. A unique borrow alone
/// proves neither. An `f` that adds a counter from a static `AtomicU32`
/// maps two equal slices `[0]` to `[0]` and `[1]`. Under the condition, a
/// change through a unique reference is a function of the value alone.
/// RustHorn's prophecy-pair model of `&mut` states that formally (argued
/// here, not proved).
///
/// # Design
/// A Pearlite annotation discharges this law in Creusot. The laws stay in
/// one greppable doc format, so that the annotation step stays
/// mechanical.
pub fn map_in_place<A>(xs: &mut [A], f: impl Fn(&mut A)) {
    xs.iter_mut().for_each(f)
}

// ============================ Monoidal Zip ============================
//
// Applicative in its lax-monoidal presentation: `zip`, not `<*>`.
//
// Foreclosed: the `<*>` presentation (`F<A -> B>` applied to `F<A>`).
// A container *of functions* reifies the exponential inside F, and Rust
// has no exponential objects without boxing, which is where
// `higher`'s `ApplyFn = Box<dyn Fn>` comes from. In a cartesian closed
// category the two presentations are interderivable by currying. Rust
// breaks exactly that equivalence, so the crate takes the presentation
// with no exponential anywhere. The rule, inductive over every case met so
// far: a closure passed as an argument is free, and a closure stored as a
// value is boxed.
//
// The trait is binary (`Zip<A, B>`) so that duplication costs land
// per-instance, per-parameter, in the impl bounds where they are true —
// rather than boxed away uniformly for everyone.

/// The unit of an applicative: `pure : A -> F<A>`, the identity for
/// [`Zip`] up to the unit isomorphism `F<((), A)> ≅ F<A>`.
///
/// # Laws
/// The unit law is argued, not proved. The test `pointed_units` checks it for `Option`.
///
/// # Design
/// This trait is split from [`Zip`], because not every lawful `Zip` has a
/// `pure`. [`ZipVec`]'s `pure` is the infinite repetition, which a finite
/// carrier cannot represent. The split makes the distinction between
/// `Apply` and `Applicative` a type.
pub trait Pointed<A> {
    /// `F<A>` for this carrier.
    type Wrap;
    /// Lift a value into the carrier (the applicative unit).
    fn pure(a: A) -> Self::Wrap;
}

/// The monoidal structure map `(F<A>, F<B>) -> F<(A, B)>`: pair two
/// structures of the same carrier into one over tupled elements.
///
/// # Laws
/// * associativity up to reassociation:
///   `zip(zip(a, b), c)` mapped by `((x, y), z) -> (x, (y, z))` equals
///   `zip(a, zip(b, c))`.
/// * unit laws with `pure` where an instance provides one.
///
/// # Design
/// The trait is not object-safe, because of the associated types `Rhs` and
/// `Zipped` and the shape of the pairing. Use it concretely.
///
/// `Rhs` and `Zipped` are associated types, which assumes one carrier
/// family. A future cannot implement this trait: every future is its own
/// type, and `join` pairs two carriers that differ. `Zip` is therefore
/// scoped to containers. The zip at the level of effects belongs to the
/// machine spine, as a join of effectful transducers, and not here.
/// Widening `Rhs` to a type parameter breaks that scoping, so the trait
/// keeps it associated.
///
/// Two directions stay deferred, and both are additive. The crate defers
/// `traverse` by decision, in two shapes. One is a concrete `try_map`
/// family. The other is the brand-generic `traverse::<F, _, _>`, which is
/// witnessed compiling on stable. It pays a mandatory annotation at every
/// call, because a concrete value has several brand decompositions and no
/// solver chooses one. A generic `lift_a2` is deferred with its bound
/// plumbing, since it needs a `Map` bound on `FAB`.
pub trait Zip<A, B> {
    /// `F<B>` for the same carrier — the right-hand side of the
    /// structure map (the `Add<Rhs>` convention).
    type Rhs;
    /// `F<(A, B)>` for the same carrier.
    type Zipped;
    /// Pair two structures into one over tupled elements.
    fn zip(self, other: Self::Rhs) -> Self::Zipped;
}

/// Single slot: no duplication needed — works for non-`Clone` types.
impl<A, B> Zip<A, B> for Option<A> {
    type Rhs = Option<B>;
    type Zipped = Option<(A, B)>;
    fn zip(self, other: Option<B>) -> Option<(A, B)> {
        self.zip(other)
    }
}

/// `Result` zip: short-circuit on the first `Err` — the most common
/// applicative in Rust, single-slot so no duplication bound.
impl<A, B, E> Zip<A, B> for Result<A, E> {
    type Rhs = Result<B, E>;
    type Zipped = Result<(A, B), E>;
    fn zip(self, other: Result<B, E>) -> Result<(A, B), E> {
        Ok((self?, other?))
    }
}

impl<A> Pointed<A> for Option<A> {
    type Wrap = Option<A>;
    fn pure(a: A) -> Option<A> {
        Some(a)
    }
}
impl<A, E> Pointed<A> for Result<A, E> {
    type Wrap = Result<A, E>;
    fn pure(a: A) -> Result<A, E> {
        Ok(a)
    }
}
impl<A> Pointed<A> for Vec<A> {
    type Wrap = Vec<A>;
    fn pure(a: A) -> Vec<A> {
        alloc::vec![a]
    }
}

/// The cartesian product: the list applicative. It materialises |a|·|b|
/// pairs, so its duplication cost stands in the bounds rather than out of
/// sight. The impl duplicates `A` once per column, and each row duplicates
/// the whole `other` vector. That is `Vec<B>: Comonoid`, which is
/// `B: Clone` through the blanket impl. `B: Comonoid` alone cannot
/// duplicate a value out of storage, because `dup` takes ownership.
impl<A: Comonoid, B> Zip<A, B> for Vec<A>
where
    Vec<B>: Comonoid,
{
    type Rhs = Vec<B>;
    type Zipped = Vec<(A, B)>;
    fn zip(self, mut ys: Vec<B>) -> Vec<(A, B)> {
        let n = self.len();
        self.into_iter()
            .enumerate()
            .flat_map(|(i, a)| {
                // Every row but the last is a copy of `ys`; the last is `ys` itself.
                let row = if i + 1 < n {
                    let (row, keep) = core::mem::take(&mut ys).dup();
                    ys = keep;
                    row
                } else {
                    core::mem::take(&mut ys)
                };
                row_of(a, row)
            })
            .collect()
    }
}

/// `a` paired with each item of `row`: a copy of `a` for every pair but the last, which gets
/// `a` itself.
fn row_of<A: Comonoid, B>(a: A, row: Vec<B>) -> impl core::iter::Iterator<Item = (A, B)> {
    let m = row.len();
    let mut a = Some(a);
    row.into_iter().enumerate().map(move |(j, b)| {
        // SAFETY(panic-free): `a` is `Some` until the last pair takes it, and every pair
        // before the last puts a copy back; so each `unwrap` sees `Some`.
        let give = if j + 1 < m {
            let (keep, give) = a.take().unwrap().dup();
            a = Some(keep);
            give
        } else {
            a.take().unwrap()
        };
        (give, b)
    })
}

/// Total element-wise zip of two arrays: both lengths are `N`, equal by
/// construction, so nothing truncates, where [`ZipVec`] does. This is the
/// total monoidal structure, and it needs no duplication bound.
impl<A, B, const N: usize> Zip<A, B> for [A; N] {
    type Rhs = [B; N];
    type Zipped = [(A, B); N];
    fn zip(self, other: [B; N]) -> [(A, B); N] {
        let mut b = other.into_iter();
        // SAFETY(panic-free): `self.map` calls the closure exactly N times,
        // and `b` is an into_iter over `[B; N]` yielding exactly N items, so
        // `next()` is `Some` on every call. Length equality is by type.
        self.map(|a| (a, b.next().unwrap()))
    }
}

/// The same carrier under a second monoidal structure: element-wise and
/// truncating, the ZipList.
///
/// It carries no duplication bound at all, so an element that is not
/// `Clone` is welcome. One carrier has two lawful `Zip`s, which makes the
/// structure a choice, not a property of the carrier.
///
/// # Laws
/// In the vocabulary of the semigroupoids tradition, this instance is
/// `Apply`, and not `Applicative`. A lawful `pure` is the infinite
/// repetition, which a strict finite carrier cannot represent (argued, not
/// proved). So the crate leaves out the unit on purpose.
pub struct ZipVec<A>(
    /// The public field is the interface, which is the carrier exception
    /// that [`crate::machines::Pair`] also takes. The wrapper is a `Vec`
    /// under its second monoidal structure, and `.0` is how the vector
    /// goes in and comes back out.
    pub Vec<A>,
);
impl<A, B> Zip<A, B> for ZipVec<A> {
    type Rhs = ZipVec<B>;
    type Zipped = ZipVec<(A, B)>;
    fn zip(self, other: ZipVec<B>) -> ZipVec<(A, B)> {
        ZipVec(self.0.into_iter().zip(other.0).collect())
    }
}

// The tests are application code: the lints the library is exempt from apply to them.
#[cfg(test)]
#[warn(clippy::disallowed_methods, clippy::disallowed_types)]
mod tests {
    use super::*;
    // A crossing to std: these tests read what a run gives into std's `Vec`, whatever its
    // contract, to compare it with a literal.
    #[allow(clippy::disallowed_types)]
    type Vec<T> = alloc::vec::Vec<T>;
    use alloc::{format, string::String, vec};

    #[test]
    fn graded_fmap() {
        // FnOnce grade: closure consumes a capture — impossible under the
        // `Fn` grade.
        let owned = String::from("moved");
        let out = Some(1).fmap_once(move |n| format!("{n}:{owned}"));
        assert_eq!(out.unwrap(), "1:moved");
        // Fn grade: many calls, no state of the closure's own.
        let offset = 10;
        assert_eq!(vec![1, 2, 3].fmap(|x| x + offset), vec![11, 12, 13]);
    }

    #[test]
    fn grade_subsumption_supertrait() {
        fn doubles<T: MapFn<i32>>(t: T) -> T::Output<i32> {
            t.fmap(|x| x * 2)
        }
        // Vec: manual MapFn impl; Option/Result: via the blanket.
        assert_eq!(doubles(vec![1, 2]), vec![2, 4]);
        assert_eq!(doubles(Some(3)), Some(6));
        assert_eq!(doubles(Ok::<_, ()>(4)), Ok(8));
    }

    #[test]
    fn inplace_law() {
        let mut a = vec![1u64, 2, 3];
        let b = a.clone().fmap(|x| x * 10);
        map_in_place(&mut a, |x| *x *= 10);
        assert_eq!(a, b);
    }

    /// A canary, not a law: a failure on a future toolchain is
    /// information, that std's in-place specialisation changed, and not a
    /// bug in this crate.
    #[test]
    fn inplace_reuse_canary() {
        let v: Vec<u64> = vec![7; 1000];
        let p0 = v.as_ptr() as usize;
        let w = v.fmap(|x| x + 1);
        assert_eq!(p0, w.as_ptr() as usize);
    }

    #[test]
    fn zip_associativity_and_bounds() {
        struct NoClone(u32);
        // non-Clone through Option and ZipVec: single-slot / element-wise
        // need no diagonal.
        let x = Some(NoClone(1)).zip(Some(NoClone(2)));
        assert!(matches!(x, Some((NoClone(1), NoClone(2)))));
        let z = ZipVec(vec![NoClone(7)]).zip(ZipVec(vec![NoClone(9)]));
        assert_eq!(z.0[0].1 .0, 9);

        // cartesian: associativity up to reassoc
        let (a, b, c) = (vec![1, 2], vec!["x", "y"], vec![true]);
        let lhs: Vec<_> = a
            .clone()
            .zip(b.clone())
            .zip(c.clone())
            .fmap(|((p, q), r)| (p, (q, r)));
        assert_eq!(lhs, a.zip(b.zip(c)));
    }

    #[test]
    fn array_functor_and_total_zip() {
        assert_eq!([1, 2, 3].fmap(|x| x * 10), [10, 20, 30]);
        // total zip: no truncation, length fixed by type
        assert_eq!([1, 2].zip(["a", "b"]), [(1, "a"), (2, "b")]);
    }

    #[test]
    fn pointed_units() {
        use super::Pointed;
        assert_eq!(<Option<i32> as Pointed<i32>>::pure(5), Some(5));
        assert_eq!(<Vec<i32> as Pointed<i32>>::pure(5), vec![5]);
        // and the unit law: zip(pure(()), fa) is fa up to reassoc
        let fa = Some(9);
        assert_eq!(Some(()).zip(fa).map(|((), a)| a), fa);
    }
}
