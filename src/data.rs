//! # `data` — map inside a container
//!
//! ```
//! use affine_cat::data::{map_in_place, MapFn, MapOnce};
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
//! ## Laws
//! Each is a functor, graded by how often it calls the closure: identity and composition
//! hold pointwise (`agda/Holes.agda`: `map-id`, `map-∘`, `map-shape`). `zip` is the
//! monoidal presentation of an applicative, with no boxes.
//!
//! ## Status
//! Graded consuming functors, the lawful in-place story, and the box-free monoidal (`zip`)
//! presentation of Applicative. The pushed encoding of a stream that lived here (`Visit`,
//! `FromIter`, `Promises`, `accumulate`) is [`crate::push_based`]. Whether the functors and
//! `Zip` are redundant with iterate–map–collect on a stream with a contract is an open
//! question, and nothing here is deleted until it is ruled on.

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
// over-demands: it makes `Option`'s fmap strictly weaker than
// `std::option::Option::map` (which takes `FnOnce`). The closure grade is
// the comonoid requirement on the mapping function's captures, and it
// varies per instance — so it must live per trait, not per method.
// Two grades: `FnOnce` where there is at most one slot, `Fn` where there
// may be many. `FnMut` is not a grade here: a closure with state of its
// own is a step with memory, which is a machine's (`machines::Mealy`).
// Two traits, ratified over a single grade-indexed trait for simplicity;
// a grade-generic bridge is additive later.

/// Refinement of [`MapFn`] for containers with **≤ 1 element slot**:
/// the map is invoked at most once, so the strongest caller interface —
/// `FnOnce`, closures that consume their captures — is sound.
///
/// # Laws
/// * identity and composition as in [`MapFn`], for `fmap_once`.
/// * coherence with the supertrait: `x.fmap_once(f) == x.fmap(f)`
///   whenever `f` is `Fn` — the grades agree where both apply.
///
/// Method-name note: `fmap`, not `map` — an extension-trait `map`
/// silently loses to inherent methods (`Option::map`, `Iterator::map`)
/// during method resolution, a divergence hazard.
pub trait MapOnce<A>: MapFn<A> {
    /// Map with a closure that may consume its captures. Distinct name per
    /// the Fn-hierarchy precedent (`call_once`/`call_mut`): a shared name
    /// across the grades would make every call site ambiguous, and a
    /// blanket-impl subsumption is ruled out by coherence — with `A` as a
    /// trait parameter, downstream crates can legally instantiate it with
    /// a local type over a foreign carrier, so the overlap is real.
    /// Subsumption is therefore a supertrait bound: every `MapOnce`
    /// carrier is a `MapFn` carrier (`Fn: FnOnce`), enforced by the
    /// bound and discharged by a small manual impl per type — the only
    /// impls this forecloses are unlawful ones, since on a ≤1-slot
    /// carrier the graded behaviors are extensionally forced equal.
    fn fmap_once<B>(self, f: impl FnOnce(A) -> B) -> Self::Output<B>;
}

/// Functor whose map is invoked **sequentially, possibly many times**.
/// The `Fn` grade demands the captures survive repeated calls (a
/// comonoid condition on the environment) and keeps no state of its own.
///
/// # Laws
/// Identity and composition as in [`MapOnce`].
/// **Not object-safe**: `fmap<B>` is generic and `Output<B>` is a GAT, so
/// there is no `dyn MapFn`. This is inherent to a shape-changing functor;
/// runtime polymorphism needs a monomorphic erasing wrapper. (`Machine`,
/// `BlackboxMachine`, `MutatedBy` *are* object-safe.)
pub trait MapFn<A> {
    /// The type family `F<B>`: same carrier, new parameter.
    type Output<B>;
    /// Map, consuming `self`; the closure may run many times.
    fn fmap<B>(self, f: impl Fn(A) -> B) -> Self::Output<B>;
}

functor1!(Option<A> => Option<B>, map, <>);
functor1!(Result<A, E> => Result<B, E>, map, <E>);
/// Arrays map length-preservingly via `core::array::map` — the one functor
/// where the output length is fixed by the type, so `into_iter().collect()`
/// (which cannot target `[U; N]`) is the wrong tool.
impl<A, const N: usize> MapFn<A> for [A; N] {
    type Output<B> = [B; N];
    fn fmap<B>(self, f: impl Fn(A) -> B) -> [B; N] {
        self.map(f)
    }
}

// Box maps through deref, not a `.map` method — one line either way:
// No `functor1!(core::task::Poll<A> => ...)`: a functor instance for the
// async tier that is deferred (the Pin wall) would be an
// instance ahead of its own design. It arrives with the async-machine
// tier, additively.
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
/// The crate's `Vec`: each item mapped once, in order; the result claims what this one did,
/// since a map keeps every guarantee. `cata`'s holes map through it.
impl<A, G> MapFn<A> for crate::collections::Vec<A, G> {
    type Output<B> = crate::collections::Vec<B, G>;
    fn fmap<B>(self, f: impl Fn(A) -> B) -> crate::collections::Vec<B, G> {
        crate::collections::Vec::<A, G>::remapped(self.into_items().into_iter().map(f).collect())
    }
}
impl<A> MapFn<A> for Vec<A> {
    type Output<B> = Vec<B>;
    /// # In-place note (behavior, not contract)
    /// `self` is owned, hence unique, so when source and target layouts
    /// match this compiles to an allocation-reusing map (std's in-place
    /// collect). That reuse rides on **unstable std internals**
    /// (specialization) and is therefore stated as observed behavior and
    /// pinned by a *canary* test — never promised. Whether
    /// pointer-comparison across an ownership transfer even means what it
    /// appears to is itself a provenance question; the canary is an early
    /// warning, not a law.
    fn fmap<B>(self, f: impl Fn(A) -> B) -> Vec<B> {
        self.into_iter().map(f).collect()
    }
}

/// Endo-map in place: the optimized transport of a pure `fmap`, licensed
/// by `&mut`'s uniqueness proof.
///
/// # Law (this one *is* a law)
/// `map_in_place(&mut xs, f)` ≡
/// `xs = take(xs).fmap(|mut a| { f(&mut a); a })` — mutation through a
/// unique reference is observationally a pure function on values
/// (RustHorn's prophecy-pair model of `&mut` is the formal statement).
///
/// # Future directions
/// Pearlite annotations discharging this law in Creusot; laws are kept in
/// one greppable doc format so the annotation step stays mechanical.
pub fn map_in_place<A>(xs: &mut [A], f: impl Fn(&mut A)) {
    xs.iter_mut().for_each(f)
}

// ============================ Monoidal Zip ============================
//
// Applicative in its lax-monoidal presentation: `zip`, not `<*>`.
//
// Foreclosed: the `<*>` presentation (`F<A -> B>` applied to `F<A>`).
// A container *of functions* reifies the exponential inside F, and Rust
// has no exponential objects without boxing — this is precisely where
// `higher`'s `ApplyFn = Box<dyn Fn>` comes from. In a CCC the two
// presentations are interderivable by currying; Rust breaks exactly that
// equivalence, so the crate takes the presentation with no exponential
// anywhere. Governing dichotomy (inductive over every case met so far):
// closures as *arguments* are free; closures as *inhabitants* are boxed.
//
// The trait is binary (`Zip<A, B>`) so that duplication costs land
// per-instance, per-parameter, in the impl bounds where they are true —
// rather than boxed away uniformly for everyone.

/// The unit of an applicative: `pure : A -> F<A>` — the identity for
/// [`Zip`] up to the unit isomorphism `F<((), A)> ≅ F<A>`. Split from
/// `Zip` because not every lawful `Zip` has a `pure`: [`ZipVec`]'s would
/// be the infinite repetition, unrepresentable in a finite carrier (the
/// `Apply`-not-`Applicative` distinction, made a type).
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
/// **Not object-safe** (associated types `Rhs`/`Zipped` plus the pairing
/// shape). Use concretely.
///
/// # Foreclosed: per-value carriers
/// `Rhs`/`Zipped` are associated types, which assumes one carrier
/// *family*. Futures cannot implement this trait — every future is its
/// own type, and `join` pairs two *different* carriers. `Zip` is therefore
/// container-scoped; the effect-level zip belongs to the machine spine (an
/// effectful-transducer join), not here. Widening `Rhs` to a type parameter
/// would break this scoping, so the trait keeps it associated.
///
/// # Future directions
/// * `traverse` — deferred by decision. Both futures are additive: a
///   concrete `try_map` family, and/or the brand-generic
///   `traverse::<F, _, _>` (witnessed compiling on stable; pays the
///   mandatory-annotation tax at every call because a concrete value has
///   multiple brand decompositions and no solver can choose one).
/// * generic `lift_a2` (needs a Map bound on `FAB`; bound-plumbing
///   deferred with it).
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

/// The cartesian product — THE list applicative. Materializes |a|·|b|
/// pairs, so its duplication cost is visible in the bounds instead of
/// hidden: `A` is duplicated per column, and each row duplicates the
/// whole `other` vector (`Vec<B>: Comonoid`, i.e. `B: Clone` through the
/// blanket — `B: Comonoid` alone cannot duplicate out of storage because
/// `dup` takes ownership).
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

/// Total element-wise zip of arrays: length is equal by construction (both
/// `N`), so unlike [`ZipVec`] there is no truncation — the *total* monoidal
/// structure. No duplication bound.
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

/// Same carrier, second monoidal structure: element-wise, truncating
/// ("ZipList"). **No duplication bounds at all** — non-`Clone` elements
/// welcome. One carrier, two lawful `Zip`s: the structure is a choice,
/// not a property.
///
/// Vocabulary note (in the semigroupoids tradition): this instance is
/// `Apply`, **not** `Applicative` — a lawful `pure` would be the infinite
/// repetition, which a strict finite carrier cannot represent. The unit is
/// absent by theorem, not omission.
pub struct ZipVec<A>(
    /// The public field is the interface (the carrier exception, cf.
    /// [`crate::machines::Pair`]): the wrapper *is* a `Vec` under its
    /// second monoidal structure, and `.0` is how the vector goes in and
    /// comes back out.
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

    /// CANARY, not a law: failure on a future toolchain is information
    /// (std's in-place specialization changed), not a bug in this crate.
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
