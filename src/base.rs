//! # `base` — copying, round trips, lenses
//!
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::base::Rc;
//! let (a, b) = 7u32.dup(); // a copy, made on purpose
//! assert_eq!(a, b);
//! let shared = Rc::from(String::from("read-only"));
//! let (x, y) = shared.dup(); // a count bump, not a deep copy
//! assert_eq!(*x, *y);
//! ```
//!
//! A [`Comonoid`] type can copy a value on purpose: [`Comonoid::dup`] turns one value into
//! two. A [`Wysiwyg`] type shows no change through a shared reference. With both, the two
//! copies are independent. [`Arc`] and [`Rc`] share a `Wysiwyg` value, so a copy of one is a
//! count bump.
//!
//! [`RoundTripApprox`] and [`RoundTripExact`] state the laws of two-way maps, and [`lens`]
//! composes `&mut` projections. The pure arrows that lived here (`Piece` and its
//! combinators) are machines: see [`crate::machines`]' arrow vocabulary.
//!
//! ## Laws
//! Rust may drop a value, and it may not copy one for free: the category is affine. A copy
//! is therefore a capability, and [`Comonoid`] names it. [`Comonoid`] is a commutative
//! comonoid on a type, the dual of a commutative monoid: `dup` with `drop` as its counit.
//! The counit laws force the diagonal, so a type has at most one (`Comonoid.dup-unique`).

extern crate alloc;
use alloc::boxed::Box;
use alloc::rc::Rc as StdRc;
use alloc::string::String;
#[cfg(target_has_atomic = "ptr")]
use alloc::sync::Arc as StdArc;
use alloc::vec::Vec;

// ============================== Comonoid ==============================

/// Copies a value on purpose: the diagonal `A -> (A, A)`. A bound `A: Comonoid` declares
/// that the code copies the value. It does not declare that the type is cheap. Every
/// `Clone` type is a `Comonoid`.
///
/// # Examples
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// let x = String::from("witness");
/// let (a, b) = x.clone().dup();
/// drop(a);
/// assert_eq!(b, x); // dropping either copy leaves the original
/// ```
///
/// std's `Rc` and `Arc`, and raw pointers, are `Comonoid`, but their copies share state.
/// [`Wysiwyg`] is the trait that rules that sharing out.
///
/// # Laws
/// The counit laws force any lawful copy to be the plain diagonal (`Comonoid.dup-unique`).
/// A type therefore has at most one lawful `dup`, and there is no other
/// choice to make.
#[diagnostic::on_unimplemented(
    message = "`{Self}` cannot be copied for a second reader",
    label = "each reader gets its own copy (`Pair`, a pair of states, `FirstSeen`)",
    note = "a copy is `Clone`: derive or implement `Clone` for it, or `map` each item to a part that is (a key, a number, a reference) first"
)]
pub trait Comonoid: Sized {
    /// Returns two values where there was one: the comultiplication. The counit is implicit,
    /// since Rust drops a value for free (affine).
    fn dup(self) -> (Self, Self);
}

impl<T: Clone> Comonoid for T {
    fn dup(self) -> (Self, Self) {
        let copy = self.clone();
        (copy, self)
    }
}

// ================================ Wysiwyg ================================

/// Shows no change through a shared reference: while a `&Self` exists, nothing observable
/// through it changes. The name stands for "what you see is what you get".
///
/// The law is deep. It covers everything reachable from the value, through any number of
/// pointers, and not only the bytes of `Self` (std's `Freeze` is shallow).
///
/// It rules out interior mutability anywhere a shared reference reaches: `Cell`, `RefCell`,
/// `Mutex`, atomics, and std's `Rc` and `Arc`, whose count a `&` reads. Take a type that
/// holds a `Cell` and copies it on `clone`. Its copies are independent, and it is still not
/// `Wysiwyg`: its cell changes through a shared reference.
///
/// It is separate from [`Comonoid`]: a value may be `Wysiwyg` and not copyable, such as an
/// error to be handled once. Together the two give independent copies. After
/// `let (a, b) = x.dup()`, nothing done to `a` changes what `b` shows, since a change to
/// shared state changes what a `&b` shows. A combinator that copies for two consumers
/// requires both traits.
///
/// `Copy` does not imply it: a `&Cell<_>` is `Copy`, and its copies share the cell (test
/// `copy_diagonal_on_shared_cell_breaks_the_independence_law`):
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// fn wysiwyg<T: Wysiwyg>(_: T) {}
/// wysiwyg(&::machines::mtd::cell::Cell::new(1u32));
/// ```
/// A break of the law is a logic error, not undefined behaviour, so the trait is not
/// `unsafe`. Nothing checks it but the structure. The leaf impls in this module hold no
/// interior mutability, and the structural ones pass the law through what they own or point
/// to. `#[derive(Wysiwyg)]` checks every field. Turn on the crate's `derive` feature to
/// name it as `machines::Wysiwyg`.
#[diagnostic::on_unimplemented(
    message = "`{Self}` must show only what it holds: nothing seen through `&` may change",
    label = "needs `Wysiwyg`",
    note = "it is copied (for two machines, or for each run), and a copy that shares a `Cell`, `RefCell` or `Rc` lets one see the other's changes",
    note = "for a type of your own with no interior mutability: `#[derive(Wysiwyg)]` (the `derive` feature, `machines::Wysiwyg`), which checks every field",
    note = "`Wysiwyg` is in `mtd::prelude`: write `T: Wysiwyg`; a full path starts with `::machines::`"
)]
pub trait Wysiwyg {}

macro_rules! wysiwyg_leaf {
    ($($t:ty),* $(,)?) => { $(impl Wysiwyg for $t {})* };
}
wysiwyg_leaf!(
    (),
    bool,
    char,
    u8,
    u16,
    u32,
    u64,
    u128,
    usize,
    i8,
    i16,
    i32,
    i64,
    i128,
    isize,
    f32,
    f64,
    str,
    String,
    core::time::Duration,
    core::num::NonZeroU8,
    core::num::NonZeroU16,
    core::num::NonZeroU32,
    core::num::NonZeroU64,
    core::num::NonZeroUsize,
    core::num::NonZeroI8,
    core::num::NonZeroI16,
    core::num::NonZeroI32,
    core::num::NonZeroI64,
    core::num::NonZeroIsize,
    core::num::NonZeroU128,
    core::num::NonZeroI128
);

#[cfg(feature = "std")]
wysiwyg_leaf!(
    std::net::Ipv4Addr,
    std::net::Ipv6Addr,
    std::net::IpAddr,
    std::collections::hash_map::RandomState
);

// Structural rules: a value shows what its parts show.
/// A shared reference shows what it points to, and nothing can change that while the
/// reference lives.
impl<T: ?Sized + Wysiwyg> Wysiwyg for &T {}
impl<T: ?Sized + Wysiwyg> Wysiwyg for Box<T> {}
impl<T: Wysiwyg> Wysiwyg for [T] {}
impl<T: Wysiwyg, const N: usize> Wysiwyg for [T; N] {}
impl<T: Wysiwyg> Wysiwyg for Option<T> {}
impl<T: Wysiwyg, E: Wysiwyg> Wysiwyg for Result<T, E> {}
impl<T: Wysiwyg> Wysiwyg for Vec<T> {}
impl<T> Wysiwyg for core::marker::PhantomData<T> {}
impl<A: Wysiwyg> Wysiwyg for core::num::Wrapping<A> {}
impl<A: Wysiwyg> Wysiwyg for core::cmp::Reverse<A> {}
impl<A: Wysiwyg> Wysiwyg for alloc::collections::VecDeque<A> {}
impl<K: Wysiwyg, V: Wysiwyg> Wysiwyg for alloc::collections::BTreeMap<K, V> {}
impl<T: Wysiwyg> Wysiwyg for alloc::collections::BTreeSet<T> {}
/// The hasher is part of what the map shows, so it is `Wysiwyg` too.
#[cfg(feature = "std")]
impl<K: Wysiwyg, V: Wysiwyg, S: Wysiwyg> Wysiwyg for std::collections::HashMap<K, V, S> {}
#[cfg(feature = "std")]
impl<T: Wysiwyg, S: Wysiwyg> Wysiwyg for std::collections::HashSet<T, S> {}
macro_rules! wysiwyg_tuples {
    ($( ( $($t:ident),+ ) )+) => {
        $( impl<$($t: Wysiwyg),+> Wysiwyg for ($($t,)+) {} )+
    };
}
wysiwyg_tuples! {
    (A)
    (A, B)
    (A, B, C)
    (A, B, C, D)
    (A, B, C, D, E)
    (A, B, C, D, E, F)
    (A, B, C, D, E, F, G)
    (A, B, C, D, E, F, G, H)
    (A, B, C, D, E, F, G, H, I)
    (A, B, C, D, E, F, G, H, I, J)
    (A, B, C, D, E, F, G, H, I, J, K)
    (A, B, C, D, E, F, G, H, I, J, K, L)
}

// ============================== Finite ==============================

/// A type with finitely many values, numbered `0..N`: a table's index
/// ([`crate::machines::DfaMachine`]). `#[derive(Finite)]` numbers a fieldless enum's variants
/// in declaration order; `u8`, `bool`, `()`, pairs and `Option` of finite types are finite.
///
/// # Examples
/// ```
/// #![no_implicit_prelude]
/// # #[cfg(feature = "derive")]
/// # fn main() {
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::base::Finite;
/// #[derive(Clone, Copy, PartialEq, Eq, Debug, ::machines::Finite)]
/// enum Mode { Start, InField, Quoted }
/// assert_eq!(Mode::N, 3);
/// assert_eq!(Mode::Quoted.index(), 2);
/// assert_eq!(<(Mode, Option<bool>)>::N, 9);
/// assert_eq!(<(Mode, Option<bool>)>::from_index((Mode::InField, Some(true)).index()), (Mode::InField, Some(true)));
/// # }
/// # #[cfg(not(feature = "derive"))]
/// # fn main() {}
/// ```
/// The derive counts fieldless variants only:
/// ```compile_fail
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// // error: #[derive(Finite)] counts fieldless variants only
/// #[derive(Clone, Copy, PartialEq, Eq, ::machines::Finite)]
/// enum Token { Byte(u8), End }
/// ```
///
/// # Laws
/// `index(x) < N`, and `from_index(index(x)) == x`, so no two values share an index. The
/// crate asks `from_index(i)` only for `i < N`.
///
/// # Hazard
/// A hand-written impl is an unchecked boundary (`HAZARDS.md`). A broken impl reads the
/// wrong row of a table, or an index past its end. Test the round trip on every value. A
/// table built from a broken impl panics on its first out-of-range index, or at
/// construction, since [`crate::machines::DfaMachine::tabulate`] checks the round trip once.
pub trait Finite: Copy + Eq {
    /// How many values: the indices are `0..N`.
    const N: usize;
    /// This value's index, below `N`.
    fn index(self) -> usize;
    /// The value with index `i`, for `i < N`.
    fn from_index(i: usize) -> Self;
}
impl Finite for u8 {
    const N: usize = 256;
    #[inline(always)]
    fn index(self) -> usize {
        usize::from(self)
    }
    #[inline(always)]
    fn from_index(i: usize) -> u8 {
        i as u8
    }
}
impl Finite for bool {
    const N: usize = 2;
    #[inline(always)]
    fn index(self) -> usize {
        usize::from(self)
    }
    #[inline(always)]
    fn from_index(i: usize) -> bool {
        i != 0
    }
}
impl Finite for () {
    const N: usize = 1;
    #[inline(always)]
    fn index(self) -> usize {
        0
    }
    #[inline(always)]
    fn from_index(_: usize) {}
}
/// `A::N · B::N` values, `a` major.
impl<A: Finite, B: Finite> Finite for (A, B) {
    const N: usize = A::N * B::N;
    #[inline(always)]
    fn index(self) -> usize {
        self.0.index() * B::N + self.1.index()
    }
    #[inline(always)]
    fn from_index(i: usize) -> Self {
        (A::from_index(i / B::N), B::from_index(i % B::N))
    }
}
/// `A::N + 1` values, `None` first.
impl<A: Finite> Finite for Option<A> {
    const N: usize = A::N + 1;
    #[inline(always)]
    fn index(self) -> usize {
        match self {
            None => 0,
            Some(a) => 1 + a.index(),
        }
    }
    #[inline(always)]
    fn from_index(i: usize) -> Self {
        i.checked_sub(1).map(A::from_index)
    }
}

// ============================ Shared values ============================

macro_rules! shared {
    ($(#[$doc:meta])* $name:ident, $ptr:ident, $($cfg:meta)?) => {
        $(#[$doc])*
        ///
        /// Comparisons, hashing and `Debug` are the value's.
        $(#[cfg($cfg)])?
        #[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name<T: Wysiwyg>($ptr<T>);
        /// Share `value`.
        $(#[cfg($cfg)])?
        impl<T: Wysiwyg> From<T> for $name<T> {
            fn from(value: T) -> Self {
                $name($ptr::new(value))
            }
        }
        /// Duplication is a count bump. The wrapper is a [`Comonoid`] exactly when its
        /// value is.
        $(#[cfg($cfg)])?
        impl<T: Wysiwyg + Comonoid> Clone for $name<T> {
            fn clone(&self) -> Self {
                $name($ptr::clone(&self.0))
            }
        }
        $(#[cfg($cfg)])?
        impl<T: Wysiwyg> core::ops::Deref for $name<T> {
            type Target = T;
            fn deref(&self) -> &T {
                &self.0
            }
        }
        $(#[cfg($cfg)])?
        impl<T: Wysiwyg> AsRef<T> for $name<T> {
            fn as_ref(&self) -> &T {
                &self.0
            }
        }
        $(#[cfg($cfg)])?
        impl<T: Wysiwyg> core::borrow::Borrow<T> for $name<T> {
            fn borrow(&self) -> &T {
                &self.0
            }
        }
        /// [`Wysiwyg`]: the value is one, and the wrapper never shows the count, the one
        /// thing the copies share.
        $(#[cfg($cfg)])?
        impl<T: Wysiwyg> Wysiwyg for $name<T> {}
    };
}
shared!(
    /// A [`Wysiwyg`] value shared across threads by reference count. A copy of it is a
    /// count bump, not a copy of the value. It is [`Comonoid`] (it has `clone`) only when
    /// the value is: a value that may not be copied is not copied this way either. It has no
    /// methods of its own, so every method call reaches the value, and nothing shows the
    /// count. It is `Send` and `Sync` when std's `Arc` of the value is.
    ///
    /// # Examples
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::base::Arc;
    /// let (a, b) = Arc::from(vec![1, 2, 3]).dup(); // no vector is copied
    /// assert_eq!((a.len(), &*a), (3, &*b));
    /// ```
    ///
    /// A value with interior mutability cannot be shared this way:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::base::Arc;
    /// let _ = Arc::from(::machines::mtd::cell::Cell::new(1));
    /// ```
    Arc,
    StdArc,
    target_has_atomic = "ptr"
);
shared!(
    /// A value shared within one thread by reference count. As [`Arc`], without atomics.
    Rc,
    StdRc,
);

// ============================ RoundTripApprox connections ============================

/// Two maps that round-trip approximately: `lower` goes one way, and `upper` comes back.
/// Neither round trip is the identity. A round trip returns a value that is close in the
/// order, not the same value: `a <= upper(lower(a))`, and `lower(upper(b)) <= b`. `align_up`
/// and `align_down` are one such pair, and `ceil` and `floor` are another.
///
/// [`RoundTripExact`] is the pair whose forward leg recovers the value exactly. This pair is
/// the abstraction and concretisation pair of abstract interpretation.
///
/// # Laws
/// The two maps are an adjunction between posets. An adjunction is a pair of maps where each
/// one determines the other. The law is one biconditional: `lower(a) <= b` exactly when
/// `a <= upper(b)`, for all `a` and `b`.
///
/// A decidable biconditional states this fragment of adjointness, so
/// [`round_trip_approx_law`] tests the law rather than claiming it. The law gives the unit
/// and counit inequalities, `a <= upper(lower(a))` and `lower(upper(b)) <= b`. A poset is a
/// thin category, so the triangle identities then hold automatically, and both round trips
/// are idempotent (argued).
pub trait RoundTripApprox<A: PartialOrd, B: PartialOrd> {
    /// The left adjoint, such as `align_up` or `ceil`.
    fn lower(&self, a: A) -> B;
    /// The right adjoint, such as `align_down` or `floor`.
    fn upper(&self, b: B) -> A;
}

/// Checks the adjunction law at one point. A test enumerates a domain and checks every
/// point in it.
pub fn round_trip_approx_law<A, B, G>(g: &G, a: A, b: B) -> bool
where
    A: PartialOrd + Comonoid + Wysiwyg,
    B: PartialOrd,
    G: RoundTripApprox<A, B>,
{
    let (a1, a) = a.dup();
    (g.lower(a1) <= b) == (a <= g.upper(b))
}

// ============================ RoundTripExact (roundtrip) ============================

/// Two maps that round-trip exactly: `ser` writes a value out, and `de` reads it back. The
/// read of a write gives the value again. This is the serde-shaped contract, and every
/// round-trip test checks this pair.
///
/// # Laws
/// * `de(ser(t)) == Some(t)` for every value `t`.
/// * Where `de(r) == Some(t)`, `de(ser(t)) == Some(t)` too: a canonicalisation is invisible
///   to decoding. This follows from the first law.
///
/// Algebraically, `de ∘ ser = id` on values, so `ser` is a section and `de` is a retraction:
/// a section–retraction pair. On the representations that decode, `ser ∘ de` is idempotent:
/// a canonicalisation. Every round-trip test checks the first law.
pub trait RoundTripExact<T> {
    /// The written representation.
    type Repr;
    /// Writes the value out. It is total.
    fn ser(&self, t: &T) -> Self::Repr;
    /// Reads the value back. It is partial, since not every representation is valid.
    fn de(&self, r: Self::Repr) -> Option<T>;
}

// ============================ Lenses by reborrow ============================

/// Composes two mutable projections into one: `lens(p, q)` is `|s| q(p(s))`. Use it to
/// reach a field of a field, for a step that reads and writes through the whole path.
///
/// `A: 'static` is a wart of closure lifetime inference on the returned `for<'r> Fn`
/// signature, not of the construction.
///
/// # Laws
/// A `&mut S -> &mut A` projection `p` gives a get (`&*p(s)`) and a put (`*p(s) = v`). The
/// pair is a lens when `p` picks the same place whatever the value holds, and writes
/// nothing: for example, a fixed path of fields. Then the get-put, put-get and put-put laws
/// hold (argued, not proved), and `lens` of two such projections is one too.
///
/// Other projections can break the laws. One that picks `s.0` while `s.0 == 0`, and `s.1`
/// otherwise, breaks put-get: from `(0, 10)`, a put of 1 then a get reads 10. One that counts
/// its calls in `s` breaks get-put. The type prevents neither, so for any other projection
/// the lens laws are the caller's claim.
///
/// This is not folklore. The verification line RustHorn, RustHornBelt and Creusot models
/// `&mut T` as the pair of the current value and the final, prophesied value. That pair is
/// the lens presentation, and on it the line translates Rust programs to pure functional
/// programs. This library's mutation story rests on the same fact.
pub fn lens<S, A: 'static, B>(
    p: impl Fn(&mut S) -> &mut A,
    q: impl Fn(&mut A) -> &mut B,
) -> impl Fn(&mut S) -> &mut B {
    move |s| q(p(s))
}

/// Re-exported for the signatures of steps and visits.
pub use core::ops::ControlFlow;

// The tests are application code: the lints the library is exempt from apply to them.
#[cfg(test)]
#[warn(clippy::disallowed_methods, clippy::disallowed_types)]
mod tests {
    use super::*;
    // A crossing to std: these tests read what a run gives into std's `Vec`, whatever its
    // contract, to compare it with a literal.
    #[allow(clippy::disallowed_types)]
    type Vec<T> = alloc::vec::Vec<T>;
    use alloc::{string::String, string::ToString};

    #[test]
    // A witness about Rust: a shared `Cell` is what `Wysiwyg` excludes.
    #[allow(clippy::disallowed_types)]
    fn copy_diagonal_on_shared_cell_breaks_the_independence_law() {
        // `&Cell<i32>` is `Copy`, so the diagonal exists in the syntax:
        use core::cell::Cell;
        let cell = Cell::new(0);
        let x: &Cell<i32> = &cell;
        let (a, b) = (x, x); // the bitwise Δ that `Copy` licenses
                             // ...but the halves are not independent: a mutation through `a`
                             // shows through `b`. The independence law fails here, in the
                             // run — the exact content `Wysiwyg` excludes and a `Copy`
                             // bound readmits. (The other direction — a lawful copy can
                             // only be the diagonal — is `Comonoid.dup-unique`;
                             // this half is a fact about Rust's semantics, so Rust
                             // witnesses it.)
        a.set(41);
        assert_eq!(b.get(), 41); // both names refer to one cell
                                 // and the entanglement is symmetric:
        b.set(b.get() + 1);
        assert_eq!(a.get(), 42);
    }

    #[test]
    fn comonoid_laws() {
        let x = String::from("witness");
        let (a, b) = x.clone().dup();
        assert_eq!(a, x);
        assert_eq!(b, x);
        // coassociativity up to reassoc:
        let (p, q) = x.clone().dup();
        let (l1, l2) = p.dup();
        assert_eq!((l1, l2, q), (x.clone(), x.clone(), x));
    }

    #[test]
    fn wysiwyg_excludes_aliased_duplication() {
        // Positive: these compile (are Wysiwyg).
        fn requires_wysiwyg<T: Wysiwyg>() {}
        requires_wysiwyg::<u32>();
        requires_wysiwyg::<(bool, char)>();
        requires_wysiwyg::<alloc::string::String>();
        // Borrowed data shows what it points to: shared copies are lawful.
        requires_wysiwyg::<&alloc::string::String>();
        requires_wysiwyg::<&str>();
        requires_wysiwyg::<&[u8]>();
        requires_wysiwyg::<Arc<Vec<u8>>>();
        let s = alloc::string::String::from("seen");
        let (a, b) = (&s).dup();
        assert_eq!((a, b), (&s, &s));
        // No impl covers the negative instances (*mut T, std Rc, Cell,
        // &mut T), and that absence is the check; the `compile_fail` on the
        // trait checks `&Cell`. This test pins the positive direction, so a
        // regression that drops a leaf fails here.
    }

    #[test]
    fn galois_alignment() {
        struct Align8;
        impl RoundTripApprox<usize, usize> for Align8 {
            fn lower(&self, a: usize) -> usize {
                a.div_ceil(8)
            } // up into units
            fn upper(&self, b: usize) -> usize {
                b * 8
            } // units back to bytes
        }
        use crate::iter::Iterator as Stream;
        assert!(Stream::all(0..100usize, |a| Stream::all(0..20usize, |b| {
            round_trip_approx_law(&Align8, a, b)
        })));
    }

    #[test]
    fn retract_roundtrip() {
        struct Dec; // i32 <-> decimal string
        impl RoundTripExact<i32> for Dec {
            type Repr = String;
            fn ser(&self, t: &i32) -> String {
                t.to_string()
            }
            fn de(&self, r: String) -> Option<i32> {
                r.parse().ok()
            }
        }
        use crate::iter::{IntoIterator as Source, Iterator as Stream};
        let samples = Source::into_iter(crate::vec![-5i32, 0, 42, i32::MAX]);
        assert!(Stream::all(samples, |t| Dec.de(Dec.ser(&t)) == Some(t)));
        // canonicalisation: "+42" is read back, then written out canonically
        let canon = Dec.ser(&Dec.de("+42".into()).unwrap());
        assert_eq!(Dec.de(canon), Dec.de("+42".into()));
    }

    #[test]
    fn lens_by_reborrow() {
        struct Engine {
            rpm: u32,
        }
        struct Car {
            engine: Engine,
        }
        let rpm = lens(|c: &mut Car| &mut c.engine, |e: &mut Engine| &mut e.rpm);
        let mut car = Car {
            engine: Engine { rpm: 800 },
        };
        *rpm(&mut car) = 6000;
        assert_eq!(*rpm(&mut car), 6000);
    }
}
