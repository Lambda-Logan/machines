//! # `iter` — iterators that declare what they provide
//!
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::fold::Sum;
//! let evens: Vec<u32> = vec![1u32, 2, 3, 4].into_iter().filter(|x| x % 2 == 0).collect();
//! assert_eq!(evens, vec![2, 4]);
//! assert_eq!(evens.into_iter().fold(Sum(0)), Sum(6));
//! ```
//!
//! * **Get a stream**: a collection, a `str` piece, a range or an `Option`. Each declares its
//!   contract. A std iterator comes in with [`from_std`], with the contract of its type.
//!   Another crate's comes in with [`from_unseen`]. It declares the weakest idempotence and
//!   order, that the stream ends or stalls, and that a reader may stop early. [`declare`]
//!   gives your claim, with its `lawful_reasoning`.
//! * **Shape it**: `map`, `filter`, `take`, `zip`, `flat_map`, `through(machine)`.
//! * **Answer**: `fold(state)`, `collect`, `sum`, `count`, `max`, `first`, `find`, `any`.
//!   Each answer method declares what it requires of the stream.
//! * **Not here**: `next` (sealed: [`crate::sealing`]), `for_each` and the other loops by
//!   another name.
//!
//! ## Details
//! An [`Iterator`] gives items, and its `Contract` ([`crate::execution`]) answers four
//! questions about them. Does every item arrive once? Is the order the same on every run?
//! Does the stream end? Is a prefix a valid answer?
//!
//! A consumer declares what it requires, and the compiler checks one against the other. That shared contract is what a `for` loop over
//! a std iterator lacks. It is also why application code drives machines instead of writing
//! loops.
//!
//! Std iterators come in through [`from_std`], which gives each the contract true of its type
//! ([`crate::std_iters::StdContract`]). Another crate's iterator comes in through
//! [`from_unseen`], which declares only that the stream ends or stalls and that a reader may
//! drop it early. Every function that gives a stream a stronger contract is a claim
//! ([`declare`], [`unfold`], [`unfold_ending`], [`forever`]). A claim states the contract in
//! full, and it takes a `lawful_reasoning` string that states why the contract holds. Nothing
//! checks a claim: the string makes it findable, and it states what to test.
//!
//! Implementing [`Iterator`] for a type of your own declares its `Contract`. That is a law,
//! as it is with `Ord`: the compiler does not check it, and a false one is a logic error.
//!
//! A stream may also implement std's `DoubleEndedIterator`, and not be stored. The same law
//! then covers reading it from its far end (`rev`). Such a reading is a reading of the same
//! value, with the same contract. It gives its items once, in the reverse of a consistent
//! order, and it ends when the stream ends. A part of the reversal is as much an answer as a
//! part read from the front.
//!
//! std's value types keep that law ([`crate::std_iters`]). A stored stream keeps it by what
//! its exit policy means ([`crate::execution`]), and a `declare`d iterator keeps it by its
//! caller's claim (`declare`'s Safety). A stream that is also `Clone` declares that a clone
//! is another reading from where the stream stands, with the same contract
//! ([`Iterator::cycle`]).
//!
//! std's iterators over values (`str::split`, ranges, `Option`, `path::Components`, ...) and
//! std's adapters over them are iterators of this crate too, each with the strongest contract
//! true of it. [`crate::std_iters`] lists them and argues each one.
//!
//! Their own methods share
//! names with std's `Iterator`, which std's prelude keeps in scope. So on one of them a
//! method call is ambiguous, unless the module replaces std's prelude
//! (`#![no_implicit_prelude]` with `machines::mtd::prelude`). Passing one where an
//! [`IntoIterator`] is taken works anywhere (`fold_wrapped`, `chain`, `zip`, `flat_map`). The
//! collections of [`crate::collections`] are sources too.
//!
//! A stream's methods are its steps (`map`, `filter`, `enumerate`, `take`, `zip`, ...) and
//! the reads that stop at an item (`first`, `find`, `position`, `nth`, `any`, `all`). Where
//! one has std's name, it has std's meaning, and it declares what that meaning requires.
//! `first` requires an order. `position` requires an order and no retries. Both require that
//! the stream may be stopped.
//!
//! A fold reads every item for one answer at the end. [`Iterator::fold`] is std's fold, with
//! a state as the starting value. The stream acts on the state, and the state declares what
//! it requires ([`crate::machines::MutatedBy`]). `items.fold(&mut held)` folds in place.
//!
//! [`Iterator::fold_with_default`] is the fold of a semigroup, whose default is the answer
//! for no items only. A fold with an answer of its own is a machine
//! ([`crate::machines::Machine`], run by `fold_wrapped` or `fold`). [`crate::fold`] has the
//! totals, the extremes and the count, and a machine composes with others where a method
//! cannot (`Pair(count(), sum())` reads the stream once).
//!
//! std's methods are here too, each with the requirement its answer has. `count` and `sum`
//! require each item once, in any order, and an end. `max` requires only an end. `last`
//! and `max_by_key` require an order. `take_while` requires a stream that allows an early
//! stop. Every closure a method takes is `Fn`, so the method calls it through a shared
//! reference.
//!
//! `Fn` does not prevent interior mutability: a `move` closure that owns a `Cell` can count
//! its calls. So the crate separately requires that a closure's answers not depend on the
//! arrival order. mtd's clippy settings reject `Cell`, `RefCell`, `Mutex`, the atomics and
//! `thread_local!`. std's `fold(init, f)` and `try_fold` take no closure here: they fold
//! into a state (`items.fold(state)`), and a step with memory is
//! [`crate::machines::Mealy`].
//!
//! std's loops by another name are not here. `for_each`, `try_for_each`, `reduce` and `scan`
//! put the work in a closure with no stated law. `max_by`, `min_by`, `is_sorted_by` and
//! `rposition` take a comparator, or count from the far end, with no law either.
//!
//! Fold into a
//! state, run a machine, or give a key (`max_by_key`); mtd's clippy settings refuse std's
//! forms. [`Iterator::next`] is sealed ([`crate::sealing`]): the methods read the items, and
//! each one declares what it requires. Where the compiler rejects such a pair, the refusal
//! names the clause that failed.
//! [`crate::execution`](crate::execution#a-refusal-and-the-three-ways-to-fix-it) walks
//! through one refusal and the three ways to fix it.
//!
//! [`Iterator::collect`] builds a [`FromIterator`] as std's does: a map keeps the last value
//! for a key, and `Option` stops at the first `None`. It is the fold from the unit of the
//! state std means (`FromIterator::Builder`). That state may differ from the type's own
//! state. A map of totals merges what it takes (the crate's meaning, `items.fold(map)`),
//! where `collect` keeps the last value.
//!
//! The crate assumes one thing of every closure an iterator or a machine takes. The closure
//! does not make an answer depend on the arrival order. Where calls may come in any order, a
//! closure's answer depends only on its argument. Machines take `Fn`, and `Fn` does not
//! prevent a `Cell` inside the closure. So this requirement stands apart from the bound:
//! state lives in the machine's `State`. The crate assumes the same of the trait impls it
//! calls (`Ord`, `StableOrd`, `Eq`, `Hash`, `Plus`): each one is lawful.

#[cfg(feature = "std")]
use crate::base::Comonoid;
use crate::base::Wysiwyg;
use crate::execution::*;
use crate::machines::{After, Folds, Stops};
use crate::machines::{
    ContractMorphism, Enumerate, Filter, Filters, HasUnit, InfalliblyMutatedBy, Machine, Map,
    MergeSorted, MutatedBy, Side, Tee, Values,
};
#[cfg(feature = "std")]
use crate::machines::{FirstSeen, PerKey};
use crate::push_based::Faucet;
use crate::sealing::Sealed;
#[cfg(feature = "std")]
use alloc::collections::VecDeque;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::convert::Infallible;
#[cfg(feature = "std")]
use core::hash::Hash;
use core::marker::PhantomData as P;
use core::ops::ControlFlow::{self, Break, Continue};

/// Items that [`Iterator::is_sorted`] compares under the repeats clause `R`. A retry repeats
/// an item in place, and the check compares it with itself. That changes nothing only if an
/// item is at most itself, which `Ord` makes sure of. `PartialOrd` does not: `NaN` is not at
/// most `NaN`. So a stream that may retry needs `Ord`, and one with no retries needs
/// `PartialOrd`. The trait is sealed.
#[diagnostic::on_unimplemented(
    message = "this stream may repeat an item in place, and `{Self}` may not be at most itself",
    label = "needs `{Self}: Ord`: a repeat of an item compares with itself",
    note = "`PartialOrd` alone lets an item be incomparable with itself (`f64::NAN`), so a repeat changes the answer",
    note = "give the items a total order (`Ord`; for floats, `total_cmp` in a key), or read a stream with no retries (`RepeatsMatter`)"
)]
pub trait SortedUnder<R>: PartialOrd + sorted::Sealed<R> {}
mod sorted {
    pub trait Sealed<R> {}
}
impl<T: PartialOrd> sorted::Sealed<RepeatsMatter> for T {}
impl<T: PartialOrd> SortedUnder<RepeatsMatter> for T {}
impl<T: Ord> sorted::Sealed<Idempotent> for T {}
impl<T: Ord> SortedUnder<Idempotent> for T {}

/// Gives items, one at a time, on request. `Item` and `Contract` (what it provides) are those
/// of the [`Faucet`] every iterator is. An iterator pushes its items into a sink by reading
/// them (`push_based::pull`). Implementing it takes two impls: the [`Faucet`] impl, written
/// by [`crate::faucet_by_pull`], and this one. `next` is sealed: an impl receives a
/// [`Sealed`], and an adapter passes its own on to the stream it reads.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, faucet_by_pull};
/// struct Countdown(u32);
/// faucet_by_pull! { [] Countdown => u32, Plain; }
/// impl Iterator for Countdown {
///     fn next(&mut self, _: Sealed) -> Option<u32> {
///         self.0 = self.0.checked_sub(1)?;
///         Some(self.0)
///     }
/// }
///
/// struct Doubled<I>(I);
/// faucet_by_pull! { [I: Iterator<Item = u32>] Doubled<I> => u32, I::Contract; }
/// impl<I: Iterator<Item = u32>> Iterator for Doubled<I> {
///     fn next(&mut self, s: Sealed) -> Option<u32> {
///         self.0.next(s).map(|x| x * 2)
///     }
/// }
/// ```
/// Outside an impl, nothing can call `next`. "The next item" of a stream with no order names
/// the arrival order, which the contract does not state. Read with the methods, which declare
/// what they require (`first`, `peekable`, a fold).
/// ```compile_fail,E0061
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, iter::declare};
/// let mut bag = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([3u32, 1], "a literal array, each item once in its written order: `AnyOrder` is weaker");
/// let x = bag.next(); // error[E0061]: `next` takes a `Sealed`, which only the crate makes
/// ```
pub trait Iterator: Faucet {
    /// The next item. Sealed: see [`crate::sealing`].
    fn next(&mut self, sealed: Sealed<'_>) -> Option<Self::Item>;

    /// Put a machine after this iterator: the result gives what the machine yields. The
    /// machine's footnote is not an item; [`Through::end`] gives it.
    fn through<M: Machine<Self::Item, F>, F>(self, m: M) -> Through<Self, M, F>
    where
        Self: Sized,
        Self::Contract: Satisfies<M::InputContract>,
    {
        Through::new(self, m)
    }

    /// The first item. After `filter` this is a search. It requires a consistent order, and
    /// a later repeat cannot matter[^p1]. It stops reading after one item.
    ///
    /// [^p1]: Proved in `agda/`: `Summaries.first-ignores-late`.
    fn first(mut self) -> Option<Self::Item>
    where
        Self: Sized,
        Self::Contract: Satisfies<MayStop<Idempotent, ConsistentOrder>>,
    {
        self.next(Sealed::new())
    }

    /// Item by item. Offered where the consistency does not mention keys, so the contract
    /// is kept; for pairs see `map_values` and `rekey`.
    fn map<B, F: Fn(Self::Item) -> B>(self, f: F) -> Through<Self, Map<F>, ()>
    where
        Self: Sized,
        <Self::Contract as Clauses>::Consistency: NotKeyed,
    {
        Through::new(self, Map(f))
    }
    /// `map` for a stream whose consistency is stated per key, when the keys may change.
    fn rekey<B, F: Fn(Self::Item) -> B>(self, f: F) -> Through<Self, Map<F>, ()>
    where
        Self: Sized,
    {
        Through::new(self, Map(f))
    }
    /// Changes the values of pairs and keeps the keys, and with them the contract. It weakens
    /// only what was stated about the values' own keys ([`crate::machines::KeepsKeys`]).
    fn map_values<K, V, W, F: Fn(V) -> W>(self, f: F) -> Through<Self, Values<F>, ()>
    where
        Self: Sized + Iterator<Item = (K, V)>,
    {
        Through::new(self, Values(f))
    }
    /// The items `f` says yes to. On a stream that never ends it may stall (`next` never
    /// returns). So the result is only known to maybe end ([`Filters`]). On a stream that
    /// ends, it ends.
    fn filter<F: Fn(&Self::Item) -> bool>(self, f: F) -> OnlySome<Through<Self, Filter<F>, ()>>
    where
        Self: Sized,
    {
        OnlySome(Through::new(self, Filter(f)))
    }
    /// Drops the `None`s. The items that remain are unchanged; as for `filter`, a stream
    /// that never ends may stall.
    fn only_some<T>(self) -> OnlySome<Self>
    where
        Self: Sized + Iterator<Item = Option<T>>,
    {
        OnlySome(self)
    }
    /// Each item becomes an iterator of its own, read to its end before the next item
    /// (`execution::Flattened`). Inner iterators may be empty, so a stream that never ends
    /// may stall, as for `filter`.
    fn flat_map<U: IntoIterator, F: Fn(Self::Item) -> U>(self, f: F) -> FlatMap<Self, F, U>
    where
        Self: Sized,
        Self::Contract: Flattened<U::Contract>,
    {
        FlatMap(self, f, None)
    }
    /// Pairs each item with its position.
    fn enumerate(self) -> Through<Self, Enumerate, ()>
    where
        Self: Sized,
        Self::Contract: Satisfies<Strict>,
    {
        self.through(Enumerate)
    }
    /// Each item with the number of its first occurrence: see [`FirstSeen`].
    #[cfg(feature = "std")]
    fn number_by_first_seen(self) -> Through<Self, FirstSeen<Self::Item>, ()>
    where
        Self: Sized,
        Self::Item: Eq + Hash + Comonoid,
        Self::Contract: Satisfies<Needs<Idempotent, ConsistentOrder, AnyEnding, AnyExit>>,
    {
        self.through(FirstSeen::default())
    }
    /// Each value with its position within its key: see [`PerKey`].
    #[cfg(feature = "std")]
    fn number_per_key<K: Eq + Hash + Comonoid, V>(self) -> Through<Self, PerKey<K>, ()>
    where
        Self: Sized + Iterator<Item = (K, V)>,
        Self::Contract:
            Satisfies<Needs<RepeatsMatter, Per<AnyOrder, ConsistentOrder>, AnyEnding, AnyExit>>,
    {
        self.through(PerKey::default())
    }
    /// The first `n` items; it never reads item n + 1. It ends whenever its input ends or
    /// keeps producing ([`crate::machines::Takes`]), and it stops reading early, so its input must allow that.
    /// A count of arrivals requires each item once. In no order, the first `n` arrivals are a
    /// part an arrival chose ([`SoFar`]). A reader that may stop early reads that part, and
    /// one that requires the whole refuses it.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::HashSet;
    /// let ids = HashSet::from([3u32, 8, 12]);
    /// assert!(ids.into_iter().take(2).all(|n| n > 2));
    /// ```
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::HashSet;
    /// let ids = HashSet::from([3u32, 8, 12]);
    /// // error: this stream is a part of a stream with no order (`SoFar`), and this consumer needs the whole
    /// let _ = ids.into_iter().take(2).sum::<u32>();
    /// ```
    fn take(self, n: usize) -> Take<Self>
    where
        Self: Sized,
        Self::Contract: Satisfies<MayStop<RepeatsMatter, AnyOrder>>,
        <Self::Contract as Clauses>::Consistency: Cutting,
    {
        Take(self, n)
    }

    /// This iterator, then the other (`execution::Chained`).
    fn chain<B: IntoIterator<Item = Self::Item>>(self, b: B) -> Chain<Self, B::IntoIter>
    where
        Self: Sized,
        Self::Contract: Chained<B::Contract>,
    {
        Chain(Some(self), b.into_iter())
    }
    /// Pairs by position. A repeat or a reordering on either side changes every later pair,
    /// so both sides must have no retries and a consistent order. Nothing reads the longer
    /// side to its end, so both sides must allow stopping early:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::iter::from_std;
    /// from_std([1, 2]).zip(from_std(['a', 'b']));
    /// ```
    fn zip<B: IntoIterator>(self, b: B) -> Zip<Self, B::IntoIter>
    where
        Self: Sized,
        Self::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>> + Zipped<B::Contract>,
        B::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        Zip(self, b.into_iter())
    }
    /// All items of both, each with its side, interleaved in a way the contract does not
    /// state. To choose the interleaving, use a [`Tee`] (`through_tee`).
    fn merge<B: IntoIterator<Item = Self::Item>>(self, b: B) -> Merge<Self, B::IntoIter>
    where
        Self: Sized,
        Self::Contract: Merged<B::Contract>,
    {
        Merge(Some(self), Some(b.into_iter()), Side::Left)
    }
    /// Every pair of values that share a key. It remembers all items of both sides, so
    /// either side may still be arriving; its memory only grows. A pair carries the key of
    /// its later half, so keys must be [`StableOrd`]. A value is copied into every pair it
    /// joins, so values are [`Wysiwyg`]: what one pair's reader does cannot reach another.
    /// It requires nothing of order or retries: a retried row only repeats its pairs, so the
    /// pairs may repeat when either side may ([`Joined`]). The join of two sets is a set:
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, iter::declare};
    /// type Set = Provides<Idempotent, AnyOrder, AlwaysEnds, CanExitEarly>;
    /// let a = declare::<Set, _>([(1u8, 'a'), (1, 'a')], "a literal array, each item once in its written order: `Set` is weaker, and it reads the second `(1, 'a')` as a repeat");
    /// let b = declare::<Set, _>([(1u8, 'x')], "a literal array of one item: `Set` is weaker");
    /// assert!(a.join(b).all(|(k, (v, w))| (k, v, w) == (1, 'a', 'x')));
    /// ```
    /// So a count of the pairs of a set is refused:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, iter::declare};
    /// type Set = Provides<Idempotent, AnyOrder, AlwaysEnds, CanExitEarly>;
    /// let a = declare::<Set, _>([(1u8, 'a'), (1, 'a')], "a literal array, each item once in its written order: `Set` is weaker, and it reads the second `(1, 'a')` as a repeat");
    /// let b = declare::<Set, _>([(1u8, 'x')], "a literal array of one item: `Set` is weaker");
    /// // error: items of this stream may arrive more than once, and this consumer sees each arrival
    /// let _ = a.join(b).count();
    /// ```
    #[cfg(feature = "std")]
    fn join<
        K: StableOrd + Hash + Clone,
        V: Wysiwyg + Clone,
        W: Wysiwyg + Clone,
        B: IntoIterator<Item = (K, W)>,
    >(
        self,
        b: B,
    ) -> Join<Self, B::IntoIter, K, V, W>
    where
        Self: Sized + Iterator<Item = (K, V)>,
        Self::Contract: Joined<B::Contract>,
    {
        Join {
            a: Some(self),
            b: Some(b.into_iter()),
            turn: Side::Left,
            left: std::collections::HashMap::new(),
            right: std::collections::HashMap::new(),
            ready: VecDeque::new(),
        }
    }
    /// Two inputs read by a [`Tee`], which chooses the side it reads next.
    fn through_tee<B: IntoIterator, M: Tee<Self::Item, B::Item, F>, F>(
        self,
        b: B,
        m: M,
    ) -> ThroughTee<Self, B::IntoIter, M, F>
    where
        Self: Sized,
        Self::Contract: Satisfies<M::Left> + Interleaved<B::Contract>,
        B::Contract: Satisfies<M::Right>,
    {
        let state = Some(m.start());
        ThroughTee {
            a: Some(self),
            b: Some(b.into_iter()),
            machine: m,
            state,
            footnote: P,
        }
    }
    /// Two sorted iterators into one sorted iterator; at a tie, the left item first. The
    /// order is part of the contract, so the result is consistent when both inputs are.
    fn merge_sorted<B: IntoIterator<Item = Self::Item>>(
        self,
        b: B,
    ) -> OnlySome<ThroughTee<Self, B::IntoIter, MergeSorted, ()>>
    where
        Self: Sized,
        Self::Item: StableOrd,
        Self::Contract: Satisfies<Needs<Idempotent, ConsistentOrder, AnyEnding, AnyExit>>
            + Interleaved<B::Contract>,
        B::Contract: Satisfies<Needs<Idempotent, ConsistentOrder, AnyEnding, AnyExit>>,
    {
        OnlySome(self.through_tee(b, MergeSorted))
    }
    /// Look at the next item without taking it.
    fn peekable(self) -> Peekable<Self>
    where
        Self: Sized,
    {
        Peekable(self, None)
    }
    /// The items in sorted order. A sort creates the order, the same whatever the
    /// arrival[^p1]. It keeps whether items may repeat, and it does not change it[^p2]. It
    /// also keeps whether a part is an answer ([`Sorted`]). The proofs cover arrivals of each
    /// item once (`RepeatsMatter`). For `Idempotent` arrivals, both claims are argued, not
    /// proved.
    ///
    /// [^p1]: Proved in `agda/`, for arrivals of each item once: `Sorted.sorted-is-bag-invariant`.
    /// [^p2]: Proved in `agda/`, for arrivals of each item once: `Sorted.sort-keeps-the-bag`.
    fn sorted(
        mut self,
    ) -> Sorted<
        Self::Item,
        <Self::Contract as Clauses>::Idempotence,
        <Self::Contract as Clauses>::ExitPolicy,
    >
    where
        Self: Sized,
        Self::Item: StableOrd,
        Self::Contract: Satisfies<Ends>,
    {
        let mut v = Vec::new();
        let _ = drain(&mut self, |t| {
            v.push(t);
            Continue(())
        });
        v.sort();
        Iter::new(v.into_iter())
    }

    /// `map`, keeping only the `Some`s.
    fn filter_map<B, F: Fn(Self::Item) -> Option<B>>(
        self,
        f: F,
    ) -> OnlySome<Through<Self, Map<F>, ()>>
    where
        Self: Sized,
        <Self::Contract as Clauses>::Consistency: NotKeyed,
    {
        OnlySome(Through::new(self, Map(f)))
    }
    /// Every item after the first `n`. A position requires no retries and a consistent order.
    /// What is left is a part of the stream, so a part must be an answer (`CanExitEarly`), as
    /// for `take`. A part read from the back is as much an answer as one read from the front.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// assert_eq!(vec![5u32, 9, 1].into_iter().skip(1).max(), Some(9));
    /// ```
    /// A fold's provisional answers are an answer only whole (`MustFinish`):
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, iter::declare};
    /// type Estimates = Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds, MustFinish>;
    /// // error: only the whole of this stream is an answer, and this consumer reads part of it
    /// let _ = declare::<Estimates, _>([5u32, 9, 1], "a literal array that stands for provisional estimates; `MustFinish` is weaker than what it gives").skip(1).max();
    /// ```
    fn skip(self, n: usize) -> Skip<Self>
    where
        Self: Sized,
        Self::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        Skip(self, n)
    }
    /// Every `step`th item, from the first, as std's `step_by`. It panics if `step` is 0, as
    /// std's does.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// let tens: Vec<u32> = vec![1u32, 2, 3, 4, 5].into_iter().map(|x| x * 10).step_by(2).collect();
    /// assert_eq!(tens, vec![10, 30, 50]);
    /// ```
    /// A position means something only in an order, and a retry shifts the stride. So it
    /// requires each item once, in order, and that a part is an answer, as `skip` does. The
    /// output keeps the input's contract. A set's members have no positions, and
    /// [`ConsistentOrder`] shows that refusal.
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, iter::declare};
    /// type Estimates = Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds, MustFinish>;
    /// // error: only the whole of this stream is an answer, and this consumer reads part of it
    /// let _ = declare::<Estimates, _>([5u32, 9, 1], "a literal array that stands for provisional estimates; `MustFinish` is weaker than what it gives").step_by(2).max();
    /// ```
    fn step_by(self, step: usize) -> StepBy<Self>
    where
        Self: Sized,
        Self::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        assert!(step != 0, "`step_by` needs a step of at least 1");
        StepBy {
            it: self,
            gap: step - 1,
            skip: 0,
        }
    }
    /// A double-ended std source, read from its far end: std's `Rev` (see
    /// [`crate::std_iters`]). A stored stream has its own `rev` ([`Iter::rev`]).
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// assert_eq!(Iterator::rev("abc".chars()).first(), Some('c'));
    /// // An adapter's output, stored first, then read from its far end:
    /// let tens: Vec<u32> = vec![1u32, 2, 3].into_iter().map(|x| x * 10).collect();
    /// let back: Vec<u32> = tens.into_iter().rev().collect();
    /// assert_eq!(back, vec![30, 20, 10]);
    /// ```
    /// It is not offered on the crate's adapters. They read their input from the front. A
    /// machine's state carries from item to item (`enumerate`'s positions, `take`'s count, a
    /// `Mealy` step). So their output has no far end until it is stored whole. Collect it
    /// into a `Vec` with the list contract, and read that in reverse ([`Reversible`]):
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// // error: `Through<..>` cannot be read from its far end
    /// let _ = vec![1u32, 2, 3].into_iter().map(|x| x * 10).rev();
    /// ```
    fn rev(self) -> core::iter::Rev<Self>
    where
        Self: Sized + Reversible,
    {
        core::iter::Iterator::rev(self)
    }
    /// The stream again and again, as std's `cycle`. Each pass reads a clone of the stream
    /// as it was when `cycle` was called.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// let ab: Vec<char> = vec!['a', 'b'].into_iter().filter(|c| *c != 'x').cycle().take(5).collect();
    /// assert_eq!(ab, vec!['a', 'b', 'a', 'b', 'a']);
    /// ```
    /// A clone is another reading of the stream from where it stands. By a law of
    /// implementing [`Iterator`] for a type that is also `Clone`, it gives the same items with
    /// the same contract. The crate's adapters and std's value types keep it. So each pass
    /// gives what the input declares, and a pass joined to a pass keeps it. The output keeps
    /// every clause but finiteness, which becomes `lattice::Cycling`'s image. An empty stream
    /// still ends, and any other never does (`Lattice.rust-img-cycling`).
    ///
    /// It asks nothing of the contract. Each item is a copy for another pass, so the items
    /// must be [`Wysiwyg`], as for `vec![x; n]`. The compiler rejects a stream that cannot be
    /// read again; store it first:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::iter::unfold;
    /// let halvings = unfold(8u32, |n| (n > 0).then(|| (n, n / 2)), "the step reads only its seed");
    /// // error: the trait bound `impl Iterator<..>: Clone` is not satisfied
    /// let _ = halvings.cycle();
    /// ```
    fn cycle(self) -> Cycle<Self>
    where
        Self: Sized + Clone,
        <Self as Faucet>::Item: Wysiwyg,
    {
        Cycle {
            start: self.clone(),
            it: self,
        }
    }
    /// The number of items: [`crate::fold::count`]. It counts a retry twice, so it requires
    /// each item once, in any order.
    fn count(mut self) -> usize
    where
        Self: Sized,
        Self::Contract: Satisfies<Counted> + Satisfies<Ends>,
    {
        let mut n = 0usize;
        let _ = drain(&mut self, |_| {
            n += 1;
            Continue(())
        });
        n
    }
    /// The total, in any order: [`crate::fold::sum`]. It adds with [`crate::fold::Plus`]
    /// (saturating, checked or wrapping, as the type states; not floats), so it is the same
    /// in every order. std's `sum` panics on overflow in debug builds, and this one does not.
    /// It requires each item once. `S` may be wider than the items (`u64` from `u32`).
    fn sum<S: crate::fold::Plus + MadeFrom<Self::Item>>(mut self) -> S
    where
        Self: Sized,
        Self::Contract: Satisfies<Counted> + Satisfies<Ends>,
    {
        let mut total = S::zero();
        let _ = drain(&mut self, |t| {
            total.plus(S::made_from(t));
            Continue(())
        });
        total
    }
    /// The product, in any order: [`crate::fold::product`], with [`crate::fold::Times`]. It
    /// requires each item once.
    fn product<S: crate::fold::Times + MadeFrom<Self::Item>>(mut self) -> S
    where
        Self: Sized,
        Self::Contract: Satisfies<Counted> + Satisfies<Ends>,
    {
        let mut product = S::one();
        let _ = drain(&mut self, |t| {
            product.times(S::made_from(t));
            Continue(())
        });
        product
    }
    /// The largest item: [`crate::fold::max`]. It ignores order and repeats. Of equal items it
    /// gives the last, as std's does; for a [`StableOrd`] type equal items cannot be told
    /// apart.
    fn max(mut self) -> Option<Self::Item>
    where
        Self: Sized,
        Self::Item: StableOrd,
        Self::Contract: Satisfies<Any> + Satisfies<Ends>,
    {
        let mut best = None;
        let _ = drain(&mut self, |t| {
            best = match best.take() {
                Some(b) if t < b => Some(b),
                _ => Some(t),
            };
            Continue(())
        });
        best
    }
    /// The smallest item: [`crate::fold::min`]. As [`Iterator::max`]; of equal items it gives
    /// the first, as std's does.
    fn min(mut self) -> Option<Self::Item>
    where
        Self: Sized,
        Self::Item: StableOrd,
        Self::Contract: Satisfies<Any> + Satisfies<Ends>,
    {
        let mut best = None;
        let _ = drain(&mut self, |t| {
            best = match best.take() {
                Some(b) if b <= t => Some(b),
                _ => Some(t),
            };
            Continue(())
        });
        best
    }
    /// The last item: [`crate::fold::last`]. It requires an order, and a repeat in place
    /// changes nothing.
    fn last(mut self) -> Option<Self::Item>
    where
        Self: Sized,
        Self::Contract: Satisfies<InOrder> + Satisfies<Ends>,
    {
        let mut last = None;
        let _ = drain(&mut self, |t| {
            last = Some(t);
            Continue(())
        });
        last
    }
    /// Whether `f` says yes to some item. The answer does not depend on order or repeats; it
    /// stops at the first yes, so the stream must allow stopping. Over a stream that never
    /// ends and has no yes, it does not return, as std's does not.
    fn any<F: Fn(Self::Item) -> bool>(mut self, f: F) -> bool
    where
        Self: Sized,
        Self::Contract: Satisfies<MayStop<Idempotent, AnyOrder>>,
    {
        drain(&mut self, |t| if f(t) { Break(()) } else { Continue(()) }).is_break()
    }
    /// Whether `f` says yes to every item, as for `any`.
    fn all<F: Fn(Self::Item) -> bool>(mut self, f: F) -> bool
    where
        Self: Sized,
        Self::Contract: Satisfies<MayStop<Idempotent, AnyOrder>>,
    {
        drain(&mut self, |t| if f(t) { Continue(()) } else { Break(()) }).is_continue()
    }
    /// The first item `f` says yes to: `filter`, then `first`.
    fn find<F: Fn(&Self::Item) -> bool>(mut self, f: F) -> Option<Self::Item>
    where
        Self: Sized,
        Self::Contract: Satisfies<MayStop<Idempotent, ConsistentOrder>>,
    {
        let mut found = None;
        let _ = drain(&mut self, |t| {
            if f(&t) {
                found = Some(t);
                Break(())
            } else {
                Continue(())
            }
        });
        found
    }
    /// The position of the first item `f` says yes to. A position requires no retries and a
    /// consistent order, and it stops there.
    fn position<F: Fn(Self::Item) -> bool>(mut self, f: F) -> Option<usize>
    where
        Self: Sized,
        Self::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        let mut i = 0;
        let mut found = None;
        let _ = drain(&mut self, |t| {
            if f(t) {
                found = Some(i);
                return Break(());
            }
            i += 1;
            Continue(())
        });
        found
    }
    /// The item at position `n` from here, reading through it. As for `position`.
    fn nth(&mut self, mut n: usize) -> Option<Self::Item>
    where
        Self::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        first_kept(self, |t| match n {
            0 => Some(t),
            _ => {
                n -= 1;
                None
            }
        })
    }
    /// std's `fold`, with a state as the starting value: the state takes every item in turn,
    /// and the method gives the state back. A state declares how it takes an item, and what
    /// that requires of the stream ([`MutatedBy`]). The stream must provide that, and it must
    /// end.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::fold::{Max, Sum};
    /// assert_eq!(vec![3u32, 1, 4].into_iter().fold(Sum(0)), Sum(8));
    /// // Any starting value: a semigroup's start takes part in the answer.
    /// assert_eq!(vec![3u32, 1].into_iter().fold(Max(10)), Max(10));
    /// // In place, from a state the caller keeps: `&mut held` is a state.
    /// let mut total = Sum(10u32);
    /// vec![1u32, 2].into_iter().fold(&mut total);
    /// vec![3u32].into_iter().fold(&mut total);
    /// assert_eq!(total, Sum(16));
    /// ```
    /// **The law.** `b.fold(a.fold(s))` is `a.chain(b).fold(s)`, and folding nothing changes
    /// nothing (`Action.feed-++`): the stream acts on the state, and the step determines the
    /// action[^p1]. Each call checks its own stream. The state carries no record of what it took,
    /// and loses nothing by it. A requirement that each of two streams meets is met by their
    /// [`Chained`] contract, which gives no behaviour that neither gives. The converse holds in
    /// every clause but finiteness[^p2], and [`Plain`] is the unit of chaining[^p3].
    ///
    /// What no type catches, and is the caller's, as it already is for `chain`:
    /// * **the same item on both sides of a boundary.** Two segments that each list their
    ///   items once make a history that does so only if they share no item. A source that
    ///   delivers its last item again when it resumes provides `Idempotent` in every stream
    ///   drawn from it.
    /// * **the order of calls made by hand.** `&mut` gives one call after another and
    ///   nothing more: a lock hands it out in race order, and a borrowed segment can be
    ///   delivered twice. Fold segments that are the items of a stream as one stream
    ///   (`batches.flat_map(|b| b).fold(state)`). Their order and retries are then ordinary
    ///   contract checks ([`Flattened`]). `machines::Endo` over a stream of updates is the
    ///   same fold seen as updates[^p4].
    ///
    /// A fold is the state's algebra, then a reader to the end ([`Ends`]). A state never
    /// stops, so what it yields ends as its input does (`machines::Folds`), and the input
    /// meets both requirements: the state's and `Ends`. A stream that never ends is not
    /// folded, because a fold that stops is a machine
    /// (`machines::Machine::fold_wrapped`). A state that requires an order is not fed what
    /// arrived in none:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{fold::Last, iter::from_std};
    /// let _ = from_std([1u32, 2]).fold(Last(0));
    /// ```
    ///
    /// [^p1]: Proved in `agda/`: `Action.feed-unique`.
    /// [^p2]: Proved in `agda/`: `Meet.each⇒chained-meets`, and `Meet.chained-meets⇒each`
    /// for the converse.
    /// [^p3]: Proved in `agda/`: `Meet.plain-is-unit`.
    /// [^p4]: Proved in `agda/`: `Cayley.endo-hom`.
    fn fold<S: InfalliblyMutatedBy<Self::Item>>(mut self, mut start: S) -> S
    where
        Self: Sized,
        Self::Contract: Satisfies<S::Contract> + Satisfies<Ends>,
    {
        let _ = drain(&mut self, |t| {
            start.eat(t);
            Continue(())
        });
        start
    }
    /// The fold from a seed: every item read into it, and the answer given back. The seed's
    /// type is the algebra ([`crate::machines::Algebra`]). A state takes each item and is the
    /// answer (`Max(v)`, `Last(0)`, a map of summaries, `&mut held` to go on from a state the
    /// caller keeps). A machine with an answer for no items gives its final value (`count()`,
    /// `Pair(count(), sum())`). Haskell: `foldl'` from the seed; for a machine, `L.fold`.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::fold::{count, Max, Sum};
    /// assert_eq!(vec![3u32, 1, 4].into_iter().fold_from(Sum(0)), Sum(8));
    /// // Any seed: a semigroup's seed takes part in the answer.
    /// assert_eq!(vec![3u32, 1].into_iter().fold_from(Max(10)), Max(10));
    /// assert_eq!(vec![3u32, 1].into_iter().fold_from(count()), 2);
    /// // In place, from a state the caller keeps: `&mut held` is a state.
    /// let mut total = Sum(10u32);
    /// vec![1u32, 2].into_iter().fold_from(&mut total);
    /// vec![3u32].into_iter().fold_from(&mut total);
    /// assert_eq!(total, Sum(16));
    /// ```
    /// **The law.** Take a state seed `s`, whose answer is the state itself. Then
    /// `b.fold_from(a.fold_from(s))` is `a.chain(b).fold_from(s)`, and folding nothing changes
    /// nothing (`Action.feed-++`). The stream acts on the state, and the step determines the
    /// action[^p1]. A machine's answer (the `usize` of `count()`) is not a seed, so the law
    /// does not apply to it.
    ///
    /// Each call checks its own stream. The state carries no record of what it took, and loses
    /// nothing by it. A requirement that each of two streams meets is met by their
    /// [`Chained`] contract, which gives no behaviour that neither gives. The converse holds in
    /// every clause but finiteness[^p2], and [`Plain`] is the unit of chaining[^p3].
    ///
    /// What no type catches, and is the caller's, as it already is for `chain`:
    /// * **the same item on both sides of a boundary.** Two segments that each list their
    ///   items once make a history that does so only if they share no item. A source that
    ///   delivers its last item again when it resumes provides `Idempotent` in every stream
    ///   drawn from it.
    /// * **the order of calls made by hand.** `&mut` gives one call after another and
    ///   nothing more: a lock hands it out in race order, and a borrowed segment can be
    ///   delivered twice. Fold segments that are the items of a stream as one stream
    ///   (`batches.flat_map(|b| b).fold_from(state)`). Their order and retries are then ordinary
    ///   contract checks ([`Flattened`]). `machines::Endo` over a stream of updates is the
    ///   same fold seen as updates[^p4].
    ///
    /// A fold is the algebra, then a reader to the end ([`Ends`]). The input meets the
    /// algebra's requirement, and `Ends` pulled back through what the algebra yields. A state
    /// never stops, so what it yields ends as its input does (`machines::Folds`). So no state
    /// folds a stream that never ends into one; a machine that stops reads it
    /// (`take_first().or_none()`, a server). A state that requires an order is not fed what
    /// arrived in none:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{collections::HashSet, fold::Last};
    /// // error: this stream has no order that is the same on every run, and this consumer needs one
    /// let _ = HashSet::from([1u32, 2]).into_iter().fold_from(Last(0));
    /// ```
    ///
    /// [^p1]: Proved in `agda/`: `Action.feed-unique`.
    /// [^p2]: Proved in `agda/`: `Meet.each⇒chained-meets`, and `Meet.chained-meets⇒each`
    /// for the converse.
    /// [^p3]: Proved in `agda/`: `Meet.plain-is-unit`.
    /// [^p4]: Proved in `agda/`: `Cayley.endo-hom`.
    fn fold_from<A: crate::machines::Algebra<Self::Item, How>, How>(self, seed: A) -> A::Answer
    where
        Self: Sized,
        Self::Contract:
            Satisfies<A::Need> + Satisfies<<A::YieldContract as ContractMorphism>::Requires<Ends>>,
    {
        seed.fold_all(self)
    }
    /// The fold from the type's unit, read after every item: `scan_from(unit)`.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::fold::Sum;
    /// let running: Vec<Sum<u32>> = vec![3u32, 1, 4].into_iter().scan::<Sum<u32>>().collect();
    /// assert_eq!(running, vec![Sum(3), Sum(4), Sum(8)]);
    /// ```
    fn scan<A: crate::machines::Unital<Self::Item>>(
        self,
    ) -> Through<Self, crate::scan::Running<A::Machine>, A::Answer>
    where
        Self: Sized,
        crate::scan::Running<A::Machine>: Machine<Self::Item, A::Answer>,
        Self::Contract: Satisfies<
            <crate::scan::Running<A::Machine> as Machine<Self::Item, A::Answer>>::InputContract,
        >,
    {
        Through::new(self, crate::scan::Running(A::unital()))
    }
    /// The fold from a seed, read after every item. Each yield is the answer for the items so
    /// far: Haskell's `scanl`, less its first element, the seed. The seed is a state or a
    /// machine, as for [`Iterator::fold_from`] ([`crate::machines::Scanner`]). It requires
    /// what the scan requires ([`crate::scan::Running`]: an order, and the algebra's
    /// requirement). It asks nothing about ending: its yields are a stream, and whoever reads
    /// them declares what it requires. Every prefix of them is an answer, so they may be cut
    /// short.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{fold::Max, iter::from_std};
    /// let highs: Vec<Max<i32>> = from_std(0..).scan_from(Max(1)).take(3).collect();
    /// assert_eq!(highs, vec![Max(1), Max(1), Max(2)]);
    /// ```
    /// A running answer sees the order, so a stream with none is refused:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{collections::HashSet, fold::Max};
    /// // error: this stream has no order that is the same on every run, and this consumer needs one
    /// let _ = HashSet::from([1u32, 2]).into_iter().scan_from(Max(0));
    /// ```
    fn scan_from<A: crate::machines::Scanner<Self::Item, How>, How>(
        self,
        seed: A,
    ) -> Through<Self, crate::scan::Running<A::Machine>, A::Answer>
    where
        Self: Sized,
        crate::scan::Running<A::Machine>: Machine<Self::Item, A::Answer>,
        Self::Contract: Satisfies<
            <crate::scan::Running<A::Machine> as Machine<Self::Item, A::Answer>>::InputContract,
        >,
    {
        Through::new(self, crate::scan::Running(seed.scanner()))
    }
    /// [`Iterator::fold`] into a state that may refuse: it stops at the first refusal, which
    /// it gives back, and it does not read the rest. By default, a refusal leaves the state
    /// as it was ([`MutatedBy`]). Then a state lent as `&mut held` holds the fold of the items
    /// before the refused one[^p1]. A state that documents a partial take holds more.
    /// Which item is refused first, and what the state took before it, depend on the order.
    /// So it requires a consistent order, and that the stream may be stopped, whatever the
    /// state requires[^p2].
    ///
    /// It is the sink `machines::try_folding`, a fold that may stop. So the stream meets `Ends`
    /// pulled back through what a stopping fold yields (`After<Folds, Stops>`), as
    /// `fold_wrapped` pulls it back. Whether a refusal comes is the state's. So it reads a
    /// stream that never ends until the refusal comes, as `Find` reads one.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, iter::forever};
    /// struct Budget(u32);
    /// impl MutatedBy<u32> for Budget {
    ///     type Contract = Needs<RepeatsMatter, AnyOrder, AnyEnding, AnyExit>;
    ///     type Error = u32;
    ///     fn try_eat(&mut self, cost: u32) -> Result<(), u32> {
    ///         self.0 = self.0.checked_sub(cost).ok_or(cost)?;
    ///         Ok(())
    ///     }
    /// }
    /// let costs = forever(1u32, |n| (n, n.wrapping_add(1)), "the step reads only its seed and always returns: 1, 2, 3, ..., wrapping at `u32::MAX`");
    /// assert_eq!(costs.try_fold(Budget(10)).err(), Some(5)); // 1 + 2 + 3 + 4, then 5 is refused
    /// ```
    /// A fold that cannot refuse never stops, and is refused such a stream (`Iterator::fold`).
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::fmt;
    /// struct Path(Vec<&'static str>);
    /// impl fmt::Display for Path {
    ///     // `f` is borrowed: others wrote to it before, and others write to it after.
    ///     fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    ///         self.0.iter().copied().try_fold(f).map(drop)
    ///     }
    /// }
    /// assert_eq!(format!("<{}>", Path(vec!["usr", "/", "lib"])), "<usr/lib>");
    /// ```
    ///
    /// [^p1]: Proved in `agda/`, for a refusal that leaves the state as it was:
    ///     `TryFeed.stops-at-a-prefix`.
    /// [^p2]: Proved in `agda/`: `Kleisli.kept-sees-order`.
    fn try_fold<S: MutatedBy<Self::Item>>(mut self, mut start: S) -> Result<S, S::Error>
    where
        Self: Sized,
        Self::Contract: Satisfies<S::Contract>
            + Satisfies<StopsAtErr>
            + Satisfies<<After<Folds, Stops> as ContractMorphism>::Requires<Ends>>,
    {
        let mut refused = None;
        let _ = drain(&mut self, |t| match start.try_eat(t) {
            Ok(()) => Continue(()),
            Err(e) => {
                refused = Some(e);
                Break(())
            }
        });
        match refused {
            None => Ok(start),
            Some(e) => Err(e),
        }
    }
    /// The fold of a semigroup, with a default for no items. The first item makes the state
    /// (`From`), and the state takes the rest. `default` is the answer only for no items. A
    /// default takes no part in the answer, where a starting value of [`Iterator::fold`] does.
    /// The largest of -3 and -1, defaulting to 0, is -1, and starting from 0 it is 0.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, fold::Max, iter::declare};
    /// let readings = || declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([-3i32, -1], "a literal array, each item once in its written order: `AnyOrder` is weaker");
    /// assert_eq!(readings().fold_with_default(Max(0)), Max(-1));
    /// assert_eq!(readings().fold(Max(0)), Max(0));
    /// let none = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([0i32; 0], "an empty literal array: it ends at once, and no item can repeat or move");
    /// assert_eq!(none.fold_with_default(Max(0)), Max(0));
    /// ```
    fn fold_with_default<S: From<Self::Item> + InfalliblyMutatedBy<Self::Item>>(
        mut self,
        default: S,
    ) -> S
    where
        Self: Sized,
        Self::Contract: Satisfies<S::Contract> + Satisfies<Ends>,
    {
        match self.next(Sealed::new()) {
            None => default,
            Some(first) => self.fold(S::from(first)),
        }
    }

    /// Build `S` from every item, as std's `collect` does: [`FromIterator`] as a method. `S`
    /// declares what it requires, so `collect::<Vec<T>>()` requires an order and
    /// `collect::<HashSet<T>>()` does not. It reads to the end, so the stream must end.
    fn collect<S: FromIterator<Self::Item>>(self) -> S
    where
        Self: Sized,
        Self::Contract: Satisfies<Needed<S, Self::Item>> + Satisfies<Ends>,
    {
        S::from_iter(self)
    }

    /// The items while `f` says yes. It stops at the first no, so the stream must allow
    /// stopping. A repeat in place is kept or dropped with its item.
    ///
    /// Which items come before the first no depends on the order. In order they are a prefix.
    /// In no order they are a part an arrival chose ([`SoFar`]), as for `until_err`
    /// (`Couplings.Cut.cut-is-a-part`). A reader that may stop early reads that part, and one
    /// that requires the whole refuses it.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::HashSet;
    /// let readings = HashSet::from([3u32, 8, 12]);
    /// assert!(readings.into_iter().take_while(|n| *n < 10).all(|n| n < 10));
    /// ```
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::HashSet;
    /// let readings = HashSet::from([3u32, 8, 12]);
    /// // error: this stream is a part of a stream with no order (`SoFar`), and this consumer needs the whole
    /// let _ = readings.into_iter().take_while(|n| *n < 10).count();
    /// ```
    fn take_while<F: Fn(&Self::Item) -> bool>(self, f: F) -> TakeWhile<Self, F>
    where
        Self: Sized,
        Self::Contract: Satisfies<MayStop<Idempotent, AnyOrder>>,
        <Self::Contract as Clauses>::Consistency: Cutting,
    {
        TakeWhile {
            it: self,
            f,
            done: false,
        }
    }
    /// The items from the first one `f` says no to. Which items those are depends on the
    /// order, and they are a part, so a part must be an answer, as for `skip`. Its first read
    /// drops items until one is a no. So on a stream that never ends it may stall, as `filter`
    /// may. The result is only known to maybe end ([`Filters`], as for std's `SkipWhile`).
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// let rest: Vec<u32> = vec![1u32, 2, 5, 1].into_iter().skip_while(|n| *n < 3).collect();
    /// assert_eq!(rest, vec![5, 1]);
    /// ```
    /// Zipped with a stream that ends, it is not known to end, so a fold that requires an end
    /// is refused:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, iter::forever};
    /// fn needs_an_end<I: Iterator>(_: I) where I::Contract: Satisfies<Needs<Idempotent, AnyOrder, AlwaysEnds, AnyExit>> {}
    /// let zeros = forever(0u32, |n| (n, n), "always 0").skip_while(|_| true); // never returns
    /// // error: this stream may stall (a call that never returns), and this consumer needs every call to return
    /// needs_an_end(zeros.zip(vec![1u8]));
    /// ```
    fn skip_while<F: Fn(&Self::Item) -> bool>(self, f: F) -> SkipWhile<Self, F>
    where
        Self: Sized,
        Self::Contract: Satisfies<MayStop<Idempotent, ConsistentOrder>>,
    {
        SkipWhile {
            it: self,
            f,
            skipping: true,
        }
    }
    /// `f`'s values while it gives `Some`: `map`, then [`Iterator::take_while`]. In no order it
    /// is a part, as for `take_while`:
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::HashSet;
    /// let words = HashSet::from(["4", "15"]);
    /// assert!(words.into_iter().map_while(|w| w.parse::<u32>().ok()).any(|n| n > 3));
    /// ```
    // The answer is the named adapter stack, as std's adapters are, so a caller can name it.
    #[allow(clippy::type_complexity)]
    fn map_while<B, F: Fn(Self::Item) -> Option<B>>(
        self,
        f: F,
    ) -> OnlySome<TakeWhile<Through<Self, Map<F>, ()>, fn(&Option<B>) -> bool>>
    where
        Self: Sized,
        <Self::Contract as Clauses>::Consistency: NotKeyed + Cutting,
        Self::Contract: Satisfies<MayStop<Idempotent, AnyOrder>>,
    {
        OnlySome(TakeWhile {
            it: Through::new(self, Map(f)),
            f: Option::<B>::is_some,
            done: false,
        })
    }
    /// The items, with `f` shown each one as it passes. `f` takes `&` and is `Fn`, as `map`'s
    /// is: what it does outside the stream (printing, logging) is not seen by the contract.
    fn inspect<F: Fn(&Self::Item)>(self, f: F) -> Inspect<Self, F>
    where
        Self: Sized,
    {
        Inspect(self, f)
    }
    /// The items, and `None` for ever after the first `None`.
    fn fuse(self) -> Fuse<Self>
    where
        Self: Sized,
    {
        Fuse(Some(self))
    }
    /// The stream borrowed: what is read through the borrow is gone from the stream. A
    /// borrowed stream may be dropped half read and the rest read later. So it is offered
    /// where that rest is the same on every run. That is the list contract, and that a reader
    /// may stop (`&mut I` as an [`Iterator`]).
    fn by_ref(&mut self) -> &mut Self
    where
        Self: Sized,
        Self::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        self
    }
    /// The items, copied out of their references.
    // The answer is the named adapter stack, as std's adapters are, so a caller can name it.
    #[allow(clippy::type_complexity)]
    fn copied<'a, T: Copy + 'a>(self) -> Through<Self, Map<fn(&'a T) -> T>, ()>
    where
        Self: Sized + Iterator<Item = &'a T>,
        <Self::Contract as Clauses>::Consistency: NotKeyed,
    {
        Through::new(self, Map(copy_of::<T> as fn(&'a T) -> T))
    }
    /// The items, cloned out of their references.
    // The answer is the named adapter stack, as std's adapters are, so a caller can name it.
    #[allow(clippy::type_complexity)]
    fn cloned<'a, T: Clone + 'a>(self) -> Through<Self, Map<fn(&'a T) -> T>, ()>
    where
        Self: Sized + Iterator<Item = &'a T>,
        <Self::Contract as Clauses>::Consistency: NotKeyed,
    {
        Through::new(self, Map(T::clone as fn(&'a T) -> T))
    }
    /// The items of each item, in turn: `flat_map` with nothing to map.
    // The answer is the named adapter stack, as std's adapters are, so a caller can name it.
    #[allow(clippy::type_complexity)]
    fn flatten(self) -> FlatMap<Self, fn(Self::Item) -> Self::Item, Self::Item>
    where
        Self: Sized,
        Self::Item: IntoIterator,
        Self::Contract: Flattened<<Self::Item as IntoIterator>::Contract>,
    {
        FlatMap(
            self,
            identity::<Self::Item> as fn(Self::Item) -> Self::Item,
            None,
        )
    }
    /// The first of `f`'s values that is `Some`: a search, as [`Iterator::find`].
    fn find_map<B, F: Fn(Self::Item) -> Option<B>>(mut self, f: F) -> Option<B>
    where
        Self: Sized,
        Self::Contract: Satisfies<MayStop<Idempotent, ConsistentOrder>>,
    {
        first_kept(&mut self, f)
    }
    /// The item whose key is largest; of equal keys, the last, as std's. Which item that is
    /// depends on the order, so it requires one; a repeat in place changes nothing. The key's
    /// order must be [`StableOrd`]; `f` is `Fn`, as `map`'s is.
    fn max_by_key<K: StableOrd, F: Fn(&Self::Item) -> K>(mut self, f: F) -> Option<Self::Item>
    where
        Self: Sized,
        Self::Contract: Satisfies<InOrder> + Satisfies<Ends>,
    {
        let mut best: Option<(K, Self::Item)> = None;
        let _ = drain(&mut self, |t| {
            let k = f(&t);
            best = match best.take() {
                Some((bk, b)) if k < bk => Some((bk, b)),
                _ => Some((k, t)),
            };
            Continue(())
        });
        best.map(|(_, t)| t)
    }
    /// The item whose key is smallest; of equal keys, the first, as std's. As
    /// [`Iterator::max_by_key`].
    fn min_by_key<K: StableOrd, F: Fn(&Self::Item) -> K>(mut self, f: F) -> Option<Self::Item>
    where
        Self: Sized,
        Self::Contract: Satisfies<InOrder> + Satisfies<Ends>,
    {
        let mut best: Option<(K, Self::Item)> = None;
        let _ = drain(&mut self, |t| {
            let k = f(&t);
            best = match best.take() {
                Some((bk, b)) if bk <= k => Some((bk, b)),
                _ => Some((k, t)),
            };
            Continue(())
        });
        best.map(|(_, t)| t)
    }
    /// The items `f` says yes to, and the rest, each collected as `B`. Each side is the stream
    /// filtered, so each must provide what `B` requires; `B`'s builder may not refuse.
    fn partition<B, F: Fn(&Self::Item) -> bool>(mut self, f: F) -> (B, B)
    where
        Self: Sized,
        B: FromIterator<Self::Item>,
        B::Builder: InfalliblyMutatedBy<Self::Item>,
        <Filters as ContractMorphism>::Provides<Self::Contract>: Satisfies<Needed<B, Self::Item>>,
        Self::Contract: Satisfies<Ends>,
    {
        let (mut yes, mut no) = (B::Builder::unit(), B::Builder::unit());
        let _ = drain(&mut self, |t| {
            if f(&t) {
                yes.eat(t)
            } else {
                no.eat(t)
            }
            Continue(())
        });
        (
            B::seal(Ok(yes), Sealed::new()),
            B::seal(Ok(no), Sealed::new()),
        )
    }
    /// Pairs split into two collections, in one pass: `collect` into a pair.
    fn unzip<A, B, FromA, FromB>(self) -> (FromA, FromB)
    where
        Self: Sized + Iterator<Item = (A, B)>,
        (FromA, FromB): FromIterator<(A, B)>,
        Self::Contract: Satisfies<Needed<(FromA, FromB), (A, B)>> + Satisfies<Ends>,
    {
        self.collect()
    }
    /// Whether each item is at most the next. It requires an order. A repeat in place
    /// compares an item with itself, so over a stream that may retry the items must be `Ord`
    /// ([`SortedUnder`]). It stops at the first item out of order, as the search `any` does.
    /// So over a stream that never ends and never descends it does not return.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::iter::forever;
    /// assert!(!forever(9u32, |n| (n, n.saturating_sub(1)), "the step reads only its seed and always returns: 9, 8, ..., 1, then 0 for ever").is_sorted());
    /// ```
    /// `NaN` is not at most itself, so a repeat of it changes the answer:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::execution::Stutters;
    /// let xs: Vec<f64, Stutters> = vec![f64::NAN].into_iter().collect();
    /// // error: this stream may repeat an item in place, and `f64` may not be at most itself
    /// let _ = xs.into_iter().is_sorted();
    /// ```
    // std's method of this name takes `self` by value, and this method keeps std's signature.
    #[allow(clippy::wrong_self_convention)]
    fn is_sorted(mut self) -> bool
    where
        Self: Sized,
        Self::Item: SortedUnder<<Self::Contract as Clauses>::Idempotence>,
        Self::Contract: Satisfies<MayStop<Idempotent, ConsistentOrder>>,
    {
        let mut prev: Option<Self::Item> = None;
        drain(&mut self, |t| match prev.replace(t) {
            Some(p)
                if prev.as_ref().is_some_and(|t| {
                    !matches!(p.partial_cmp(t), Some(Ordering::Less | Ordering::Equal))
                }) =>
            {
                Break(())
            }
            _ => Continue(()),
        })
        .is_continue()
    }
    /// Whether the keys are sorted: [`Iterator::is_sorted`] on `f`'s values. Over a stream
    /// that may retry, the keys must be `Ord`, as the items must be there.
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::execution::Stutters;
    /// let xs: Vec<u32, Stutters> = vec![1u32].into_iter().collect();
    /// // error: this stream may repeat an item in place, and `f64` may not be at most itself
    /// let _ = xs.into_iter().is_sorted_by_key(|_| f64::NAN);
    /// ```
    // std's method of this name takes `self` by value, and this method keeps std's signature.
    #[allow(clippy::wrong_self_convention)]
    fn is_sorted_by_key<K, F: Fn(Self::Item) -> K>(mut self, f: F) -> bool
    where
        Self: Sized,
        K: SortedUnder<<Self::Contract as Clauses>::Idempotence>,
        Self::Contract: Satisfies<MayStop<Idempotent, ConsistentOrder>>,
    {
        let mut prev: Option<K> = None;
        drain(&mut self, |t| match prev.replace(f(t)) {
            Some(p)
                if prev.as_ref().is_some_and(|k| {
                    !matches!(p.partial_cmp(k), Some(Ordering::Less | Ordering::Equal))
                }) =>
            {
                Break(())
            }
            _ => Continue(()),
        })
        .is_continue()
    }
    /// Compare with another stream item by item, as std's: the first difference decides, and
    /// a stream that ends first is less. Both must give each item once, in order. A search,
    /// as `any` is: over two streams that never end and never differ, it does not return.
    fn cmp<I: IntoIterator<Item = Self::Item>>(self, other: I) -> Ordering
    where
        Self: Sized,
        Self::Item: Ord,
        Self::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
        I::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        compare_streams(self, other.into_iter(), |a, b| Some(a.cmp(b))).unwrap_or(Ordering::Equal)
    }
    /// As [`Iterator::cmp`], for items with a partial order: `None` if two items are not
    /// comparable.
    fn partial_cmp<I: IntoIterator>(self, other: I) -> Option<Ordering>
    where
        Self: Sized,
        Self::Item: PartialOrd<I::Item>,
        Self::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
        I::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        compare_streams(self, other.into_iter(), |a, b| a.partial_cmp(b))
    }
    /// Whether the two streams have equal items, in the same order.
    fn eq<I: IntoIterator>(self, other: I) -> bool
    where
        Self: Sized,
        Self::Item: PartialEq<I::Item>,
        Self::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
        I::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        compare_streams(self, other.into_iter(), |a, b| {
            if a == b {
                Some(Ordering::Equal)
            } else {
                None
            }
        }) == Some(Ordering::Equal)
    }
    /// Whether the two streams differ.
    fn ne<I: IntoIterator>(self, other: I) -> bool
    where
        Self: Sized,
        Self::Item: PartialEq<I::Item>,
        Self::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
        I::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        !self.eq(other)
    }
    /// Whether this stream comes before the other: [`Iterator::partial_cmp`] is `Less`.
    fn lt<I: IntoIterator>(self, other: I) -> bool
    where
        Self: Sized,
        Self::Item: PartialOrd<I::Item>,
        Self::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
        I::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        self.partial_cmp(other) == Some(Ordering::Less)
    }
    /// [`Iterator::partial_cmp`] is `Less` or `Equal`.
    fn le<I: IntoIterator>(self, other: I) -> bool
    where
        Self: Sized,
        Self::Item: PartialOrd<I::Item>,
        Self::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
        I::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        matches!(
            self.partial_cmp(other),
            Some(Ordering::Less | Ordering::Equal)
        )
    }
    /// [`Iterator::partial_cmp`] is `Greater`.
    fn gt<I: IntoIterator>(self, other: I) -> bool
    where
        Self: Sized,
        Self::Item: PartialOrd<I::Item>,
        Self::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
        I::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        self.partial_cmp(other) == Some(Ordering::Greater)
    }
    /// [`Iterator::partial_cmp`] is `Greater` or `Equal`.
    fn ge<I: IntoIterator>(self, other: I) -> bool
    where
        Self: Sized,
        Self::Item: PartialOrd<I::Item>,
        Self::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
        I::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        matches!(
            self.partial_cmp(other),
            Some(Ordering::Greater | Ordering::Equal)
        )
    }
}

/// What [`Iterator::sorted`] gives: the items in order, with the input's idempotence and exit
/// policy. A sort reads every item. But a part of the sorted items (the smallest) is an
/// answer only if a part of the input was. If only the whole input is one, as for a fold's
/// provisional yields, the smallest of them is not.
pub type Sorted<T, U, E> =
    Iter<alloc::vec::IntoIter<T>, Provides<U, ConsistentOrder, AlwaysEnds, E>>;

/// Anything that can be read as an [`Iterator`].
#[diagnostic::on_unimplemented(
    message = "`{Self}` has no contract",
    label = "this is read where a contract is needed",
    note = "a std container holds whatever order it was given, so it has none: use the \
            container of the same name from `machines::mtd::collections` (or `machines::collections`)",
    note = "to state what a std iterator does promise, see `iter::declare`; to promise \
            nothing, `iter::from_unseen`; a std iterator, `iter::from_std`"
)]
pub trait IntoIterator {
    /// What it gives.
    type Item;
    /// What it declares about the items.
    type Contract: Clauses;
    /// The iterator it becomes.
    type IntoIter: Iterator<Item = Self::Item, Contract = Self::Contract>;
    /// Become an iterator.
    fn into_iter(self) -> Self::IntoIter;
}
impl<I: Iterator> IntoIterator for I {
    type Item = I::Item;
    type Contract = I::Contract;
    type IntoIter = I;
    fn into_iter(self) -> I {
        self
    }
}

/// An array carries the list contract ([`Plain`]): its order is its content, each item
/// arrives once, and it ends. [`Plain`] shows what every method then reads.
impl<T, const N: usize> IntoIterator for [T; N] {
    type Item = T;
    type Contract = crate::execution::Plain;
    type IntoIter = Iter<core::array::IntoIter<T, N>, crate::execution::Plain>;
    fn into_iter(self) -> Self::IntoIter {
        Iter::new(core::iter::IntoIterator::into_iter(self))
    }
}
/// A borrowed array: the list contract, as for the array.
impl<'a, T, const N: usize> IntoIterator for &'a [T; N] {
    type Item = &'a T;
    type Contract = crate::execution::Plain;
    type IntoIter = Iter<core::slice::Iter<'a, T>, crate::execution::Plain>;
    fn into_iter(self) -> Self::IntoIter {
        Iter::new(self.iter())
    }
}
/// A slice declares only that it ends, and that a reader may stop early ([`ByHand`]). Its
/// type does not state what filled it, and a std `Vec` filled from a `HashSet` looks ordered
/// and is not. It still reads, for the answers
/// that require nothing: `max`, `any`, a set, `sorted()`. For more, take a
/// [`Seq`](crate::collections::Seq), which carries what filled it, or make a claim with
/// [`declare`].
///
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// let from_somewhere: &[u32] = &[3, 1, 2];
/// assert_eq!(IntoIterator::into_iter(from_somewhere).max(), Some(&3));
/// ```
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// let from_somewhere: &[u32] = &[3, 1, 2];
/// let _ = IntoIterator::into_iter(from_somewhere).last(); // no order
/// ```
impl<'a, T> IntoIterator for &'a [T] {
    type Item = &'a T;
    type Contract = crate::execution::ByHand;
    type IntoIter = Iter<core::slice::Iter<'a, T>, crate::execution::ByHand>;
    fn into_iter(self) -> Self::IntoIter {
        Iter::new(self.iter())
    }
}

crate::faucet_by_pull! { [I: Iterator + ?Sized] &mut I => I::Item, I::Contract, where [I::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>]; }
/// Read through a borrow: the items the iterator has left. Whoever reads through it may stop,
/// and a later reader reads the rest. So it asks what [`Iterator::nth`] asks: the list
/// contract, and that a reader may stop. Only then is the rest after a stop the same on every
/// run.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// let mut it = vec![1u32, 2, 3, 4].into_iter();
/// assert!((&mut it).any(|x| x == 2));
/// assert_eq!(it.sum::<u32>(), 7); // the items after the first 2: [3, 4]
/// ```
/// In no order, what is left after a stop depends on the arrival:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::collections::HashSet;
/// let mut it = HashSet::from([1u32, 2, 3, 4, 5, 6, 7, 8]).into_iter();
/// // error: this stream has no order that is the same on every run, and this consumer needs one
/// let _ = it.by_ref().any(|x| x == 4);
/// let rest: u32 = it.sum(); // the members that arrived after 4: a different total each run
/// ```
/// (`(&mut it).any(..)` is refused too, as E0507: the borrow is not a stream, so the call
/// falls through to `it.any(..)`, which moves `it`.)
/// Under `Idempotent`, `[2, 2, 87]` is `[2, 87]`, yet two reads give `(2, 2)` and `(2, 87)`:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, iter::declare};
/// let mut it = declare::<Stutters, _>([2u32, 2, 87], "a literal array, each item once in its written order: `Stutters` is weaker, and it reads the second 2 as a retry");
/// // error: items of this stream may arrive more than once, and this consumer sees each arrival
/// let _ = (it.by_ref().first(), it.by_ref().first());
/// ```
/// A fold's yields may not be split this way either, because only the whole is an answer
/// ([`MustFinish`]).
///
/// Law: under the list contract, `k` items read through the borrow and then the rest are the
/// stream (Haskell's `splitAt`). To read an unordered stream in parts, give it an order first
/// (`.sorted()`); to stop at an `Err` and keep it, read by value
/// ([`UntilErr::all_then_end`](crate::machines::UntilErr::all_then_end)).
impl<I: Iterator + ?Sized> Iterator for &mut I
where
    I::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
{
    fn next(&mut self, s: Sealed) -> Option<I::Item> {
        (**self).next(s)
    }
}
crate::faucet_by_pull! { [I: Iterator + ?Sized] alloc::boxed::Box<I> => I::Item, I::Contract; }
/// An iterator on the heap is the same iterator.
impl<I: Iterator + ?Sized> Iterator for alloc::boxed::Box<I> {
    fn next(&mut self, s: Sealed) -> Option<I::Item> {
        (**self).next(s)
    }
}

/// Something built from every item of a stream, as std's `FromIterator` builds it. It is a
/// view that names the state which builds it, and how what was built is sealed. It carries no
/// contract of its own. A `collect` requires what its builder requires ([`Needed`]), and
/// [`Iterator::collect`] is the fold from the builder's unit, sealed.
///
/// Under std's name it means what std means, or it is not implemented. For most types the
/// builder is the type itself, a state whose `eat` is std's one-item insert. Where std means
/// something other than the type's own `eat`, the builder is the state std means. The
/// difference is a type one can read:
///
/// | std's name on | the builder | the crate's own `eat` on that type |
/// |---|---|---|
/// | a map, `(K, V)` | `MapBuilder`: each key's value is a [`Last`](crate::fold::Last) | each key's value takes its items ([`MutatedBy`] on the map) |
/// | `Option<V>` from `Option<T>` | [`UntilNone`]: the first `None` stops it | `None` is the unit |
/// | `Result<V, E>` from `Result<T, E>` | [`UntilErr`]: the first `Err` stops it | — |
/// | a pair, `(T, U)` | [`Unzip`]: each half takes its half, in one pass | each half takes a copy |
/// | a container that claims `G` | `ListBuilder`: takes what meets `G`, and is sealed once | only a container written by hand takes items |
///
/// So each builder requires what its meaning requires:
/// * A list (`Vec`, `VecDeque`, `LinkedList` of [`crate::collections`]) holds every item in
///   turn, and it requires what it claims.
/// * A set holds each item once, and it requires nothing.
/// * A `BinaryHeap` counts them.
/// * A map keeps the last value for each key. So it requires each key's values in a
///   consistent order. The keys themselves may come in any order.
/// * A text (`String`, `Box<str>`, `Cow<str>`, `OsString`, `PathBuf`) joins its pieces in
///   turn, and it requires an order and no retries.
/// * `Option` and `Result` stop at the first `None` or `Err`, which is the answer. For
///   `Result`, which one is first depends on the order; every `None` is the same answer. They
///   do not read the rest, so the stream must allow stopping, as
///   [`crate::machines::Compose::until_err`] does.
/// * `()` reads every `()`.
///
/// A merge into a state (a total, a map of totals, a summary in an `Option`) is the crate's
/// own meaning. Fold the items into it ([`Iterator::fold`]). A boxed or shared slice
/// (`Box<[T]>`, `Rc<[T]>`, `Arc<[T]>`, `Cow<[T]>`) has several slots and no replacement type.
/// So the crate does not build it. Collect a [`crate::collections::Vec`], and leave with
/// `into_std`.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not built from a stream of `{T}` here",
    label = "`collect` builds a `FromIterator` of the crate's",
    note = "a std container has no contract: collect the one of the same name from `machines::mtd::collections` (`machines::collections`), and leave with `into_std()` at an API boundary",
    note = "a boxed or shared slice (`Box<[T]>`, `Rc<[T]>`): collect a `collections::Vec`, then `into_std()` and convert; merging into a state (a total, a map of totals) is a fold: `items.fold(state)`"
)]
pub trait FromIterator<T>: Sized {
    /// The state that builds it, from its unit. It may refuse an item (`Option`, `Result`),
    /// which stops the build.
    type Builder: HasUnit + MutatedBy<T>;
    /// What was built, or the refusal that stopped the builder. A container claims its
    /// builder's contract, so `seal` takes a [`Sealed`]. The crate gives one to an impl, and
    /// an impl passes it on to the builders it seals. Outside an impl, a `Sealed` is a claim
    /// with its reason ([`Sealed::unchecked`]). A hand that fills a builder with `eat` has no
    /// token to seal it with:
    /// ```compile_fail,E0624
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::execution::*;
    /// use ::machines::collections::ListBuilder;
    /// let mut builder = ListBuilder::<::std::vec::Vec<u32>, Plain>::unit();
    /// builder.eat(3);
    /// // error: associated function `new` is private
    /// let list: Vec<u32, Plain> = FromIterator::seal(Ok(builder), Sealed::new());
    /// ```
    /// A list whose order is the arrival order of std code takes a claim, with its reason:
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, iter::declare};
    /// let std_items = ::std::vec![3u32, 1];
    /// let list: Vec<u32, Plain> = declare::<Plain, _>(std_items, "a std `Vec`: each item once, in its stored order, and it ends").collect();
    /// assert_eq!(list.first(), Some(&3));
    /// ```
    fn seal(
        built: Result<Self::Builder, <Self::Builder as MutatedBy<T>>::Error>,
        sealed: Sealed<'_>,
    ) -> Self;
    /// Build it from every item: the fold from the builder's unit, sealed. It stops at the
    /// first refusal, which only a builder whose requirement allows stopping may make.
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self
    where
        I::Contract: Satisfies<Needed<Self, T>> + Satisfies<Ends>,
    {
        let mut builder = Self::Builder::unit();
        let mut refused = None;
        let _ = drain(&mut items.into_iter(), |t| match builder.try_eat(t) {
            Ok(()) => Continue(()),
            Err(e) => {
                refused = Some(e);
                Break(())
            }
        });
        Self::seal(
            match refused {
                None => Ok(builder),
                Some(e) => Err(e),
            },
            Sealed::new(),
        )
    }
}
/// What collecting `C` from `T`s requires: what its builder requires.
pub type Needed<C, T> = <<C as FromIterator<T>>::Builder as MutatedBy<T>>::Contract;

/// `FromIterator` for a type that is its own builder: std's name means its own `eat`
/// (`[..] $target => $item`).
macro_rules! own_builder {
    ($([$($g:tt)*] $target:ty => $item:ty;)*) => { $(
        impl<$($g)*> $crate::iter::FromIterator<$item> for $target {
            type Builder = Self;
            fn seal(built: Result<Self, core::convert::Infallible>, _: $crate::sealing::Sealed<'_>) -> Self {
                match built {
                    Ok(s) => s,
                    Err(never) => match never {},
                }
            }
        }
    )* };
}
pub(crate) use own_builder;

own_builder! {
    [] alloc::string::String => char;
    ['a] alloc::string::String => &'a char;
    ['a] alloc::string::String => &'a str;
    [] alloc::string::String => alloc::string::String;
    [] alloc::string::String => alloc::boxed::Box<str>;
    ['a] alloc::string::String => alloc::borrow::Cow<'a, str>;
    [T] alloc::vec::Vec<T> => T;
    [T: StableOrd] alloc::collections::BTreeSet<T> => T;
    [] () => ();
}
#[cfg(feature = "std")]
own_builder! {
    [T: StableEq + Hash] std::collections::HashSet<T> => T;
    [] std::ffi::OsString => std::ffi::OsString;
    ['a] std::ffi::OsString => &'a std::ffi::OsStr;
    ['a] std::ffi::OsString => alloc::borrow::Cow<'a, std::ffi::OsStr>;
    [P: AsRef<std::path::Path>] std::path::PathBuf => P;
}

/// A text from pieces that a `String` joins: a `String` builds it.
macro_rules! text_from {
    ($($target:ty => $($piece:ty),*;)*) => { $($(
        impl<'a> FromIterator<$piece> for $target {
            type Builder = alloc::string::String;
            fn seal(built: Result<alloc::string::String, Infallible>, _: Sealed<'_>) -> Self {
                match built {
                    Ok(s) => s.into(),
                    Err(never) => match never {},
                }
            }
        }
    )*)* };
}
text_from! {
    alloc::boxed::Box<str> => char, &'a char, &'a str, alloc::string::String, alloc::borrow::Cow<'a, str>, alloc::boxed::Box<str>;
    alloc::borrow::Cow<'a, str> => char, &'a str, alloc::string::String;
}

/// What a stop at the first `Err` adds to a requirement. The part read so far is the
/// answer, and which error is first depends on the order. It is what
/// [`crate::fold::TakeFirst`] asks.
use crate::machines::StopsAtErr;

/// `Option<V>` under std's names: the builder of `V`, which the first `None` stops for good.
pub struct UntilNone<B>(B);
impl<B: HasUnit> HasUnit for UntilNone<B> {
    fn unit() -> Self {
        UntilNone(B::unit())
    }
}
/// A `None` is a refusal (`Err(None)`); so is the inner builder's (`Err(Some(_))`).
impl<T, B: MutatedBy<T>> MutatedBy<Option<T>> for UntilNone<B>
where
    B::Contract: Stricter<MayStop<Idempotent, AnyOrder>>,
    <B::Contract as Stricter<MayStop<Idempotent, AnyOrder>>>::Out: Clauses,
{
    type Contract = <B::Contract as Stricter<MayStop<Idempotent, AnyOrder>>>::Out;
    type Error = Option<B::Error>;
    fn try_eat(&mut self, t: Option<T>) -> Result<(), Option<B::Error>> {
        self.0.try_eat(t.ok_or(None)?).map_err(Some)
    }
}
impl<T, V: FromIterator<T>> FromIterator<Option<T>> for Option<V>
where
    Needed<V, T>: Stricter<MayStop<Idempotent, AnyOrder>>,
    <Needed<V, T> as Stricter<MayStop<Idempotent, AnyOrder>>>::Out: Clauses,
{
    type Builder = UntilNone<V::Builder>;
    fn seal(
        built: Result<Self::Builder, Option<<V::Builder as MutatedBy<T>>::Error>>,
        s: Sealed<'_>,
    ) -> Self {
        match built {
            Ok(b) => Some(V::seal(Ok(b.0), s)),
            Err(None) => None,
            Err(Some(inner)) => Some(V::seal(Err(inner), s)),
        }
    }
}

/// `Result<V, E>` under std's names: the builder of `V`, which the first `Err` stops.
pub struct UntilErr<B, E>(B, P<fn() -> E>);
impl<B: HasUnit, E> HasUnit for UntilErr<B, E> {
    fn unit() -> Self {
        UntilErr(B::unit(), P)
    }
}
/// An `Err` item is a refusal (`Err(Err(e))`); so is the inner builder's (`Err(Ok(_))`).
impl<T, E, B: MutatedBy<T>> MutatedBy<Result<T, E>> for UntilErr<B, E>
where
    B::Contract: Stricter<StopsAtErr>,
    <B::Contract as Stricter<StopsAtErr>>::Out: Clauses,
{
    type Contract = <B::Contract as Stricter<StopsAtErr>>::Out;
    type Error = Result<B::Error, E>;
    fn try_eat(&mut self, t: Result<T, E>) -> Result<(), Result<B::Error, E>> {
        self.0.try_eat(t.map_err(Err)?).map_err(Ok)
    }
}
impl<T, E, V: FromIterator<T>> FromIterator<Result<T, E>> for Result<V, E>
where
    Needed<V, T>: Stricter<StopsAtErr>,
    <Needed<V, T> as Stricter<StopsAtErr>>::Out: Clauses,
{
    type Builder = UntilErr<V::Builder, E>;
    fn seal(
        built: Result<Self::Builder, Result<<V::Builder as MutatedBy<T>>::Error, E>>,
        s: Sealed<'_>,
    ) -> Self {
        match built {
            Ok(b) => Ok(V::seal(Ok(b.0), s)),
            Err(Err(e)) => Err(e),
            Err(Ok(inner)) => Ok(V::seal(Err(inner), s)),
        }
    }
}

/// A pair under std's names: each half takes its half of every pair, in one pass, as std's
/// `unzip` and std's `FromIterator` for pairs do. A retry or a reordering of a pair is one of
/// each half, so the stream must meet what both halves require.
pub struct Unzip<A, B>(A, B);
impl<A: HasUnit, B: HasUnit> HasUnit for Unzip<A, B> {
    fn unit() -> Self {
        Unzip(A::unit(), B::unit())
    }
}
impl<T, U, A: InfalliblyMutatedBy<T>, B: InfalliblyMutatedBy<U>> MutatedBy<(T, U)> for Unzip<A, B>
where
    A::Contract: Stricter<B::Contract>,
    <A::Contract as Stricter<B::Contract>>::Out: Clauses,
{
    type Contract = <A::Contract as Stricter<B::Contract>>::Out;
    type Error = Infallible;
    fn try_eat(&mut self, (t, u): (T, U)) -> Result<(), Infallible> {
        self.0.eat(t);
        self.1.eat(u);
        Ok(())
    }
}
impl<T, U, A, B> FromIterator<(T, U)> for (A, B)
where
    A: FromIterator<T>,
    B: FromIterator<U>,
    A::Builder: InfalliblyMutatedBy<T>,
    B::Builder: InfalliblyMutatedBy<U>,
    Needed<A, T>: Stricter<Needed<B, U>>,
    <Needed<A, T> as Stricter<Needed<B, U>>>::Out: Clauses,
{
    type Builder = Unzip<A::Builder, B::Builder>;
    fn seal(built: Result<Self::Builder, Infallible>, s: Sealed<'_>) -> Self {
        match built {
            Ok(Unzip(a, b)) => (A::seal(Ok(a), s), B::seal(Ok(b), s)),
            Err(never) => match never {},
        }
    }
}

/// Read `it` until it ends or `f` says stop. Every driver in the crate reads through this.
pub(crate) fn drain<I: Iterator + ?Sized>(
    it: &mut I,
    mut f: impl FnMut(I::Item) -> ControlFlow<()>,
) -> ControlFlow<()> {
    // allow(loop): the one driver of the crate; every fold and every read reads through it.
    while let Some(t) = it.next(Sealed::new()) {
        f(t)?;
    }
    Continue(())
}

/// The first item `pick` keeps, reading no further than it.
fn first_kept<I: Iterator + ?Sized, T>(
    it: &mut I,
    mut pick: impl FnMut(I::Item) -> Option<T>,
) -> Option<T> {
    let mut kept = None;
    let _ = drain(it, |t| match pick(t) {
        Some(k) => {
            kept = Some(k);
            Break(())
        }
        None => Continue(()),
    });
    kept
}

/// An iterator followed by a machine: what the machine yields.
pub struct Through<I, M: Machine<I::Item, F>, F>
where
    I: Iterator,
{
    input: I,
    machine: M,
    state: Option<M::State>,
    stopped: bool,
    footnote: P<fn() -> F>,
}
impl<I: Iterator + Clone, M: Machine<I::Item, F> + Clone, F> Clone for Through<I, M, F>
where
    M::State: Clone,
{
    fn clone(&self) -> Self {
        Through {
            input: self.input.clone(),
            machine: self.machine.clone(),
            state: self.state.clone(),
            stopped: self.stopped,
            footnote: P,
        }
    }
}
impl<I: Iterator, M: Machine<I::Item, F>, F> Through<I, M, F> {
    /// The constructor for machines that require nothing: it makes no contract check.
    fn new(input: I, machine: M) -> Self {
        Through {
            input,
            machine,
            state: None,
            stopped: false,
            footnote: P,
        }
    }
    /// The machine's footnote for what it has read; `None` if it read nothing.
    pub fn end(self) -> Option<F> {
        let Through { machine, state, .. } = self;
        state.map(|s| machine.end(s))
    }
}
crate::faucet_by_pull! { [I: Iterator, M: Machine<I::Item, F>, F] Through<I, M, F> => M::Yields, <M::YieldContract as ContractMorphism>::Provides<I::Contract>; }
impl<I: Iterator, M: Machine<I::Item, F>, F> Iterator for Through<I, M, F> {
    fn next(&mut self, s: Sealed) -> Option<M::Yields> {
        if self.stopped {
            return None;
        }
        let t = self.input.next(s)?;
        let flow = match self.state.as_mut() {
            Some(s) => self.machine.next_step(s, t),
            None => {
                let (s, flow) = self.machine.first_step(t);
                self.state = Some(s);
                flow
            }
        };
        match flow {
            Continue(y) => Some(y),
            Break(()) => {
                self.stopped = true;
                None
            }
        }
    }
}

/// Every item of an iterator after the first `n`.
#[derive(Clone)]
pub struct Skip<I>(I, usize);
crate::faucet_by_pull! { [I: Iterator] Skip<I> => I::Item, I::Contract; }
impl<I: Iterator> Iterator for Skip<I> {
    fn next(&mut self, _: Sealed) -> Option<I::Item> {
        let Skip(items, skip) = self;
        first_kept(items, |t| match skip {
            0 => Some(t),
            _ => {
                *skip -= 1;
                None
            }
        })
    }
}

/// The first `n` items of an iterator.
#[derive(Clone)]
pub struct Take<I>(I, usize);
crate::faucet_by_pull! { [I: Iterator] Take<I> => I::Item, Taken<I::Contract>, where [<I::Contract as Clauses>::Consistency: Cutting]; }
impl<I: Iterator> Iterator for Take<I>
where
    <I::Contract as Clauses>::Consistency: Cutting,
{
    fn next(&mut self, s: Sealed) -> Option<I::Item> {
        if self.1 == 0 {
            return None;
        }
        self.1 -= 1;
        self.0.next(s)
    }
}

/// What [`Iterator::step_by`] gives: every `gap + 1`th item, from the first.
#[derive(Clone)]
pub struct StepBy<I> {
    it: I,
    gap: usize,
    skip: usize,
}
crate::faucet_by_pull! { [I: Iterator] StepBy<I> => I::Item, I::Contract; }
impl<I: Iterator> Iterator for StepBy<I> {
    fn next(&mut self, _: Sealed) -> Option<I::Item> {
        let StepBy { it, gap, skip } = self;
        let kept = first_kept(it, |t| match skip {
            0 => Some(t),
            _ => {
                *skip -= 1;
                None
            }
        });
        *skip = *gap;
        kept
    }
}

/// What [`Iterator::cycle`] gives: the stream, then a clone of it as it was at the start,
/// again and again.
#[derive(Clone)]
pub struct Cycle<I> {
    start: I,
    it: I,
}
crate::faucet_by_pull! { [I: Iterator + Clone] Cycle<I> => I::Item, WithEnd<I::Contract, lattice::Image<lattice::Cycling, <I::Contract as Clauses>::Finiteness>>; }
impl<I: Iterator + Clone> Iterator for Cycle<I> {
    fn next(&mut self, s: Sealed) -> Option<I::Item> {
        match self.it.next(s) {
            Some(t) => Some(t),
            None => {
                self.it = self.start.clone();
                self.it.next(s)
            }
        }
    }
}

/// The stream form of [`Compose::until_err`](crate::machines::Compose::until_err): the `Ok`
/// items, up to the first `Err`, which ends the stream and is kept. The `Err` is read back
/// only in order ([`StopsAtErr`], as the machine form asks). In no order, which `Err` ends the
/// stream depends on the arrival, as it does for `find(Result::is_err)`.
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::collections::HashSet;
/// let oks = HashSet::from([Err('a'), Err('b'), Err('c'), Ok(1u32)]).into_iter().until_err();
/// // error: this stream has no order that is the same on every run, and this consumer needs one
/// let _ = oks.end(); // `Err('a')`, `Err('b')` or `Err('c')`, by the arrival
/// ```
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::collections::HashSet;
/// let oks = HashSet::from([Err('a'), Err('b'), Ok(1u32)]).into_iter().until_err();
/// // error: this stream has no order that is the same on every run, and this consumer needs one
/// let _ = oks.all_then_end(|_| true);
/// ```
impl<T, E, I: Iterator<Item = Result<T, E>>> crate::machines::UntilErr<I, E> {
    /// The first `Err`, if one was read; `Ok(())` if none was. The machine form's final value.
    /// A reader that stopped early read only part of the stream: `Ok(())` says no error was
    /// read, not that none is left.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::fold::Sum;
    /// let mut oks = vec!["1", "2", "x", "4"].into_iter().map(|s| s.parse::<u32>()).until_err();
    /// assert_eq!((&mut oks).fold(Sum(0)), Sum(3));
    /// assert!(oks.end().is_err());
    /// ```
    pub fn end(self) -> Result<(), E>
    where
        I::Contract: Satisfies<StopsAtErr>,
    {
        self.err.map_or(Ok(()), Err)
    }
    /// `all`, then [`end`](Self::end), by value: whether `f` says yes to every `Ok` before the
    /// first `Err`, and that `Err`. It stops at the first no, and then the `Err` was not read.
    /// A borrow (`(&mut oks).all(f)`) asks the list contract of what is left. This asks only
    /// what `end` asks, so it also reads a stream that may repeat (`Idempotent`).
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, iter::declare};
    /// let parsed = declare::<Stutters, _>([Ok(4u32), Ok(4), Ok(5), Err('x'), Ok(1)], "a literal array, each item once in its written order: `Stutters` is weaker, and it reads the second `Ok(4)` as a retry");
    /// assert_eq!(parsed.until_err().all_then_end(|n| n > 3), (true, Err('x')));
    /// ```
    /// Law: `oks.all_then_end(f)` is `((&mut oks).all(f), oks.end())` wherever the borrow is
    /// offered. It is the same for stutter-equal inputs, because `f` reads a repeat again and
    /// gives the same answer. This law is argued, not proved in `agda/`.
    pub fn all_then_end<F: Fn(T) -> bool>(mut self, f: F) -> (bool, Result<(), E>)
    where
        I::Contract: Satisfies<StopsAtErr> + Satisfies<MayStop<Idempotent, AnyOrder>>,
        <I::Contract as Clauses>::Consistency: Cutting,
    {
        let all = drain(&mut self, |t| if f(t) { Continue(()) } else { Break(()) }).is_continue();
        (all, self.end())
    }
}
crate::faucet_by_pull! { [T, E, I: Iterator<Item = Result<T, E>>] crate::machines::UntilErr<I, E> => T, OksBeforeErr<I::Contract>, where [I::Contract: Satisfies<MayStop<Idempotent, AnyOrder>>, <I::Contract as Clauses>::Consistency: Cutting]; }
impl<T, E, I: Iterator<Item = Result<T, E>>> Iterator for crate::machines::UntilErr<I, E>
where
    I::Contract: Satisfies<MayStop<Idempotent, AnyOrder>>,
    <I::Contract as Clauses>::Consistency: Cutting,
{
    fn next(&mut self, s: Sealed) -> Option<T> {
        if self.err.is_some() {
            return None;
        }
        match self.inner.next(s)? {
            Ok(t) => Some(t),
            Err(e) => {
                self.err = Some(e);
                None
            }
        }
    }
}

/// What [`Iterator::rev`] requires: a stream that a reader can read from its far end, which
/// is a double-ended std source. It exists for its error message, which states what to do
/// with the crate's adapters, whose output has no far end until it is stored.
#[diagnostic::on_unimplemented(
    message = "`{Self}` cannot be read from its far end",
    label = "its items exist only as they are read from the front",
    note = "collect it into a `Vec` with the list contract and read that in reverse: `let v: Vec<_> = items.collect();` then `v.into_iter().rev()`",
    note = "a stream with no order has no far end: `sorted()` gives it one, and `.sorted().rev()` reads it from the largest"
)]
pub trait Reversible: core::iter::DoubleEndedIterator {}
impl<I: core::iter::DoubleEndedIterator> Reversible for I {}

/// Drops the `None`s of an iterator of options.
#[derive(Clone)]
pub struct OnlySome<I>(I);
crate::faucet_by_pull! { [T, I: Iterator<Item = Option<T>>] OnlySome<I> => T, <Filters as ContractMorphism>::Provides<I::Contract>; }
impl<T, I: Iterator<Item = Option<T>>> Iterator for OnlySome<I> {
    fn next(&mut self, _: Sealed) -> Option<T> {
        first_kept(&mut self.0, |o| o)
    }
}

/// Each item read as an iterator of its own.
pub struct FlatMap<I, F, U: IntoIterator>(I, F, Option<U::IntoIter>);
impl<I: Clone, F: Clone, U: IntoIterator> Clone for FlatMap<I, F, U>
where
    U::IntoIter: Clone,
{
    fn clone(&self) -> Self {
        FlatMap(self.0.clone(), self.1.clone(), self.2.clone())
    }
}
crate::faucet_by_pull! { [I: Iterator, F: Fn(I::Item) -> U, U: IntoIterator] FlatMap<I, F, U> => U::Item, <I::Contract as Flattened<U::Contract>>::Contract, where [I::Contract: Flattened<U::Contract>]; }
impl<I: Iterator, F: Fn(I::Item) -> U, U: IntoIterator> Iterator for FlatMap<I, F, U>
where
    I::Contract: Flattened<U::Contract>,
{
    fn next(&mut self, s: Sealed) -> Option<U::Item> {
        let FlatMap(outer, f, current) = self;
        if let Some(t) = current.as_mut().and_then(|inner| inner.next(s)) {
            return Some(t);
        }
        *current = None;
        first_kept(outer, |x| {
            let mut inner = f(x).into_iter();
            let t = inner.next(s)?;
            *current = Some(inner);
            Some(t)
        })
    }
}

/// An iterator whose next item can be looked at.
pub struct Peekable<I: Iterator>(I, Option<Option<I::Item>>);
crate::faucet_by_pull! { [I: Iterator] Peekable<I> => I::Item, I::Contract; }
impl<I: Iterator + Clone> Clone for Peekable<I>
where
    I::Item: Clone,
{
    fn clone(&self) -> Self {
        Peekable(self.0.clone(), self.1.clone())
    }
}
impl<I: Iterator> Iterator for Peekable<I> {
    fn next(&mut self, s: Sealed) -> Option<I::Item> {
        match self.1.take() {
            Some(seen) => seen,
            None => self.0.next(s),
        }
    }
}
impl<I: Iterator> Peekable<I> {
    /// The next item, not taken. Before any read it is [`Iterator::first`], and it requires
    /// what `first` requires: an order, and that a part is an answer. A later read is through
    /// a borrow (`&mut I`), which asks the list contract, so a repeat cannot make two peeks
    /// differ.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, iter::declare};
    /// let mut p = declare::<Stutters, _>([2u32, 2, 87], "a literal array, each item once in its written order: `Stutters` is weaker, and it reads the second 2 as a retry").peekable();
    /// assert_eq!(p.peek(), Some(&2));
    /// ```
    /// A fold's provisional answers are an answer only whole:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::fold::sum;
    /// let mut totals = vec![3u32, 1].into_iter().through(sum::<u32>()).peekable();
    /// // error: only the whole of this stream is an answer, and this consumer reads part of it
    /// let _ = totals.peek();
    /// ```
    pub fn peek(&mut self) -> Option<&I::Item>
    where
        I::Contract: Satisfies<MayStop<Idempotent, ConsistentOrder>>,
    {
        let inner = &mut self.0;
        self.1
            .get_or_insert_with(|| inner.next(Sealed::new()))
            .as_ref()
    }
}

/// The next item of an iterator that may have ended; the iterator is dropped when it ends.
fn next_of<I: Iterator>(iter: &mut Option<I>) -> Option<I::Item> {
    match iter.as_mut()?.next(Sealed::new()) {
        Some(t) => Some(t),
        None => {
            *iter = None;
            None
        }
    }
}

/// One iterator, then another.
#[derive(Clone)]
pub struct Chain<A, B>(Option<A>, B);
crate::faucet_by_pull! { [A: Iterator, B: Iterator<Item = A::Item>] Chain<A, B> => A::Item, <A::Contract as Chained<B::Contract>>::Contract, where [A::Contract: Chained<B::Contract>]; }
impl<A: Iterator, B: Iterator<Item = A::Item>> Iterator for Chain<A, B>
where
    A::Contract: Chained<B::Contract>,
{
    fn next(&mut self, s: Sealed) -> Option<A::Item> {
        next_of(&mut self.0).or_else(|| self.1.next(s))
    }
}

/// Two iterators, paired by position.
#[derive(Clone)]
pub struct Zip<A, B>(A, B);
crate::faucet_by_pull! { [A: Iterator, B: Iterator] Zip<A, B> => (A::Item, B::Item), <A::Contract as Zipped<B::Contract>>::Contract, where [A::Contract: Zipped<B::Contract>]; }
impl<A: Iterator, B: Iterator> Iterator for Zip<A, B>
where
    A::Contract: Zipped<B::Contract>,
{
    fn next(&mut self, s: Sealed) -> Option<Self::Item> {
        Some((self.0.next(s)?, self.1.next(s)?))
    }
}

/// Two iterators, interleaved. It takes turns today; the contract does not say so, and a
/// consumer must not rely on it.
#[derive(Clone)]
pub struct Merge<A, B>(Option<A>, Option<B>, Side);
impl<A: Iterator, B: Iterator<Item = A::Item>> Merge<A, B> {
    fn read(&mut self, side: Side) -> Option<(Side, A::Item)> {
        let item = match side {
            Side::Left => next_of(&mut self.0),
            Side::Right => next_of(&mut self.1),
        };
        item.map(|t| (side, t))
    }
}
crate::faucet_by_pull! { [A: Iterator, B: Iterator<Item = A::Item>] Merge<A, B> => (Side, A::Item), <A::Contract as Merged<B::Contract>>::Contract, where [A::Contract: Merged<B::Contract>]; }
impl<A: Iterator, B: Iterator<Item = A::Item>> Iterator for Merge<A, B>
where
    A::Contract: Merged<B::Contract>,
{
    fn next(&mut self, _: Sealed) -> Option<(Side, A::Item)> {
        let side = self.2;
        self.2 = side.other();
        self.read(side).or_else(|| {
            self.2 = side;
            self.read(side.other())
        })
    }
}

/// Every pair of values that share a key.
#[cfg(feature = "std")]
#[derive(Clone)]
pub struct Join<A, B, K, V, W> {
    a: Option<A>,
    b: Option<B>,
    turn: Side,
    left: std::collections::HashMap<K, Vec<V>>,
    right: std::collections::HashMap<K, Vec<W>>,
    ready: VecDeque<(K, (V, W))>,
}
#[cfg(feature = "std")]
impl<
        K: StableOrd + Hash + Clone,
        V: Wysiwyg + Clone,
        W: Wysiwyg + Clone,
        A: Iterator<Item = (K, V)>,
        B: Iterator<Item = (K, W)>,
    > Join<A, B, K, V, W>
{
    /// Read one item from `side`, and queue the pairs it completes.
    fn read(&mut self, side: Side) -> bool {
        match side {
            Side::Left => next_of(&mut self.a).map(|(k, v)| {
                let ws = self.right.get(&k).map_or(&[][..], |ws| &ws[..]);
                self.ready
                    .extend(ws.iter().map(|w| (k.clone(), (v.clone(), w.clone()))));
                self.left.entry(k).or_default().push(v);
            }),
            Side::Right => next_of(&mut self.b).map(|(k, w)| {
                let vs = self.left.get(&k).map_or(&[][..], |vs| &vs[..]);
                self.ready
                    .extend(vs.iter().map(|v| (k.clone(), (v.clone(), w.clone()))));
                self.right.entry(k).or_default().push(w);
            }),
        }
        .is_some()
    }
}
#[cfg(feature = "std")]
crate::faucet_by_pull! { [
K: StableOrd + Hash + Clone,
V: Wysiwyg + Clone,
W: Wysiwyg + Clone,
A: Iterator<Item = (K, V)>,
B: Iterator<Item = (K, W)>] Join<A, B, K, V, W> => (K, (V, W)), <A::Contract as Joined<B::Contract>>::Contract, where [A::Contract: Joined<B::Contract>]; }
#[cfg(feature = "std")]
impl<
        K: StableOrd + Hash + Clone,
        V: Wysiwyg + Clone,
        W: Wysiwyg + Clone,
        A: Iterator<Item = (K, V)>,
        B: Iterator<Item = (K, W)>,
    > Iterator for Join<A, B, K, V, W>
where
    A::Contract: Joined<B::Contract>,
{
    /// A pair is given when the later of its halves arrives, so never twice.
    fn next(&mut self, _: Sealed) -> Option<(K, (V, W))> {
        // allow(loop): reads the sides in turn until a pair is ready; no one stream to drain.
        loop {
            if let Some(pair) = self.ready.pop_front() {
                return Some(pair);
            }
            let side = self.turn;
            self.turn = side.other();
            if !self.read(side) && !self.read(side.other()) {
                return None;
            }
        }
    }
}

/// Two iterators read by a [`Tee`]: what it yields.
pub struct ThroughTee<A, B, M: Tee<A::Item, B::Item, F>, F>
where
    A: Iterator,
    B: Iterator,
{
    a: Option<A>,
    b: Option<B>,
    machine: M,
    state: Option<M::State>,
    footnote: P<fn() -> F>,
}
impl<A: Iterator + Clone, B: Iterator + Clone, M: Tee<A::Item, B::Item, F> + Clone, F> Clone
    for ThroughTee<A, B, M, F>
where
    M::State: Clone,
{
    fn clone(&self) -> Self {
        ThroughTee {
            a: self.a.clone(),
            b: self.b.clone(),
            machine: self.machine.clone(),
            state: self.state.clone(),
            footnote: P,
        }
    }
}
impl<A: Iterator, B: Iterator, M: Tee<A::Item, B::Item, F>, F> ThroughTee<A, B, M, F> {
    /// The tee's footnote for what it has read.
    pub fn end(self) -> Option<F> {
        let ThroughTee { machine, state, .. } = self;
        state.map(|s| machine.end(s))
    }
}
crate::faucet_by_pull! { [A: Iterator, B: Iterator, M: Tee<A::Item, B::Item, F>, F] ThroughTee<A, B, M, F> => M::Yields, M::Provides<<A::Contract as Interleaved<B::Contract>>::Contract>, where [A::Contract: Interleaved<B::Contract>]; }
impl<A: Iterator, B: Iterator, M: Tee<A::Item, B::Item, F>, F> Iterator for ThroughTee<A, B, M, F>
where
    A::Contract: Interleaved<B::Contract>,
{
    fn next(&mut self, _: Sealed) -> Option<M::Yields> {
        let state = self.state.as_mut()?;
        if self.a.is_none() && self.b.is_none() {
            return None;
        }
        let flow = match self.machine.wants(state) {
            Side::Left => self.machine.left(state, next_of(&mut self.a)),
            Side::Right => self.machine.right(state, next_of(&mut self.b)),
        };
        match flow {
            Continue(y) => Some(y),
            Break(()) => {
                self.a = None;
                self.b = None;
                None
            }
        }
    }
}

/// A std iterator with a contract.
pub struct Iter<I, G> {
    it: I,
    contract: P<G>,
}
impl<I: Clone, G> Clone for Iter<I, G> {
    fn clone(&self) -> Self {
        Iter::new(self.it.clone())
    }
}
impl<I, G> Iter<I, G> {
    pub(crate) fn new(it: I) -> Self {
        Iter { it, contract: P }
    }
    /// The same items read from the far end, with the same contract (see the module docs).
    pub fn rev(self) -> Iter<core::iter::Rev<I>, G>
    where
        I: core::iter::DoubleEndedIterator,
    {
        Iter::new(core::iter::Iterator::rev(self.it))
    }
    /// Each borrowed item copied. A copy is for another reader, so the items are
    /// [`Wysiwyg`], as for `vec![x; n]`.
    pub fn copied<'a, T: 'a + Copy + Wysiwyg>(self) -> Iter<core::iter::Copied<I>, G>
    where
        I: core::iter::Iterator<Item = &'a T>,
    {
        Iter::new(core::iter::Iterator::copied(self.it))
    }
    /// Each borrowed item cloned, as for `copied`.
    pub fn cloned<'a, T: 'a + Clone + Wysiwyg>(self) -> Iter<core::iter::Cloned<I>, G>
    where
        I: core::iter::Iterator<Item = &'a T>,
    {
        Iter::new(core::iter::Iterator::cloned(self.it))
    }
}

/// Pairs by position: [`Iterator::zip`] as a function, as std's `iter::zip`.
pub fn zip<A: IntoIterator, B: IntoIterator>(a: A, b: B) -> Zip<A::IntoIter, B::IntoIter>
where
    A::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>> + Zipped<B::Contract>,
    B::Contract: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
{
    a.into_iter().zip(b)
}
crate::faucet_by_pull! { [I: core::iter::Iterator, G: Clauses] Iter<I, G> => I::Item, G; }
impl<I: core::iter::Iterator, G: Clauses> Iterator for Iter<I, G> {
    fn next(&mut self, _: Sealed) -> Option<I::Item> {
        self.it.next()
    }
}

/// A std iterator, with the contract true of its type ([`crate::std_iters::StdContract`]). A source
/// of [`crate::std_iters`]'s tables gives its contract there (a range, a text's pieces). A
/// container's iterator (a slice, a std `Vec`, a std map) declares only that it ends ([`ByHand`]).
/// A std adapter gives its input's finiteness through the adapter. A source driven by a closure
/// (`iter::from_fn`, `successors`) gives what a source the crate cannot see gives
/// ([`crate::std_iters::Unseen`]). A reader may drop every one of them before its end.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{fold::Max, iter::from_std};
/// assert_eq!(Iterator::fold(from_std([3u32, 9, 4]), Max(0)), Max(9)); // a container: it ends
/// ```
/// So what is known to go on for ever is not read to the end:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::iter::from_std;
/// // error: this stream may give items for ever, and this consumer reads to the end
/// let _ = Iterator::max(from_std(0u32..));
/// ```
/// An iterator of another crate is read with [`from_unseen`].
pub fn from_std<I: core::iter::IntoIterator>(
    it: I,
) -> Iter<I::IntoIter, <I::IntoIter as crate::std_iters::StdContract>::Contract>
where
    I::IntoIter: crate::std_iters::StdContract,
{
    Iter::new(it.into_iter())
}

/// Any iterator, as a source the crate cannot see ([`crate::std_iters::Unseen`]).
///
/// It declares `Provides<Idempotent, AnyOrder, EndsOrStalls, CanExitEarly>`. So it may
/// repeat, in any order, it ends or stalls, and a reader may drop it before its end. It takes
/// no `lawful_reasoning`. The crate counts whatever such a source does after its last item
/// as a stall ([`EndsOrStalls`]), so the contract is true of every iterator. Use it for an
/// iterator of another crate. [`from_std`] reads std's own, and it knows more.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{fold::Max, iter::from_unseen};
/// struct Countdown(u32);
/// impl ::core::iter::Iterator for Countdown {
///     type Item = u32;
///     fn next(&mut self) -> Option<u32> {
///         self.0 = self.0.checked_sub(1)?;
///         Some(self.0)
///     }
/// }
/// assert_eq!(Iterator::fold(from_unseen(Countdown(3)), Max(0)), Max(2));
/// ```
pub fn from_unseen<I: core::iter::IntoIterator>(
    it: I,
) -> Iter<I::IntoIter, crate::std_iters::Unseen> {
    Iter::new(it.into_iter())
}

/// A std iterator, with a contract the type system cannot see: a claim.
///
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::Plain, fold::Last, iter::declare};
/// let msg = [7u8, 3, 9];
/// let bytes = declare::<Plain, _>(msg, "a message: its order is its content");
/// assert_eq!(bytes.fold(Last(0)), Last(9));
/// ```
///
/// Every claim states its contract in full, as `G`: for example [`Plain`], or
/// `Provides<RepeatsMatter, AnyOrder, EndsOrStalls, CanExitEarly>`. It states why that
/// contract holds in `lawful_reasoning`, which is why every run gives the items with that
/// contract. Nothing checks a claim, and a false claim makes every law downstream false.
/// If the iterator is double-ended, the claim covers reading it from its far end
/// (`Iter::rev`) too. That reading gives its items once if they are once, in the reverse of
/// the stated order.
/// Find every claim with the grep line in `HAZARDS.md`.
pub fn declare<G: Clauses, I: core::iter::IntoIterator>(
    items: I,
    lawful_reasoning: &'static str,
) -> Iter<I::IntoIter, G>
where
    G::Finiteness: GivenEnding,
{
    claimed(lawful_reasoning);
    Iter::new(items.into_iter())
}

/// Every claim states why it holds. An empty reason is a claim with none.
#[inline(always)]
pub(crate) fn claimed(lawful_reasoning: &'static str) {
    debug_assert!(
        !lawful_reasoning.trim().is_empty(),
        "a claim needs its lawful reasoning"
    );
}

/// A stream from a seed and a step; it may end. `unfoldr` in Haskell.
///
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{fold::Sum, iter::unfold};
/// let halvings = unfold(100u32, |n| (n > 0).then(|| (n, n / 2)), "the step reads only its seed");
/// assert_eq!(halvings.fold(Sum(0)), Sum(100 + 50 + 25 + 12 + 6 + 3 + 1));
/// ```
///
/// A claim: `lawful_reasoning` states why the seed and the step give the same items in the
/// same order on every run. A seed read from a `HashSet`, a clock or a global breaks it, and
/// so does a step with effects.
pub fn unfold<S, T>(
    seed: S,
    step: impl Fn(S) -> Option<(T, S)>,
    lawful_reasoning: &'static str,
) -> impl Iterator<
    Item = T,
    Contract = Provides<RepeatsMatter, ConsistentOrder, EndsOrStalls, CanExitEarly>,
> {
    claimed(lawful_reasoning);
    stepped(seed, step)
}

/// [`unfold`], with the further claim that the step reaches `None`: the stream ends, so a
/// fold reads it. `lawful_reasoning` states why it ends too, such as a measure that shrinks
/// at each step.
pub fn unfold_ending<S, T>(
    seed: S,
    step: impl Fn(S) -> Option<(T, S)>,
    lawful_reasoning: &'static str,
) -> impl Iterator<Item = T, Contract = Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds, CanExitEarly>>
{
    claimed(lawful_reasoning);
    stepped(seed, step)
}

fn stepped<S, T, G>(
    seed: S,
    step: impl Fn(S) -> Option<(T, S)>,
) -> Iter<impl core::iter::Iterator<Item = T>, G> {
    let mut s = Some(seed);
    Iter::new(core::iter::from_fn(move || {
        let (t, next) = step(s.take()?)?;
        s = Some(next);
        Some(t)
    }))
}

/// A stream from a seed and a step that cannot stop; it never ends, and it gives an item
/// on every call. `iterate` in Haskell. A claim, as for [`unfold`].
pub fn forever<S, T>(
    seed: S,
    step: impl Fn(S) -> (T, S),
    lawful_reasoning: &'static str,
) -> impl Iterator<Item = T, Contract = Provides<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>>
{
    claimed(lawful_reasoning);
    let mut s = Some(seed);
    Iter::new(core::iter::from_fn(move || {
        let (t, next) = step(s.take()?);
        s = Some(next);
        Some(t)
    }))
}

// The tests are application code: the lints the library is exempt from apply to them.

/// What [`Iterator::take_while`] gives.
#[derive(Clone)]
pub struct TakeWhile<I, F> {
    it: I,
    f: F,
    done: bool,
}
crate::faucet_by_pull! { [I: Iterator, F: Fn(&I::Item) -> bool] TakeWhile<I, F> => I::Item, BeforeStop<I::Contract>, where [<I::Contract as Clauses>::Consistency: Cutting]; }
impl<I: Iterator, F: Fn(&I::Item) -> bool> Iterator for TakeWhile<I, F>
where
    <I::Contract as Clauses>::Consistency: Cutting,
{
    fn next(&mut self, s: Sealed) -> Option<I::Item> {
        if self.done {
            return None;
        }
        match self.it.next(s) {
            Some(t) if (self.f)(&t) => Some(t),
            _ => {
                self.done = true;
                None
            }
        }
    }
}

/// What [`Iterator::skip_while`] gives.
#[derive(Clone)]
pub struct SkipWhile<I, F> {
    it: I,
    f: F,
    skipping: bool,
}
crate::faucet_by_pull! { [I: Iterator, F: Fn(&I::Item) -> bool] SkipWhile<I, F> => I::Item, <Filters as ContractMorphism>::Provides<I::Contract>; }
impl<I: Iterator, F: Fn(&I::Item) -> bool> Iterator for SkipWhile<I, F> {
    fn next(&mut self, s: Sealed) -> Option<I::Item> {
        if self.skipping {
            self.skipping = false;
            let f = &self.f;
            return first_kept(&mut self.it, |t| if f(&t) { None } else { Some(t) });
        }
        self.it.next(s)
    }
}

/// What [`Iterator::inspect`] gives: the items, unchanged.
#[derive(Clone)]
pub struct Inspect<I, F>(I, F);
crate::faucet_by_pull! { [I: Iterator, F: Fn(&I::Item)] Inspect<I, F> => I::Item, I::Contract; }
impl<I: Iterator, F: Fn(&I::Item)> Iterator for Inspect<I, F> {
    fn next(&mut self, s: Sealed) -> Option<I::Item> {
        let t = self.0.next(s)?;
        (self.1)(&t);
        Some(t)
    }
}

/// What [`Iterator::fuse`] gives: the items, then `None` for ever.
#[derive(Clone)]
pub struct Fuse<I>(Option<I>);
crate::faucet_by_pull! { [I: Iterator] Fuse<I> => I::Item, I::Contract; }
impl<I: Iterator> Iterator for Fuse<I> {
    fn next(&mut self, s: Sealed) -> Option<I::Item> {
        let t = self.0.as_mut()?.next(s);
        if t.is_none() {
            self.0 = None;
        }
        t
    }
}

/// Compare two streams item by item. The first pair that `cmp` does not call `Equal` decides
/// (`None` where it calls them incomparable). A stream that ends first is less.
fn compare_streams<A: Iterator, B: Iterator>(
    mut a: A,
    mut b: B,
    mut cmp: impl FnMut(&A::Item, &B::Item) -> Option<Ordering>,
) -> Option<Ordering> {
    let mut decided = Some(Ordering::Equal);
    let flow = drain(&mut a, |x| match b.next(Sealed::new()) {
        None => {
            decided = Some(Ordering::Greater);
            Break(())
        }
        Some(y) => match cmp(&x, &y) {
            Some(Ordering::Equal) => Continue(()),
            other => {
                decided = other;
                Break(())
            }
        },
    });
    if flow.is_continue() && b.next(Sealed::new()).is_some() {
        decided = Some(Ordering::Less);
    }
    decided
}
/// `S: MadeFrom<T>`: std's `From`, for the items `sum` and `product` take. It exists mainly
/// for a better error message: std sums references, and here they are copied first.
#[diagnostic::on_unimplemented(
    message = "a total of `{Self}` cannot be made from items of type `{T}`",
    label = "the items must convert into the total (`From`)",
    note = "for references, copy them first: `items.copied().sum()`"
)]
pub trait MadeFrom<T> {
    /// The value made from an item.
    fn made_from(t: T) -> Self;
}
impl<T, S: From<T>> MadeFrom<T> for S {
    fn made_from(t: T) -> Self {
        S::from(t)
    }
}
fn copy_of<T: Copy>(t: &T) -> T {
    *t
}
fn identity<T>(t: T) -> T {
    t
}

#[cfg(test)]
#[warn(clippy::disallowed_methods, clippy::disallowed_types)]
mod tests {
    use super::*;
    // A crossing to std: these tests read what a run gives into std's `Vec`, whatever its
    // contract, to compare it with a literal.
    #[allow(clippy::disallowed_types)]
    type Vec<T> = alloc::vec::Vec<T>;
    use alloc::vec;

    type Ordered<T> = Iter<
        alloc::vec::IntoIter<T>,
        Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds, CanExitEarly>,
    >;
    fn ordered<T>(v: Vec<T>) -> Ordered<T> {
        declare::<crate::execution::Plain, _>(v, "a literal list")
    }

    /// std's methods give std's answers on a list-like stream, each with the requirement its
    /// answer has.
    #[test]
    // A `Cell` watches what `inspect` is shown; that is the point of `inspect`.
    #[allow(clippy::disallowed_types)]
    fn std_methods_give_std_answers() {
        let v = || ordered(vec![3u32, 1, 4, 1, 5]);
        assert_eq!(v().count(), 5);
        assert_eq!(v().sum::<u64>(), 14);
        assert_eq!(v().product::<u32>(), 60);
        assert_eq!(
            (v().max(), v().min(), v().last()),
            (Some(5), Some(1), Some(5))
        );
        let taken: Vec<u32> = v().take_while(|x| *x != 4).collect();
        let skipped: Vec<u32> = v().skip_while(|x| *x != 4).collect();
        assert_eq!((taken, skipped), (vec![3, 1], vec![4, 1, 5]));
        let halves: Vec<u32> = v()
            .map_while(|x| if x % 2 == 1 { Some(x * 2) } else { None })
            .collect();
        assert_eq!(halves, vec![6, 2]);
        let shown = core::cell::Cell::new(0u32);
        let kept: Vec<u32> = v().inspect(|x| shown.set(shown.get() + x)).collect();
        assert_eq!((kept.len(), shown.get()), (5, 14));
        assert_eq!(v().fuse().count(), 5);
        let mut it = v();
        let two: Vec<u32> = it.by_ref().take(2).collect();
        assert_eq!((two, it.count()), (vec![3, 1], 3));
        let refs = [7u32, 8];
        let copies: Vec<u32> = ordered(vec![&refs[0], &refs[1]]).copied().collect();
        let clones: Vec<u32> = ordered(vec![&refs[0], &refs[1]]).cloned().collect();
        assert_eq!((copies, clones), (vec![7, 8], vec![7, 8]));
        let flat: Vec<u32> = ordered(vec![ordered(vec![1u32, 2]), ordered(vec![3])])
            .flatten()
            .collect();
        assert_eq!(flat, vec![1, 2, 3]);
        assert_eq!(
            v().find_map(|x| if x > 3 { Some(x * 2) } else { None }),
            Some(8)
        );
        let words = || ordered(vec!["bb", "a", "cc", "d"]);
        assert_eq!(
            (
                words().max_by_key(|w| w.len()),
                words().min_by_key(|w| w.len())
            ),
            (Some("cc"), Some("a"))
        );
        let (odd, even): (Vec<u32>, Vec<u32>) = v().partition(|x| x % 2 == 1);
        assert_eq!((odd, even), (vec![3, 1, 1, 5], vec![4]));
        let (n, c): (Vec<u32>, Vec<char>) = ordered(vec![(1u32, 'a'), (2, 'b')]).unzip();
        assert_eq!((n, c), (vec![1, 2], vec!['a', 'b']));
        assert!(!v().is_sorted() && ordered(vec![1u32, 1, 2]).is_sorted());
        assert!(words().is_sorted_by_key(|w| w.is_empty()));
        assert_eq!(
            v().cmp(ordered(vec![3u32, 1, 4])),
            core::cmp::Ordering::Greater
        );
        assert_eq!(
            v().partial_cmp(ordered(vec![3u32, 2])),
            Some(core::cmp::Ordering::Less)
        );
        assert!(v().eq(ordered(vec![3u32, 1, 4, 1, 5])) && v().ne(ordered(vec![3u32])));
        assert!(
            v().lt(ordered(vec![4u32]))
                && v().le(v())
                && v().gt(ordered(vec![3u32]))
                && v().ge(v())
        );
    }

    /// Each answer that does not depend on the order is given in any order.
    #[test]
    fn order_free_answers_take_any_order() {
        let bag = || {
            declare::<
                crate::execution::Provides<
                    RepeatsMatter,
                    AnyOrder,
                    crate::execution::AlwaysEnds,
                    crate::execution::CanExitEarly,
                >,
                _,
            >(
                [3u32, 1, 4],
                "a literal array, each item once in its written order: `AnyOrder` is weaker",
            )
        };
        let set = || {
            declare::<
                crate::execution::Provides<
                    Idempotent,
                    AnyOrder,
                    crate::execution::AlwaysEnds,
                    crate::execution::CanExitEarly,
                >,
                _,
            >([3u32, 3, 1], "a literal array, each item once in its written order: `Idempotent, AnyOrder` is weaker")
        };
        assert_eq!((bag().count(), bag().sum::<u32>()), (3, 8));
        assert_eq!((set().max(), set().min()), (Some(3), Some(1)));
    }
    fn all<I: Iterator>(mut it: I) -> Vec<I::Item> {
        let mut v = Vec::new();
        let _ = drain(&mut it, |t| {
            v.push(t);
            Continue(())
        });
        v
    }

    #[test]
    fn map_filter_enumerate_take() {
        let it = ordered(vec![1, 2, 3, 4, 5])
            .map(|x| x * 10)
            .filter(|x| *x != 20)
            .enumerate()
            .take(3);
        assert_eq!(all(it), [(0, 10), (1, 30), (2, 40)]);
    }

    #[test]
    fn take_reads_exactly_n() {
        // Read through a borrow, what `take` leaves is what it did not read.
        let mut it = ordered(vec![1, 2, 3, 4]);
        assert_eq!(all((&mut it).take(2)), [1, 2]);
        assert_eq!(all(it), [3, 4]);
    }

    #[test]
    fn chain_zip_flat_map() {
        assert_eq!(all(ordered(vec![1, 2]).chain(ordered(vec![3]))), [1, 2, 3]);
        assert_eq!(
            all(ordered(vec![1, 2, 3]).zip(ordered(vec!['a', 'b']))),
            [(1, 'a'), (2, 'b')]
        );
        assert_eq!(
            all(ordered(vec![1, 2]).flat_map(|x| (x == 2).then_some(x))),
            [2]
        );
    }

    #[test]
    fn merge_gives_every_item_once_with_its_side() {
        let mut got = all(ordered(vec![1, 2, 3]).merge(ordered(vec![4])));
        got.sort();
        assert_eq!(
            got,
            [
                (Side::Left, 1),
                (Side::Left, 2),
                (Side::Left, 3),
                (Side::Right, 4)
            ]
        );
    }

    #[test]
    fn merge_sorted_and_sorted() {
        assert_eq!(
            all(ordered(vec![1, 4, 5]).merge_sorted(ordered(vec![2, 3, 6]))),
            [1, 2, 3, 4, 5, 6]
        );
        assert_eq!(all(ordered(vec![5]).merge_sorted(ordered(Vec::new()))), [5]);
        assert_eq!(all(once_any_order(vec![3, 1, 2]).sorted()), [1, 2, 3]);
    }
    fn once_any_order<T>(
        v: Vec<T>,
    ) -> Iter<alloc::vec::IntoIter<T>, Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>>
    {
        declare::<
            crate::execution::Provides<
                RepeatsMatter,
                AnyOrder,
                crate::execution::AlwaysEnds,
                crate::execution::CanExitEarly,
            >,
            _,
        >(
            v,
            "a `Vec`: each item once, in its written order; `AnyOrder` is weaker",
        )
    }

    #[cfg(feature = "std")]
    #[test]
    fn join_pairs_values_that_share_a_key() {
        let a = once_any_order(vec![('x', 1), ('y', 2), ('x', 3)]);
        let b = once_any_order(vec![('x', 'p'), ('z', 'q')]);
        let mut got = all(a.join(b));
        got.sort();
        assert_eq!(got, [('x', (1, 'p')), ('x', (3, 'p'))]);
    }

    /// The same pairs whichever side's items arrive first.
    #[cfg(feature = "std")]
    #[test]
    fn join_pairs_do_not_depend_on_arrival() {
        let left = || vec![('x', 1), ('y', 2), ('x', 3)];
        let right = || vec![('x', 'p'), ('y', 'q')];
        let mut one = all(once_any_order(left()).join(once_any_order(right())));
        let mut other = all(once_any_order(right())
            .join(once_any_order(left()))
            .map(|(k, (w, v))| (k, (v, w))));
        one.sort();
        other.sort();
        assert_eq!(one, other);
    }

    #[test]
    fn ranges_are_sources() {
        use crate::fold::Product;
        assert_eq!(all(2u8..5), [2, 3, 4]);
        assert_eq!(all(-1i32..=1), [-1, 0, 1]);
        // A range is passed, which works under std's prelude too.
        assert_eq!(crate::fold::product().fold(1u64..=5), Product(120));
        assert_eq!(
            all(ordered(vec!['a', 'b']).zip(10usize..20)),
            [('a', 10), ('b', 11)]
        );
    }

    /// Two types are one type.
    fn same_type<A>(_: P<A>, _: P<A>) {}
    /// What a stream provides, as a type.
    fn contract_of<I: Iterator>(_: &I) -> P<I::Contract> {
        P
    }

    /// `step_by` keeps its input's contract, and `cycle` keeps every clause but finiteness. A
    /// stop at the first `Err` may end a stream that never ends, on a stream and in the
    /// machine form.
    #[test]
    fn step_by_cycle_and_until_err_state_their_contracts() {
        use crate::machines::{Compose, Echo};
        type Endless = Provides<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>;
        let ones = || declare::<Endless, _>(core::iter::repeat(1u8), "every step gives 1");
        let tens = ordered(vec![1u32, 2, 3]).map(|x| x * 10);
        same_type(contract_of(&tens.step_by(2)), P::<Plain>);
        same_type(contract_of(&ones().step_by(2)), P::<Endless>);
        let cycled = ordered(vec![1u32]).filter(|x| *x > 0).cycle();
        same_type(contract_of(&cycled), P::<WithEnd<Plain, NeverStalls>>);
        same_type(contract_of(&ones().cycle()), P::<Endless>);
        let results = || ones().map(|x| if x > 0 { Ok(x) } else { Err(x) });
        same_type(
            contract_of(&results().until_err()),
            P::<WithEnd<Plain, EndsOrStalls>>,
        );
        same_type(
            contract_of(&results().through(Echo.until_err())),
            P::<WithEnd<Plain, EndsOrStalls>>,
        );
    }

    /// `fold::TakeFirst` stops at the first item, as `take(1)` does. Through it, a stream that
    /// never ends ends. One that may end still may, because it may stall before its first item.
    #[test]
    fn first_ends_what_never_ends() {
        use crate::fold::take_first;
        type Endless = Provides<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>;
        let ones = || declare::<Endless, _>(core::iter::repeat(1u8), "every step gives 1");
        same_type(contract_of(&ones().through(take_first())), P::<Plain>);
        let positive = ones().filter(|x| *x > 1);
        same_type(
            contract_of(&positive.through(take_first())),
            P::<WithEnd<Plain, EndsOrStalls>>,
        );
        same_type(
            contract_of(&ordered(vec![1u32]).through(take_first())),
            P::<Plain>,
        );
        let mut head = ones().through(take_first());
        assert_eq!(all(&mut head), []);
        assert_eq!(head.end(), Some(1));
    }

    /// Each pass of `cycle` reads a clone of the stream as it was, machine state and all.
    #[test]
    fn cycle_restarts_every_adapter() {
        let running = ordered(vec![1u32, 2, 3])
            .through(crate::machines::Mealy(0u32, |t: &mut u32, x: u32| {
                *t += x;
                *t
            }))
            .skip(1)
            .cycle()
            .take(5);
        assert_eq!(all(running), [3, 6, 3, 6, 3]);
        let pairs = ordered(vec!['a', 'b'])
            .zip(0u8..)
            .step_by(1)
            .cycle()
            .take(3);
        assert_eq!(all(pairs), [('a', 0), ('b', 1), ('a', 0)]);
        let empty: Vec<u32> = Vec::new();
        assert_eq!(all(ordered(empty).cycle()), []);
    }

    /// The views ask what the hand-written impls they replace asked, as types.
    #[test]
    fn the_views_ask_what_the_hand_written_impls_asked() {
        use crate::collections::{BTreeMap, BTreeSet};
        type LastWins = Needs<Idempotent, Per<AnyOrder, ConsistentOrder>, AnyEnding, AnyExit>;
        same_type(P::<Needed<BTreeMap<u8, char>, (u8, char)>>, P::<LastWins>);
        same_type(P::<Needed<BTreeSet<u8>, u8>>, P::<Any>);
        same_type(P::<Needed<alloc::string::String, char>>, P::<Strict>);
        same_type(
            P::<Needed<crate::collections::Vec<u8>, u8>>,
            P::<WithEnd<Plain, AnyEnding>>,
        );
        same_type(
            P::<Needed<Option<BTreeSet<u8>>, Option<u8>>>,
            P::<<Any as Stricter<Needs<Idempotent, AnyOrder, AnyEnding, CanExitEarly>>>::Out>,
        );
        same_type(
            P::<Needed<Result<BTreeSet<u8>, char>, Result<u8, char>>>,
            P::<<Any as Stricter<Needs<Idempotent, ConsistentOrder, AnyEnding, CanExitEarly>>>::Out>,
        );
        same_type(
            P::<Needed<(alloc::string::String, BTreeSet<u8>), (char, u8)>>,
            P::<<Strict as Stricter<Any>>::Out>,
        );
    }

    /// And they build what std builds.
    #[test]
    fn the_views_build_what_std_builds() {
        use crate::collections::{BTreeMap, BTreeSet};
        use alloc::string::String;
        let map: BTreeMap<u8, char> = ordered(vec![(1u8, 'a'), (2, 'b'), (1, 'c')]).collect();
        assert_eq!((map[&1], map[&2]), ('c', 'b'));
        let mut map = map;
        let _ = ordered(vec![(2u8, 'z')]).fold(map.overwrites());
        assert_eq!(map[&2], 'z');
        let some: Option<String> = ordered(vec![Some('a'), Some('b')]).collect();
        let none: Option<String> = ordered(vec![Some('a'), None, Some('b')]).collect();
        assert_eq!((some.as_deref(), none), (Some("ab"), None));
        let ok: Result<String, u8> = ordered(vec![Ok('a'), Ok('b')]).collect();
        let err: Result<String, u8> = ordered(vec![Ok('a'), Err(7), Err(9)]).collect();
        assert_eq!((ok.as_deref(), err), (Ok("ab"), Err(7)));
        // One pass, no buffer: each half takes its half.
        let (text, set): (String, BTreeSet<u8>) =
            ordered(vec![('a', 2u8), ('b', 1), ('c', 2)]).collect();
        assert_eq!((text.as_str(), set.len()), ("abc", 2));
        // The builders nest as the types do.
        let nested: Option<Result<String, u8>> =
            ordered(vec![Some(Ok('a')), Some(Err(4))]).collect();
        assert_eq!(nested, Some(Err(4)));
    }

    /// `b.fold(a.fold(s))` is `a.chain(b).fold(s)`; folding nothing changes nothing.
    #[test]
    fn folding_twice_is_folding_the_chain() {
        use crate::fold::{Last, Sum};
        let twice = ordered(vec![3u32]).fold(ordered(vec![1u32, 2]).fold(Last(0)));
        let once = ordered(vec![1u32, 2]).chain(ordered(vec![3])).fold(Last(0));
        assert_eq!(twice, once);
        assert_eq!(ordered(Vec::<u32>::new()).fold(Last(9)), Last(9));
        // In place, through a borrow.
        let mut total = Sum(10u32);
        ordered(vec![1u32, 2]).fold(&mut total);
        ordered(vec![3u32]).fold(&mut total);
        assert_eq!(total, Sum(16));
    }

    /// A refusal leaves the fold of the items before it.
    #[test]
    fn a_refusal_leaves_a_prefix() {
        struct Budget(u32);
        impl MutatedBy<u32> for Budget {
            type Contract = Needs<RepeatsMatter, AnyOrder, AnyEnding, AnyExit>;
            type Error = u32;
            fn try_eat(&mut self, cost: u32) -> Result<(), u32> {
                self.0 = self.0.checked_sub(cost).ok_or(cost)?;
                Ok(())
            }
        }
        let mut budget = Budget(10);
        assert_eq!(ordered(vec![3, 9, 1]).try_fold(&mut budget).err(), Some(9));
        assert_eq!(budget.0, 7);
        assert!(ordered(vec![1]).try_fold(&mut budget).is_ok());
        assert_eq!(budget.0, 6);
    }

    #[test]
    fn peek_does_not_take() {
        let mut it = ordered(vec![7, 8]).peekable();
        assert_eq!(it.peek().copied(), Some(7));
        assert_eq!(it.collect::<Vec<_>>(), vec![7, 8]);
    }

    #[test]
    fn first_after_filter_is_a_search() {
        assert_eq!(
            ordered(vec![1, 6, 9]).filter(|x| x % 3 == 0).first(),
            Some(6)
        );
    }

    #[test]
    fn through_keeps_the_footnote_aside() {
        let mut it = ordered(vec![1, 2, 3]).through(crate::machines::Find(|x: &u32| *x == 2));
        let s = Sealed::new();
        assert_eq!((it.next(s), it.next(s), it.next(s)), (Some(()), None, None));
        assert_eq!(it.end(), Some(Some(2)));
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "a claim needs its lawful reasoning")]
    fn a_claim_with_no_reasoning_is_refused_in_debug_builds() {
        let _ = declare::<crate::execution::Plain, _>(vec![1u8], " ");
    }
}
