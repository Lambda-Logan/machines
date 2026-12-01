//! # `fold` — summaries that give one answer at the end
//!
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::fold::{reduce, FoldFrom, Max, Sum};
//! assert_eq!(FoldFrom(Sum(0u32)).fold(vec![3u32, 4]), Sum(7));         // from a start
//! assert_eq!(reduce::<Max<u32>>().fold_wrapped(vec![0u32; 0]), None); // from the first item: none here
//! ```
//!
//! The summaries are states, as in Haskell's `Data.Monoid`: [`Max`], [`Min`], [`First`],
//! [`Last`], [`Sum`], [`Product`]. Each one takes its own kind, to merge partial answers.
//! Every summary but `First` takes items too. Each one requires only what its answer
//! depends on: `Sum` ignores the order, and `Max` ignores the order and the repeats.
//!
//! `From` makes a summary from one item. Only `Sum` and `Product` have a unit. Any summary
//! gains a unit as an `Option`, where `None` is the summary of nothing.
//!
//! Two machines run a state over items, one for each way a fold can start:
//! * [`Reduce`] starts from the first item (`From<T>`): a fold over a non-empty stream, the
//!   free semigroup's algebra. An empty stream has no answer, so `fold_wrapped` gives
//!   `None`, and there is no `fold`.
//! * [`FoldFrom`] starts from a state you give (`foldl`'s `Fold`: a step, a start, and the
//!   answer at the end). An empty stream's answer is the start, so `fold` is available.
//!   It requires no unit. A state with a unit starts from a fresh one on each run with
//!   [`FoldFrom::unit`], which requires neither `Clone` nor `Wysiwyg`. The collections run
//!   with it, since `Vec` has no `From<T>`.
//!
//! A state with a unit, such as `Sum`, runs with either machine. The two agree, because the
//! unit that takes an item is that item (`reduce_and_collect_agree`).
//!
//! [`Count`] and [`TakeFirst`] are machines of their own. Every fold's answer is its final
//! value, so what follows a fold may not stop early (`machines::Folds`). `TakeFirst` is the
//! exception: its answer is right on any prefix, and it stops at its first item. It is the
//! machine behind `xs.first()`. [`crate::scan`] reads a fold after every item.
//!
//! ## Laws
//! Each summary is a semigroup, and each one declares which equations it keeps. The first
//! column gives in plain words what a summary ignores. The second names the structure that
//! makes the first true, and the third cites its proof.
//!
//! | summary | what it ignores | the structure | proved in |
//! |---|---|---|---|
//! | `Sum` | the order | a commutative monoid, with zero as its unit | the order: `Summaries.Saturating.saturating-ignores-order`, `Summaries.Checked.checked-ignores-order`; the monoid laws: argued, tested in `plus_and_times_are_a_commutative_semiring` |
//! | `Product` | the order | a commutative monoid, with one as its unit | tested: `products_ignore_order` |
//! | `Max`, `Min` | the order and the repeats | a semilattice: a commutative, idempotent semigroup | for `Max` over ℕ, that the order and the repeats do not count: `Summaries.max-ignores-order-and-repeats`; the semilattice laws, and `Min` as `Max` reversed: argued |
//! | `First` | what comes after the first item | a left-zero semigroup, which keeps its left item: `x · y = x` | `Summaries.first-ignores-late` |
//! | `Last` | a retry in place (an item again right after itself); it sees the order | a right-zero semigroup, which keeps its right item: `x · y = y` | the order: `Summaries.last-sees-order`; a late repeat, after another item, can change the last item: `Summaries.last-sees-repeat`; that a retry in place changes nothing: argued (`x · x = x`) |
//!
//! The proofs are over ℕ, in `agda/Summaries.agda`. The wrapping total is addition modulo
//! 2ⁿ; that it ignores the order is not proved here. Nothing about [`Product`] is proved
//! either: [`Times`] argues that each of its products ignores the order, and
//! `products_ignore_order` tests it.
//!
//! [`Reduce`] is the free semigroup's algebra; [`FoldFrom`] is a monoid action from a start.
//! In Haskell: `foldMap` for a summary, `sconcat` for `Reduce`, `foldl'` from a start for
//! `FoldFrom`, and a tuple of summaries is `Control.Foldl`'s applicative.
//!
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{execution::*, fold::{sum, Sum}, iter::declare};
//! // Readings that each arrive once, in no particular order: enough for a total.
//! let readings = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([3u32, 1, 4], "a literal array, each item once in its written order: `AnyOrder` is weaker");
//! assert_eq!(sum().fold_wrapped(readings), Some(Sum(8)));
//! ```

use crate::base::Wysiwyg;
use crate::execution::*;
use crate::machines::{
    Folds, HasOpposite, HasUnit, InfalliblyMutatedBy, Machine, MutatedBy, OfNothing, StartsFrom,
    Takes,
};
use core::convert::Infallible;
use core::marker::PhantomData as P;
use core::ops::ControlFlow::{self, Break, Continue};

/// The largest item. It takes items in any order, and a repeat does not change it. Of two
/// equal items it keeps the first, so equal must mean "cannot be told apart"
/// ([`StableOrd`]).
///
/// # Laws
/// `Max` is a semilattice: a commutative, idempotent semigroup. A semilattice ignores both
/// the order and the repeats. Over ℕ, two streams with the same members have the same
/// maximum[^p1]. The semilattice laws, for every [`StableOrd`] type, are argued.
///
/// [^p1]: Proved in `agda/`: `Summaries.max-ignores-order-and-repeats`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Max<T>(pub T);
/// The smallest item. It is [`Max`] with the order reversed, and it is a semilattice too.
/// Nothing about `Min` is proved apart from `Max`; the reversal is argued.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Min<T>(pub T);
/// The last item, in stream order. It requires a consistent order. A retry in place cannot
/// change it, since its step is idempotent[^p1]. A late repeat takes its place, and only a
/// change of order lets a late repeat arrive[^p2].
///
/// # Laws
/// `Last` is a right-zero semigroup, which keeps its right item: `x · y = y`. It is
/// Haskell's `Data.Semigroup.Last`, beside [`First`].
///
/// [^p1]: Proved in `agda/`: `Square.Laws.exact`.
/// [^p2]: Proved in `agda/`: `Summaries.last-sees-repeat`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Last<T>(pub T);
/// The first item, in stream order. It takes only its own kind, to merge partial answers,
/// such as the first value per key. In a map of summaries its contract is per key. Once a
/// key's `First` is set, later items for that key cannot change it, so that key is done.
/// The fold still reads on, since any key may come next. To stop the whole stream, a
/// contract must declare that keys arrive grouped, and no contract declares that yet.
///
/// To read a stream's first item and stop there, use `xs.first()`, or [`TakeFirst`] where a
/// machine is wanted. `First` takes no items, so `items.fold(First(x))` does not compile:
/// such a fold reads every item and answers `x`.
///
/// # Examples
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::BTreeMap, fold::{First, FoldFrom, Last}};
/// let seen = || vec![('a', 1u32), ('b', 2), ('a', 3)].into_iter();
/// let firsts = FoldFrom(BTreeMap::<char, First<u32>>::new()).fold(seen().map_values(First));
/// let lasts = FoldFrom(BTreeMap::<char, Last<u32>>::new()).fold(seen().map_values(Last));
/// assert_eq!((firsts[&'a'], lasts[&'a'], firsts[&'b']), (First(1), Last(3), First(2)));
/// ```
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::fold::First;
// ste-exception(9): the next line quotes the message `MutatedBy` prints, which says "eats";
// a paraphrase is not the compiler's own words.
/// // error: `First<u32>` is not a state that eats `u32`. The first item is `xs.first()`.
/// let _ = vec![3u32, 4].into_iter().fold(First(0));
/// ```
///
/// # Laws
/// `First` is a left-zero semigroup, which keeps its left item: `x · y = x`. It is Haskell's
/// `Data.Semigroup.First`, beside [`Last`]. A `First` that is set is a left zero, so a later
/// item for its key cannot change it (`Summaries.first-ignores-late`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct First<T>(pub T);
/// The total. It takes items in any order. It counts every arrival, so a retry changes it.
///
/// # Laws
/// `Sum` is a commutative monoid, with zero as its unit. That is argued, and the test
/// `plus_and_times_are_a_commutative_semiring` checks it. Its saturating and checked totals
/// ignore the order (`Summaries.Saturating.saturating-ignores-order`,
/// `Summaries.Checked.checked-ignores-order`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub struct Sum<N>(pub N);
/// The product. It takes items in any order. It counts every arrival, so a retry changes
/// it. Its unit is one, so it has no `Default`; std's `Default` for a number is zero.
///
/// # Laws
/// `Product` is a commutative monoid, with one as its unit. [`Times`] argues that each of
/// its products ignores the order, and `products_ignore_order` tests it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Product<N>(pub N);
/// A summary shows only what it holds.
macro_rules! shows_what_it_holds { ($($s:ident)*) => { $(impl<T: Wysiwyg> Wysiwyg for $s<T> {})* } }
shows_what_it_holds!(Max Min Last First Sum Product);
/// A summary orders and compares as what it holds, so it is as stable as that ([`StableOrd`],
/// [`StableEq`]). A map of summaries per key then sorts by key and summary.
macro_rules! stable_as_what_it_holds {
    ($($s:ident)*) => { $(
        impl<T: StableEq> StableEq for $s<T> {}
        impl<T: StableOrd> StableOrd for $s<T> {}
    )* }
}
stable_as_what_it_holds!(Max Min Last First Sum Product);

/// A summary takes items, and its own kind.
macro_rules! summary {
    ($($s:ident<$t:ident $(: $bound:path)?>, $need:ty, |$state:ident, $x:ident| $merge:expr;)*) => { $(
        impl<$t> From<$t> for $s<$t> {
            fn from(t: $t) -> Self {
                $s(t)
            }
        }
        impl<$t $(: $bound)?> MutatedBy<$s<$t>> for $s<$t> {
            type Contract = $need;
            type Error = Infallible;
            fn try_eat(&mut self, $x: Self) -> Result<(), Infallible> {
                let $state = self;
                $merge;
                Ok(())
            }
        }
        impl<$t $(: $bound)?> MutatedBy<$t> for $s<$t> {
            type Contract = $need;
            type Error = Infallible;
            fn try_eat(&mut self, t: $t) -> Result<(), Infallible> {
                self.eat($s(t));
                Ok(())
            }
        }
    )* };
}
summary! {
    Max<T: StableOrd>, Any, |s, t| if t.0 > s.0 { *s = t };
    Min<T: StableOrd>, Any, |s, t| if t.0 < s.0 { *s = t };
    Last<T>, InOrder, |s, t| *s = t;
}
/// One item starts a summary that has no unit: a key's first item in a map of summaries.
macro_rules! starts_from {
    ($([$($g:tt)*] $s:ty => $what:ty;)*) => { $(
        impl<$($g)*> StartsFrom<$what> for $s {
            fn starts_from(t: $what) -> Result<Self, Infallible> {
                Ok(Self::from(t))
            }
        }
    )* };
}
starts_from! {
    [T: StableOrd] Max<T> => T;
    [T: StableOrd] Max<T> => Max<T>;
    [T: StableOrd] Min<T> => T;
    [T: StableOrd] Min<T> => Min<T>;
    [T] Last<T> => T;
    [T] Last<T> => Last<T>;
    [T] First<T> => First<T>;
}
impl<T> From<T> for First<T> {
    fn from(t: T) -> Self {
        First(t)
    }
}
impl<T> MutatedBy<First<T>> for First<T> {
    type Contract = InOrder;
    type Error = Infallible;
    fn try_eat(&mut self, _: Self) -> Result<(), Infallible> {
        Ok(())
    }
}
impl<N: Plus> From<N> for Sum<N> {
    fn from(n: N) -> Self {
        Sum(n)
    }
}
impl<N: Plus> MutatedBy<Sum<N>> for Sum<N> {
    type Contract = Counted;
    type Error = Infallible;
    fn try_eat(&mut self, t: Self) -> Result<(), Infallible> {
        self.0.plus(t.0);
        Ok(())
    }
}
impl<N: Plus> MutatedBy<N> for Sum<N> {
    type Contract = Counted;
    type Error = Infallible;
    fn try_eat(&mut self, n: N) -> Result<(), Infallible> {
        self.0.plus(n);
        Ok(())
    }
}
impl<N: Plus> HasUnit for Sum<N> {
    fn unit() -> Self {
        Sum(N::zero())
    }
}
impl<N: Times> From<N> for Product<N> {
    fn from(n: N) -> Self {
        Product(n)
    }
}
impl<N: Times> MutatedBy<Product<N>> for Product<N> {
    type Contract = Counted;
    type Error = Infallible;
    fn try_eat(&mut self, t: Self) -> Result<(), Infallible> {
        self.0.times(t.0);
        Ok(())
    }
}
impl<N: Times> MutatedBy<N> for Product<N> {
    type Contract = Counted;
    type Error = Infallible;
    fn try_eat(&mut self, n: N) -> Result<(), Infallible> {
        self.0.times(n);
        Ok(())
    }
}
impl<N: Times> HasUnit for Product<N> {
    fn unit() -> Self {
        Product(N::one())
    }
}
/// A total or product of `Copy` numbers takes references to them too, so `iter()` reads a
/// collection as well as `into_iter()` does. `Max`, `Min` and `Last` require no such impl: a
/// reference is a summary item in its own right (`Max<&T>`), with no copy.
macro_rules! eats_references {
    ($($s:ident<$t:ident: $($bound:path),+>;)*) => { $(
        impl<'a, $t: Copy $(+ $bound)+> From<&'a $t> for $s<$t> {
            fn from(t: &'a $t) -> Self {
                $s::from(*t)
            }
        }
        impl<'a, $t: Copy $(+ $bound)+> MutatedBy<&'a $t> for $s<$t> {
            type Contract = <$s<$t> as MutatedBy<$t>>::Contract;
            type Error = Infallible;
            fn try_eat(&mut self, t: &'a $t) -> Result<(), Infallible> {
                self.eat(*t);
                Ok(())
            }
        }
    )* };
}
eats_references! {
    Sum<N: Plus>;
    Product<N: Times>;
}

/// The signed totals wrap, so every total has an opposite.
macro_rules! opposite { ($($n:ty)*) => { $(
    impl HasOpposite for Sum<$n> {
        fn opposite(self) -> Self { Sum(self.0.wrapping_neg()) }
    }
)* } }
opposite!(i8 i16 i32 i64 i128 isize);

/// A fold that starts from the first item. The first item becomes the state, through
/// `From<T>`, and every later item goes into that state. An empty stream has no answer, so
/// `fold_wrapped` gives `None`, and there is no `fold`. The module documentation sets it
/// beside [`FoldFrom`].
///
/// # Laws
/// `Reduce` is the free semigroup's algebra: it folds a non-empty stream with the state's
/// own merge, and with nothing else. [`FoldFrom`] is the monoid action from a start.
pub struct Reduce<S>(P<fn() -> S>);
impl<S> Reduce<S> {
    /// Returns the fold into `S`.
    pub fn new() -> Self {
        Reduce(P)
    }
}
impl<S> Default for Reduce<S> {
    fn default() -> Self {
        Reduce::new()
    }
}
impl<T, S: From<T> + InfalliblyMutatedBy<T>> Machine<T, S> for Reduce<S> {
    type State = S;
    type Yields = ();
    type InputContract = S::Contract;
    type YieldContract = Folds;
    fn first_step(&self, t: T) -> (S, ControlFlow<(), ()>) {
        (S::from(t), Continue(()))
    }
    fn next_step(&self, s: &mut S, t: T) -> ControlFlow<(), ()> {
        s.eat(t);
        Continue(())
    }
    fn end(&self, s: S) -> S {
        s
    }
}

/// A fold from a start you give. The module documentation sets it beside [`Reduce`]. It
/// copies the start for each run, so the start is [`Wysiwyg`]: one run cannot see what
/// another did to a shared part of it. It requires no unit, and [`FoldFrom::unit`] starts
/// from a state's unit and copies nothing.
///
/// A state merges what it takes. A map of summaries gives each key's items to that key's
/// summary, and a summary in an `Option` ignores `None`. std's `collect` keeps the last
/// value for a key, and it stops at the first `None`.
///
/// # Examples
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::BTreeMap, fold::{FoldFrom, Last, Sum}};
/// let sales = vec![("fig", 3u32), ("kale", 1), ("fig", 4)];
/// let totals = FoldFrom(BTreeMap::<&str, Sum<u32>>::new()).fold(sales);
/// assert_eq!(totals[&"fig"], Sum(7));
/// assert_eq!(FoldFrom(Sum(10u32)).fold(vec![0u32; 0]), Sum(10)); // no items: the start
/// assert_eq!(FoldFrom(Last(0u32)).fold(vec![3u32, 4]), Last(4)); // `Last` has no unit
/// ```
///
/// # Laws
/// A state is a monoid action, and `FoldFrom` is that action from a start: folding two
/// streams in turn equals folding their chain (`agda/`: `Action.feed-++`).
#[derive(Clone, Copy, Debug)]
pub struct FoldFrom<S>(pub S);
impl<S> FoldFrom<S> {
    /// Returns the fold from the unit of `S`: a fresh unit for each run, so `S` requires
    /// neither `Clone` nor `Wysiwyg`. `FoldFrom::<S>::unit().fold(items)` is
    /// `items.fold(S::unit())`.
    ///
    /// # Examples
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{collections::BTreeMap, fold::{FoldFrom, Sum}};
    /// let totals = FoldFrom::<BTreeMap<&str, Sum<u32>>>::unit().fold(vec![("a", 1u32), ("a", 2)]);
    /// assert_eq!(totals[&"a"], Sum(3));
    /// ```
    /// It refuses a summary that has no unit:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::fold::{FoldFrom, Max};
    /// // error: `Max<u32>` has no unit: no value of it stands for no items
    /// let _ = FoldFrom::<Max<u32>>::unit();
    /// ```
    pub fn unit() -> FromUnit<S>
    where
        S: HasUnit,
    {
        FromUnit(P)
    }
}
/// The fold from a fresh unit of `S` on each run: what [`FoldFrom::unit`] returns.
pub struct FromUnit<S>(P<fn() -> S>);
impl<S> Clone for FromUnit<S> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<S> Copy for FromUnit<S> {}
impl<S> core::fmt::Debug for FromUnit<S> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("FoldFrom::unit()")
    }
}
/// The unit is the answer for no items.
impl<S: HasUnit> OfNothing<S> for FromUnit<S> {
    fn of_nothing(&self) -> S {
        S::unit()
    }
}
impl<T, S: HasUnit + InfalliblyMutatedBy<T>> Machine<T, S> for FromUnit<S> {
    type State = S;
    type Yields = ();
    type InputContract = S::Contract;
    type YieldContract = Folds;
    fn first_step(&self, t: T) -> (S, ControlFlow<(), ()>) {
        let mut s = S::unit();
        s.eat(t);
        (s, Continue(()))
    }
    fn next_step(&self, s: &mut S, t: T) -> ControlFlow<(), ()> {
        s.eat(t);
        Continue(())
    }
    fn end(&self, s: S) -> S {
        s
    }
}
/// `FromUnit<S>` is its own unit, as `S` is.
impl<T, S: HasUnit + InfalliblyMutatedBy<T>> crate::machines::Unital<T> for FromUnit<S> {
    type Answer = S;
    type Machine = FromUnit<S>;
    fn unital() -> FromUnit<S> {
        FromUnit(P)
    }
}
/// The start is the answer for no items.
impl<S: Clone> OfNothing<S> for FoldFrom<S> {
    fn of_nothing(&self) -> S {
        self.0.clone()
    }
}
impl<T, S: Clone + Wysiwyg + InfalliblyMutatedBy<T>> Machine<T, S> for FoldFrom<S> {
    type State = S;
    type Yields = ();
    type InputContract = S::Contract;
    type YieldContract = Folds;
    fn first_step(&self, t: T) -> (S, ControlFlow<(), ()>) {
        let mut s = self.0.clone();
        s.eat(t);
        (s, Continue(()))
    }
    fn next_step(&self, s: &mut S, t: T) -> ControlFlow<(), ()> {
        s.eat(t);
        Continue(())
    }
    fn end(&self, s: S) -> S {
        s
    }
}

/// Returns the fold from the first item into the state `S`: [`Reduce`]. An empty stream has
/// no answer, so `fold_wrapped` gives `None`.
pub fn reduce<S>() -> Reduce<S> {
    Reduce::new()
}
/// Returns the fold that totals the items: [`Sum`], from zero.
pub fn sum<N>() -> FromUnit<Sum<N>> {
    FromUnit(P)
}
/// Returns the fold that multiplies the items: [`Product`], from one.
pub fn product<N>() -> FromUnit<Product<N>> {
    FromUnit(P)
}
/// Returns the fold for the largest item: [`Max`]. A stream with no items has none.
pub fn max<T>() -> Reduce<Max<T>> {
    Reduce::new()
}
/// Returns the fold for the smallest item: [`Min`]. A stream with no items has none.
pub fn min<T>() -> Reduce<Min<T>> {
    Reduce::new()
}
/// Returns the fold for the last item: [`Last`]. A stream with no items has none.
pub fn last<T>() -> Reduce<Last<T>> {
    Reduce::new()
}
/// Returns the machine for the first item, which stops there: [`TakeFirst`].
pub fn take_first() -> TakeFirst {
    TakeFirst
}
/// Returns the fold that counts the items: [`Count`].
pub fn count() -> Count {
    Count
}

/// The number of items. It is a total of ones, so two counts merge as two totals do. It
/// takes items in any order, and it counts every arrival, so a retry changes it.
/// [`crate::machines::Enumerate`] is the same count, read after every item.
///
/// Why a machine and not a summary? Its state is a `Sum<usize>` and its answer is a
/// `usize`, so the state and the answer are different types. A summary is its own answer.
///
/// # Laws
/// `Count` is the commutative monoid `Sum<usize>` over one per item, so it ignores the order
/// and two counts add (`counts_merge_as_totals`).
#[derive(Clone, Copy, Debug, Default)]
pub struct Count;
impl OfNothing<usize> for Count {
    fn of_nothing(&self) -> usize {
        0
    }
}
/// `Count` is its own unit: `xs.fold::<Count>()`.
impl<T> crate::machines::Unital<T> for Count {
    type Answer = usize;
    type Machine = Count;
    fn unital() -> Count {
        Count
    }
}
impl<T> Machine<T, usize> for Count {
    type State = Sum<usize>;
    type Yields = ();
    type InputContract = Counted;
    type YieldContract = Folds;
    fn first_step(&self, _: T) -> (Sum<usize>, ControlFlow<(), ()>) {
        (Sum(1), Continue(()))
    }
    fn next_step(&self, n: &mut Sum<usize>, _: T) -> ControlFlow<(), ()> {
        n.eat(1);
        Continue(())
    }
    fn end(&self, n: Sum<usize>) -> usize {
        n.0
    }
}

/// The first item, and it stops there. It is the machine behind `xs.first()`, for where a
/// machine is wanted (`through`, `then`, a sink). It stops at the first item, so it may stop
/// early. Its answer is right on any non-empty prefix, since a later item cannot change it
/// (`ExitPolicy.first-prefix-exact`). A later repeat cannot matter either, so it requires a
/// consistent order and nothing more.
///
/// # Examples
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::fold::{last, take_first, Last};
/// assert_eq!(take_first().fold_wrapped(vec![3u32, 4]), Some(3));
/// assert_eq!(last().fold_wrapped(vec![3u32, 4]), Some(Last(4)));
/// ```
/// It stops as `take(1)` does. A stream that never ends therefore ends through it
/// (`machines::Takes`), and `fold_wrapped` reads one item:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{fold::take_first, iter::forever};
/// assert_eq!(take_first().fold_wrapped(forever(7u32, |n| (n, n.wrapping_add(1)), "the step reads only its seed and always returns: 7, 8, 9, ..., wrapping at `u32::MAX`")), Some(7));
/// ```
/// Its state is the summary [`First`], which a later item does not change. Only an item
/// makes a `First`, so `TakeFirst` has no answer for no items, and it offers no `fold`.
///
/// Why a machine and not a summary, as `Last` is: a state's step cannot declare that
/// nothing after it changes the answer. A fold of a summary reads to the end, and its
/// yields claim what the input claimed about ending (`machines::Folds`). `TakeFirst`
/// declares both: it stops, and what it yields ends.
#[derive(Clone, Copy, Debug, Default)]
pub struct TakeFirst;
impl<T> Machine<T, T> for TakeFirst {
    type State = First<T>;
    type Yields = ();
    type InputContract = Needs<Idempotent, ConsistentOrder, AnyEnding, CanExitEarly>;
    /// The first item stops it, so a stream that never ends ends.
    type YieldContract = Takes;
    fn first_step(&self, t: T) -> (First<T>, ControlFlow<(), ()>) {
        (First(t), Break(()))
    }
    fn next_step(&self, _: &mut First<T>, _: T) -> ControlFlow<(), ()> {
        Break(())
    }
    fn end(&self, t: First<T>) -> T {
        t.0
    }
}

/// A `+` that gives the same total in every order. Floats are not included.
/// * Unsigned integers stop at their maximum, and so does a `Duration`.
/// * `Result<unsigned, Overflow>` is exact, or `Err(Overflow)`; a too-large total stays too
///   large, so the order cannot matter. This is the total that can fail, so its failure is
///   in the answer.
/// * Signed integers wrap: an overflow report depends on the order (127 + 1 - 1 in `i8`),
///   so they have none.
/// * `Wrapping` integers wrap, as their type declares: addition modulo 2ⁿ.
#[diagnostic::on_unimplemented(
    message = "`{Self}` has no total that is the same in every order",
    label = "`fold::Sum` adds with `Plus`",
    note = "`Plus` is implemented for unsigned integers (saturating), `Result<_, Overflow>` (checked), signed and `Wrapping` integers (wrapping), and `Duration`",
    note = "a float total depends on the order of the items, so floats are not included"
)]
pub trait Plus: Sized {
    /// Returns the total of nothing.
    fn zero() -> Self;
    /// Adds `other` in place.
    fn plus(&mut self, other: Self);
}
/// The total does not fit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Overflow;
macro_rules! unsigned { ($($n:ty)*) => { $(
    impl Plus for $n {
        fn zero() -> Self { 0 }
        fn plus(&mut self, o: Self) { *self = self.saturating_add(o) }
    }
    impl Plus for Result<$n, Overflow> {
        fn zero() -> Self { Ok(0) }
        fn plus(&mut self, o: Self) {
            *self = match (*self, o) { (Ok(a), Ok(b)) => a.checked_add(b).ok_or(Overflow), _ => Err(Overflow) }
        }
    }
)* } }
macro_rules! signed { ($($n:ty)*) => { $(
    impl Plus for $n {
        fn zero() -> Self { 0 }
        fn plus(&mut self, o: Self) { *self = self.wrapping_add(o) }
    }
)* } }
unsigned!(u8 u16 u32 u64 u128 usize);
signed!(i8 i16 i32 i64 i128 isize);
impl Plus for core::time::Duration {
    fn zero() -> Self {
        core::time::Duration::ZERO
    }
    fn plus(&mut self, o: Self) {
        *self = self.saturating_add(o)
    }
}
/// A total and a product of `Wrapping` integers: their own arithmetic, modulo 2ⁿ.
macro_rules! wrapping { ($($n:ty)*) => { $(
    impl Plus for core::num::Wrapping<$n> {
        fn zero() -> Self { core::num::Wrapping(0) }
        fn plus(&mut self, o: Self) { *self += o }
    }
    impl Times for core::num::Wrapping<$n> {
        fn one() -> Self { core::num::Wrapping(1) }
        fn times(&mut self, o: Self) { *self *= o }
    }
)* } }
wrapping!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);

/// A `×` that gives the same product in every order, as [`Plus`] does for `+`. Floats are
/// not included: their rounding depends on the order.
/// * Unsigned integers stop at their maximum. A zero anywhere makes the product zero.
///   Otherwise every factor is at least one, so a product past the maximum stays there.
///   The answer is zero or the smaller of the exact product and the maximum, in any order.
/// * `Result<unsigned, Overflow>` is exact, or `Err(Overflow)`. A zero makes the product
///   zero even after an overflow, since the exact product is then zero and fits. Otherwise
///   a too-large product stays too large. So the order cannot matter.
/// * Signed integers wrap: multiplication modulo 2ⁿ. An overflow report depends on the
///   order, since the range is lopsided: in `i8`, 2 × 64 overflows, while -1 × 2 × 64 is
///   -128, which fits. So they have none.
/// * `Wrapping` integers wrap, as their type declares.
pub trait Times: Sized {
    /// Returns the product of nothing.
    fn one() -> Self;
    /// Multiplies by `other` in place.
    fn times(&mut self, other: Self);
}
macro_rules! unsigned_times { ($($n:ty)*) => { $(
    impl Times for $n {
        fn one() -> Self { 1 }
        fn times(&mut self, o: Self) { *self = self.saturating_mul(o) }
    }
    impl Times for Result<$n, Overflow> {
        fn one() -> Self { Ok(1) }
        fn times(&mut self, o: Self) {
            *self = match (*self, o) {
                (Ok(0), _) | (_, Ok(0)) => Ok(0),
                (Ok(a), Ok(b)) => a.checked_mul(b).ok_or(Overflow),
                _ => Err(Overflow),
            }
        }
    }
)* } }
macro_rules! signed_times { ($($n:ty)*) => { $(
    impl Times for $n {
        fn one() -> Self { 1 }
        fn times(&mut self, o: Self) { *self = self.wrapping_mul(o) }
    }
)* } }
unsigned_times!(u8 u16 u32 u64 u128 usize);
signed_times!(i8 i16 i32 i64 i128 isize);

// The tests are application code: the lints the library is exempt from apply to them.
#[cfg(test)]
#[warn(clippy::disallowed_methods, clippy::disallowed_types)]
mod tests {
    use super::*;
    // A crossing to std: these tests read what a run gives into std's `Vec`, whatever its
    // contract, to compare it with a literal.
    #[allow(clippy::disallowed_types)]
    type Vec<T> = alloc::vec::Vec<T>;
    use crate::iter::{declare, from_std, Iterator as _};

    #[test]
    fn first_stops_after_one_item() {
        let mut src = declare::<crate::execution::Plain, _>([5u32, 6, 7], "a literal array");
        assert_eq!(TakeFirst.fold_wrapped(&mut src), Some(5));
        // Read through a borrow, what `TakeFirst` did not read is still there.
        assert_eq!(Count.fold(src), 2);
    }

    #[test]
    fn reduce_and_collect_agree() {
        let src = || {
            declare::<
                crate::execution::Provides<
                    RepeatsMatter,
                    AnyOrder,
                    crate::execution::AlwaysEnds,
                    crate::execution::CanExitEarly,
                >,
                _,
            >([3u32, 1, 4], "a literal array")
        };
        assert_eq!(
            Reduce::<Sum<u32>>::new().fold_wrapped(src()),
            FoldFrom(Sum(0u32)).fold_wrapped(src())
        );
        assert_eq!(FoldFrom(Sum(0u32)).fold(src()), Sum(8));
    }

    #[test]
    fn an_empty_stream_has_no_reduce_but_has_a_collect() {
        let none = || {
            declare::<
                crate::execution::Provides<
                    RepeatsMatter,
                    AnyOrder,
                    crate::execution::AlwaysEnds,
                    crate::execution::CanExitEarly,
                >,
                _,
            >(Vec::<u32>::new(), "nothing")
        };
        assert_eq!(Reduce::<Max<u32>>::new().fold_wrapped(none()), None);
        assert_eq!(FoldFrom(Sum(0u32)).fold(none()), Sum(0));
        assert_eq!(Count.fold(none()), 0);
    }

    #[test]
    fn max_needs_nothing_but_the_end() {
        assert_eq!(
            Reduce::<Max<u8>>::new().fold_wrapped(from_std([3u8, 9, 4])),
            Some(Max(9))
        );
    }

    #[test]
    fn opposites_cancel_even_at_the_edges() {
        let cancels = |x: i8| {
            let mut s = Sum(x);
            s.eat(Sum(x).opposite());
            s == Sum::unit()
        };
        let edges = from_std([i8::MIN, -1, 0, 1, i8::MAX]).map(cancels);
        assert_eq!(
            Reduce::<Min<bool>>::new().fold_wrapped(edges),
            Some(Min(true))
        ); // every one cancels
    }

    #[test]
    fn overflow_is_reported_in_every_order() {
        let mut a: Result<u8, Overflow> = Ok(200);
        a.plus(Ok(100));
        a.plus(Ok(0));
        assert_eq!(a, Err(Overflow));
    }

    #[test]
    fn a_summary_without_a_unit_has_one_as_an_option() {
        let mut first = Option::<First<u32>>::unit();
        first.eat(Some(First::from(3)));
        first.eat(Option::unit());
        first.eat(Some(First::from(4)));
        assert_eq!(first, Some(First(3)));
        let mut largest = Option::<Max<u32>>::unit();
        largest.eat(Some(Max(3)));
        largest.eat(Some(Max(9)));
        assert_eq!(largest, Some(Max(9)));
    }

    #[test]
    fn products_ignore_order() {
        // Every order of [0, 200, 2] in u8: a zero after an overflow still gives zero.
        let orders = [[0u8, 200, 2], [200, 0, 2], [200, 2, 0], [2, 200, 0]];
        let checked = |o: [u8; 3]| {
            let mut p: Result<u8, Overflow> = Ok(1);
            p.times(Ok(o[0]));
            p.times(Ok(o[1]));
            p.times(Ok(o[2]));
            p
        };
        let saturating = |o: [u8; 3]| {
            let mut p = Product(o[0]);
            p.eat(o[1]);
            p.eat(o[2]);
            p
        };
        let all_same = |a: [Result<u8, Overflow>; 4]| a[1..] == [a[0]; 3];
        assert!(all_same(orders.map(checked)));
        assert_eq!(orders.map(saturating), [Product(0); 4]);
        // Without a zero: too large stays too large, in every order.
        let mut p: Result<u8, Overflow> = Ok(200);
        p.times(Ok(2));
        p.times(Ok(1));
        assert_eq!(p, Err(Overflow));
        assert_eq!(saturating([200, 2, 1]), Product(u8::MAX));
        assert_eq!(saturating([1, 2, 200]), Product(u8::MAX));
    }

    #[test]
    fn signed_products_wrap() {
        let mut p = Product(2i8);
        p.eat(64);
        p.eat(-1);
        let mut q = Product(-1i8);
        q.eat(2);
        q.eat(64);
        assert_eq!((p, q), (Product(-128), Product(-128)));
    }

    #[test]
    fn a_product_folds_from_one() {
        let src = || {
            declare::<
                crate::execution::Provides<
                    RepeatsMatter,
                    AnyOrder,
                    crate::execution::AlwaysEnds,
                    crate::execution::CanExitEarly,
                >,
                _,
            >([3u32, 1, 4], "a literal array")
        };
        assert_eq!(FoldFrom(Product(1u32)).fold(src()), Product(12));
        assert_eq!(
            Reduce::<Product<u32>>::new().fold_wrapped(src()),
            Some(Product(12))
        );
        let none = declare::<
            crate::execution::Provides<
                RepeatsMatter,
                AnyOrder,
                crate::execution::AlwaysEnds,
                crate::execution::CanExitEarly,
            >,
            _,
        >(Vec::<u32>::new(), "nothing");
        assert_eq!(FoldFrom(Product(1u32)).fold(none), Product(1));
    }

    /// `Sum` and `Product` are a commutative semiring on each number type: checked on a
    /// spread of `u8` triples, saturating, wrapping and checked.
    #[test]
    fn plus_and_times_are_a_commutative_semiring() {
        fn laws<N: Plus + Times + Copy + PartialEq + core::fmt::Debug>(a: N, b: N, c: N) {
            let add = |x: N, y: N| {
                let mut s = x;
                s.plus(y);
                s
            };
            let mul = |x: N, y: N| {
                let mut s = x;
                s.times(y);
                s
            };
            assert_eq!(add(a, b), add(b, a));
            assert_eq!(mul(a, b), mul(b, a));
            assert_eq!(add(add(a, b), c), add(a, add(b, c)));
            assert_eq!(mul(mul(a, b), c), mul(a, mul(b, c)));
            assert_eq!(add(a, N::zero()), a);
            assert_eq!(mul(a, N::one()), a);
            assert_eq!(mul(a, N::zero()), N::zero());
            assert_eq!(mul(a, add(b, c)), add(mul(a, b), mul(a, c)));
        }
        let spread = [0u8, 1, 2, 3, 7, 16, 100, 128, 200, 255];
        let all = |f: &dyn Fn(u8, u8, u8)| {
            let _ = spread.map(|a| spread.map(|b| spread.map(|c| f(a, b, c))));
        };
        all(&|a, b, c| {
            laws(
                core::num::Wrapping(a),
                core::num::Wrapping(b),
                core::num::Wrapping(c),
            )
        });
        all(&|a, b, c| laws(a, b, c));
        all(&|a, b, c| laws::<Result<u8, Overflow>>(Ok(a), Ok(b), Ok(c)));
    }

    /// A pair of a key and a summary sorts by key, then by what the summary holds.
    #[test]
    fn summaries_sort_as_what_they_hold() {
        fn stable<T: StableOrd>() {}
        stable::<(&str, Sum<u32>)>();
        stable::<(Max<u8>, Min<u8>, First<char>, Last<char>, Product<u64>)>();
        let totals = crate::vec![("b", Sum(2u32)), ("a", Sum(9)), ("a", Sum(1))].sorted();
        assert_eq!(
            totals.as_slice(),
            [("a", Sum(1)), ("a", Sum(9)), ("b", Sum(2))]
        );
    }

    #[test]
    fn counts_merge_as_totals() {
        let src = || {
            declare::<
                crate::execution::Provides<
                    RepeatsMatter,
                    AnyOrder,
                    crate::execution::AlwaysEnds,
                    crate::execution::CanExitEarly,
                >,
                _,
            >([7u8, 7, 7], "three readings")
        };
        let mut a = Sum(Count.fold(src()));
        a.eat(Sum(Count.fold(src())));
        assert_eq!(a, Sum(6));
    }
}
