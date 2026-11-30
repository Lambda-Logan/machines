//! # `fold` — summaries that give one answer at the end
//!
//! ```
//! use affine_cat::{fold::{reduce, FoldFrom, Max, Sum}, machines::Machine, vec};
//! assert_eq!(FoldFrom(Sum(0u32)).fold(vec![3u32, 4]), Sum(7));         // from a start
//! assert_eq!(reduce::<Max<u32>>().fold_wrapped(vec![0u32; 0]), None); // from the first item: none here
//! ```
//!
//! The summaries are states, as in Haskell's `Data.Monoid`: [`Max`], [`Min`], [`First`],
//! [`Last`], [`Sum`], [`Product`]. Each eats its own kind, to merge partial results, and all
//! but `First` eat items too; each needs only what its answer depends on: `Sum` ignores
//! order, `Max` ignores order and repeats. Each is made from one item with `From`. Only
//! `Sum` and `Product` have a unit; any summary gains one as an `Option` (`None` is the
//! summary of nothing).
//!
//! Two machines run a state over items, one for each way a fold can start:
//! * [`Reduce`] starts from the first item (`From<T>`): a fold over a non-empty stream, the
//!   free semigroup's algebra. An empty stream has no answer, so `fold_wrapped` gives
//!   `None`, and there is no `fold`.
//! * [`FoldFrom`] starts from a state you give (`foldl`'s `Fold`: a step, a start, and the
//!   answer at the end). An empty stream's answer is the start, so `fold` is available.
//!   No unit is needed. A state with a unit starts from a fresh one on each run with
//!   [`FoldFrom::unit`], which needs neither `Clone` nor `Wysiwyg`. The collections are run
//!   with it, since `Vec` has no `From<T>`.
//!
//! A state with a unit, such as `Sum`, runs with either; the two agree because the unit
//! eating an item is that item (`reduce_and_collect_agree`).
//!
//! [`Count`] and [`TakeFirst`] are machines of their own. Every fold's answer is its
//! footnote, so what follows it may not stop early (`machines::Folds`); `TakeFirst` is the
//! exception, since its answer is right on any prefix, and it stops at its first item (the
//! machine behind `xs.first()`). [`crate::scan`] reads a fold after every item.
//!
//! ## Laws
//! Each summary is a semigroup that says which equations it keeps:
//!
//! | summary | structure | ignores |
//! |---|---|---|
//! | `Sum`, `Product` | commutative monoid | order |
//! | `Max`, `Min` | semilattice (commutative, idempotent) | order and repeats |
//! | `First` | left-zero semigroup (`x · y = x`) | what comes after |
//! | `Last` | right-zero semigroup (`x · y = y`) | nothing |
//!
//! [`Reduce`] is the free semigroup's algebra; [`FoldFrom`] is a monoid action from a start.
//! In Haskell: `foldMap` for a summary, `sconcat` for `Reduce`, `foldl'` from a start for
//! `FoldFrom`, and a tuple of summaries is `Control.Foldl`'s applicative.
//!
//! Proved over ℕ in `agda/Summaries.agda`: the saturating and the checked total ignore
//! order (`saturating-ignores-order`, `checked-ignores-order`); the largest ignores order
//! and repeats (`max-ignores-order-and-repeats`); the last sees both (`last-sees-order`,
//! `last-sees-repeat`); the first ignores what comes after it (`first-ignores-late`).
//! The wrapping total is addition modulo 2ⁿ; that it ignores order is not proved here.
//! Nor is anything about [`Product`]: that each of its products ignores order is argued at
//! [`Times`] and tested (`products_ignore_order`).
//!
//! ```
//! use affine_cat::{execution::*, fold::{sum, Sum}, iter::declare, machines::Machine};
//! // Distinct readings in no particular order: enough for a total.
//! let readings = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([3u32, 1, 4], "one reading per sensor");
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

/// The largest item. Any order, repeats allowed[^p1]. Of two equal items
/// it keeps the first, so equal must mean "cannot be told apart" ([`StableOrd`]).
///
/// [^p1]: Proved in `agda/`: `Summaries.max-ignores-order-and-repeats`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Max<T>(pub T);
/// The smallest item. As [`Max`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Min<T>(pub T);
/// The last item: Haskell's `Data.Semigroup.Last` (`x <> y = y`), beside [`First`]. Needs a
/// consistent order. A retry in place cannot change it (its step is
/// idempotent)[^p1]; a late repeat, which only a change of order allows, would win[^p2].
///
/// [^p1]: Proved in `agda/`: `Square.exact`.
/// [^p2]: Proved in `agda/`: `Summaries.last-sees-repeat`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Last<T>(pub T);
/// The first item, in stream order: Haskell's `Data.Semigroup.First` (`x <> y = x`), beside
/// [`Last`]. It eats only its own kind, to merge partial results, such as the first value per
/// key. In a map of summaries its contract is per key: once a key's `First` is set, it is a
/// left zero, and later items for that key cannot change it, so that key is done. The fold
/// still reads on, since any key may come next; stopping the whole stream would need a
/// contract saying keys arrive grouped, which none says yet. To read a stream's first item,
/// stopping there, use `xs.first()` (as a machine, [`TakeFirst`]); `First` eats no items, so
/// `items.fold(First(x))` (which would be `x`, having read everything) does not compile.
/// ```
/// use affine_cat::{collections::BTreeMap, fold::{First, FoldFrom, Last}, prelude::*, vec};
/// let seen = || vec![('a', 1u32), ('b', 2), ('a', 3)].into_iter();
/// let firsts = FoldFrom(BTreeMap::<char, First<u32>>::new()).fold(seen().map_values(First));
/// let lasts = FoldFrom(BTreeMap::<char, Last<u32>>::new()).fold(seen().map_values(Last));
/// assert_eq!((firsts[&'a'], lasts[&'a'], firsts[&'b']), (First(1), Last(3), First(2)));
/// ```
/// ```compile_fail
/// use affine_cat::{fold::First, prelude::*, vec};
/// // error: `First<u32>` is not a state that eats `u32`. The first item is `xs.first()`.
/// let _ = vec![3u32, 4].into_iter().fold(First(0));
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct First<T>(pub T);
/// The total. Any order, no retries.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Sum<N>(pub N);
/// The product. Any order, no retries. Its unit is one, so it has no `Default`, which would
/// be zero.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Product<N>(pub N);
/// A summary shows only what it holds.
macro_rules! shows_what_it_holds { ($($s:ident)*) => { $(impl<T: Wysiwyg> Wysiwyg for $s<T> {})* } }
shows_what_it_holds!(Max Min Last First Sum Product);

/// A summary eats items, and its own kind.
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
/// A summary with no unit is started by one item: a key's first in a map of summaries.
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
/// A total or product of `Copy` numbers eats references to them too, so a collection can be
/// read by `iter()` as well as `into_iter()`. `Max`, `Min` and `Last` need no such impl: a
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

/// A fold from the first item: see the module docs.
pub struct Reduce<S>(P<fn() -> S>);
impl<S> Reduce<S> {
    /// A fold into `S`.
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

/// A fold from a start you give: see the module docs. The start is copied for each run, so
/// it is [`Wysiwyg`]: one run cannot see what another did to a shared part of it. No unit is
/// needed; [`FoldFrom::unit`] starts from a state's unit, copying nothing. A state merges what it
/// eats (a map of summaries gives each key's items to that key's summary, a summary in an
/// `Option` ignores `None`), where std's `collect` keeps the last value for a key and stops
/// at the first `None`.
/// ```
/// use affine_cat::{collections::BTreeMap, fold::{FoldFrom, Last, Sum}, machines::Machine, vec};
/// let sales = vec![("fig", 3u32), ("kale", 1), ("fig", 4)];
/// let totals = FoldFrom(BTreeMap::<&str, Sum<u32>>::new()).fold(sales);
/// assert_eq!(totals[&"fig"], Sum(7));
/// assert_eq!(FoldFrom(Sum(10u32)).fold(vec![0u32; 0]), Sum(10)); // no items: the start
/// assert_eq!(FoldFrom(Last(0u32)).fold(vec![3u32, 4]), Last(4)); // `Last` has no unit
/// ```
#[derive(Clone, Copy, Debug)]
pub struct FoldFrom<S>(pub S);
impl<S> FoldFrom<S> {
    /// The fold from the unit of `S`: a fresh unit for each run, so `S` need not be `Clone`
    /// or `Wysiwyg`. `FoldFrom::<S>::unit().fold(items)` is `items.fold(S::unit())`.
    /// ```
    /// use affine_cat::{collections::BTreeMap, fold::{FoldFrom, Sum}, machines::Machine, vec};
    /// let totals = FoldFrom::<BTreeMap<&str, Sum<u32>>>::unit().fold(vec![("a", 1u32), ("a", 2)]);
    /// assert_eq!(totals[&"a"], Sum(3));
    /// ```
    /// A summary with no unit is refused here:
    /// ```compile_fail,E0277
    /// use affine_cat::fold::{FoldFrom, Max};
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
/// [`FoldFrom::unit`]: the fold from a fresh unit of `S` on each run.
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

/// The fold from the first item into the state `S`: [`Reduce`]. An empty stream has no
/// answer, so `fold_wrapped` gives `None`.
pub fn reduce<S>() -> Reduce<S> {
    Reduce::new()
}
/// The total: [`Sum`], from zero.
pub fn sum<N>() -> FromUnit<Sum<N>> {
    FromUnit(P)
}
/// The product: [`Product`], from one.
pub fn product<N>() -> FromUnit<Product<N>> {
    FromUnit(P)
}
/// The largest item: [`Max`]; a stream with no items has none.
pub fn max<T>() -> Reduce<Max<T>> {
    Reduce::new()
}
/// The smallest item: [`Min`]; a stream with no items has none.
pub fn min<T>() -> Reduce<Min<T>> {
    Reduce::new()
}
/// The last item: [`Last`]; a stream with no items has none.
pub fn last<T>() -> Reduce<Last<T>> {
    Reduce::new()
}
/// The first item, stopping there: [`TakeFirst`].
pub fn take_first() -> TakeFirst {
    TakeFirst
}
/// The number of items: [`Count`].
pub fn count() -> Count {
    Count
}

/// The number of items: a total of ones, so counts merge as totals do. Any order, no
/// retries. [`crate::machines::Enumerate`] is the same count read after every item.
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

/// The first item, stopping there: the machine behind `xs.first()`, for where a machine is
/// wanted (`through`, `then`, a sink). It stops at the first item, so it may stop early, and its answer is right on any non-empty prefix: a later item
/// cannot change it (`first-prefix-exact`). A later repeat cannot matter, so it needs a
/// consistent order only.
/// ```
/// use affine_cat::{fold::{last, take_first, Last}, machines::Machine, vec};
/// assert_eq!(take_first().fold_wrapped(vec![3u32, 4]), Some(3));
/// assert_eq!(last().fold_wrapped(vec![3u32, 4]), Some(Last(4)));
/// ```
/// It stops as `take(1)` does, so through it a stream that never ends ends
/// (`machines::Takes`), and `fold_wrapped` reads one:
/// ```
/// use affine_cat::{fold::take_first, iter::forever, machines::Machine};
/// assert_eq!(take_first().fold_wrapped(forever(7u32, |n| (n, n + 1), "from n alone")), Some(7));
/// ```
/// Its state is the summary [`First`], which a later item does
/// not change; only an item can make it, so it has no answer for no items and `fold` is not
/// offered.
///
/// Why a machine and not a summary, as `Last` is: a state's step cannot say "nothing after
/// this can change me", and a fold of a summary reads to the end, its yields claiming what
/// the input claimed about ending (`machines::Folds`). `TakeFirst` says both: it stops, and
/// what it yields ends.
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
/// * Signed integers wrap: an overflow report would depend on the order (127 + 1 - 1 in
///   `i8`), so they have none.
/// * `Wrapping` integers wrap, as their type says: addition modulo 2ⁿ.
#[diagnostic::on_unimplemented(
    message = "`{Self}` has no total that is the same in every order",
    label = "`fold::Sum` adds with `Plus`",
    note = "`Plus` is implemented for unsigned integers (saturating), `Result<_, Overflow>` (checked), signed and `Wrapping` integers (wrapping), and `Duration`",
    note = "a float total depends on the order of the items, so floats are not included"
)]
pub trait Plus: Sized {
    /// The total of nothing.
    fn zero() -> Self;
    /// Add `other` in place.
    fn plus(&mut self, other: Self);
}
/// The total did not fit.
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
/// * Unsigned integers stop at their maximum. A zero anywhere makes the product zero, and
///   otherwise every factor is at least one, so a product past the maximum stays there:
///   the answer is zero or the smaller of the exact product and the maximum, in any order.
/// * `Result<unsigned, Overflow>` is exact, or `Err(Overflow)`. A zero makes the product
///   zero even after an overflow, since the exact product is then zero and fits; otherwise
///   a too-large product stays too large. So the order cannot matter.
/// * Signed integers wrap: multiplication modulo 2ⁿ. An overflow report would depend on the
///   order, since the range is lopsided: in `i8`, 2 × 64 overflows, while -1 × 2 × 64 is
///   -128, which fits. So they have none.
/// * `Wrapping` integers wrap, as their type says.
pub trait Times: Sized {
    /// The product of nothing.
    fn one() -> Self;
    /// Multiply by `other` in place.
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
