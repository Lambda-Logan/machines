//! # `machines` — states, and machines that step them
//!
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{fold::{count, max, Max}, machines::Pair};
//! // A machine is behaviour; `fold_wrapped` reads a stream through it. `Pair` runs two in one pass.
//! assert_eq!(Pair(count(), max()).fold_wrapped(vec![3u32, 9, 4]), Some((3, Max(9))));
//! ```
//!
//! A state takes items one at a time ([`MutatedBy`]). Its `Contract` is the weakest
//! contract under which the answer does not depend on how the input arrived. A state with a
//! unit ([`HasUnit`]) that takes its own kind is a [`Monoid`].
//!
//! A [`Machine`] is behaviour only. It holds no state, so it is shared through `&self`, and
//! its state lives beside it. It is a Mealy machine that can stop: a Mealy machine takes one
//! item, changes its state, and gives one output.
//! * `first_step`: the first item makes the state, and may give something. No state exists
//!   before the first item. A driver that must hold one holds an `Option`, which is `None`
//!   until the first item arrives. `iter::Through` does this, and [`Machine::fold_wrapped`]
//!   answers `None` for no items. Nothing on a machine makes a state from nothing, because
//!   a semigroup has no unit to make one from;
//! * `next_step`: each later item changes the state, and may give something;
//! * `end`: the state becomes the final value.
//!
//! A machine declares two contracts. `InputContract` is what it requires of its input.
//! `YieldContract` is a [`ContractMorphism`]: what its yields provide, given what its input
//! provides. The table on [`ContractMorphism`] chooses that type for your own machine. The
//! final value is not an item. It takes no part in composing a machine, and no part in the
//! contract.
//!
//! A machine stops (`Break`) only to declare it is done, never to report a failure. A machine
//! that can fail reports the failure in its final value, as a `Result`. No machine in this
//! crate panics on its own. When a closure it calls panics, the state is left as it was when
//! the panic began.
//!
//! In Haskell: a machine is a Mealy machine that may halt (`Data.Machine.Mealy`), `then` is
//! `>>>`, [`Map`] is `arr`, [`Pair`] is `&&&` and [`EachSide`] is `+++`.
//!
//! Machines form a category: [`Compose::then`] composes and [`Echo`] is the identity on
//! yields (tested on one input: `then_is_associative`, `echo_is_the_identity_of_then`;
//! not proved).
//!
//! ## The arrow vocabulary
//! The ways to build a machine from machines live here once. Each serves a pulled stream
//! (`items.through(m)`) and a pushed one (`m.start_at(s)` as a sink) alike:
//!
//! | arrow | machine | what it is |
//! |---|---|---|
//! | `arr f` | [`Map`]`(f)` | a closure is a machine with no state that never stops |
//! | `id` | [`Echo`] | gives what it takes |
//! | `>>>` | [`Then`] (`a.then(b)`) | `a`'s yields are `b`'s items |
//! | `&&&` | [`Pair`] | both read every item; each step gives [`These`] |
//! | `\|\|\|` | [`EachSide`] | a `Left` item to one, a `Right` item to the other |
//!
//! The examples that follow show each one on a shape the ported crates met. The first counts
//! the digits in a text, as `semver` and `humantime` do when they tokenise: a closure
//! classifies each byte, then a machine counts.
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{execution::*, iter::declare, machines::{Map, Mealy}};
//! let text = || declare::<Plain, _>(*b"v1.20", "a byte-string literal: each byte once, in its written order, and it ends");
//! let digits = Map(|b: u8| u32::from(b.is_ascii_digit()))
//!     .then(Mealy(0u32, |n: &mut u32, d: u32| { *n += d; *n }));
//! let seen: Vec<u32> = text().through(digits).collect();
//! assert_eq!(seen, vec![0, 1, 1, 2, 3]);
//! ```
//! The next example takes the mean in one pass, as `average`'s estimators combine: two folds
//! side by side, and one division at the end.
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{execution::*, fold::{count, sum, Sum}, iter::declare, machines::Pair};
//! let readings = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([3u32, 1, 5], "a literal array: each item once, and it ends; `AnyOrder` is weaker than its written order");
//! let mean = Pair(count(), sum()).map_footnote(|(n, Sum(total))| total / n as u32);
//! assert_eq!(mean.fold_wrapped(readings), Some(3));
//! ```
//! The last example counts the deleted lines apart from the inserted ones, as `similar`
//! reports them. `merge` joins the two streams, then each side goes to its own machine.
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{execution::*, fold::count, iter::declare, machines::EachSide};
//! let deleted = declare::<Plain, _>(["a", "b"], "a literal array: each item once, in its written order, and it ends");
//! let inserted = declare::<Plain, _>(["c"], "a literal array: each item once, in its written order, and it ends");
//! let counts = EachSide(count(), count()).fold_wrapped(deleted.merge(inserted));
//! assert_eq!(counts, Some((Some(2), Some(1))));
//! ```
//!
//! The pure arrows that were `base::Piece` and its combinators are these machines, or
//! plain closures inside a [`Map`]:
//!
//! | was | is |
//! |---|---|
//! | `Embed(f)`, `Id` | `Map(f)`, [`Echo`]; or `f` itself where a function is taken |
//! | `f.link(g)` | `f.then(g)`; for two closures, `Map(\|x\| g(f(x)))` |
//! | `f.duplicate_to(g)` | `Pair(f, g)` |
//! | `alongside(f, g)`, `OnFirst`, `OnSecond`, `Swap`, `KeepLeft`, `KeepRight` | `Map(\|(a, c)\| (f(a), g(c)))` and its kin |
//! | `consume_result(f, g)`, `MapOk`, `MapErr`, `InjectOk`, `InjectErr` | `Map` over `Result`'s own methods (`map`, `map_err`, `unwrap_or_else`) |
//! | `link_ok`, `link_err` | per item, `Map(\|r\| r.and_then(g))`; across items, [`Compose::until_err`] (stop at the first error) or [`Compose::errors_into`] (keep them all) |

use crate::base::{Comonoid, Finite, Wysiwyg};
use crate::collections::Seq;
use crate::execution::lattice::{No, Yes};
use crate::execution::*;
use crate::iter::{drain, IntoIterator, Iterator};
use crate::sealing::Sealed;
use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;
use core::convert::Infallible;
#[cfg(feature = "std")]
use core::hash::Hash;
use core::marker::PhantomData as P;
use core::ops::ControlFlow::{self, Break, Continue};

/// A state that takes items one at a time: a step `S × T → S` that may refuse an item.
///
/// This is the trait a state implements. One that refuses nothing sets `type Error =
/// Infallible`, and gains [`InfalliblyMutatedBy::eat`].
///
/// `Contract` is the weakest contract it accepts:
/// * it requires `ConsistentOrder` unless its steps commute;
/// * it requires `RepeatsMatter` unless taking the same item twice in a row changes nothing.
///
/// A refusal means the state did not take the item. The state then holds the fold of the
/// items before it. Some states may take part of a refused item, as std's `write_all` does.
/// Such a state records that in its own documentation, and is not offered that item again.
///
/// A refusal that depends on the state, such as a budget running out, can depend on the order
/// of what came before it. So a fold into a state the caller keeps requires an order
/// ([`crate::iter::Iterator::try_fold`]).
///
/// # Laws
/// A refusal that depends on the state can depend on the order of the items before it[^p7].
/// Where the refusal depends on the item alone, what the kept state holds after it can still
/// depend on the order[^p8].
///
/// Both directions hold. A state's fold cannot tell apart the arrivals a contract calls the
/// same, exactly when its step keeps that contract's equations[^p1]. The product of the
/// idempotence clause and the consistency clause says which monoid the arrivals form:
///
/// | | `ConsistentOrder` | `AnyOrder` |
/// |---|---|---|
/// | `RepeatsMatter` | the list contract[^p2] | a bag[^p3] |
/// | `Idempotent` | words with each block of equal items cut to one ([`Stutters`])[^p4] | a set[^p5] |
///
/// A state may claim a contract exactly when its step keeps that monoid's laws. The fourth
/// corner is not a band: 1 2 1 2 is not 1 2[^p6]. Only one item again, right after itself,
/// is absorbed.
///
/// [^p1]: Proved in `agda/`: `Square.Laws.exact`, from `Square.Laws.sound` and
/// `Square.Laws.complete`.
/// [^p2]: Proved in `agda/`: `Square.list-corner`.
/// [^p3]: Proved in `agda/`: `Square.bag-corner`, which proves that the classes commute.
/// That they are exactly the bags is argued.
/// [^p4]: Proved in `agda/` over lists of naturals: `Square.stutter-exact`. For other items,
/// it is argued.
/// [^p5]: Proved in `agda/`: `Square.set-exact`.
/// [^p6]: Proved in `agda/`: `Square.not-a-band`.
/// [^p7]: Proved in `agda/`: `Kleisli.ceiling-sees-order`.
/// [^p8]: Proved in `agda/`: `Kleisli.kept-sees-order`.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a state that eats `{Input}`",
    label = "a fold starts from a state, which eats each item",
    note = "a total: `items.fold(fold::Sum(0))`; a summary per key: `fold::FoldFrom::<BTreeMap<K, fold::Sum<u32>>>::unit()`",
    note = "a step with memory that is not a state: `.through(machines::Mealy(start, |state, item| ..))`",
    note = "items that are `Result`s: `let mut ok = xs.until_err();` fold `&mut ok`, then `ok.end()?`; `try_fold` is for a state whose step rejects",
    note = "a state of your own: implement `MutatedBy<{Input}>` (its `Contract` is a claim the compiler cannot check; see the `hazards` docs)"
)]
pub trait MutatedBy<Input> {
    /// What the state requires of its input.
    type Contract: Clauses;
    /// Why an item was refused: `Infallible` for a state that refuses nothing.
    type Error;
    /// Takes one item, or refuses it.
    fn try_eat(&mut self, t: Input) -> Result<(), Self::Error>;
}

/// A state that refuses nothing: one whose `Error` has no values. One blanket impl gives it
/// for every such [`MutatedBy`], and nobody implements it by hand.
///
/// The other direction does not work. Put `MutatedBy` at the base, and give the fallible
/// trait by a blanket impl. Coherence then rejects that blanket (E0119) for any adapter
/// generic in its item: "downstream crates may implement" the base for it.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a state that eats `{Input}` and never refuses",
    label = "a fold starts from a state, which eats each item",
    note = "a total: `items.fold(fold::Sum(0))`; a summary per key: `fold::FoldFrom::<BTreeMap<K, fold::Sum<u32>>>::unit()`",
    note = "a step with memory that is not a state: `.through(machines::Mealy(start, |state, item| ..))`",
    note = "items that are `Result`s: `let mut ok = xs.until_err();` fold `&mut ok`, then `ok.end()?`; `try_fold` is for a state whose step rejects",
    note = "a state that may refuse is folded with `try_fold`; a state of your own implements `MutatedBy<{Input}>`"
)]
pub trait InfalliblyMutatedBy<Input>: MutatedBy<Input, Error = Infallible> {
    /// Takes one item.
    fn eat(&mut self, t: Input);
}
impl<T, S: MutatedBy<T, Error = Infallible> + ?Sized> InfalliblyMutatedBy<T> for S {
    #[inline]
    fn eat(&mut self, t: T) {
        match self.try_eat(t) {
            Ok(()) => {}
            Err(never) => match never {},
        }
    }
}

/// A borrowed state is a state: it takes what the state it borrows takes. A fold into
/// `&mut held` goes on from a state the caller keeps.
impl<T, S: MutatedBy<T> + ?Sized> MutatedBy<T> for &mut S {
    type Contract = S::Contract;
    type Error = S::Error;
    #[inline]
    fn try_eat(&mut self, t: T) -> Result<(), S::Error> {
        (**self).try_eat(t)
    }
}

/// The value that a step leaves unchanged: `unit().eat(x)` is `x` for a state that takes
/// its own kind.
#[diagnostic::on_unimplemented(
    message = "`{Self}` has no unit: no value of it stands for no items",
    label = "a unit is needed here (`fold::<S>()`, `scan::<S>()`, `FoldFrom::unit()`, `collect`, a map's summary)",
    note = "`Max`, `Min`, `First` and `Last` have no unit: give a seed (`xs.fold_from(Max(v))`, `xs.scan_from(Max(v))`), ask the stream (`xs.max()`), or gain one as an `Option` (`Option<Max<_>>`: `None` is no items)"
)]
pub trait HasUnit {
    /// The unit.
    fn unit() -> Self;
}

/// A state an item can start: what a map of summaries keeps per key, made by the key's first
/// item. A state with a unit starts as the unit after it takes that item. A summary with no
/// unit (`First`, `Last`, `Max`, `Min`) is made from the item itself, so
/// `BTreeMap<K, First<T>>` carries no `Option`.
///
/// # Laws
/// `starts_from(t)` is the state that taking `t` leaves, had there been a state before it.
/// For a state with a unit, that state is `unit().eat(t)`. A refusal makes nothing.
pub trait StartsFrom<T>: MutatedBy<T> + Sized {
    /// The state of one item, or its refusal.
    fn starts_from(t: T) -> Result<Self, Self::Error>;
}
impl<T, S: HasUnit + MutatedBy<T>> StartsFrom<T> for S {
    fn starts_from(t: T) -> Result<Self, S::Error> {
        let mut s = S::unit();
        s.try_eat(t)?;
        Ok(s)
    }
}

/// A state with a unit that takes its own kind: two partial answers merge into one.
///
/// # Laws
/// No trait in this crate declares more than this one. `Sum` and `Product` together are a
/// commutative semiring on each number type of [`crate::fold::Plus`] and
/// [`crate::fold::Times`] (tested: `plus_and_times_are_a_commutative_semiring`). `Min`
/// with `Sum` is the tropical semiring, which gives shortest paths, where the addition does
/// not wrap. That holds on the unsigned integers, which stop at their maximum (argued). Signed
/// integers wrap, and there distributivity fails: in `i8`, `127 + min(0, 1)` is 127, and
/// `min(127 + 0, 127 + 1)` is -128. A trait for a semiring waits for a combinator that
/// requires distributivity.
pub trait Monoid: HasUnit + InfalliblyMutatedBy<Self> + Sized {}
impl<S: HasUnit + InfalliblyMutatedBy<Self>> Monoid for S {}

/// A monoid where every value has an opposite: `x` after it takes `x.opposite()` is the
/// unit.
pub trait HasOpposite: Monoid {
    /// The value that cancels this one.
    fn opposite(self) -> Self;
}

impl HasUnit for () {
    fn unit() {}
}
/// `()` takes `()`s, as std's `()` does when it is collected or extended. It requires
/// nothing of its input.
impl MutatedBy<()> for () {
    type Contract = Any;
    type Error = Infallible;
    fn try_eat(&mut self, (): ()) -> Result<(), Infallible> {
        Ok(())
    }
}
/// A summary without a unit gains one as an `Option`: `None` is the summary of nothing. The
/// crate says "no item yet" this way throughout. A machine has no state before its first
/// item, and [`Machine::fold_wrapped`] answers `None` for no items.
///
/// # Laws
/// With the `MutatedBy` impl for `Option<S>`, this is the free unit on a state that merges
/// (Haskell's `Semigroup a => Monoid (Maybe a)`). Whatever maps `S` into a monoid, and keeps
/// the merge, maps `Option<S>` into that monoid in one way, and sends `None` to the
/// unit[^p1].
///
/// [^p1]: Proved in `agda/`: `Unit.FreeUnit.Universal.lift-hom`,
/// `Unit.FreeUnit.Universal.lift-unique`.
impl<S> HasUnit for Option<S> {
    fn unit() -> Self {
        None
    }
}
/// `Option<S>` merges as `S` does, and `None` changes nothing.
impl<S: MutatedBy<S>> MutatedBy<Option<S>> for Option<S> {
    type Contract = S::Contract;
    type Error = S::Error;
    fn try_eat(&mut self, t: Self) -> Result<(), S::Error> {
        match (self.as_mut(), t) {
            (Some(s), Some(t)) => s.try_eat(t),
            (None, t) => {
                *self = t;
                Ok(())
            }
            (Some(_), None) => Ok(()),
        }
    }
}
impl<A: HasUnit, B: HasUnit> HasUnit for (A, B) {
    fn unit() -> Self {
        (A::unit(), B::unit())
    }
}
/// Two states fed one stream: each one takes its own copy of every item.
impl<T: Comonoid + Wysiwyg, A: InfalliblyMutatedBy<T>, B: InfalliblyMutatedBy<T>> MutatedBy<T>
    for (A, B)
where
    A::Contract: Stricter<B::Contract>,
    <A::Contract as Stricter<B::Contract>>::Out: Clauses,
{
    type Contract = <A::Contract as Stricter<B::Contract>>::Out;
    type Error = Infallible;
    fn try_eat(&mut self, t: T) -> Result<(), Infallible> {
        let (t1, t2) = t.dup();
        self.0.eat(t1);
        self.1.eat(t2);
        Ok(())
    }
}

/// How a machine changes a contract: what its yields provide, as a function of what its
/// input provides.
///
/// `Requires<N>` is what the input must give so that the yields give `N`. `Provides<G>` is
/// what the yields give when the input gives `G`. [`Then`] uses `Requires` to turn the next
/// machine's requirement into a requirement on this machine's input.
///
/// Every `impl Machine` names one of these as its `type YieldContract`. The choice describes
/// the machine's **yields**, not the control flow of its step. Read the rows in order and
/// take the first that fits:
///
/// | If your machine | Write | As in |
/// |---|---|---|
/// | yields one value for each item, and changes neither the keys nor the ending | [`Keeps`] | `Echo`, `Filter`, `Mealy`, `Enumerate` |
/// | maps each item to a new value | [`Rekeys`] | `Map`, `Each` |
/// | maps the value of a keyed item and keeps its key | [`KeepsKeys`] | `Values` |
/// | gives its answer as the final value | [`Folds`] | `Endo` |
/// | can stop before the input ends | [`Stops`] | `DfaMachine`, `Pulled` |
/// | bounds the input to a known count | [`Takes`] | `Take` |
/// | wraps another machine and changes nothing | `M::YieldContract` | `Box<M>`, `OrNone` |
///
/// For a machine that does two of these, compose them with [`After`]. A machine that folds
/// and can stop writes `After<Folds, Stops>`, which is what `Find` and `Server` write.
///
/// A machine that drops items is not in this table. `Filter` yields `Option<T>` once for
/// each item and drops nothing, so it writes [`Keeps`]; `iter::Iterator::only_some` drops
/// the `None`s, and [`Filters`] describes that relation. The remaining types serve the
/// combinators ([`Both`], [`Longer`], [`EndsAs`], [`InKey`]) and the finiteness relations
/// ([`EndsBy`], [`Unordered`]).
///
/// The compiler cannot check the choice. A machine that claims more than its step keeps
/// gives a wrong answer. A search for `type YieldContract` finds every place a choice is
/// made.
///
/// # Laws
/// `Requires` and `Provides` relate contracts ordered by [`Satisfies`]. Every pair must be
/// sound: an input that meets `Requires<N>` gives yields that meet `N`. Where `Requires` is
/// exact (the weakest sound one), the pair is a Galois connection: `Requires<N> ≤ G` exactly
/// when `N ≤ Provides<G>`. That is the law [`crate::base::RoundTripApprox`] states for values
/// (`lower(a) ≤ b` ⟺ `a ≤ upper(b)`), at the level of contracts.
///
/// The trait allows a stronger `Requires`, which is sound but not minimal, and then the pair
/// is not adjoint. [`Unordered`] is one: it refuses at `Per<AnyOrder, AnyOrder>`, where the
/// exact requirement accepts more (`Couplings.unordered-not-adjoint-at-PA`).
pub trait ContractMorphism {
    /// An input contract under which the yields provide `N`: what `then` requires of the
    /// input, so that the next machine gets what it requires. `then` trusts this type, so it
    /// must be sound. An input that meets `Requires<N>` gives yields that meet `N`. Where no
    /// input can, a clause is [`Refused`].
    ///
    /// # Laws
    /// The best `Requires<N>` is the weakest one: `Requires<N> ≤ G` exactly when
    /// `N ≤ Provides<G>`. A stronger one is sound, and it refuses more streams.
    type Requires<N: Clauses>: Clauses;
    /// What the yields provide when the input provides `G`.
    type Provides<G: Clauses>: Clauses;
}
/// Keeps every clause of the input's contract.
pub struct Keeps;
impl ContractMorphism for Keeps {
    type Requires<N: Clauses> = N;
    type Provides<G: Clauses> = G;
}
/// May change keys, so it keeps what is still true without the old keys.
///
/// # Laws
/// A rekey drops the old keys. So it can demote a clause the contract stated per key to the
/// clause that holds across keys, and the proof gives one case[^p1]. That it demotes each
/// such clause is argued. That `Requires` and `Provides` here are an adjoint pair is argued,
/// not proved.
///
/// [^p1]: Proved in `agda/`: `Keyed.rekey-demotes`.
pub struct Rekeys;
impl ContractMorphism for Rekeys {
    type Requires<N: Clauses> = Unrekeyed<N>;
    type Provides<G: Clauses> = Rekeyed<G>;
}
/// Keeps the keys of pairs and may change their values (`execution::Revalued`).
///
/// # Laws
/// A change of values that keeps the keys keeps agreement within each key[^p1]. That
/// `Requires` and `Provides` here are an adjoint pair is argued, not proved.
///
/// [^p1]: Proved in `agda/`: `Keyed.map-values-keeps`.
pub struct KeepsKeys;
impl ContractMorphism for KeepsKeys {
    type Requires<N: Clauses> = Unrevalued<N>;
    type Provides<G: Clauses> = Revalued<G>;
}
/// Changes only the finiteness clause, by a relation on its atoms
/// (`execution::lattice::Rel`).
///
/// # Laws
/// `Provides` is the relation's image, and `Requires` is its universal preimage. Both come
/// from the one relation, so `Requires<N> ≤ G` exactly when `N ≤ Provides<G>`. The other
/// clauses pass through unchanged. `Lattice.galois` proves the law in the finiteness clause,
/// for every relation. The test `image_and_preimage_are_adjoint` checks it for the crate's
/// relations.
pub struct EndsBy<R>(P<R>);
impl<R: lattice::Relation> ContractMorphism for EndsBy<R> {
    type Requires<N: Clauses> = WithEnd<N, lattice::Preimage<R, N::Finiteness>>;
    type Provides<G: Clauses> = WithEnd<G, lattice::Image<R, G::Finiteness>>;
}
/// The yields of `take(n)`. They end if the input ends or never ends, and they may stall if
/// the input may stall ([`lattice::Taking`]).
pub type Takes = EndsBy<lattice::Taking>;
/// The yields of a machine that drops items (`filter`). An input that never ends may stall
/// while the machine looks for the next item it keeps. An input that does not end gives
/// yields that do not end ([`lattice::Filtering`]).
pub type Filters = EndsBy<lattice::Filtering>;
/// The yields of a machine that may stop (`Break`). Write this one when your step can
/// `Break`.
///
/// Over a stream that never ends, the yields end at the stop, or go on where the stop never
/// comes. Over a stream that may stall, the stop may come first ([`lattice::Stopping`]).
pub type Stops = EndsBy<lattice::Stopping>;
/// Forgets the order across items, so what follows it may not require an order:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, fold::last, iter::declare, machines::*};
/// let src = declare::<Plain, _>([(Side::Left, 1u8)], "a literal");
/// // The sides' yields arrive in no order the contract fixes, so the last is not an answer.
/// Then(EachSide(Echo, Echo), last::<Option<(Side, u8)>>()).fold_wrapped(src);
/// ```
pub struct Unordered;
impl ContractMorphism for Unordered {
    type Requires<N: Clauses> = Execution<
        N::Idempotence,
        <N::Consistency as AfterRekey>::Unordered,
        N::Finiteness,
        N::ExitPolicy,
    >;
    type Provides<G: Clauses> = Execution<G::Idempotence, AnyOrder, G::Finiteness, G::ExitPolicy>;
}
/// A machine whose answer is its final value. Its yields must be read to the end, so what
/// follows it may not stop early (`execution::Exits`). The compiler rejects a fold cut
/// short:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, fold::{count, sum}, iter::declare};
/// let src = declare::<Plain, _>([3u32, 1, 4], "a literal array");
/// count().fold_wrapped(src.through(sum()).take(1));
/// ```
/// A scan may be cut short, since every prefix is an answer ([`crate::scan::Prefixes`]):
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, fold::{count, sum}, iter::declare, scan::Running};
/// let src = declare::<Plain, _>([3u32, 1, 4], "a literal array");
/// assert_eq!(count().fold_wrapped(src.through(Running(sum())).take(1)), Some(1));
/// ```
pub struct Folds;
impl ContractMorphism for Folds {
    type Requires<N: Clauses> =
        Execution<N::Idempotence, N::Consistency, N::Finiteness, lattice::Unfolded<N::ExitPolicy>>;
    type Provides<G: Clauses> =
        Execution<G::Idempotence, G::Consistency, G::Finiteness, lattice::Folded<G::ExitPolicy>>;
}
/// `A`'s clauses, with `B`'s ending: for a machine whose yields are `A`'s, and end when
/// another machine's yields end (`scan::Running(m)` ends as `m`'s yields end).
///
/// # Laws
/// Every clause is computed on its own, and [`crate::execution::Ending`] reads only the
/// finiteness. So where `A` and `B` are adjoint pairs, this one is an adjoint pair too. That
/// is argued, not proved.
pub struct EndsAs<A, B>(P<(A, B)>);
impl<A: ContractMorphism, B: ContractMorphism> ContractMorphism for EndsAs<A, B> {
    type Requires<N: Clauses> = WithEnd<A::Requires<N>, <B::Requires<N> as Clauses>::Finiteness>;
    type Provides<G: Clauses> = WithEnd<A::Provides<G>, <B::Provides<G> as Clauses>::Finiteness>;
}
/// `M`'s clauses, with the input's ending. It is for a machine that never stops, though a
/// part of it may stop. In [`ErrorsInto`], a part that has stopped gives `None`, and the
/// stream goes on.
pub type KeepsEnding<M> = EndsAs<M, Keeps>;
/// Two morphisms read side by side: the meet taken inside a morphism, which two machines on
/// one input require ([`Pair`], [`EachSide`]). What both sets of yields give together is the
/// meet of the two in every clause ([`lattice::GivenMeet`]). What an input must give for both
/// to meet a requirement is the meet of the two pullbacks ([`lattice::NeedMeet`]).
///
/// # Laws
/// Where `A` and `B` are adjoint pairs, so is this one, on orders that declare nothing per
/// key. The chain of equivalences is `G ⊨ NeedMeet<RA N, RB N>` ⟺ `G ⊨ RA N` and
/// `G ⊨ RB N` ⟺ `PA G ⊨ N` and `PB G ⊨ N` ⟺ `GivenMeet<PA G, PB G> ⊨ N`. Each step is a meet's universal property, clause by clause
/// (tested: `both_is_the_meet_of_two_morphisms`).
pub struct Both<A, B>(P<(A, B)>);
impl<A: ContractMorphism, B: ContractMorphism> ContractMorphism for Both<A, B> {
    type Requires<N: Clauses> = lattice::NeedMeet<A::Requires<N>, B::Requires<N>>;
    type Provides<G: Clauses> = lattice::GivenMeet<A::Provides<G>, B::Provides<G>>;
}
/// The finiteness of two machines' yields read side by side, each until it stops, as
/// [`Pair`] reads them. The pair yields while either part yields. So the yields end when both
/// parts have ended, and they stall when either part stalls. They never end when one part
/// never ends, and the other part ends or never ends ([`lattice::Merged`]). That holds for
/// each behaviour of the input. The other clauses are the input's; compose this type with
/// [`Both`] through [`EndsAs`].
///
/// # Laws
/// `Provides` is computed per atom of the input, so it preserves unions. `Requires` is its
/// universal preimage, made from the same per-atom images, so the two are adjoint. A part's
/// ending is read from its morphism on a probe that differs from the input only in its
/// ending. So this type is exact where a part's ending depends only on its input's ending,
/// which holds for every machine of the crate. These claims are argued, not proved.
pub struct Longer<A, B>(P<(A, B)>);
/// How two parts end, side by side, over an input `G`.
type SideBySide<A, B, G> = lattice::Merged<
    <<A as ContractMorphism>::Provides<G> as Clauses>::Finiteness,
    <<B as ContractMorphism>::Provides<G> as Clauses>::Finiteness,
>;
/// `G` with only the behaviour `Halts`, `Stalls` or `Endless`.
type Only<G, H, S, E> = WithEnd<G, lattice::Set<H, S, E>>;
type AtHalts<A, B, G> = SideBySide<A, B, Only<G, Yes, No, No>>;
type AtStalls<A, B, G> = SideBySide<A, B, Only<G, No, Yes, No>>;
type AtEndless<A, B, G> = SideBySide<A, B, Only<G, No, No, Yes>>;
impl<A: ContractMorphism, B: ContractMorphism> ContractMorphism for Longer<A, B> {
    type Requires<N: Clauses> = WithEnd<
        N,
        lattice::Set<
            lattice::Subset<AtHalts<A, B, Plain>, N::Finiteness>,
            lattice::Subset<AtStalls<A, B, Plain>, N::Finiteness>,
            lattice::Subset<AtEndless<A, B, Plain>, N::Finiteness>,
        >,
    >;
    type Provides<G: Clauses> = WithEnd<
        G,
        lattice::Union<
            lattice::Gate<<G::Finiteness as Ending>::Halts, AtHalts<A, B, G>>,
            lattice::Union<
                lattice::Gate<<G::Finiteness as Ending>::Stalls, AtStalls<A, B, G>>,
                lattice::Gate<<G::Finiteness as Ending>::Endless, AtEndless<A, B, G>>,
            >,
        >,
    >;
}
/// One morphism, then another.
pub struct After<A, B>(P<(A, B)>);
impl<A: ContractMorphism, B: ContractMorphism> ContractMorphism for After<A, B> {
    type Requires<N: Clauses> = A::Requires<B::Requires<N>>;
    type Provides<G: Clauses> = B::Provides<A::Provides<G>>;
}
/// A morphism applied inside each key, for a machine that requires `C` of each key's items.
/// Within a key it provides what the morphism provides, including the exit policy, so the
/// yields of a fold per key are read whole. Across keys it provides nothing, so what follows
/// it may not require an order:
// ste-exception(9): every `// error:` comment in this file quotes an
// `#[diagnostic::on_unimplemented]` message of `crate::execution` word for word, so a reader
// can match the doctest against the compiler's output. A rewrite of "needs" to "requires"
// there makes the quotation false.
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{fold::sum, machines::each_key};
/// let pairs = vec![('a', 1u32), ('a', 2), ('b', 3)];
/// // error: only the whole of this stream is an answer, and this consumer reads part of it
/// let _ = pairs.into_iter().through(each_key::<char, _>(sum::<u32>())).any(|y| y.is_some());
/// ```
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{fold::{sum, Sum}, machines::each_key};
/// let pairs = vec![('a', 1u32), ('a', 2), ('b', 3)];
/// let totals = each_key::<char, _>(sum::<u32>()).fold_wrapped(pairs).unwrap();
/// assert_eq!((totals[&'a'], totals[&'b']), (Sum(3), Sum(3)));
/// ```
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, fold::last, iter::declare, machines::*};
/// let src = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>(::std::vec![('a', 1u32), ('b', 2)], "a literal vec: each item once, and it ends; `AnyOrder` is weaker than its written order");
/// Then(each_key::<char, _>(Echo), last::<Option<(char, u32)>>()).fold_wrapped(src);
/// ```
pub struct InKey<S, C>(P<(S, C)>);
impl<S: ContractMorphism, C: Clauses> ContractMorphism for InKey<S, C> {
    /// Across keys nothing is kept, so what follows may not require an order.
    type Requires<N: Clauses> = Execution<
        <S::Requires<N> as Clauses>::Idempotence,
        <N::Consistency as AfterRekey>::Unordered,
        N::Finiteness,
        <S::Requires<N> as Clauses>::ExitPolicy,
    >;
    type Provides<G: Clauses> = Execution<
        <S::Provides<WithinKey<G, C>> as Clauses>::Idempotence,
        Per<AnyOrder, <S::Provides<WithinKey<G, C>> as Clauses>::Consistency>,
        G::Finiteness,
        <S::Provides<WithinKey<G, C>> as Clauses>::ExitPolicy,
    >;
}

/// A machine's answer for a stream of no items: the final value of nothing.
///
/// No machine has a state before its first item, and no machine requires one.
/// [`Machine::fold_wrapped`] answers `None` for no items, the unit every answer gains as an
/// `Option`. Some machines have an answer of their own for no items: a total's zero, an
/// empty `Vec`, a seeded machine's seed. Such a machine gives that answer here, and
/// [`Machine::fold`] returns it in place of `None`.
///
/// The answer for nothing is an answer, not a state. So a machine whose state only an item
/// can make (`Reduce` of `Max`, `TakeFirst`) has none, and the compiler does not offer it
/// `fold`:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::fold::max;
/// // The largest of no items is not an item.
/// let _ = max::<u32>().fold(vec![3u32, 1]);
/// ```
///
/// # Laws
/// `of_nothing()` is what the machine means by no items. Where the machine can also be
/// stepped from a state `s` that its author hands out, `end(s)` is `of_nothing()`.
#[diagnostic::on_unimplemented(
    message = "`{Self}` has no answer for no items, so it has no `fold`",
    label = "use `fold_wrapped`, which gives `None` for no items",
    note = "the largest, smallest or last of no items is not an item: `max().fold_wrapped(items)` gives an `Option`; `fold` is for machines with an answer for nothing (`sum`, `count`, `FoldFrom`)"
)]
pub trait OfNothing<Footnote> {
    /// Gives the final value for no items.
    fn of_nothing(&self) -> Footnote;
}

/// Behaviour that steps a state. The `machines` module documentation introduces machines.
///
/// # Contract
/// A machine declares these two, and the compiler cannot check either one.
/// * `YieldContract::Provides<G>` is true of what the machine yields whenever its input
///   provides `G`. So a machine whose step can `Break` does not keep `NeverEnds`: compose
///   [`Filters`] or [`Takes`]. A machine that never stops does not claim a part's stop:
///   compose [`KeepsEnding`]. A fold reads this clause to know whether it returns, and a
///   server after the machine reads it to know its input never ended. A search for `type
///   YieldContract` finds every place a machine claims one;
/// * if `InputContract` is weaker than [`Strict`], a later step cannot depend on what the
///   contract leaves open.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a machine that reads `{Input}`",
    label = "a machine steps a state, item by item",
    note = "a closure is a machine as `machines::Map(f)`; on a stream, `.map(f)` is clearer",
    note = "a step with memory: `machines::Mealy(start, |state, item| ..)`; a state that eats items is folded (`items.fold(state)`), or made a machine with `fold::FoldFrom(state)`"
)]
pub trait Machine<Input, Footnote = ()> {
    /// The machine keeps one value of this type between items.
    type State;
    /// Each step gives one value of this type.
    type Yields;
    /// What the machine requires of its input.
    type InputContract: Clauses;
    /// What its yields provide, given what its input provides. The table on
    /// [`ContractMorphism`] chooses this type.
    type YieldContract: ContractMorphism;
    /// Takes the first item: makes the state, and gives `Continue(y)`, or `Break` to want no
    /// more items.
    fn first_step(&self, t: Input) -> (Self::State, ControlFlow<(), Self::Yields>);
    /// Takes a later item.
    fn next_step(&self, state: &mut Self::State, t: Input) -> ControlFlow<(), Self::Yields>;
    /// Ends the machine, after the input ran out or after the machine stopped.
    fn end(&self, state: Self::State) -> Footnote;

    /// Reads an iterator until it ends or until this machine stops. What the steps give is
    /// dropped. The answer is the final value, and `None` for an iterator with no items.
    ///
    /// A fold is this machine, then a reader of its yields to the end: `self.then(r)`, where
    /// `r` requires [`Ends`]. So the input meets two requirements: this machine's, and
    /// `Ends` pulled back through its `YieldContract` (`Requires<Ends>`), as [`Then`] pulls
    /// back the requirement of what follows. A machine that stops declares that in its
    /// yields ([`Takes`], [`Filters`]), and then a stream that never ends may be its
    /// input:
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{fold::take_first, iter::forever};
    /// let naturals = forever(0u32, |n| (n, n.wrapping_add(1)), "the n-th item comes from n alone; `wrapping_add` cannot panic, so it never ends");
    /// assert_eq!(take_first().fold_wrapped(naturals), Some(0));
    /// ```
    /// A server requires a stream that never ends (`NeverEnds`), and stops (`Break`) on a
    /// shutdown item, so its yields may end ([`Filters`]).
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, iter::forever, machines::{After, Folds, Stops}};
    /// use ::machines::mtd::ops::ControlFlow::{self, Break, Continue};
    /// enum Request { Work(u32), Shutdown }
    /// struct Server;
    /// impl Machine<Request, u32> for Server {
    ///     type State = u32;
    ///     type Yields = ();
    ///     type InputContract = Needs<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>;
    ///     /// Its answer is its final value, and it stops on `Shutdown`.
    ///     type YieldContract = After<Folds, Stops>;
    ///     fn first_step(&self, r: Request) -> (u32, ControlFlow<(), ()>) {
    ///         let mut done = 0;
    ///         let flow = self.next_step(&mut done, r);
    ///         (done, flow)
    ///     }
    ///     fn next_step(&self, done: &mut u32, r: Request) -> ControlFlow<(), ()> {
    ///         match r {
    ///             Request::Work(n) => { *done += n; Continue(()) }
    ///             Request::Shutdown => Break(()),
    ///         }
    ///     }
    ///     fn end(&self, done: u32) -> u32 { done }
    /// }
    /// let requests = forever(0u32, |n| (if n == 3 { Request::Shutdown } else { Request::Work(n) }, n.wrapping_add(1)), "the n-th request comes from n alone; `wrapping_add` cannot panic, so it never ends");
    /// assert_eq!(Server.fold_wrapped(requests), Some(0 + 1 + 2));
    /// ```
    /// The server's own requirement rejects a stream that ends:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// # use ::machines::mtd::{execution::*, machines::{After, Folds, Stops}};
    /// # use ::machines::mtd::ops::ControlFlow::{self, Continue};
    /// # struct Server;
    /// # impl Machine<u32, u32> for Server {
    /// #     type State = u32;
    /// #     type Yields = ();
    /// #     type InputContract = Needs<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>;
    /// #     type YieldContract = After<Folds, Stops>;
    /// #     fn first_step(&self, n: u32) -> (u32, ControlFlow<(), ()>) { (n, Continue(())) }
    /// #     fn next_step(&self, s: &mut u32, n: u32) -> ControlFlow<(), ()> { *s += n; Continue(()) }
    /// #     fn end(&self, s: u32) -> u32 { s }
    /// # }
    /// // error: this stream may end, and this consumer needs one that never ends
    /// let _ = Server.fold_wrapped(vec![1u32, 2]);
    /// ```
    /// The reader rejects a machine that never stops over a stream that never ends:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{fold::sum, iter::forever};
    /// // error: this stream may give items for ever, and this consumer reads to the end
    /// let _ = sum::<u32>().fold(forever(1u32, |n| (n, n), "every step gives 1"));
    /// ```
    ///
    /// To go on from a state, or to keep the state a run reached, use a sink. Hand the items
    /// to the sink that [`Machine::start_at`] makes (from a state). Or hand them to the sink
    /// that [`Machine::unstarted`] makes (from no state). Then `open` that sink to take the
    /// machine and its state back. As a
    /// sink, either one requires what this method requires ([`FoldNeeds`]), so `pump_into`
    /// accepts it exactly where a fold reads it.
    ///
    /// # Laws
    /// `Requires` is the left adjoint of `Provides` ([`ContractMorphism`]). So the input
    /// meets `Requires<Ends>` exactly when `items.through(self)` meets `Ends`, where the
    /// morphism is exact. Meeting two requirements is meeting their meet ([`Stricter`]).
    fn fold_wrapped<I: IntoIterator<Item = Input>>(&self, items: I) -> Option<Footnote>
    where
        Self: Sized,
        I::Contract: Satisfies<Self::InputContract>
            + Satisfies<<Self::YieldContract as ContractMorphism>::Requires<Ends>>,
    {
        let mut items = items.into_iter();
        let (mut state, flow) = self.first_step(items.next(Sealed::new())?);
        if flow.is_continue() {
            let _ = drain(&mut items, |t| {
                self.next_step(&mut state, t)?;
                Continue(())
            });
        }
        Some(self.end(state))
    }

    /// Puts this machine and a state for it together, with the state inside. The result is a
    /// [`BlackboxMachine`], and so a [`Sink`](crate::push_based::Sink) that `pump_into`
    /// accepts. It is also a machine of its own, which starts each run at a copy of the
    /// state. The state is often one the caller held, or one a first item made.
    fn start_at(self, state: Self::State) -> StartAt<Self, Input, Footnote>
    where
        Self: Sized,
    {
        StartAt {
            machine: self,
            state,
            of: P,
        }
    }

    /// Puts this machine together with no state at all. Its first item makes its state, as in
    /// `fold_wrapped`, and its final value is `None` for no items. Nothing makes a state from
    /// nothing.
    fn unstarted(self) -> Unstarted<Self, Input, Footnote>
    where
        Self: Sized,
    {
        Unstarted {
            machine: self,
            state: None,
            of: P,
        }
    }

    /// Runs `fold_wrapped`, with the machine's own answer for no items in place of `None`
    /// ([`OfNothing`]). It never starts from the unit of the state's type. A machine with a
    /// seed of its own, such as a header it writes first, does not start from that unit.
    ///
    /// # Laws
    /// A stream is no items, or a first item and the rest. So an answer for nothing adds
    /// nothing else to `fold_wrapped`[^p1]. The two cannot disagree on a stream that has an
    /// item, because `fold` is `fold_wrapped` there.
    ///
    /// [^p1]: Proved in `agda/`: `Unit.Counit.fold-is-run-or-empty`.
    fn fold<I: IntoIterator<Item = Input>>(&self, items: I) -> Footnote
    where
        Self: Sized + OfNothing<Footnote>,
        I::Contract: Satisfies<Self::InputContract>
            + Satisfies<<Self::YieldContract as ContractMorphism>::Requires<Ends>>,
    {
        match self.fold_wrapped(items) {
            Some(footnote) => footnote,
            None => self.of_nothing(),
        }
    }
}

/// How a seed folds: as a state that takes each item. The compiler infers it, and nobody
/// writes it.
pub struct AsState;
/// How a seed folds: as a machine whose final value is `F`. The compiler infers it, and
/// nobody writes it.
pub struct AsMachine<F>(P<fn() -> F>);

/// What a stream folds into from a seed ([`crate::iter::Iterator::fold_from`]).
///
/// A seed is one of two things. It is a state, which takes each item and is itself the
/// answer: `Max(0)`, `Last(0)`, a map of summaries, or `&mut held`. Or it is a machine with
/// an answer for no items ([`OfNothing`]), whose final value is the answer: `count()`, or
/// `Pair(count(), sum())`. `How` ([`AsState`] or [`AsMachine`]) is inferred from the seed's
/// type.
///
/// A fold is the algebra, then a reader of what it yields to the end ([`Ends`]). The input
/// meets the algebra's requirement (`Need`), and `Ends` pulled back through what it yields
/// (`YieldContract::Requires<Ends>`). A state never stops, so its yields end as its input
/// ends ([`Folds`]). A machine that stops (`take_first()`, a server) reads a stream that
/// never ends.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a seed `fold_from` can fold `{T}` into",
    label = "a seed is a state that eats each item, or a machine with an answer for no items",
    note = "a state: `xs.fold_from(Max(0))`, `xs.fold_from(&mut held)`; one of your own implements `MutatedBy<{T}>`",
    note = "a machine with no answer for no items (`take_first()`, `max()`, `reduce()`): `m.or_none()` answers `None` for no items, `xs.fold_from(take_first().or_none())`",
    note = "a step with memory, an output per item: `xs.through(machines::Mealy(start, |state, item| ..))`"
)]
pub trait Algebra<T, How> {
    /// What the algebra requires of its input.
    type Need: Clauses;
    /// What it yields, given what its input provides.
    type YieldContract: ContractMorphism;
    /// The answer.
    type Answer;
    /// Reads `items` to their end, or until the algebra stops. This is what `fold_from`
    /// runs, and it has the same two bounds. So a call by its full path cannot fold a
    /// stream that does not meet the algebra's requirement:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{collections::HashSet, machines::{Algebra, AsState}};
    /// let set = HashSet::from([1u32, 2, 3]);
    /// // error: this stream has no order that is the same on every run, and this consumer needs one
    /// let _ = <Vec<u32> as Algebra<u32, AsState>>::fold_all(Vec::new(), set.into_iter());
    /// ```
    fn fold_all<I: Iterator<Item = T>>(self, items: I) -> Self::Answer
    where
        I::Contract: Satisfies<Self::Need>
            + Satisfies<<Self::YieldContract as ContractMorphism>::Requires<Ends>>;
}
impl<T, S: InfalliblyMutatedBy<T>> Algebra<T, AsState> for S {
    type Need = S::Contract;
    type YieldContract = Folds;
    type Answer = S;
    fn fold_all<I: Iterator<Item = T>>(mut self, mut items: I) -> S
    where
        I::Contract:
            Satisfies<S::Contract> + Satisfies<<Folds as ContractMorphism>::Requires<Ends>>,
    {
        let _ = drain(&mut items, |t| {
            self.eat(t);
            Continue(())
        });
        self
    }
}
impl<T, F, M: Machine<T, F> + OfNothing<F>> Algebra<T, AsMachine<F>> for M {
    type Need = M::InputContract;
    type YieldContract = M::YieldContract;
    type Answer = F;
    fn fold_all<I: Iterator<Item = T>>(self, items: I) -> F
    where
        I::Contract: Satisfies<M::InputContract>
            + Satisfies<<M::YieldContract as ContractMorphism>::Requires<Ends>>,
    {
        run(&self, items).unwrap_or_else(|| self.of_nothing())
    }
}
/// Reads `items` through `m` until they end or until `m` stops. Gives `None` for no items.
pub(crate) fn run<T, F, M: Machine<T, F>, I: Iterator<Item = T>>(m: &M, mut items: I) -> Option<F> {
    let (mut state, flow) = m.first_step(items.next(Sealed::new())?);
    if flow.is_continue() {
        let _ = drain(&mut items, |t| {
            m.next_step(&mut state, t)?;
            Continue(())
        });
    }
    Some(m.end(state))
}

/// A seed that scans a stream ([`crate::iter::Iterator::scan_from`]).
///
/// A seed is one of two things. It is a state, read after every item: the scan copies it to
/// read it, so it is `Clone` and [`Wysiwyg`]. Or it is a machine, whose final value is read
/// after every item ([`crate::scan::Running`]). `How` is inferred, as it is for
/// [`Algebra`].
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a seed `scan_from` can read after every `{T}`",
    label = "a seed is a state that eats each item (`Clone` and `Wysiwyg`, to be read), or a machine",
    note = "a state: `xs.scan_from(Max(0))`, `xs.scan_from(Sum(0))`; a machine: `xs.scan_from(max())`",
    note = "a step with memory, an output per item: `xs.through(machines::Mealy(start, |state, item| ..))`"
)]
pub trait Scanner<T, How> {
    /// What the seed gives after each item.
    type Answer;
    /// The seed, as a machine.
    type Machine: Machine<T, Self::Answer>;
    /// Gives the seed as a machine.
    fn scanner(self) -> Self::Machine;
}
impl<T, S: InfalliblyMutatedBy<T> + Clone + Wysiwyg> Scanner<T, AsState> for S {
    type Answer = S;
    type Machine = crate::fold::FoldFrom<S>;
    fn scanner(self) -> crate::fold::FoldFrom<S> {
        crate::fold::FoldFrom(self)
    }
}
impl<T, F, M: Machine<T, F>> Scanner<T, AsMachine<F>> for M {
    type Answer = F;
    type Machine = M;
    fn scanner(self) -> M {
        self
    }
}

/// An algebra that requires no seed, for [`crate::iter::Iterator::fold`] and `scan`.
///
/// It is a state with a unit ([`HasUnit`]: `Sum`, `Product`, `Option<Max<_>>`, a map of
/// summaries), folded from that unit ([`crate::fold::FromUnit`]). Or it is a machine that is
/// its own unit, with an answer for no items ([`crate::fold::Count`], `FromUnit`). A machine
/// of your own may implement this trait, as `Count` does.
///
/// # Laws
/// `xs.fold::<S>()` is Haskell's `mconcat` (`foldMap`) by the `Monoid` instance.
#[diagnostic::on_unimplemented(
    message = "`{Self}` has no unit, so `fold::<{Self}>()` and `scan::<{Self}>()` have nothing to start from",
    label = "`fold` and `scan` start from the type's unit; `fold_from` and `scan_from` start from a seed",
    note = "give a seed: `xs.fold_from(Max(v))`, `xs.scan_from(Last(v))`: `Max`, `Min`, `First` and `Last` have no unit (no value of them stands for no items)",
    note = "or ask the stream (`xs.max()`), or gain a unit as an `Option` (`Option<Max<_>>`: `None` is no items)"
)]
pub trait Unital<T> {
    /// The answer.
    type Answer;
    /// The machine that folds from the unit.
    type Machine: Machine<T, Self::Answer> + OfNothing<Self::Answer>;
    /// Gives the machine that folds from the unit.
    fn unital() -> Self::Machine;
}
impl<T, S: HasUnit + InfalliblyMutatedBy<T>> Unital<T> for S {
    type Answer = S;
    type Machine = crate::fold::FromUnit<S>;
    fn unital() -> crate::fold::FromUnit<S> {
        crate::fold::FoldFrom::unit()
    }
}

/// A machine with its state inside: [`Machine`]'s associated types, less `State`.
///
/// This is what an implementor writes when the state is the machine's own business. [`step`]
/// changes that state in place. It names no state type, so it is also what `dyn` holds
/// ([`DynBlackbox`]). `pump_into` is given one as a [`crate::push_based::Sink`], whose
/// by-value face cannot be stepped after it stops.
///
/// A [`Machine`] and a blackbox machine are the same data held differently. A `Machine` is a
/// description. It is used through `&self` any number of times, and its state sits beside it
/// with the type exposed. It has no state until the first item. The exposed state is what
/// lets a caller lend a cache, pair two states, or checkpoint a run. A blackbox machine is one
/// running thing with its state inside. [`Machine::start_at`] makes one from a machine and a
/// state for it, and [`Machine::unstarted`] makes one from a machine that has no state yet. A
/// borrowed state that takes items and refuses nothing, `&mut S`, is one already.
///
/// Its step may `Break`, so what it yields over its input is [`Stops`]. Over a stream that
/// never ends, its yields end at the stop, or stall where the stop does not come. That is
/// the yield contract of every blackbox machine, and so of every sink, through which a
/// `Faucet` pulls back [`Ends`] ([`crate::push_based::SinkEnds`]). Its [`Machine`] view,
/// [`Pulled`], declares it. `Contract` holds what is known more exactly. A machine started
/// at a state requires what a fold through it requires ([`FoldNeeds`]). A borrowed state
/// requires its input to end ([`AndEnds`]).
///
/// Its answer is its `Footnote`, whoever ended it: it stopped, or the items ran out. Where
/// the two mean different things, the final value is an enum that separates them. A fallible
/// sink's is a `Result`, and a search's is an `Option`. Either exit can carry either arm,
/// because a parser fails at the end of its input and a search succeeds early.
///
/// # Laws
/// `Contract` is the weakest contract its input may have, as [`Machine::InputContract`] is.
/// After `step` gives `Break`, the caller ends the machine and does not step it again. A
/// sink cannot break the second law; code that holds the machine itself, or a `dyn` one,
/// keeps it.
///
/// [`step`]: BlackboxMachine::step
pub trait BlackboxMachine<Input> {
    /// Each step gives one value of this type. A `Faucet` reads it as its `HeartBeat`.
    type Yields;
    /// Its answer once finished, whether it stopped or the items ran out.
    type Footnote;
    /// What the machine requires of its input.
    type Contract: Clauses;
    /// Takes one item: `Continue(y)`, or `Break` to want no more.
    fn step(&mut self, t: Input) -> ControlFlow<(), Self::Yields>;
    /// Ends the machine, after the items ran out or after it stopped.
    fn end(self) -> Self::Footnote
    where
        Self: Sized;
    /// [`end`](Self::end) for a boxed one, which is how a `dyn` machine is ended. Write
    /// `(*self).end()`.
    fn end_boxed(self: Box<Self>) -> Self::Footnote;
    /// Gives the same machine with nothing to say per item: its `HeartBeat` is `()`. A
    /// `Faucet` that is known only as an [`Iterator`] (`impl Iterator`, or a type parameter)
    /// is a `Faucet` for the `HeartBeat` `()`. `pump_into` accepts this machine.
    fn muted(self) -> Muted<Self>
    where
        Self: Sized,
    {
        Muted(self)
    }
}

/// A blackbox machine whose yields are dropped: [`BlackboxMachine::muted`].
pub struct Muted<B>(B);
impl<B> Muted<B> {
    /// The machine again.
    pub fn into_inner(self) -> B {
        self.0
    }
}
impl<T, B: BlackboxMachine<T>> BlackboxMachine<T> for Muted<B> {
    type Yields = ();
    type Footnote = B::Footnote;
    type Contract = B::Contract;
    fn step(&mut self, t: T) -> ControlFlow<(), ()> {
        self.0.step(t)?;
        Continue(())
    }
    fn end(self) -> B::Footnote {
        self.0.end()
    }
    fn end_boxed(self: Box<Self>) -> B::Footnote {
        (*self).end()
    }
}
/// A blackbox machine behind a pointer, with no state type to name: input `T`, yields `Y`,
/// final value `F`, and `C` for what it requires.
pub type DynBlackbox<'a, T, Y, F, C> =
    Box<dyn BlackboxMachine<T, Yields = Y, Footnote = F, Contract = C> + 'a>;

/// A boxed blackbox machine is one, erased or not.
impl<T, B: ?Sized + BlackboxMachine<T>> BlackboxMachine<T> for Box<B> {
    type Yields = B::Yields;
    type Footnote = B::Footnote;
    type Contract = B::Contract;
    fn step(&mut self, t: T) -> ControlFlow<(), B::Yields> {
        (**self).step(t)
    }
    fn end(self) -> B::Footnote {
        self.end_boxed()
    }
    fn end_boxed(self: Box<Self>) -> B::Footnote {
        (*self).end_boxed()
    }
}

/// A machine and a state for it, as one thing: [`Machine::start_at`].
pub struct StartAt<M: Machine<T, F>, T, F> {
    machine: M,
    state: M::State,
    of: P<fn(T) -> F>,
}
impl<M: Machine<T, F>, T, F> StartAt<M, T, F> {
    /// Gives the machine and its state back, to step by hand, to lend, or to keep.
    pub fn open(self) -> (M, M::State) {
        (self.machine, self.state)
    }
}
/// What a fold through `M` requires of its input: `M`'s own requirement, met with [`Ends`]
/// pulled back through its yields ([`Stricter`]). It is the two bounds of
/// [`Machine::fold_wrapped`] as one.
///
/// It is also what `M` requires as a sink ([`StartAt`], [`Unstarted`]), so `pump_into`
/// accepts it exactly where a fold reads it. A server that stops takes a stream that never
/// ends; a total does not.
pub type FoldNeeds<M, T, F> = <<M as Machine<T, F>>::InputContract as Stricter<
    <<M as Machine<T, F>>::YieldContract as ContractMorphism>::Requires<Ends>,
>>::Out;
impl<M: Machine<T, F>, T, F> BlackboxMachine<T> for StartAt<M, T, F>
where
    M::InputContract: Stricter<<M::YieldContract as ContractMorphism>::Requires<Ends>>,
    FoldNeeds<M, T, F>: Clauses,
{
    type Yields = M::Yields;
    type Footnote = F;
    type Contract = FoldNeeds<M, T, F>;
    fn step(&mut self, t: T) -> ControlFlow<(), M::Yields> {
        self.machine.next_step(&mut self.state, t)
    }
    fn end(self) -> F {
        self.machine.end(self.state)
    }
    fn end_boxed(self: Box<Self>) -> F {
        (*self).end()
    }
}
/// A machine started at a state, as a machine. Each run starts at a copy of the state, as
/// [`Mealy`] starts at a copy of its seed. So a stream is pulled through it from there
/// (`items.through(m.start_at(s))`). Its yields are `M`'s, with `M`'s own `YieldContract`.
/// That contract is exact, where any other blackbox machine's view declares only [`Stops`]
/// ([`Pulled`]).
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::machines::Mealy;
/// let running = Mealy(0u32, |s: &mut u32, t: u32| { *s += t; *s });
/// let seen: Vec<u32> = vec![1u32, 2].into_iter().through(running.start_at(10)).collect();
/// assert_eq!(seen, vec![11, 13]);
/// ```
impl<M: Machine<T, F>, T, F> Machine<T, F> for StartAt<M, T, F>
where
    M::State: Wysiwyg + Clone,
{
    type State = M::State;
    type Yields = M::Yields;
    type InputContract = M::InputContract;
    type YieldContract = M::YieldContract;
    fn first_step(&self, t: T) -> (M::State, ControlFlow<(), M::Yields>) {
        let mut s = self.state.clone();
        let flow = self.machine.next_step(&mut s, t);
        (s, flow)
    }
    fn next_step(&self, s: &mut M::State, t: T) -> ControlFlow<(), M::Yields> {
        self.machine.next_step(s, t)
    }
    fn end(&self, s: M::State) -> F {
        self.machine.end(s)
    }
}

/// Any blackbox machine as a [`Machine`]. Its state is the blackbox machine itself. Each run
/// starts at a copy of this one, as [`Mealy`] starts at a copy of its seed. Its step may
/// `Break`, so its yields are [`Stops`], the yield contract of every blackbox machine and of
/// every sink ([`crate::push_based::SinkEnds`]). A machine started at a state is a machine of
/// its own, with its machine's exact contract ([`StartAt`]).
///
/// It is a wrapper, not `impl Machine for B`. Coherence rejects that blanket impl (E0119),
/// because a machine of the crate (`Then<A, B>`, `StartAt`) may be a blackbox machine too,
/// downstream or here. Stable Rust has no specialisation to prefer the exact contract over
/// `Stops`.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::Strict, machines::{BlackboxMachine, Pulled}};
/// use ::machines::mtd::ops::ControlFlow::{self, Break, Continue};
/// /// A running total that stops once it passes a limit.
/// #[derive(Clone)]
/// struct UpTo { total: u32, limit: u32 }
/// impl Wysiwyg for UpTo {}
/// impl BlackboxMachine<u32> for UpTo {
///     type Yields = u32;
///     type Footnote = u32;
///     type Contract = Strict;
///     fn step(&mut self, t: u32) -> ControlFlow<(), u32> {
///         self.total += t;
///         if self.total > self.limit { Break(()) } else { Continue(self.total) }
///     }
///     fn end(self) -> u32 { self.total }
///     fn end_boxed(self: Box<Self>) -> u32 { (*self).end() }
/// }
/// let seen: Vec<u32> =
///     vec![1u32, 2, 3, 4].into_iter().through(Pulled(UpTo { total: 0, limit: 5 })).collect();
/// assert_eq!(seen, vec![1, 3]);
/// ```
#[derive(Clone, Copy, Debug)]
pub struct Pulled<B>(pub B);
impl<T, B: BlackboxMachine<T> + Wysiwyg + Clone> Machine<T, B::Footnote> for Pulled<B> {
    type State = B;
    type Yields = B::Yields;
    type InputContract = B::Contract;
    type YieldContract = Stops;
    fn first_step(&self, t: T) -> (B, ControlFlow<(), B::Yields>) {
        let mut b = self.0.clone();
        let flow = b.step(t);
        (b, flow)
    }
    fn next_step(&self, b: &mut B, t: T) -> ControlFlow<(), B::Yields> {
        b.step(t)
    }
    fn end(&self, b: B) -> B::Footnote {
        b.end()
    }
}

/// A machine that has no state yet, as one thing: [`Machine::unstarted`]. Its first item
/// makes the state. With no item there is no state, and its final value is `None`, as
/// [`Machine::fold_wrapped`] answers.
pub struct Unstarted<M: Machine<T, F>, T, F> {
    machine: M,
    state: Option<M::State>,
    of: P<fn(T) -> F>,
}
impl<M: Machine<T, F>, T, F> Unstarted<M, T, F> {
    /// Gives the machine back, with its state if an item made one.
    pub fn open(self) -> (M, Option<M::State>) {
        (self.machine, self.state)
    }
}
impl<M: Machine<T, F>, T, F> BlackboxMachine<T> for Unstarted<M, T, F>
where
    M::InputContract: Stricter<<M::YieldContract as ContractMorphism>::Requires<Ends>>,
    FoldNeeds<M, T, F>: Clauses,
{
    type Yields = M::Yields;
    type Footnote = Option<F>;
    type Contract = FoldNeeds<M, T, F>;
    fn step(&mut self, t: T) -> ControlFlow<(), M::Yields> {
        step_or_start(&self.machine, &mut self.state, t)
    }
    fn end(self) -> Option<F> {
        let Unstarted { machine, state, .. } = self;
        state.map(|s| machine.end(s))
    }
    fn end_boxed(self: Box<Self>) -> Option<F> {
        (*self).end()
    }
}

/// One step of a machine that may not have started: the first item makes its state.
/// `iter::Through`, [`Then`] and [`Unstarted`] step with this function, and
/// [`Machine::fold_wrapped`] is the fold from it.
///
/// # Laws
/// `None` is every machine's free start[^p1].
///
/// [^p1]: Proved in `agda/`: `Unit.OneFold.one-fold-none`.
pub(crate) fn step_or_start<T, F, M: Machine<T, F> + ?Sized>(
    m: &M,
    state: &mut Option<M::State>,
    t: T,
) -> ControlFlow<(), M::Yields> {
    match state {
        Some(s) => m.next_step(s, t),
        None => {
            let (s, flow) = m.first_step(t);
            *state = Some(s);
            flow
        }
    }
}

/// A borrowed state that takes items and refuses nothing is a blackbox machine. It gives
/// nothing per item, it never stops, and its answer is the state the caller still holds. So a
/// `pump_into` sends a `Faucet`'s items to a sink the caller holds
/// (`items.pump_into(&mut total)`), and that sink requires no unit. It never stops, so it
/// requires what the state requires, and that its input ends ([`AndEnds`]).
impl<T, S: MutatedBy<T, Error = Infallible> + ?Sized> BlackboxMachine<T> for &mut S {
    type Yields = ();
    type Footnote = ();
    type Contract = AndEnds<S::Contract>;
    fn step(&mut self, t: T) -> ControlFlow<(), ()> {
        self.eat(t);
        Continue(())
    }
    fn end(self) {}
    fn end_boxed(self: Box<Self>) {}
}

/// What a stop at the first refusal adds to a state's requirement. What the state took
/// before the refusal can depend on the order, and so can which item is refused. The rest of
/// the stream is not read.
///
/// # Laws
/// A fold that keeps the state it reached can see the order of the items before the
/// refusal[^p1].
///
/// [^p1]: A counterexample in `agda/`: `Kleisli.kept-sees-order`.
pub type StopsAtErr = Needs<Idempotent, ConsistentOrder, AnyEnding, CanExitEarly>;

/// A state that may refuse, as a blackbox machine. It stops at the first refusal, and its
/// answer is the state, or the refusal ([`try_folding`]). The state is often lent
/// (`try_folding(&mut held)`), and then the caller keeps what the state took before the
/// refusal.
pub struct TryFolding<S, E> {
    state: S,
    refused: Option<E>,
}
/// A state that may refuse, as a sink.
pub fn try_folding<T, S: MutatedBy<T>>(state: S) -> TryFolding<S, S::Error> {
    TryFolding {
        state,
        refused: None,
    }
}
impl<T, S: MutatedBy<T>> BlackboxMachine<T> for TryFolding<S, S::Error>
where
    S::Contract: Stricter<StopsAtErr>,
    <S::Contract as Stricter<StopsAtErr>>::Out: Clauses,
{
    type Yields = ();
    type Footnote = Result<S, S::Error>;
    type Contract = <S::Contract as Stricter<StopsAtErr>>::Out;
    fn step(&mut self, t: T) -> ControlFlow<(), ()> {
        match self.state.try_eat(t) {
            Ok(()) => Continue(()),
            Err(e) => {
                self.refused = Some(e);
                Break(())
            }
        }
    }
    fn end(self) -> Result<S, S::Error> {
        match self.refused {
            None => Ok(self.state),
            Some(e) => Err(e),
        }
    }
    fn end_boxed(self: Box<Self>) -> Result<S, S::Error> {
        (*self).end()
    }
}

/// The ways to combine machines, as methods. They name no input, so they work on a machine
/// that accepts several kinds of item: `Take`, `Echo`, `Count`, `FoldFrom<Sum<_>>`. Such a
/// machine's input is known only once it runs. Every type implements this trait, and the
/// result is a machine when its parts are machines.
pub trait Compose: Sized {
    /// Gives this machine, then `b`: what this one yields goes into `b`. The final value is
    /// both final values, side by side, and `b`'s is `None` when this machine never yielded.
    ///
    /// A pure step (`Map`, `Filter`) reads better on the stream, where the stream is to hand.
    /// Write `sum().fold_wrapped(xs.map(f))` rather than `Map(f).then(sum())`. The final value
    /// of the second carries `Map`'s `()`.
    fn then<B>(self, b: B) -> Then<Self, B> {
        Then(self, b)
    }
    /// Gives the same machine with its final value passed through `f`: the final value's
    /// `map`, as a fold's answer maps. It changes nothing else, so the contracts are this
    /// machine's.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, fold::{count, sum, Sum}, iter::declare, machines::Pair};
    /// let src = || declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([3u32, 1, 5], "a literal array: each item once, and it ends; `AnyOrder` is weaker than its written order");
    /// // The mean, in one pass: a count and a total, then one division.
    /// let mean = Pair(count(), sum()).map_footnote(|(n, Sum(total))| total / n as u32);
    /// assert_eq!(mean.fold_wrapped(src()), Some(3));
    /// ```
    ///
    /// # Laws
    /// A fold is a functor in its answer (`foldl`'s `Fold`), and this method is that
    /// functor's `map`. The functor laws are argued, not proved.
    fn map_footnote<F, G, H: Fn(F) -> G>(self, f: H) -> MapFootnote<Self, H, F> {
        MapFootnote(self, f, P)
    }

    /// Takes items that are `Result`s, and the first `Err` stops them. On a machine, the `Ok`
    /// items go to the machine, and the first `Err` becomes the final value. On a stream, the
    /// answer is the stream of the `Ok`s before the first `Err`. That `Err` ends the stream
    /// and is kept: [`UntilErr::end`] gives it. The rest is not read, so the input must be
    /// one that may be stopped (`CanExitEarly`). Like `filter`, it may end where its input
    /// never ends.
    ///
    /// Which `Ok`s come before the first `Err` depends on the order. In order they are a
    /// prefix, and any consumer reads them. In no order, as from a `HashSet`, they are a part
    /// that no order fixes. That part is [`SoFar`] in the exit clause: what has arrived so far.
    /// Only a consumer that requires no order, and may stop early, reads them (`any`,
    /// `all`). A machine stops at the first `Err` it is given, so its form requires an order
    /// ([`StopsAtErr`]).
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::fold::{sum, Sum};
    /// let parsed = || vec!["1", "2", "x", "4"].into_iter().map(|s| s.parse::<u32>());
    /// // A machine: the total of the `Ok`s, or the first `Err`.
    /// assert!(sum::<u32>().until_err().fold(parsed()).is_err());
    /// // A stream: the `Ok`s before the first `Err`; `end` gives the `Err`.
    /// let mut oks = parsed().until_err();
    /// assert_eq!((&mut oks).fold(Sum(0)), Sum(3));
    /// assert!(oks.end().is_err());
    /// ```
    /// Over a stream with no order, a consumer that is commutative and may stop early reads
    /// the `Ok`s before the first `Err`. The compiler rejects one that reads to the end, or
    /// that requires an order:
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::HashSet;
    /// let parsed = HashSet::from([Ok(4u32), Ok(5), Err('x')]);
    /// assert!(parsed.into_iter().until_err().all(|n| n > 3));
    /// ```
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{collections::HashSet, fold::Sum};
    /// let parsed = HashSet::from([Ok(4u32), Ok(5), Err('x')]);
    /// // error: this stream is a part of a stream with no order (`SoFar`), and this consumer
    /// // needs the whole. A total of some part is not the total.
    /// let total = parsed.into_iter().until_err().fold(Sum(0));
    /// ```
    ///
    /// # Laws
    /// Take a consumer that is commutative (`AnyOrder`) and safe to stop early
    /// (`CanExitEarly`). Safe to stop early means that its answer on a part is an answer.
    /// It answers rightly for the part
    /// before the first `Err` in any arrival order, because that part is one such part. Any
    /// other consumer answers for a part the arrival chose.
    fn until_err<E>(self) -> UntilErr<Self, E> {
        UntilErr {
            inner: self,
            err: None,
        }
    }

    /// Takes items that are `Result`s: the `Ok` items go to this machine, and every `Err`
    /// goes to `errors`. The final value is this machine's final value where there was no
    /// error. Otherwise it is the final value of `errors`, which holds every error, as
    /// `Validated` does. It never stops, because the `Ok`s of a stopped machine are dropped
    /// and the errors go on. So its yields end as its input ends ([`KeepsEnding`]):
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::fold::{count, take_first};
    /// let parsed = vec![Ok(1u32), Err('x'), Ok(2), Err('y')];
    /// assert_eq!(take_first().errors_into(count()).fold_wrapped(parsed), Some(Err(2)));
    /// ```
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{fold::{count, take_first}, iter::forever};
    /// let oks = forever(0u32, |n| (Ok::<u32, char>(n), n.wrapping_add(1)), "the n-th item comes from n alone; `wrapping_add` cannot panic, so it never ends");
    /// // error: this stream may give items for ever, and this consumer reads to the end
    /// let _ = take_first().errors_into(count()).fold_wrapped(oks);
    /// ```
    fn errors_into<N>(self, errors: N) -> ErrorsInto<Self, N> {
        ErrorsInto(self, errors)
    }

    /// Gives the same machine with `None` as its answer for no items, and `Some` of its final
    /// value otherwise. It changes nothing else, so a machine with no answer of its own for
    /// nothing is folded ([`Algebra`]).
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{fold::{take_first, Max}, iter::forever};
    /// assert_eq!(forever(7u32, |n| (n, n.wrapping_add(1)), "each item comes from n alone; `wrapping_add` cannot panic, so it never ends").fold_from(take_first().or_none()), Some(7));
    /// assert_eq!(vec![0u32; 0].into_iter().fold_from(take_first().or_none()), None);
    /// ```
    ///
    /// # Laws
    /// This is the unit every answer gains as an `Option`: Haskell's `Maybe` over a
    /// semigroup.
    fn or_none(self) -> OrNone<Self> {
        OrNone(self)
    }
}
impl<M> Compose for M {}

/// A machine whose answer for no items is `None`: [`Compose::or_none`].
#[derive(Clone, Copy, Debug, Default)]
pub struct OrNone<M>(pub M);
impl<T, F, M: Machine<T, F>> Machine<T, Option<F>> for OrNone<M> {
    type State = M::State;
    type Yields = M::Yields;
    type InputContract = M::InputContract;
    type YieldContract = M::YieldContract;
    fn first_step(&self, t: T) -> (M::State, ControlFlow<(), M::Yields>) {
        self.0.first_step(t)
    }
    fn next_step(&self, s: &mut M::State, t: T) -> ControlFlow<(), M::Yields> {
        self.0.next_step(s, t)
    }
    fn end(&self, s: M::State) -> Option<F> {
        Some(self.0.end(s))
    }
}
/// `None` is no items.
impl<F, M> OfNothing<Option<F>> for OrNone<M> {
    fn of_nothing(&self) -> Option<F> {
        None
    }
}

/// A machine with its final value mapped: [`Compose::map_footnote`].
pub struct MapFootnote<M, H, F>(M, H, P<fn(F)>);
impl<T, F, G, M: Machine<T, F>, H: Fn(F) -> G> Machine<T, G> for MapFootnote<M, H, F> {
    type State = M::State;
    type Yields = M::Yields;
    type InputContract = M::InputContract;
    type YieldContract = M::YieldContract;
    fn first_step(&self, t: T) -> (M::State, ControlFlow<(), M::Yields>) {
        self.0.first_step(t)
    }
    fn next_step(&self, s: &mut M::State, t: T) -> ControlFlow<(), M::Yields> {
        self.0.next_step(s, t)
    }
    fn end(&self, s: M::State) -> G {
        (self.1)(self.0.end(s))
    }
}

/// A shared machine is a machine.
impl<T, F, M: ?Sized + Machine<T, F>> Machine<T, F> for &M {
    type State = M::State;
    type Yields = M::Yields;
    type InputContract = M::InputContract;
    type YieldContract = M::YieldContract;
    fn first_step(&self, t: T) -> (M::State, ControlFlow<(), M::Yields>) {
        (**self).first_step(t)
    }
    fn next_step(&self, s: &mut M::State, t: T) -> ControlFlow<(), M::Yields> {
        (**self).next_step(s, t)
    }
    fn end(&self, s: M::State) -> F {
        (**self).end(s)
    }
}
/// A boxed machine is a machine, erased (`Box<dyn Machine<..>>`) or not.
impl<T, F, M: ?Sized + Machine<T, F>> Machine<T, F> for Box<M> {
    type State = M::State;
    type Yields = M::Yields;
    type InputContract = M::InputContract;
    type YieldContract = M::YieldContract;
    fn first_step(&self, t: T) -> (M::State, ControlFlow<(), M::Yields>) {
        (**self).first_step(t)
    }
    fn next_step(&self, s: &mut M::State, t: T) -> ControlFlow<(), M::Yields> {
        (**self).next_step(s, t)
    }
    fn end(&self, s: M::State) -> F {
        (**self).end(s)
    }
}

/// `a.then(b)`. It requires what `a` requires, and what `a` must be given so that `b` gets
/// what it requires. `b` has no state until `a` first yields.
pub struct Then<A, B>(pub A, pub B);
type ThenNeeds<T, FA, FB, A, B> = <<A as Machine<T, FA>>::InputContract as Stricter<
    <<A as Machine<T, FA>>::YieldContract as ContractMorphism>::Requires<
        <B as Machine<<A as Machine<T, FA>>::Yields, FB>>::InputContract,
    >,
>>::Out;
impl<T, FA, FB, A: Machine<T, FA>, B: Machine<A::Yields, FB>> Machine<T, (FA, Option<FB>)>
    for Then<A, B>
where
    A::InputContract: Stricter<<A::YieldContract as ContractMorphism>::Requires<B::InputContract>>,
    ThenNeeds<T, FA, FB, A, B>: Clauses,
{
    type State = (A::State, Option<B::State>);
    type Yields = B::Yields;
    type InputContract = ThenNeeds<T, FA, FB, A, B>;
    type YieldContract = After<A::YieldContract, B::YieldContract>;
    fn first_step(&self, t: T) -> (Self::State, ControlFlow<(), B::Yields>) {
        match self.0.first_step(t) {
            (a, Continue(y)) => {
                let (b, flow) = self.1.first_step(y);
                ((a, Some(b)), flow)
            }
            (a, Break(())) => ((a, None), Break(())),
        }
    }
    fn next_step(&self, (a, b): &mut Self::State, t: T) -> ControlFlow<(), B::Yields> {
        let y = self.0.next_step(a, t)?;
        step_or_start(&self.1, b, y)
    }
    fn end(&self, (a, b): Self::State) -> (FA, Option<FB>) {
        (self.0.end(a), b.map(|b| self.1.end(b)))
    }
}

/// [`Compose::until_err`]: a machine that the first `Err` stops, or the stream of the `Ok`s
/// before the first `Err`.
#[derive(Clone)]
pub struct UntilErr<M, E> {
    pub(crate) inner: M,
    /// On a stream, the first `Err` once read. A machine keeps it in its state.
    pub(crate) err: Option<E>,
}
/// The state of a machine that may have met an error.
pub enum Failing<S, E> {
    /// No error yet.
    Running(S),
    /// The first error.
    Failed(E),
}
/// No items, so no error.
impl<F, E, M: OfNothing<F>> OfNothing<Result<F, E>> for UntilErr<M, E> {
    fn of_nothing(&self) -> Result<F, E> {
        Ok(self.inner.of_nothing())
    }
}
impl<T, E, F, M: Machine<T, F>> Machine<Result<T, E>, Result<F, E>> for UntilErr<M, E>
where
    M::InputContract: Stricter<Needs<Idempotent, ConsistentOrder, AnyEnding, CanExitEarly>>,
    <M::InputContract as Stricter<Needs<Idempotent, ConsistentOrder, AnyEnding, CanExitEarly>>>::Out:
        Clauses,
{
    type State = Failing<M::State, E>;
    type Yields = M::Yields;
    type InputContract = <M::InputContract as Stricter<
        Needs<Idempotent, ConsistentOrder, AnyEnding, CanExitEarly>,
    >>::Out;
    /// The first `Err` ends the yields, so a stream that never ends may end after it.
    type YieldContract = After<M::YieldContract, Stops>;
    fn first_step(&self, t: Result<T, E>) -> (Self::State, ControlFlow<(), M::Yields>) {
        match t {
            Ok(t) => {
                let (s, flow) = self.inner.first_step(t);
                (Failing::Running(s), flow)
            }
            Err(e) => (Failing::Failed(e), Break(())),
        }
    }
    fn next_step(&self, state: &mut Self::State, t: Result<T, E>) -> ControlFlow<(), M::Yields> {
        match (&mut *state, t) {
            (Failing::Running(s), Ok(t)) => self.inner.next_step(s, t),
            (Failing::Running(_), Err(e)) => {
                *state = Failing::Failed(e);
                Break(())
            }
            (Failing::Failed(_), _) => Break(()),
        }
    }
    fn end(&self, state: Self::State) -> Result<F, E> {
        match state {
            Failing::Running(s) => Ok(self.inner.end(s)),
            Failing::Failed(e) => Err(e),
        }
    }
}

/// [`Compose::errors_into`].
///
/// Its two parts step side by side on one stream. A cell shared by an `Ok` item and an
/// `Err` item lets one part change what the other holds. Then the order of arrival shows.
/// So the `Ok` items are [`Wysiwyg`], and nothing the part for the `Ok`s reads can change:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{cell::Cell, fold::FoldFrom, rc::Rc};
/// let cell = Rc::new(Cell::new(0u32));
/// let parsed = vec![Ok(Rc::clone(&cell)), Err(Rc::clone(&cell))];
/// let held = FoldFrom::<Vec<Rc<Cell<u32>>>>::unit();
/// // error: `Rc<Cell<u32>>` must show only what it holds: nothing seen through `&` may change
/// let _ = parsed.into_iter().through(held.errors_into(held)).count();
/// ```
/// `Ok` items that hold only values run beside any errors:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::fold::{count, sum};
/// let parsed = vec![Ok(3u32), Err('x'), Ok(4), Err('y')];
/// assert_eq!(sum::<u32>().errors_into(count()).fold_wrapped(parsed), Some(Err(2)));
/// ```
pub struct ErrorsInto<M, N>(M, N);
impl<T: Wysiwyg, E, F, FE, M: Machine<T, F>, N: Machine<E, FE>> Machine<Result<T, E>, Result<F, FE>>
    for ErrorsInto<M, N>
where
    M::InputContract: Stricter<N::InputContract>,
    <M::InputContract as Stricter<N::InputContract>>::Out: Clauses,
{
    type State = Validated<Stoppable<M::State>, Stoppable<N::State>>;
    type Yields = Option<M::Yields>;
    type InputContract = <M::InputContract as Stricter<N::InputContract>>::Out;
    /// `M`'s, but it never stops. A stopped `M` gives `None` and the errors go on, so its
    /// yields end as its input ends ([`KeepsEnding`]).
    type YieldContract = KeepsEnding<M::YieldContract>;
    fn first_step(&self, t: Result<T, E>) -> (Self::State, ControlFlow<(), Self::Yields>) {
        match t {
            Ok(t) => {
                let (lane, y) = start_lane(&self.0, t);
                (Validated::Valid(lane), Continue(y))
            }
            Err(e) => (
                Validated::Invalid(None, start_lane(&self.1, e).0),
                Continue(None),
            ),
        }
    }
    fn next_step(&self, state: &mut Self::State, t: Result<T, E>) -> ControlFlow<(), Self::Yields> {
        match (&mut *state, t) {
            (Validated::Valid(ok), Ok(t)) => Continue(step_started(&self.0, ok, t)),
            (Validated::Invalid(ok, _), Ok(t)) => Continue(step_lane(&self.0, ok, t)),
            (Validated::Invalid(_, err), Err(e)) => {
                let _ = step_started(&self.1, err, e);
                Continue(None)
            }
            (Validated::Valid(_), Err(e)) => {
                let err = start_lane(&self.1, e).0;
                // The valid part's state moves next to the first error.
                let placeholder = Validated::Invalid(None, err);
                if let (Validated::Valid(ok), Validated::Invalid(slot, _)) =
                    (core::mem::replace(state, placeholder), &mut *state)
                {
                    *slot = Some(ok);
                }
                Continue(None)
            }
        }
    }
    fn end(&self, state: Self::State) -> Result<F, FE> {
        match state {
            Validated::Valid(ok) => Ok(self.0.end(ok.state)),
            Validated::Invalid(_, err) => Err(self.1.end(err.state)),
        }
    }
}

/// The state of [`ErrorsInto`]: no error yet, or the errors' state together with the valid
/// part's state, where that part has started.
pub enum Validated<S, E> {
    /// Every item so far was `Ok`.
    Valid(S),
    /// At least one `Err`.
    Invalid(Option<S>, E),
}

/// A machine's state, and whether it has stopped. Nothing steps a stopped machine again.
/// [`Pair`]'s state is two of these, and `Stoppable::new(s)` is one running at `s`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stoppable<S> {
    state: S,
    stopped: bool,
}
impl<S> Stoppable<S> {
    /// A machine running at `state`, not stopped.
    pub fn new(state: S) -> Self {
        Stoppable {
            state,
            stopped: false,
        }
    }
}
impl<S: Wysiwyg> Wysiwyg for Stoppable<S> {}
/// `2 · S::N` values: running at each state, then stopped at each.
impl<S: Finite> Finite for Stoppable<S> {
    const N: usize = 2 * S::N;
    #[inline(always)]
    fn index(self) -> usize {
        usize::from(self.stopped) * S::N + self.state.index()
    }
    #[inline(always)]
    fn from_index(i: usize) -> Self {
        Stoppable {
            state: S::from_index(i % S::N),
            stopped: i >= S::N,
        }
    }
}
/// Starts a machine on its first item.
fn start_lane<T, F, M: Machine<T, F>>(m: &M, t: T) -> (Stoppable<M::State>, Option<M::Yields>) {
    let (state, flow) = m.first_step(t);
    let stopped = flow.is_break();
    (Stoppable { state, stopped }, continued(flow))
}
/// One step of the machine in one part, which this function starts if it has no state yet.
fn step_lane<T, F, M: Machine<T, F>>(
    m: &M,
    lane: &mut Option<Stoppable<M::State>>,
    t: T,
) -> Option<M::Yields> {
    match lane {
        None => {
            let (started, y) = start_lane(m, t);
            *lane = Some(started);
            y
        }
        Some(Stoppable { stopped: true, .. }) => None,
        Some(lane) => match m.next_step(&mut lane.state, t) {
            Continue(y) => Some(y),
            Break(()) => {
                lane.stopped = true;
                None
            }
        },
    }
}

// What each machine answers for no items ([`OfNothing`]). A combinator answers what its
// parts answer, and a machine whose final value is `()` gives `()` for no items too.
impl<F, G, M: OfNothing<F>, H: Fn(F) -> G> OfNothing<G> for MapFootnote<M, H, F> {
    fn of_nothing(&self) -> G {
        (self.1)(self.0.of_nothing())
    }
}
impl<F, M: ?Sized + OfNothing<F>> OfNothing<F> for &M {
    fn of_nothing(&self) -> F {
        (**self).of_nothing()
    }
}
impl<F, M: ?Sized + OfNothing<F>> OfNothing<F> for Box<M> {
    fn of_nothing(&self) -> F {
        (**self).of_nothing()
    }
}
/// Nothing in, so nothing reached `b`: its final value is `None`, as when `a` never yields.
impl<FA, FB, A: OfNothing<FA>, B> OfNothing<(FA, Option<FB>)> for Then<A, B> {
    fn of_nothing(&self) -> (FA, Option<FB>) {
        (self.0.of_nothing(), None)
    }
}
/// No items, so no error.
impl<F, FE, M: OfNothing<F>, N> OfNothing<Result<F, FE>> for ErrorsInto<M, N> {
    fn of_nothing(&self) -> Result<F, FE> {
        Ok(self.0.of_nothing())
    }
}
/// Both answer for nothing.
impl<FA, FB, A: OfNothing<FA>, B: OfNothing<FB>> OfNothing<(FA, FB)> for Pair<A, B> {
    fn of_nothing(&self) -> (FA, FB) {
        (self.0.of_nothing(), self.1.of_nothing())
    }
}
/// Neither side saw an item.
impl<FL, FR, L, R> OfNothing<(Option<FL>, Option<FR>)> for EachSide<L, R> {
    fn of_nothing(&self) -> (Option<FL>, Option<FR>) {
        (None, None)
    }
}
/// No keys.
#[cfg(feature = "std")]
impl<K, F, M> OfNothing<std::collections::HashMap<K, F>> for EachKey<K, M> {
    fn of_nothing(&self) -> std::collections::HashMap<K, F> {
        std::collections::HashMap::new()
    }
}
/// Nothing was found, so the answer is `None`.
impl<T, F> OfNothing<Option<T>> for Find<F> {
    fn of_nothing(&self) -> Option<T> {
        None
    }
}
macro_rules! nothing_to_say {
    ($([$($gen:tt)*] $m:ty;)*) => { $(
        impl<$($gen)*> OfNothing<()> for $m {
            fn of_nothing(&self) {}
        }
    )* };
}
nothing_to_say! {
    [] Echo;
    [F] Map<F>;
    [F] Values<F>;
    [F] Filter<F>;
    [St, F] Mealy<St, F>;
    [] Enumerate;
    [] Take;
    [M, F] Each<M, F>;
}
#[cfg(feature = "std")]
nothing_to_say! {
    [T] FirstSeen<T>;
    [K] PerKey<K>;
}

/// Gives back what it takes: the identity of `then`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Echo;
impl<T> Machine<T> for Echo {
    type State = ();
    type Yields = T;
    type InputContract = Any;
    type YieldContract = Keeps;
    fn first_step(&self, t: T) -> ((), ControlFlow<(), T>) {
        ((), Continue(t))
    }
    fn next_step(&self, _: &mut (), t: T) -> ControlFlow<(), T> {
        Continue(t)
    }
    fn end(&self, _: ()) {}
}

/// A function, item by item: `return`, or `pure`, for machines (`arr`, in the arrow
/// vocabulary). It has no state and it never stops. It may change keys, so it provides only
/// what is still true without the old keys.
#[derive(Clone, Copy)]
pub struct Map<F>(pub F);
impl<X, B, F: Fn(X) -> B> Machine<X> for Map<F> {
    type State = ();
    type Yields = B;
    type InputContract = Any;
    type YieldContract = Rekeys;
    fn first_step(&self, x: X) -> ((), ControlFlow<(), B>) {
        ((), Continue((self.0)(x)))
    }
    fn next_step(&self, _: &mut (), x: X) -> ControlFlow<(), B> {
        Continue((self.0)(x))
    }
    fn end(&self, _: ()) {}
}

/// Changes the values of pairs and keeps the keys, so it keeps every clause declared about
/// those keys. A value may itself be a pair, and what was declared about the values' own keys
/// is demoted as `rekey` demotes it ([`KeepsKeys`]).
///
/// # Laws
/// A map of the values keeps every clause stated about the keys[^p1].
///
/// [^p1]: Proved in `agda/`: `Keyed.map-values-keeps`.
#[derive(Clone, Copy)]
pub struct Values<F>(pub F);
impl<K, V, W, F: Fn(V) -> W> Machine<(K, V)> for Values<F> {
    type State = ();
    type Yields = (K, W);
    type InputContract = Any;
    type YieldContract = KeepsKeys;
    fn first_step(&self, (k, v): (K, V)) -> ((), ControlFlow<(), (K, W)>) {
        ((), Continue((k, (self.0)(v))))
    }
    fn next_step(&self, _: &mut (), (k, v): (K, V)) -> ControlFlow<(), (K, W)> {
        Continue((k, (self.0)(v)))
    }
    fn end(&self, _: ()) {}
}

/// Keeps the items `f` accepts, and gives `None` for the others, so it yields once per item.
/// The step that drops the `None`s (`iter::Iterator::only_some`) is the one that may stall.
#[derive(Clone, Copy)]
pub struct Filter<F>(pub F);
impl<T, F: Fn(&T) -> bool> Machine<T> for Filter<F> {
    type State = ();
    type Yields = Option<T>;
    type InputContract = Any;
    type YieldContract = Keeps;
    fn first_step(&self, t: T) -> ((), ControlFlow<(), Option<T>>) {
        ((), Continue((self.0)(&t).then_some(t)))
    }
    fn next_step(&self, _: &mut (), t: T) -> ControlFlow<(), Option<T>> {
        Continue((self.0)(&t).then_some(t))
    }
    fn end(&self, _: ()) {}
}

/// A deterministic finite automaton run from a table: a [`Machine`] whose state and input are
/// [`Finite`], its step tabulated once.
///
/// It does one class load and one cell load per item, and no branch on the state. Use it
/// where a `match` on (state, input) is the hot loop. A lexer, a validator and a parser's
/// byte loop are examples.
///
/// * **Built** once, from a step ([`DfaMachine::tabulate`]) or from any machine with finite
///   state ([`DfaMachine::of`]: a [`Then`] or [`Pair`] of DFAs is one table). It is shared
///   through `&self`, and each run's state is an `S`.
/// * **Resumed** at any state with [`Machine::start_at`]: a sink, and a machine of its own.
/// * **Takes a block of items** ([`Seq`]) at a state, on the table alone. It gives `Ok` when
///   no item stops it, and the state is then the state after the block's items in order.
///   Otherwise it gives [`Stopped`] and leaves the state untouched; step the block's items
///   one at a time to reach the stop. The yields are dropped, so take blocks where the answer
///   is the state or the final value. A block comes from `Seq::chunks` or
///   `Seq::split_inclusive`.
/// * **Yields** are [`Stops`], because a cell may `Break`. That is exact up to the decision
///   still open on finiteness, where a stop that may never come counts as a stall
///   ([`lattice::Stopping`]).
/// * **Sizes** are the types': classes `I::N`, rows `S::N`, each row the class count rounded
///   up to a power of two. A table past `2^24` cells, or an `I` past `2^16` values, is a
///   build error:
// ste-exception(9): the `// error:` comment below quotes the `const` assert message word for
// word, so a reader can match the doctest against the compiler's output.
/// ```compile_fail,E0080
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::machines::DfaMachine;
/// use ::machines::mtd::ops::ControlFlow::Continue;
/// // error: a DfaMachine's input has at most 2^16 values, and its table at most 2^24 cells
/// let _ = DfaMachine::tabulate((0u8, false), |s, _: (u8, u8)| (s, Continue(())), |_| ());
/// ```
///
/// # Examples
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// # #[cfg(feature = "derive")]
/// # fn main() {
/// use ::machines::mtd::{collections::Seq, machines::{DfaMachine, Stopped}};
/// use ::machines::mtd::ops::ControlFlow::{Break, Continue};
/// // /ab*c/: a byte with no move goes to `Dead` and stops the run.
/// #[derive(Clone, Copy, PartialEq, Eq, Debug, ::machines::Finite)]
/// enum Q { Start, A, Accept, Dead }
/// let dfa = DfaMachine::tabulate(
///     Q::Start,
///     |q, b: u8| match (q, b) {
///         (Q::Start, b'a') | (Q::A, b'b') => (Q::A, Continue(())),
///         (Q::A, b'c') => (Q::Accept, Continue(())),
///         _ => (Q::Dead, Break(())),
///     },
///     |q| q == Q::Accept,
/// );
/// assert!(dfa.fold("abbbc".bytes()));
/// assert!(!dfa.fold("abx".bytes()));
/// assert!(!dfa.fold("".bytes())); // no bytes: done(start)
///
/// // Resumed at a state, it takes a whole block of items: the block's items, in order, on
/// // the table alone.
/// let mut at = (&dfa).start_at(dfa.start());
/// assert_eq!(at.try_eat(Seq::from(b"ab")), Ok(()));
/// assert_eq!(at.try_eat(Seq::from(b"bx")), Err(Stopped)); // `x` stops it: refused, untouched
/// assert_eq!(at.open().1, Q::A);
/// # }
/// # #[cfg(not(feature = "derive"))]
/// # fn main() {}
/// ```
///
/// # Laws
/// A deterministic finite automaton is classically `(Q, Σ, δ, q₀, F)`, with `δ : Q × Σ → Q`
/// and `F ⊆ Q`. Here:
/// * `Q` is `S: Finite`, and `Σ` is `I: Finite`;
/// * `δ`, with an output `λ` on each transition, which makes it a Mealy machine, is
///   `step : S × I → S × ControlFlow<(), Y>`;
/// * a partial `δ`, or a dead state, is a cell that gives `Break`, and the run stops there;
/// * `q₀` is `start`;
/// * `F ⊆ Q` is generalised to `done : S → F`, read when the input ends. Acceptance is the
///   case `F = bool`;
/// * the input classes are the kernel of `i ↦ (s ↦ step(s, i))`: two inputs share a class
///   exactly when every state steps alike on them. The build derives them, and no caller
///   supplies them.
///
/// A Moore machine has an output `ρ` per state, and embeds here as `λ = ρ ∘ δ`:
/// `|s, i| { let t = δ(s, i); (t, Continue(ρ(t))) }`.
///
/// For `d = DfaMachine::tabulate(start, step, done)`:
/// * **Table = function:** `d.next_step(&mut s, i)` gives `step(s, i)`'s flow and leaves
///   `step(s, i)`'s state in `s`; `d.end(s) = done(s)`; `d.first_step(i)` is `next_step` from
///   `start`, and `d.of_nothing() = done(start)`. Tested on all `S × I`.
/// * **Classes are the kernel:** `class(i) = class(j) ⇔ ∀ s. step(s, i) = step(s, j)`, so
///   this one is the coarsest correct classing: it factors through every correct one[^p1].
///   Tested on all pairs.
/// * **Action:** with no `Break` in `xs`, running `xs` then `ys` is running `xs ++ ys`[^p2].
///   So resuming at the state after `xs` and reading `ys` is reading `xs ++ ys`[^p3]. A run
///   that stopped at a `Break` does not resume as a concatenation.
/// * **Blocks:** a block of items is taken as its items in order when no cell breaks, and
///   refused untouched when one cell breaks[^p4]. Tested on every word up to length 6, in
///   blocks of 1, 2 and 3.
/// * **Mealy trace:** with no `Break` in `xs`, the yields over `xs ++ ys` are those over `xs`,
///   then those over `ys` from the state after `xs`[^p5].
/// * **Closure:** `DfaMachine::of(&m, s)` is `m.start_at(s)` on every word, for `m` with
///   finite state. Tested for `Then` and `Pair` of DFAs on every word up to length 6 over a
///   small alphabet.
///
/// The category theory in these two paragraphs is argued, not proved, except where a
/// footnote cites a proof. For finite `S` and `I`, the table is the isomorphism
/// `Hom(S × I, X) ≅ X^{|S|·|I|}` at `X = S × (1 + Y)`, which is the first law. The classes
/// are the image factorisation `I ↠ I/ker κ ↣ (S × (1 + Y))^S` of the curried step `κ`, which
/// is the second law. `feed` is a monoid homomorphism `I* → End(S)ᵒᵖ`[^p6].
///
/// Finite sets are closed under `×` and `1 + −`, `Then`'s state is `S₁ × (1 + S₂)`, and
/// `Pair`'s is `(2·S₁) × (2·S₂)`. So `of` applies to any composite of DFAs, and it changes the
/// representation, not the behaviour, which is the closure law. `S` is the caller's state
/// type, so it is not the minimal (Myhill–Nerode) one.
///
/// In Haskell: `foldl' step start` with `step` memoised (`Data.Machine.Mealy`, finite).
///
/// [^p1]: Proved in `agda/`: `Dfa.Kernel.classes-are-positions`, `Dfa.Kernel.kernel`,
/// `Dfa.Columns.columns`.
/// [^p2]: Proved in `agda/`: `Action.feed-++`.
/// [^p3]: Proved in `agda/`: `Action.duplicate-resumes`.
/// [^p4]: Proved in `agda/`: `Dfa.Mealy.walk-ok`, `Dfa.Mealy.walk-refuses`, `Dfa.Mealy.walk-++`.
/// [^p5]: Proved in `agda/`: `Dfa.Mealy.trace-++`.
/// [^p6]: Proved in `agda/`: `Cayley.rep-[]`, `Cayley.rep-++`.
#[derive(Clone, Debug)]
pub struct DfaMachine<I, S, Y, F> {
    start: S,
    /// Input index to class.
    classes: Box<[u16]>,
    /// Row `s.index()`, column `class`: `S::N << shift` cells. A padding column copies
    /// column 0 and is never read.
    cells: Box<[(S, ControlFlow<(), Y>)]>,
    /// Each cell's target row start (`t.index() << shift`), with [`STOPS`] set where the cell
    /// breaks: the run loop's table.
    jumps: Box<[u32]>,
    /// `done(s)`, by `s.index()`.
    done: Box<[F]>,
    /// Row width as a power of two: `1 << shift >= ` the number of classes.
    shift: u32,
    input: P<fn(I)>,
}

/// The bit of a jump that says its cell breaks: above every row start (`< 2^24`).
const STOPS: u32 = 1 << 31;

/// A block of items held an item on which the machine stops, so a [`DfaMachine`] at a state
/// refused that block untouched. Step the block's items one at a time
/// ([`BlackboxMachine::step`]) to reach the stop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stopped;

/// Tells whether `from_index(index(x)) == x`, and `index(x) < N`, for every
/// `x = from_index(i)`.
fn round_trips<X: Finite>() -> bool {
    use core::iter::Iterator as Std;
    Std::all(&mut (0..X::N), |i| {
        let x = X::from_index(i);
        x.index() < X::N && X::from_index(x.index()) == x
    })
}

impl<I: Finite, S: Finite, Y: Clone + PartialEq, F> DfaMachine<I, S, Y, F> {
    /// Tabulates `step` from every state on every input, and `done` on every state. The
    /// method is total, because the types say every index is in range. The build derives the
    /// classes, with `I::N · S::N` calls of `step`.
    ///
    /// # Panics
    /// Panics where a `Finite` impl breaks its round trip.
    pub fn tabulate(
        start: S,
        step: impl Fn(S, I) -> (S, ControlFlow<(), Y>),
        done: impl Fn(S) -> F,
    ) -> Self {
        const {
            assert!(
                I::N <= 1 << 16 && S::N.saturating_mul(I::N.next_power_of_two()) <= 1 << 24,
                "a DfaMachine's input has at most 2^16 values, and its table at most 2^24 cells"
            )
        };
        assert!(
            round_trips::<S>() && round_trips::<I>() && start.index() < S::N,
            "a `Finite` impl breaks from_index(index(x)) == x, or index(x) < N"
        );
        use core::iter::Iterator as Std;
        // An input's column: what it does from every state.
        let column = |i: usize| -> Vec<(S, ControlFlow<(), Y>)> {
            Std::collect(Std::map(0..S::N, |s| {
                step(S::from_index(s), I::from_index(i))
            }))
        };
        // An input joins the first class whose column is its own, or opens one.
        let (classes, reps) = Std::fold(
            0..I::N,
            (Vec::with_capacity(I::N), Vec::<Vec<_>>::new()),
            |(mut classes, mut reps), i| {
                let col = column(i);
                let class = match Std::position(&mut reps.iter(), |r| *r == col) {
                    Some(c) => c,
                    None => {
                        reps.push(col);
                        reps.len() - 1
                    }
                };
                classes.push(class as u16);
                (classes, reps)
            },
        );
        let shift = reps.len().next_power_of_two().trailing_zeros();
        let width = 1usize << shift;
        let cells: Vec<(S, ControlFlow<(), Y>)> =
            Std::collect(Std::filter_map(0..S::N << shift, |k| {
                let (s, c) = (k >> shift, k & (width - 1));
                reps.get(c).or(reps.first()).map(|r| r[s].clone())
            }));
        let jumps = Std::collect(Std::map(cells.iter(), |(t, flow)| {
            ((t.index() as u32) << shift) | if flow.is_break() { STOPS } else { 0 }
        }));
        DfaMachine {
            start,
            classes: Vec::into_boxed_slice(classes),
            cells: cells.into_boxed_slice(),
            jumps,
            done: Std::collect(Std::map(0..S::N, |s| done(S::from_index(s)))),
            shift,
            input: P,
        }
    }

    /// Tabulates a machine from a state: its `next_step` from every state, and its `end` on
    /// every state. The table is `m.start_at(start)`, by the closure law, so a machine built
    /// from DFAs is one table. A [`Then`] starts from `(a.start(), None)`, and a [`Pair`]
    /// from `(Stoppable::new(a.start()), Stoppable::new(b.start()))`.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::machines::{DfaMachine, Then};
    /// use ::machines::mtd::ops::ControlFlow::Continue;
    /// // Parity of the bytes, then parity of the odd prefixes seen.
    /// let parity = DfaMachine::tabulate(false, |p, b: u8| { let q = p ^ (b & 1 == 1); (q, Continue(q)) }, |p| p);
    /// let odds = DfaMachine::tabulate(false, |n, odd: bool| { let m = n ^ odd; (m, Continue(m)) }, |n| n);
    /// let both = Then(&parity, &odds);
    /// let one = DfaMachine::of(&both, (parity.start(), None));
    /// assert_eq!(Some(one.fold(vec![1u8, 2, 3])), both.fold_wrapped(vec![1u8, 2, 3]));
    /// ```
    pub fn of<M: Machine<I, F, State = S, Yields = Y>>(m: &M, start: S) -> Self {
        Self::tabulate(
            start,
            |mut s, i| {
                let flow = m.next_step(&mut s, i);
                (s, flow)
            },
            |s| m.end(s),
        )
    }
}

impl<I: Finite, S: Finite, Y, F> DfaMachine<I, S, Y, F> {
    /// Gives the start state: where `first_step` steps from, and a state to resume at.
    pub fn start(&self) -> S {
        self.start
    }
    /// Gives the class of `i`: two inputs share one exactly when every state steps alike on
    /// them.
    #[inline(always)]
    fn class(&self, i: I) -> usize {
        usize::from(self.classes[i.index()])
    }
    #[inline(always)]
    fn cell(&self, s: S, i: I) -> &(S, ControlFlow<(), Y>) {
        &self.cells[(s.index() << self.shift) | self.class(i)]
    }
    /// Gives the state after `items` from `s`, on the jump table, and `None` where a cell
    /// breaks.
    #[inline]
    fn walk(&self, s: S, items: &[I]) -> Option<S> {
        use core::iter::Iterator as Std;
        let end = Std::try_fold(
            &mut items.iter(),
            (s.index() as u32) << self.shift,
            |at, i| {
                let to = self.jumps[at as usize | self.class(*i)];
                (to & STOPS == 0).then_some(to)
            },
        )?;
        Some(S::from_index((end >> self.shift) as usize))
    }
}

impl<I: Finite, S: Finite, Y: Clone, F: Clone> Machine<I, F> for DfaMachine<I, S, Y, F> {
    type State = S;
    type Yields = Y;
    type InputContract = Strict;
    /// A cell may `Break`, so its yields may end where its input never does.
    type YieldContract = Stops;
    #[inline]
    fn first_step(&self, i: I) -> (S, ControlFlow<(), Y>) {
        self.cell(self.start, i).clone()
    }
    #[inline]
    fn next_step(&self, s: &mut S, i: I) -> ControlFlow<(), Y> {
        let (t, flow) = self.cell(*s, i);
        *s = *t;
        flow.clone()
    }
    fn end(&self, s: S) -> F {
        self.done[s.index()].clone()
    }
}
/// No items: `done(start)`.
impl<I: Finite, S: Finite, Y, F: Clone> OfNothing<F> for DfaMachine<I, S, Y, F> {
    fn of_nothing(&self) -> F {
        self.done[self.start.index()].clone()
    }
}
/// A DFA at a state takes a whole block of items, on the table, as it takes them one at a
/// time in order (`Action.feed-++`). It refuses a block that holds an item which stops it, and it
/// leaves the state untouched ([`Stopped`]). The yields are dropped. It requires what the DFA
/// requires, each item once and in order, and so does the block.
macro_rules! dfa_eats_runs {
    ($([$($g:tt)*] $m:ty;)*) => { $(
        impl<'a, $($g)* I, S, Y, F, G> MutatedBy<Seq<'a, I, G>> for StartAt<$m, I, F>
        where
            I: Finite,
            S: Finite,
            Y: Clone,
            F: Clone,
            G: Clauses,
            WithEnd<G, AlwaysEnds>: Satisfies<Strict>,
        {
            type Contract = Strict;
            type Error = Stopped;
            #[inline]
            fn try_eat(&mut self, run: Seq<'a, I, G>) -> Result<(), Stopped> {
                self.state = self.machine.walk(self.state, run.items()).ok_or(Stopped)?;
                Ok(())
            }
        }
    )* };
}
dfa_eats_runs! {
    [] DfaMachine<I, S, Y, F>;
    ['d,] &'d DfaMachine<I, S, Y, F>;
}

/// A Mealy machine from a function: the state starts as a copy of the first field, and the
/// function steps it. Any step is allowed, so it requires the strongest contract. The
/// compiler rejects an iterator that declares nothing:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{iter::from_std, machines::Mealy};
/// Mealy(0, |s: &mut u32, x: u32| { *s += x; *s }).fold_wrapped(from_std([1, 2, 3]));
/// ```
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, iter::declare, machines::Mealy};
/// let ordered = declare::<Plain, _>([1, 2, 3], "a literal array");
/// assert_eq!(Mealy(0, |s: &mut u32, x: u32| { *s += x; *s }).fold_wrapped(ordered), Some(()));
/// ```
/// Each run starts from a copy of the seed, which is [`Wysiwyg`]. So one run cannot see what
/// another run did to a shared part of it. Its state is the seed's type, whatever unit that
/// type has. [`Machine::fold`] is `fold_wrapped` with the machine's own answer for no items,
/// and never a fold from the unit of the state's type.
#[derive(Clone, Copy)]
pub struct Mealy<St, F>(pub St, pub F);
impl<T, St: Wysiwyg + Clone, B, F: Fn(&mut St, T) -> B> Machine<T> for Mealy<St, F> {
    type State = St;
    type Yields = B;
    type InputContract = Strict;
    type YieldContract = Keeps;
    fn first_step(&self, t: T) -> (St, ControlFlow<(), B>) {
        let mut s = self.0.clone();
        let y = (self.1)(&mut s, t);
        (s, Continue(y))
    }
    fn next_step(&self, s: &mut St, t: T) -> ControlFlow<(), B> {
        Continue((self.1)(s, t))
    }
    fn end(&self, _: St) {}
}

/// Pairs each item with its position. It is `fold::Count` read after every item, so the two
/// differ only in the exit clause. A position is right on any prefix, and a count only at the
/// end. Positions require every item once, in order.
#[derive(Clone, Copy, Debug, Default)]
pub struct Enumerate;
impl<T> Machine<T> for Enumerate {
    type State = usize;
    type Yields = (usize, T);
    type InputContract = Strict;
    type YieldContract = Keeps;
    fn first_step(&self, t: T) -> (usize, ControlFlow<(), (usize, T)>) {
        (1, Continue((0, t)))
    }
    fn next_step(&self, n: &mut usize, t: T) -> ControlFlow<(), (usize, T)> {
        *n += 1;
        Continue((*n - 1, t))
    }
    fn end(&self, _: usize) {}
}

/// Gives each item the number of its first occurrence: x, y, x becomes (0, x), (1, y),
/// (0, x). One item again, right after itself, gets the number it already had and changes
/// nothing, so repeats are allowed.
///
/// # Laws
/// A replayed item keeps the number it already had[^p1].
///
/// [^p1]: Proved in `agda/`: `FirstSeen.ids-replay`.
#[cfg(feature = "std")]
pub struct FirstSeen<T>(P<fn() -> T>);
#[cfg(feature = "std")]
impl<T> Default for FirstSeen<T> {
    fn default() -> Self {
        FirstSeen(P)
    }
}
#[cfg(feature = "std")]
impl<T: Eq + Hash + Comonoid> Machine<T> for FirstSeen<T> {
    type State = std::collections::HashMap<T, usize>;
    type Yields = (usize, T);
    type InputContract = Needs<Idempotent, ConsistentOrder, AnyEnding, AnyExit>;
    type YieldContract = Keeps;
    fn first_step(&self, t: T) -> (Self::State, ControlFlow<(), (usize, T)>) {
        let mut seen = std::collections::HashMap::new();
        let y = self.next_step(&mut seen, t);
        (seen, y)
    }
    fn next_step(&self, seen: &mut Self::State, t: T) -> ControlFlow<(), (usize, T)> {
        let n = seen.len();
        let (key, t) = t.dup();
        Continue((*seen.entry(key).or_insert(n), t))
    }
    fn end(&self, _: Self::State) {}
}

/// Counts within each key: the n-th value of key k becomes (k, (n, value)). It holds one
/// counter per key, so the numbers do not depend on how the keys interleave.
///
/// # Laws
/// The numbers within a key respect any interleaving of the keys[^p1].
///
/// [^p1]: Proved in `agda/`: `Keyed.number-resp`.
#[cfg(feature = "std")]
pub struct PerKey<K>(P<fn() -> K>);
#[cfg(feature = "std")]
impl<K> Default for PerKey<K> {
    fn default() -> Self {
        PerKey(P)
    }
}
#[cfg(feature = "std")]
impl<K: Eq + Hash + Comonoid, V> Machine<(K, V)> for PerKey<K> {
    type State = std::collections::HashMap<K, usize>;
    type Yields = (K, (usize, V));
    type InputContract = Needs<RepeatsMatter, Per<AnyOrder, ConsistentOrder>, AnyEnding, AnyExit>;
    type YieldContract = Keeps;
    fn first_step(&self, t: (K, V)) -> (Self::State, ControlFlow<(), Self::Yields>) {
        let mut counts = std::collections::HashMap::new();
        let y = self.next_step(&mut counts, t);
        (counts, y)
    }
    fn next_step(&self, counts: &mut Self::State, (k, v): (K, V)) -> ControlFlow<(), Self::Yields> {
        let (key, k) = k.dup();
        let n = counts.entry(key).or_insert(0);
        *n += 1;
        Continue((k, (*n - 1, v)))
    }
    fn end(&self, _: Self::State) {}
}

/// The first `n` items. A machine learns it is done only when the next item arrives, so this
/// one reads item n + 1 and drops it. `iter::Iterator::take` reads exactly `n`. It may stop
/// early, so its input must allow an early stop. It stops, so its yields end ([`Takes`]), and
/// a fold of it, or of it then a fold, reads a stream that never ends.
#[derive(Clone, Copy, Debug)]
pub struct Take(pub usize);
impl<T> Machine<T> for Take {
    type State = usize;
    type Yields = T;
    type InputContract = Needs<RepeatsMatter, ConsistentOrder, AnyEnding, CanExitEarly>;
    type YieldContract = Takes;
    fn first_step(&self, t: T) -> (usize, ControlFlow<(), T>) {
        let mut taken = 0;
        let y = self.next_step(&mut taken, t);
        (taken, y)
    }
    fn next_step(&self, taken: &mut usize, t: T) -> ControlFlow<(), T> {
        if *taken == self.0 {
            return Break(());
        }
        *taken += 1;
        Continue(t)
    }
    fn end(&self, _: usize) {}
}

/// What two machines side by side give for one item: what one gave, what the other gave, or
/// both. It is never neither, because when neither gives, both have stopped.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum These<A, B> {
    /// Only the first part gave a value; the second has stopped.
    This(A),
    /// Only the second part gave a value; the first has stopped.
    That(B),
    /// Both gave.
    Both(A, B),
}
impl<A, B> These<A, B> {
    /// Gives what each part gave, as two options. They are never both `None`.
    pub fn options(self) -> (Option<A>, Option<B>) {
        match self {
            These::This(a) => (Some(a), None),
            These::That(b) => (None, Some(b)),
            These::Both(a, b) => (Some(a), Some(b)),
        }
    }
    /// Gives two options as one of these, or `None` where neither part gave a value.
    fn of(a: Option<A>, b: Option<B>) -> Option<Self> {
        match (a, b) {
            (Some(a), Some(b)) => Some(These::Both(a, b)),
            (Some(a), None) => Some(These::This(a)),
            (None, Some(b)) => Some(These::That(b)),
            (None, None) => None,
        }
    }
}

/// Two machines on one stream, each given its own copy of every item: the product of the
/// arrow vocabulary. The items are [`Comonoid`] and [`Wysiwyg`], so neither machine sees what
/// the other does to its copy. A `Comonoid` type can copy a value on purpose. A copy that
/// shares a cell lets one part change what the other holds, and is refused:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{cell::Cell, fold::FoldFrom, machines::Pair, rc::Rc};
/// let cell = Rc::new(Cell::new(0u32));
/// let held = FoldFrom::<Vec<Rc<Cell<u32>>>>::unit();
/// // error: `Rc<Cell<u32>>` must show only what it holds: nothing seen through `&` may change
/// let _ = vec![Rc::clone(&cell)].into_iter().through(Pair(held, held)).count();
/// ```
///
/// It requires what both parts require. Each step gives what both parts give ([`These`]: a
/// part that has stopped gives nothing). It stops when both parts have stopped, and its final
/// value is both final values.
///
/// It stops when both parts have stopped, so the compiler rejects a server after it. The
/// server reads a stream that ended when the pair stopped.
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// # use ::machines::mtd::{execution::*, fold::take_first, iter::forever, machines::{After, Folds, Pair, Stops, Take}};
/// # use ::machines::mtd::ops::ControlFlow::{self, Continue};
/// # struct Server;
/// # impl<Y> Machine<Y, u32> for Server {
/// #     type State = u32;
/// #     type Yields = ();
/// #     type InputContract = Needs<Idempotent, AnyOrder, NeverEnds, CanExitEarly>;
/// #     type YieldContract = After<Folds, Stops>;
/// #     fn first_step(&self, _: Y) -> (u32, ControlFlow<(), ()>) { (1, Continue(())) }
/// #     fn next_step(&self, s: &mut u32, _: Y) -> ControlFlow<(), ()> { *s += 1; Continue(()) }
/// #     fn end(&self, s: u32) -> u32 { s }
/// # }
/// let naturals = forever(0u32, |n| (n, n.wrapping_add(1)), "the n-th item comes from n alone; `wrapping_add` cannot panic, so it never ends");
/// // error: no stream meets this consumer's finiteness clause (`Refused`)
/// let _ = Pair(take_first(), Take(2)).then(Server).fold_wrapped(naturals);
/// ```
/// It yields while either part yields. So a server beside a summary, over a stream that never
/// ends, goes on yielding until the server stops, and the summary's yields never end. The
/// compiler rejects a read of the pair to the end, as it rejects a read of the summary
/// alone.
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// # use ::machines::mtd::{execution::*, fold::count, iter::forever, machines::{After, Folds, Pair, Stops}};
/// # use ::machines::mtd::ops::ControlFlow::{self, Break, Continue};
/// # struct Server;
/// # impl Machine<u32, u32> for Server {
/// #     type State = u32;
/// #     type Yields = ();
/// #     type InputContract = Needs<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>;
/// #     type YieldContract = After<Folds, Stops>;
/// #     fn first_step(&self, n: u32) -> (u32, ControlFlow<(), ()>) { (n, Continue(())) }
/// #     fn next_step(&self, s: &mut u32, n: u32) -> ControlFlow<(), ()> { if n == 0 { Break(()) } else { *s += n; Continue(()) } }
/// #     fn end(&self, s: u32) -> u32 { s }
/// # }
/// let requests = forever(1u32, |n| (n, n.wrapping_add(1)), "the n-th request comes from n alone; `wrapping_add` cannot panic, so it never ends");
/// // error: this stream may give items for ever, and this consumer reads to the end
/// let _ = Pair(Server, count()).fold_wrapped(requests);
/// ```
/// Beside a part that stops, a reader may read it to the end ([`Longer`]):
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// # use ::machines::mtd::{execution::*, fold::take_first, iter::forever, machines::{After, Folds, Pair, Stops}};
/// # use ::machines::mtd::ops::ControlFlow::{self, Break, Continue};
/// # struct Server;
/// # impl Machine<u32, u32> for Server {
/// #     type State = u32;
/// #     type Yields = ();
/// #     type InputContract = Needs<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>;
/// #     type YieldContract = After<Folds, Stops>;
/// #     fn first_step(&self, n: u32) -> (u32, ControlFlow<(), ()>) { (n, Continue(())) }
/// #     fn next_step(&self, s: &mut u32, n: u32) -> ControlFlow<(), ()> { if n == 3 { Break(()) } else { *s += n; Continue(()) } }
/// #     fn end(&self, s: u32) -> u32 { s }
/// # }
/// let requests = forever(1u32, |n| (n, n.wrapping_add(1)), "the n-th request comes from n alone; `wrapping_add` cannot panic, so it never ends");
/// assert_eq!(Pair(Server, take_first()).fold_wrapped(requests), Some((1 + 2, 1)));
/// ```
/// Over a stream that ends, the server's own requirement rejects the pair:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// # use ::machines::mtd::{execution::*, fold::count, machines::{After, Folds, Pair, Stops}};
/// # use ::machines::mtd::ops::ControlFlow::{self, Break, Continue};
/// # struct Server;
/// # impl Machine<u32, u32> for Server {
/// #     type State = u32;
/// #     type Yields = ();
/// #     type InputContract = Needs<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>;
/// #     type YieldContract = After<Folds, Stops>;
/// #     fn first_step(&self, n: u32) -> (u32, ControlFlow<(), ()>) { (n, Continue(())) }
/// #     fn next_step(&self, s: &mut u32, n: u32) -> ControlFlow<(), ()> { if n == 0 { Break(()) } else { *s += n; Continue(()) } }
/// #     fn end(&self, s: u32) -> u32 { s }
/// # }
/// // error: this stream may end, and this consumer needs one that never ends
/// let _ = Pair(Server, count()).fold_wrapped(vec![3u32, 0]);
/// ```
/// Its yields give what both parts give together ([`Both`]). Where both parts may be cut
/// short, so may the pair:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::machines::{Echo, Pair};
/// let pairs = vec![3u32, 1, 4].into_iter().through(Pair(Echo, Echo));
/// assert_eq!(pairs.take(2).count(), 2);
/// ```
/// Where a part is a fold, a reader must read the pair's yields whole:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{fold::sum, machines::{Echo, Pair}};
/// let mut t = vec![3u32, 1, 4].into_iter().through(Pair(sum::<u32>(), Echo));
/// // error: only the whole of this stream is an answer, and this consumer reads part of it
/// let _ = t.by_ref().take(1).count();
/// ```
#[derive(Clone, Copy, Debug)]
pub struct Pair<A, B>(pub A, pub B);
impl<T: Comonoid + Wysiwyg, FA, FB, A: Machine<T, FA>, B: Machine<T, FB>> Machine<T, (FA, FB)>
    for Pair<A, B>
where
    A::InputContract: Stricter<B::InputContract>,
    <A::InputContract as Stricter<B::InputContract>>::Out: Clauses,
{
    type State = (Stoppable<A::State>, Stoppable<B::State>);
    type Yields = These<A::Yields, B::Yields>;
    type InputContract = <A::InputContract as Stricter<B::InputContract>>::Out;
    /// One pair per item, not keyed by the old key ([`Rekeys`]). It gives what both parts'
    /// yields give together ([`Both`]), and it yields while either part yields ([`Longer`]).
    type YieldContract = After<
        EndsAs<
            Both<A::YieldContract, B::YieldContract>,
            Longer<A::YieldContract, B::YieldContract>,
        >,
        Rekeys,
    >;
    fn first_step(&self, t: T) -> (Self::State, ControlFlow<(), Self::Yields>) {
        let (t1, t2) = t.dup();
        let (a, fa) = self.0.first_step(t1);
        let (b, fb) = self.1.first_step(t2);
        let state = (
            Stoppable {
                state: a,
                stopped: fa.is_break(),
            },
            Stoppable {
                state: b,
                stopped: fb.is_break(),
            },
        );
        let flow = match These::of(continued(fa), continued(fb)) {
            Some(these) => Continue(these),
            None => Break(()),
        };
        (state, flow)
    }
    fn next_step(&self, (a, b): &mut Self::State, t: T) -> ControlFlow<(), Self::Yields> {
        let (t1, t2) = t.dup();
        let ya = step_started(&self.0, a, t1);
        let yb = step_started(&self.1, b, t2);
        match These::of(ya, yb) {
            Some(these) => Continue(these),
            None => Break(()),
        }
    }
    fn end(&self, (a, b): Self::State) -> (FA, FB) {
        (self.0.end(a.state), self.1.end(b.state))
    }
}
/// What a step gave, where it went on.
fn continued<Y>(flow: ControlFlow<(), Y>) -> Option<Y> {
    match flow {
        Continue(y) => Some(y),
        Break(()) => None,
    }
}
/// One step of a started machine, which may have stopped already.
fn step_started<T, F, M: Machine<T, F>>(
    m: &M,
    lane: &mut Stoppable<M::State>,
    t: T,
) -> Option<M::Yields> {
    if lane.stopped {
        return None;
    }
    match m.next_step(&mut lane.state, t) {
        Continue(y) => Some(y),
        Break(()) => {
            lane.stopped = true;
            None
        }
    }
}

/// Which of two merged streams an item came from.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Side {
    /// The first stream.
    Left,
    /// The second stream.
    Right,
}
impl Side {
    /// The other side.
    pub fn other(self) -> Side {
        match self {
            Side::Left => Side::Right,
            Side::Right => Side::Left,
        }
    }
}
impl StableEq for Side {}
impl StableOrd for Side {}

/// One state per key, all stepped by the one machine it holds. A key whose machine stopped
/// is skipped and gives `None`, and the other keys go on. The final value is a map of final
/// values, keyed by the first of equal keys to arrive, so keys are [`StableEq`].
///
/// The keys' items may interleave in any order, so each key's state must be its own
/// ([`Wysiwyg`]), with nothing shared between two keys:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::HashMap, execution::*, fold::FoldFrom, machines::each_key};
/// use ::machines::mtd::{cell::Cell, convert::Infallible, rc::Rc};
/// struct Digits(Rc<Cell<u32>>);
/// impl HasUnit for Digits {
///     fn unit() -> Self { Digits(Rc::new(Cell::new(0))) }
/// }
/// impl MutatedBy<(Rc<Cell<u32>>, u32)> for Digits {
///     type Contract = Strict;
///     type Error = Infallible;
///     fn try_eat(&mut self, (cell, d): (Rc<Cell<u32>>, u32)) -> Result<(), Infallible> {
///         self.0 = cell;
///         self.0.set(self.0.get() * 10 + d);
///         Ok(())
///     }
/// }
/// let shared = Rc::new(Cell::new(0));
/// let bag = HashMap::from([('a', (Rc::clone(&shared), 1)), ('b', (Rc::clone(&shared), 2))]);
/// // error: `Digits` must show only what it holds: nothing seen through `&` may change
/// let _ = bag.into_iter().through(each_key::<char, _>(FoldFrom::<Digits>::unit())).count();
/// ```
///
/// The items must be [`Wysiwyg`] too. A state that holds no cell can still write through a cell
/// in its item, and two items can share that cell:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::HashMap, execution::*, fold::FoldFrom, machines::each_key};
/// use ::machines::mtd::{cell::Cell, convert::Infallible, rc::Rc};
/// struct Last(u32);
/// impl Wysiwyg for Last {}
/// impl HasUnit for Last {
///     fn unit() -> Self { Last(0) }
/// }
/// impl MutatedBy<(Rc<Cell<u32>>, u32)> for Last {
///     type Contract = Strict;
///     type Error = Infallible;
///     fn try_eat(&mut self, (cell, d): (Rc<Cell<u32>>, u32)) -> Result<(), Infallible> {
///         cell.set(cell.get() * 10 + d);
///         self.0 = cell.get();
///         Ok(())
///     }
/// }
/// let shared = Rc::new(Cell::new(0));
/// let bag = HashMap::from([('a', (Rc::clone(&shared), 1)), ('b', (shared, 2))]);
/// // error: `Rc<Cell<u32>>` must show only what it holds: nothing seen through `&` may change
/// let _ = bag.into_iter().through(each_key::<char, _>(FoldFrom::<Last>::unit())).count();
/// ```
/// A state that holds only what it shows runs per key:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::HashMap, fold::{sum, Sum}, machines::each_key};
/// let bag = HashMap::from([('a', 1u32), ('b', 2)]);
/// let totals = each_key::<char, _>(sum::<u32>()).fold_wrapped(bag).unwrap();
/// assert_eq!((totals[&'a'], totals[&'b']), (Sum(1), Sum(2)));
/// ```
#[cfg(feature = "std")]
pub struct EachKey<K, M>(pub M, P<fn() -> K>);
/// One state per key.
#[cfg(feature = "std")]
pub fn each_key<K, M>(m: M) -> EachKey<K, M> {
    EachKey(m, P)
}
#[cfg(feature = "std")]
impl<K: StableEq + Hash + Clone, V: Wysiwyg, F, M: Machine<V, F>>
    Machine<(K, V), std::collections::HashMap<K, F>> for EachKey<K, M>
where
    M::State: Wysiwyg,
{
    type State = std::collections::HashMap<K, Stoppable<M::State>>;
    type Yields = Option<(K, M::Yields)>;
    type InputContract = Keyed<M::InputContract>;
    type YieldContract = InKey<M::YieldContract, M::InputContract>;
    fn first_step(&self, t: (K, V)) -> (Self::State, ControlFlow<(), Self::Yields>) {
        let mut states = std::collections::HashMap::new();
        let y = self.next_step(&mut states, t);
        (states, y)
    }
    fn next_step(&self, states: &mut Self::State, (k, v): (K, V)) -> ControlFlow<(), Self::Yields> {
        let (y, k) = match states.get_mut(&k) {
            Some(lane) => (step_started(&self.0, lane, v), k),
            None => {
                let mut lane = None;
                let y = step_lane(&self.0, &mut lane, v);
                match lane {
                    Some(lane) => {
                        let (key, k) = k.dup();
                        states.insert(key, lane);
                        (y, k)
                    }
                    None => (y, k),
                }
            }
        };
        Continue(y.map(|y| (k, y)))
    }
    fn end(&self, states: Self::State) -> std::collections::HashMap<K, F> {
        states
            .into_iter()
            .map(|(k, lane)| (k, self.0.end(lane.state)))
            .collect()
    }
}

/// After `merge`: `left` reads the left items, and `right` reads the right ones. It skips a
/// side that stopped. Within each side it requires what both machines require, and it
/// provides only idempotence and ending. A side that saw no item has no final value.
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{fold::sum, machines::EachSide};
/// let sides = vec![1u32, 2, 3].into_iter().merge(vec![10u32, 20]);
/// // error: only the whole of this stream is an answer, and this consumer reads part of it
/// let _ = sides.through(EachSide(sum::<u32>(), sum::<u32>())).any(|y| y.is_some());
/// ```
/// Where both sides may be cut short, so may what they yield together ([`Both`]):
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::machines::{EachSide, Echo};
/// let sides = vec![1u32, 2, 3].into_iter().merge(vec![10u32, 20]);
/// assert!(sides.through(EachSide(Echo, Echo)).any(|y| y.is_some()));
/// ```
/// The two sides' items may interleave in any order, so each side's state must be its own
/// ([`Wysiwyg`]), with nothing shared between the two:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, fold::FoldFrom, machines::EachSide};
/// use ::machines::mtd::{cell::Cell, convert::Infallible, rc::Rc};
/// struct Digits(Rc<Cell<u32>>);
/// impl HasUnit for Digits {
///     fn unit() -> Self { Digits(Rc::new(Cell::new(0))) }
/// }
/// impl MutatedBy<u32> for Digits {
///     type Contract = Strict;
///     type Error = Infallible;
///     fn try_eat(&mut self, d: u32) -> Result<(), Infallible> { self.0.set(self.0.get() * 10 + d); Ok(()) }
/// }
/// let sides = vec![1u32].into_iter().merge(vec![2u32]);
/// // error: `Digits` must show only what it holds: nothing seen through `&` may change
/// let _ = sides.through(EachSide(FoldFrom::<Digits>::unit(), FoldFrom::<Digits>::unit())).count();
/// ```
///
/// The items must be [`Wysiwyg`] too. A state that holds no cell can still write through a cell
/// in its item, and two items can share that cell:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, fold::FoldFrom, machines::EachSide};
/// use ::machines::mtd::{cell::Cell, convert::Infallible, rc::Rc};
/// struct Last(u32);
/// impl Wysiwyg for Last {}
/// impl HasUnit for Last {
///     fn unit() -> Self { Last(0) }
/// }
/// impl MutatedBy<(Rc<Cell<u32>>, u32)> for Last {
///     type Contract = Strict;
///     type Error = Infallible;
///     fn try_eat(&mut self, (cell, d): (Rc<Cell<u32>>, u32)) -> Result<(), Infallible> {
///         cell.set(cell.get() * 10 + d);
///         self.0 = cell.get();
///         Ok(())
///     }
/// }
/// let shared = Rc::new(Cell::new(0));
/// let sides = vec![(Rc::clone(&shared), 1u32)].into_iter().merge(vec![(shared, 2u32)]);
/// // error: `Rc<Cell<u32>>` must show only what it holds: nothing seen through `&` may change
/// let _ = sides.through(EachSide(FoldFrom::<Last>::unit(), FoldFrom::<Last>::unit())).count();
/// ```
#[derive(Clone, Copy, Debug)]
pub struct EachSide<L, R>(pub L, pub R);
impl<T: Wysiwyg, FL, FR, L: Machine<T, FL>, R: Machine<T, FR, Yields = L::Yields>>
    Machine<(Side, T), (Option<FL>, Option<FR>)> for EachSide<L, R>
where
    L::State: Wysiwyg,
    R::State: Wysiwyg,
    L::InputContract: Stricter<R::InputContract>,
    <L::InputContract as Stricter<R::InputContract>>::Out: Clauses,
{
    type State = (Option<Stoppable<L::State>>, Option<Stoppable<R::State>>);
    type Yields = Option<(Side, L::Yields)>;
    type InputContract = Keyed<<L::InputContract as Stricter<R::InputContract>>::Out>;
    /// What both sides' yields give together ([`Both`]), in no order across the sides
    /// ([`Unordered`]). It never stops by itself, so its yields end as its input ends
    /// ([`KeepsEnding`]).
    type YieldContract = After<KeepsEnding<Both<L::YieldContract, R::YieldContract>>, Unordered>;
    fn first_step(&self, t: (Side, T)) -> (Self::State, ControlFlow<(), Self::Yields>) {
        let mut state = (None, None);
        let y = self.next_step(&mut state, t);
        (state, y)
    }
    fn next_step(
        &self,
        (l, r): &mut Self::State,
        (side, t): (Side, T),
    ) -> ControlFlow<(), Self::Yields> {
        let y = match side {
            Side::Left => step_lane(&self.0, l, t),
            Side::Right => step_lane(&self.1, r, t),
        };
        Continue(y.map(|y| (side, y)))
    }
    fn end(&self, (l, r): Self::State) -> (Option<FL>, Option<FR>) {
        (
            l.map(|l| self.0.end(l.state)),
            r.map(|r| self.1.end(r.state)),
        )
    }
}

/// A fold per item: each item is a collection, and the machine it holds folds that
/// collection ([`Machine::fold`]). It yields the machine's answer for each item, so it is a
/// [`Map`] whose function is that fold. It requires and provides what `Map` does. Each item
/// must give what the machine requires, and each item must end:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, fold::FoldFrom, iter::declare, machines::each};
/// // A `Vec` with the list contract records the order, and these rows come in none.
/// let row = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([1u32, 2], "a literal array: each item once, and it ends; `AnyOrder` is weaker than its written order");
/// vec![row].into_iter().through(each(FoldFrom(Vec::<u32>::new())));
/// ```
/// Each answer is [`Wysiwyg`]. A row's state ends with its row, but an answer that holds a
/// cell from the row keeps it. A part after `each` that steps that cell then runs between
/// the rows, and the order of the rows shows:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{cell::Cell, fold::FoldFrom, machines::each, rc::Rc};
/// let cell = Rc::new(Cell::new(0u32));
/// let rows = vec![vec![Rc::clone(&cell)], vec![Rc::clone(&cell)]];
/// // error: `Rc<Cell<u32>>` must show only what it holds: nothing seen through `&` may change
/// let _ = rows.into_iter().through(each(FoldFrom::<Vec<Rc<Cell<u32>>>>::unit())).count();
/// ```
/// An answer that holds only values is yielded for each row:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{fold::{sum, Sum}, machines::each};
/// let rows = vec![vec![1u32, 2], vec![3]];
/// let sums: Vec<Sum<u32>> = rows.into_iter().through(each(sum::<u32>())).collect();
/// assert_eq!(sums, [Sum(3), Sum(3)]);
/// ```
/// Its machine must have an answer for no items ([`OfNothing`]). For a machine that starts
/// from its first item (`Reduce`), map each item through its `fold_wrapped`:
/// `map(|row| reduce().fold_wrapped(row))`.
///
/// The machine's final value is the yield, not a field of `Each`'s value, so `Each` names it
/// as a type parameter, which [`each`] infers.
///
/// In APL, a fold per item is the rank operator.
pub struct Each<M, F>(M, P<fn() -> F>);
/// Gives a fold per item.
pub fn each<M, F>(m: M) -> Each<M, F> {
    Each(m, P)
}
impl<I: IntoIterator, F: Wysiwyg, M: Machine<I::Item, F> + OfNothing<F>> Machine<I> for Each<M, F>
where
    I::Contract: Satisfies<M::InputContract>
        + Satisfies<<M::YieldContract as ContractMorphism>::Requires<Ends>>,
{
    type State = ();
    type Yields = F;
    type InputContract = Any;
    type YieldContract = Rekeys;
    fn first_step(&self, items: I) -> ((), ControlFlow<(), F>) {
        ((), Continue(self.0.fold(items)))
    }
    fn next_step(&self, _: &mut (), items: I) -> ControlFlow<(), F> {
        Continue(self.0.fold(items))
    }
    fn end(&self, _: ()) {}
}

/// A state that takes updates: each item is a function, applied in turn, starting from a copy
/// of the field. The field is [`Wysiwyg`] for the reason given for [`Mealy`]. Any update is
/// allowed, so it requires the strongest contract. Its answer for no updates is the seed:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, iter::declare, machines::Endo};
/// let none = declare::<Plain, _>(::std::vec::Vec::<fn(&mut u32)>::new(), "an empty vec: no items, and it ends");
/// assert_eq!(Endo(5u32).fold(none), 5);
/// ```
/// Hand a stream segments as its items, and they become ordinary items, whose order and
/// whose retries the contract checks.
///
/// # Laws
/// Every other fold is this one after a `map` of its items to updates[^p1]. That `map` is the
/// only one that gives the same fold[^p2]. `Endo` is the Cayley form of a fold:
/// `xs ↦ (s ↦ feed s xs)`. That map is a monoid homomorphism `List A → (End S)ᵒᵖ`[^p3]. In
/// general it is not an embedding: two different streams can give the same update[^p4].
///
/// [^p1]: Proved in `agda/`: `Cayley.endo-hom`.
/// [^p2]: Proved in `agda/`: `Cayley.endo-unique`.
/// [^p3]: Proved in `agda/`: `Cayley.rep-[]`, `Cayley.rep-++`.
/// [^p4]: Proved in `agda/`: `Cayley.total-not-faithful`.
#[derive(Clone, Copy, Debug)]
pub struct Endo<S>(pub S);
impl<S: Wysiwyg + Clone, F: FnOnce(&mut S)> Machine<F, S> for Endo<S> {
    type State = S;
    type Yields = ();
    type InputContract = Strict;
    type YieldContract = Folds;
    fn first_step(&self, update: F) -> (S, ControlFlow<(), ()>) {
        let mut s = self.0.clone();
        update(&mut s);
        (s, Continue(()))
    }
    fn next_step(&self, s: &mut S, update: F) -> ControlFlow<(), ()> {
        update(s);
        Continue(())
    }
    fn end(&self, s: S) -> S {
        s
    }
}
/// No updates, so the answer is the seed.
impl<S: Wysiwyg + Clone> OfNothing<S> for Endo<S> {
    fn of_nothing(&self) -> S {
        self.0.clone()
    }
}

/// The first item that passes a test. It stops at that item. A later repeat cannot matter, so
/// it requires a consistent order only, and it may stop early. Its answer is its final value,
/// and it stops once it finds an item, so its yields may end where its input never ends. It
/// searches a stream that never ends, as `filter` then `first` does, and it never returns
/// where no item passes.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{iter::forever, machines::Find};
/// let naturals = forever(0u32, |n| (n, n.wrapping_add(1)), "the n-th item comes from n alone; `wrapping_add` cannot panic, so it never ends");
/// assert_eq!(Find(|n: &u32| *n == 3).fold_wrapped(naturals), Some(Some(3)));
/// ```
/// A server after it reads a stream that ended when `Find` stopped, so the compiler rejects
/// the pair:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// # use ::machines::mtd::{execution::*, iter::forever, machines::{After, Find, Folds, Stops}};
/// # use ::machines::mtd::ops::ControlFlow::{self, Break, Continue};
/// # struct Server;
/// # impl Machine<(), u32> for Server {
/// #     type State = u32;
/// #     type Yields = ();
/// #     type InputContract = Needs<Idempotent, ConsistentOrder, NeverEnds, CanExitEarly>;
/// #     type YieldContract = After<Folds, Stops>;
/// #     fn first_step(&self, _: ()) -> (u32, ControlFlow<(), ()>) { (1, Continue(())) }
/// #     fn next_step(&self, s: &mut u32, _: ()) -> ControlFlow<(), ()> { *s += 1; Continue(()) }
/// #     fn end(&self, s: u32) -> u32 { s }
/// # }
/// let naturals = forever(0u32, |n| (n, n.wrapping_add(1)), "the n-th item comes from n alone; `wrapping_add` cannot panic, so it never ends");
/// // error: no stream meets this consumer's finiteness clause (`Refused`)
/// let _ = Find(|n: &u32| *n == 3).then(Server).fold_wrapped(naturals);
/// ```
#[derive(Clone, Copy)]
pub struct Find<F>(pub F);
impl<T, F: Fn(&T) -> bool> Machine<T, Option<T>> for Find<F> {
    type State = Option<T>;
    type Yields = ();
    type InputContract = Needs<Idempotent, ConsistentOrder, AnyEnding, CanExitEarly>;
    type YieldContract = After<Folds, Stops>;
    fn first_step(&self, t: T) -> (Option<T>, ControlFlow<(), ()>) {
        let mut found = None;
        let flow = self.next_step(&mut found, t);
        (found, flow)
    }
    fn next_step(&self, found: &mut Option<T>, t: T) -> ControlFlow<(), ()> {
        if found.is_none() && (self.0)(&t) {
            *found = Some(t);
        }
        match found {
            Some(_) => Break(()),
            None => Continue(()),
        }
    }
    fn end(&self, found: Option<T>) -> Option<T> {
        found
    }
}

/// A machine with two inputs that chooses which one it reads next. Its reading order comes
/// from what it has seen, not from when items arrive, so it is consistent when both inputs
/// are consistent.
/// * `start` makes the state before any item, because the tee chooses the first side;
/// * `wants` gives the side to read next;
/// * `left(None)` or `right(None)` means that side has ended. The tee must not want an ended
///   side again, and when both sides have ended, it ends.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a tee that reads `{L}` and `{R}`",
    label = "`through_tee` takes a machine with two inputs",
    note = "two sorted streams into one: `merge_sorted`; both sides in no declared order, each with its side: `merge`, then `through(EachSide(left, right))`"
)]
pub trait Tee<L, R, Footnote = ()> {
    /// The tee keeps one value of this type between items.
    type State;
    /// Each step gives one value of this type.
    type Yields;
    /// What the tee requires of the left input.
    type Left: Clauses;
    /// What the tee requires of the right input.
    type Right: Clauses;
    /// What its yields provide when its two inputs together provide `G`
    /// (`execution::Interleaved`).
    type Provides<G: Clauses>: Clauses;
    /// Makes the state before any item.
    fn start(&self) -> Self::State;
    /// Gives the side to read next.
    fn wants(&self, state: &Self::State) -> Side;
    /// Takes one left item, or the news that the left side ended.
    fn left(&self, state: &mut Self::State, l: Option<L>) -> ControlFlow<(), Self::Yields>;
    /// Takes one right item, or the news that the right side ended.
    fn right(&self, state: &mut Self::State, r: Option<R>) -> ControlFlow<(), Self::Yields>;
    /// Ends the tee, after both inputs ran out or after it stopped.
    fn end(&self, state: Self::State) -> Footnote;
}

/// The tee behind `merge_sorted`: it gives the smaller head, and the left one at a tie. It
/// holds at most one item from each side, and it gives every item before both sides have
/// ended.
#[derive(Clone, Copy, Debug, Default)]
pub struct MergeSorted;
/// The heads [`MergeSorted`] holds.
#[doc(hidden)]
pub struct MergeHeads<T> {
    left: Option<T>,
    right: Option<T>,
    left_ended: bool,
    right_ended: bool,
}
impl<T: StableOrd> MergeHeads<T> {
    fn ready(&mut self) -> Option<T> {
        match (&self.left, &self.right) {
            (Some(l), Some(r)) => {
                if l <= r {
                    self.left.take()
                } else {
                    self.right.take()
                }
            }
            (Some(_), None) if self.right_ended => self.left.take(),
            (None, Some(_)) if self.left_ended => self.right.take(),
            _ => None,
        }
    }
}
impl<T: StableOrd> Tee<T, T> for MergeSorted {
    type State = MergeHeads<T>;
    type Yields = Option<T>;
    type Left = Needs<Idempotent, ConsistentOrder, AnyEnding, AnyExit>;
    type Right = Needs<Idempotent, ConsistentOrder, AnyEnding, AnyExit>;
    type Provides<G: Clauses> = G;
    fn start(&self) -> MergeHeads<T> {
        MergeHeads {
            left: None,
            right: None,
            left_ended: false,
            right_ended: false,
        }
    }
    fn wants(&self, s: &MergeHeads<T>) -> Side {
        if s.left.is_none() && !s.left_ended {
            Side::Left
        } else {
            Side::Right
        }
    }
    fn left(&self, s: &mut MergeHeads<T>, l: Option<T>) -> ControlFlow<(), Option<T>> {
        match l {
            Some(t) => s.left = Some(t),
            None => s.left_ended = true,
        }
        Continue(s.ready())
    }
    fn right(&self, s: &mut MergeHeads<T>, r: Option<T>) -> ControlFlow<(), Option<T>> {
        match r {
            Some(t) => s.right = Some(t),
            None => s.right_ended = true,
        }
        Continue(s.ready())
    }
    fn end(&self, _: MergeHeads<T>) {}
}

// std's containers and texts as states. A std container claims nothing afterwards, because
// it has no contract, so it requires nothing. The replacement types in `collections` carry
// what they took. A set's own order must be the same in every session (`StableOrd`). A text
// records the order and the number of its pieces, and reading it back provides `Text`, so it
// requires the strongest contract.
impl<T> HasUnit for Vec<T> {
    fn unit() -> Self {
        Vec::new()
    }
}
impl<T> MutatedBy<T> for Vec<T> {
    type Contract = Any;
    type Error = Infallible;
    fn try_eat(&mut self, t: T) -> Result<(), Infallible> {
        self.push(t);
        Ok(())
    }
}
impl HasUnit for String {
    fn unit() -> Self {
        String::new()
    }
}
/// A text takes pieces of text: `char`s, `&char`s, `&str`s, `String`s, `Box<str>`s and
/// `Cow<str>`s, as std's `String: FromIterator` does.
macro_rules! text_state {
    ($($piece:ty => |$s:ident, $p:ident| $eat:expr;)*) => { $(
        impl<'a> MutatedBy<$piece> for String {
            type Contract = Strict;
            type Error = Infallible;
            fn try_eat(&mut self, $p: $piece) -> Result<(), Infallible> {
                let $s = self;
                $eat;
                Ok(())
            }
        }
    )* };
}
text_state! {
    char => |s, c| s.push(c);
    &'a char => |s, c| s.push(*c);
    &'a str => |s, p| s.push_str(p);
    String => |s, p| s.push_str(&p);
    Box<str> => |s, p| s.push_str(&p);
    alloc::borrow::Cow<'a, str> => |s, p| s.push_str(&p);
}
#[cfg(feature = "std")]
impl HasUnit for std::ffi::OsString {
    fn unit() -> Self {
        std::ffi::OsString::new()
    }
}
#[cfg(feature = "std")]
macro_rules! text_state_os {
    ($($piece:ty => |$s:ident, $p:ident| $eat:expr;)*) => { $(
        /// An OS string takes OS strings, as std's `OsString: FromIterator` does.
        impl<'a> MutatedBy<$piece> for std::ffi::OsString {
            type Contract = Strict;
            type Error = Infallible;
            fn try_eat(&mut self, $p: $piece) -> Result<(), Infallible> {
                let $s = self;
                $eat;
                Ok(())
            }
        }
    )* };
}
#[cfg(feature = "std")]
text_state_os! {
    std::ffi::OsString => |s, p| s.push(p);
    &'a std::ffi::OsStr => |s, p| s.push(p);
    alloc::borrow::Cow<'a, std::ffi::OsStr> => |s, p| s.push(p);
}
#[cfg(feature = "std")]
impl HasUnit for std::path::PathBuf {
    fn unit() -> Self {
        std::path::PathBuf::new()
    }
}
/// A path takes its components in order, as std's `PathBuf: FromIterator` does.
#[cfg(feature = "std")]
impl<P: AsRef<std::path::Path>> MutatedBy<P> for std::path::PathBuf {
    type Contract = Strict;
    type Error = Infallible;
    fn try_eat(&mut self, p: P) -> Result<(), Infallible> {
        self.push(p);
        Ok(())
    }
}

// std's sinks as states. A formatter is only ever lent, because other code wrote to it
// before and writes to it after. So a fold writes into it in place (`items.try_fold(f)`), and
// it has no unit. Its order is its content, so it requires `Strict`.
macro_rules! formatter_eats {
    ($($piece:ty => |$f:ident, $p:ident| $eat:expr;)*) => { $(
        impl<'a> MutatedBy<$piece> for core::fmt::Formatter<'_> {
            type Contract = Strict;
            type Error = core::fmt::Error;
            fn try_eat(&mut self, $p: $piece) -> core::fmt::Result {
                let $f = self;
                $eat
            }
        }
    )* };
}
formatter_eats! {
    &'a str => |f, p| f.write_str(p);
    char => |f, c| core::fmt::Write::write_char(f, c);
    core::fmt::Arguments<'a> => |f, a| f.write_fmt(a);
}

#[cfg(feature = "std")]
impl<T> HasUnit for std::collections::HashSet<T> {
    fn unit() -> Self {
        std::collections::HashSet::new()
    }
}
/// A set ignores order and repeats. Its own iteration order is not part of its value. It
/// keeps the first of equal items, so they must be [`StableEq`].
#[cfg(feature = "std")]
impl<T: StableEq + Hash> MutatedBy<T> for std::collections::HashSet<T> {
    type Contract = Needs<Idempotent, AnyOrder, AnyEnding, AnyExit>;
    type Error = Infallible;
    fn try_eat(&mut self, t: T) -> Result<(), Infallible> {
        self.insert(t);
        Ok(())
    }
}
impl<T: StableOrd> HasUnit for BTreeSet<T> {
    fn unit() -> Self {
        BTreeSet::new()
    }
}
impl<T: StableOrd> MutatedBy<T> for BTreeSet<T> {
    type Contract = Any;
    type Error = Infallible;
    fn try_eat(&mut self, t: T) -> Result<(), Infallible> {
        self.insert(t);
        Ok(())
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
    use crate::fold::Count;
    use crate::iter::{declare, from_std};
    use alloc::vec;

    /// How a machine's yields end over a stream that never ends.
    type EndsOver<M, T, F> = <<<M as Machine<T, F>>::YieldContract as ContractMorphism>::Provides<
        Provides<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>,
    > as Clauses>::Finiteness;
    fn same<A>(_: P<A>, _: P<A>) {}

    /// `Both` gives the meet of two yields, and pulls a requirement back to the meet of the
    /// two requirements.
    #[test]
    fn both_is_the_meet_of_two_morphisms() {
        fn meets<G: Satisfies<N>, N>() {}
        fn same<A>(_: P<A>, _: P<A>) {}
        type Pr<M, G> = <M as ContractMorphism>::Provides<G>;
        type Rq<M, N> = <M as ContractMorphism>::Requires<N>;
        // A fold beside an echo: read whole; a take beside an echo over an endless stream: the
        // meet of their endings.
        same(
            P::<Pr<Both<Folds, Keeps>, Plain>>,
            P::<WithExit<Plain, MustFinish>>,
        );
        type Endless = Provides<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>;
        same(
            P::<Pr<Both<Takes, Keeps>, Endless>>,
            P::<Provides<RepeatsMatter, ConsistentOrder, NeverStalls, CanExitEarly>>,
        );
        // Pulled back: a reader that stops early refuses a fold on either side.
        same(
            P::<<Rq<Both<Folds, Keeps>, MayStop<Idempotent, AnyOrder>> as Clauses>::ExitPolicy>,
            P::<Refused>,
        );
        meets::<Endless, Rq<Both<Takes, Takes>, Ends>>();
    }
    type WithExit<G, E> = Execution<
        <G as Clauses>::Idempotence,
        <G as Clauses>::Consistency,
        <G as Clauses>::Finiteness,
        E,
    >;

    /// A machine whose step can `Break` does not say its yields never end; one that never
    /// stops does not say they end.
    #[test]
    fn a_machine_that_may_stop_says_its_yields_may_end() {
        same::<EndsOver<DfaMachine<u8, u8, u8, u8>, u8, u8>>(P, P::<EndsOrStalls>);
        same::<EndsOver<Find<fn(&u8) -> bool>, u8, Option<u8>>>(P, P::<EndsOrStalls>);
        same::<EndsOver<Pair<Take, Take>, u8, ((), ())>>(P, P::<AlwaysEnds>);
        same::<EndsOver<Pair<Take, Echo>, u8, ((), ())>>(P, P::<NeverEnds>);
        same::<EndsOver<crate::scan::Running<crate::fold::TakeFirst>, u8, u8>>(P, P::<AlwaysEnds>);
        same::<EndsOver<crate::scan::Running<Count>, u8, usize>>(P, P::<NeverEnds>);
        same::<EndsOver<ErrorsInto<Take, Count>, Result<u8, u8>, Result<(), usize>>>(
            P,
            P::<NeverEnds>,
        );
    }

    /// A value below `K`: a small finite state for the tables below.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct Small<const K: usize>(u8);
    impl<const K: usize> Wysiwyg for Small<K> {}
    impl<const K: usize> Finite for Small<K> {
        const N: usize = K;
        fn index(self) -> usize {
            usize::from(self.0)
        }
        fn from_index(i: usize) -> Self {
            Small(i as u8)
        }
    }

    /// Calls `check` on every word over `alphabet` up to length `n`, shortest first, and
    /// gives how many.
    fn every_word(alphabet: &[u8], n: u32, check: impl Fn(&[u8])) -> usize {
        use crate::iter::Iterator as It;
        let k = alphabet.len();
        let words = It::flat_map(0..=n, move |len| {
            It::map(0..k.pow(len), move |w| {
                It::collect::<Vec<u8>>(It::map(0..len, |i| alphabet[w / k.pow(i) % k]))
            })
        });
        It::count(It::map(words, |w| check(&w)))
    }
    /// A word, under the list contract.
    fn word(
        w: &[u8],
    ) -> impl crate::iter::Iterator<Item = u8, Contract = crate::execution::Plain> + '_ {
        Seq::<u8, crate::execution::Plain>::declare(
            w,
            "a byte slice: each byte once, in its written order, and it ends",
        )
        .iter()
        .copied()
    }

    /// A small lexer: 0 between, 1 ident-start, 2 ident, 3 int-start, 4 int, 5 dot, 6 frac,
    /// 7 junk. Classes: space, digit, alpha, dot, other.
    fn lexer_class(b: u8) -> u8 {
        match b {
            b' ' | b'\n' => 0,
            b'0'..=b'9' => 1,
            b'a'..=b'z' | b'_' => 2,
            b'.' => 3,
            _ => 4,
        }
    }
    fn lexer_step(s: u32, c: u8) -> u32 {
        match (s, c) {
            (_, 0) => 0,
            (0, 1) => 3,
            (0, 2) => 1,
            (0, _) => 0,
            (1 | 2, 1 | 2) => 2,
            (1 | 2, _) => 0,
            (3 | 4, 1) => 4,
            (3 | 4, 3) => 5,
            (3 | 4, 2) => 7,
            (3 | 4, _) => 0,
            (5 | 6, 1) => 6,
            (5 | 6, 2) => 7,
            (5 | 6, _) => 0,
            _ => 7,
        }
    }
    /// The lexer's state after a byte.
    fn lexed(s: Small<8>, b: u8) -> Small<8> {
        Small(lexer_step(u32::from(s.0), lexer_class(b)) as u8)
    }
    /// Its readout: a token starts here.
    fn starts(s: Small<8>) -> bool {
        s.0 == 1 || s.0 == 3
    }
    /// The lexer as a Moore machine: each step yields the readout of the state after it.
    fn moore(s: Small<8>, b: u8) -> (Small<8>, ControlFlow<(), bool>) {
        let t = lexed(s, b);
        (t, Continue(starts(t)))
    }
    /// The lexer with junk absorbing and stopping: a `Break` cell is the dead state.
    fn sticky(s: Small<8>, b: u8) -> (Small<8>, ControlFlow<(), u8>) {
        match lexed(s, b) {
            _ if s.0 == 7 => (s, Break(())),
            Small(7) => (Small(7), Break(())),
            t => (t, Continue(t.0)),
        }
    }

    #[test]
    fn dfa_agrees_with_its_functions() {
        let dfa = DfaMachine::tabulate(Small(0), moore, starts);
        // Every input up to length 4 over one byte of each class, plus a junk byte.
        let checked = every_word(b" 7a.#", 4, |bytes| {
            // The oracle is std's fold: independent of the crate's driver.
            #[allow(clippy::disallowed_methods)]
            let by_fn = bytes.iter().fold(Small(0), |s, &b| lexed(s, b));
            let mut at = (&dfa).start_at(dfa.start());
            let ate = at.try_eat(Seq::<u8, crate::execution::Plain>::declare(
                bytes,
                "a test word",
            ));
            assert_eq!((ate, at.open().1), (Ok(()), by_fn), "{bytes:?}");
            assert_eq!(dfa.fold(word(bytes)), starts(by_fn), "{bytes:?}");
            #[allow(clippy::disallowed_methods)]
            let readouts: Vec<bool> = bytes
                .iter()
                .scan(Small(0), |s, &b| {
                    *s = lexed(*s, b);
                    Some(starts(*s))
                })
                .collect();
            let seen: Vec<bool> = word(bytes).through(&dfa).collect();
            assert_eq!(seen, readouts, "{bytes:?}");
        });
        assert_eq!(checked, 1 + 5 + 25 + 125 + 625);
    }

    #[test]
    fn a_break_cell_stops_the_run() {
        let dfa = DfaMachine::tabulate(Small(0), sticky, |s| s);
        // '1' enters 3 (yielded); 'a' enters 7, a `Break` cell: the run stops there.
        let seen: Vec<u8> = word(b"1a x").through(&dfa).collect();
        assert_eq!(seen, vec![3]);
        assert_eq!(dfa.fold(word(b"1a x")), Small(7));
    }

    /// Law: the table is the function, on all of `S × I`; first step and no items too.
    #[test]
    fn table_is_the_function_on_every_cell() {
        use crate::iter::Iterator as It;
        let dfa = DfaMachine::tabulate(Small(0), sticky, |s| s.0 * 2);
        let cells = It::count(It::map(0..8 * 256usize, |k| {
            let (s, b) = (Small::<8>::from_index(k / 256), u8::from_index(k % 256));
            let mut t = s;
            let flow = dfa.next_step(&mut t, b);
            assert_eq!((t, flow), sticky(s, b), "{s:?} {b}");
            assert_eq!(dfa.end(s), s.0 * 2);
        }));
        assert_eq!(cells, 2048);
        assert_eq!(dfa.first_step(b'7'), sticky(Small(0), b'7'));
        assert_eq!(dfa.of_nothing(), 0);
    }

    /// Law: the derived classes are the kernel of `i ↦ (s ↦ step(s, i))`.
    #[test]
    fn derived_classes_are_the_kernel() {
        use crate::iter::Iterator as It;
        let dfa = DfaMachine::tabulate(Small(0), sticky, |s| s);
        let same_column = |i: u8, j: u8| {
            It::all(&mut (0..8usize), |s| {
                let s = Small::<8>::from_index(s);
                sticky(s, i) == sticky(s, j)
            })
        };
        let pairs = It::count(It::map(0..256 * 256usize, |k| {
            let (i, j) = ((k / 256) as u8, (k % 256) as u8);
            assert_eq!(dfa.class(i) == dfa.class(j), same_column(i, j), "{i} {j}");
        }));
        assert_eq!(pairs, 65536);
        // Coarser than the hand classing: with junk absorbing, a space and an `other` byte
        // step alike from every state, so the lexer's five classes are four.
        assert_eq!(It::max(It::map(0..=255u8, |b| dfa.class(b))), Some(3));
        // Without it, junk ends at a space and not at an `other`: the hand five, found.
        let moore_dfa = DfaMachine::tabulate(Small(0), moore, starts);
        assert!(It::all(&mut (0..256 * 256usize), |k| {
            let (i, j) = ((k / 256) as u8, (k % 256) as u8);
            (moore_dfa.class(i) == moore_dfa.class(j)) == (lexer_class(i) == lexer_class(j))
        }));
    }

    /// Law: resuming at the state after `xs` and reading `ys` is reading `xs ++ ys`. The
    /// yields are those over `xs`, then those after it (the Mealy trace). The final value is
    /// one value.
    #[test]
    fn resume_composes() {
        let dfa = DfaMachine::tabulate(Small(0), moore, |s| s);
        let pairs = every_word(b" 7a.#", 3, |xs| {
            let checked = every_word(b" 7a.#", 3, |ys| {
                // The oracle's words, joined by std.
                #[allow(clippy::disallowed_methods)]
                let all = [xs, ys].concat();
                #[allow(clippy::disallowed_methods)]
                let after_xs = xs.iter().fold(Small(0), |s, &b| lexed(s, b));
                let whole: Vec<bool> = word(&all).through(&dfa).collect();
                let first: Vec<bool> = word(xs).through(&dfa).collect();
                let rest: Vec<bool> = word(ys).through((&dfa).start_at(after_xs)).collect();
                #[allow(clippy::disallowed_methods)]
                let joined = [first, rest].concat();
                assert_eq!(whole, joined, "{xs:?} {ys:?}");
                let resumed = (&dfa).start_at(after_xs).fold_wrapped(word(ys));
                assert_eq!(
                    resumed.unwrap_or(after_xs),
                    dfa.fold(word(&all)),
                    "{xs:?} {ys:?}"
                );
            });
            assert_eq!(checked, 156);
        });
        assert_eq!(pairs, 156);
    }

    /// Counts `a`s mod 3, yielding the count; `#` resets it, or stops it at 2.
    fn counter() -> DfaMachine<u8, Small<3>, Small<3>, Small<3>> {
        DfaMachine::tabulate(
            Small(0),
            |Small(t), b| match b {
                b'a' => (Small((t + 1) % 3), Continue(Small((t + 1) % 3))),
                b'#' if t == 2 => (Small(t), Break(())),
                b'#' => (Small(0), Continue(Small(0))),
                _ => (Small(t), Continue(Small(t))),
            },
            |t| t,
        )
    }
    /// Flips on a 0; stops on a 2 when flipped.
    fn flipper() -> DfaMachine<Small<3>, bool, u8, bool> {
        DfaMachine::tabulate(
            false,
            |f, Small(y)| match (f, y) {
                (true, 2) => (f, Break(())),
                (_, 0) => (!f, Continue(10 + u8::from(!f))),
                _ => (f, Continue(y + 2 * u8::from(f))),
            },
            |f| f,
        )
    }
    /// The parity of the `b`s; a `c` stops it when odd.
    fn parity() -> DfaMachine<u8, bool, bool, bool> {
        DfaMachine::tabulate(
            false,
            |p, b| match b {
                b'b' => (!p, Continue(!p)),
                b'c' if p => (p, Break(())),
                _ => (p, Continue(p)),
            },
            |p| p,
        )
    }

    /// Law: `of(&m, s)` is `m.start_at(s)`; so a `Then` or `Pair` of DFAs tabulated is the
    /// composite, on every word up to length 6 over four bytes.
    #[test]
    fn tabulation_is_closed_under_then_and_pair() {
        let (a, b, c) = (counter(), flipper(), parity());
        let then = Then(&a, &b);
        let one = DfaMachine::of(&then, (a.start(), None));
        let pair = Pair(&a, &c);
        let two = DfaMachine::of(
            &pair,
            (Stoppable::new(a.start()), Stoppable::new(c.start())),
        );
        let words = every_word(b"ab#c", 6, |w| {
            let by_then: Vec<u8> = word(w).through(&then).collect();
            let by_one: Vec<u8> = word(w).through(&one).collect();
            assert_eq!(by_then, by_one, "{w:?}");
            assert_eq!(
                then.fold_wrapped(word(w)),
                one.fold_wrapped(word(w)),
                "{w:?}"
            );
            let by_pair: Vec<These<Small<3>, bool>> = word(w).through(&pair).collect();
            let by_two: Vec<These<Small<3>, bool>> = word(w).through(&two).collect();
            assert_eq!(by_pair, by_two, "{w:?}");
            assert_eq!(
                pair.fold_wrapped(word(w)),
                two.fold_wrapped(word(w)),
                "{w:?}"
            );
        });
        assert_eq!(words, 5461);
        assert_eq!(
            (one.of_nothing(), two.of_nothing()),
            (then.of_nothing(), pair.of_nothing())
        );
        // A stop is reached: `#` at 2 stops the counter, and so the composite.
        let stopped: Vec<u8> = word(b"aa#a").through(&one).collect();
        assert_eq!(stopped.len(), 2);
    }

    /// A block of items is taken as its items in order (`Action.feed-++`). A block with an
    /// item that stops the machine is refused untouched, so the state is the state before the
    /// block.
    #[test]
    fn eating_runs_is_eating_items() {
        let a = counter();
        let runs = every_word(b"ab#c", 6, |w| {
            // The oracle: the machine's own steps, by std's fold; where it stops, if it does.
            #[allow(clippy::disallowed_methods)]
            let by_items = w.iter().enumerate().try_fold(a.start(), |mut s, (k, &b)| {
                match a.next_step(&mut s, b) {
                    Continue(_) => Ok(s),
                    Break(()) => Err(k),
                }
            });
            #[allow(clippy::disallowed_methods)]
            let feed = |n: usize| {
                w[..n].iter().fold(a.start(), |mut s, &b| {
                    let _ = a.next_step(&mut s, b);
                    s
                })
            };
            let checked = crate::iter::Iterator::count(crate::iter::Iterator::map(
                crate::iter::IntoIterator::into_iter([1usize, 2, 3, 6]),
                |n| {
                    let mut at = (&a).start_at(a.start());
                    let runs = Seq::<u8, crate::execution::Plain>::declare(
                        w,
                        "a byte slice: each byte once, in its written order, and it ends",
                    )
                    .chunks(n);
                    let ate = runs.try_fold(&mut at).map(|_| ());
                    let want = match by_items {
                        Ok(s) => (Ok(()), s),
                        Err(k) => (Err(Stopped), feed(k / n * n)),
                    };
                    assert_eq!((ate, at.open().1), want, "{w:?} in runs of {n}");
                },
            ));
            assert_eq!(checked, 4);
        });
        assert_eq!(runs, 5461);
    }

    /// Adds what it takes; gives the running total; stops past the limit.
    struct Tally(u32);
    impl Machine<u32, u32> for Tally {
        type State = u32;
        type Yields = u32;
        type InputContract = Strict;
        type YieldContract = Keeps;
        fn first_step(&self, x: u32) -> (u32, ControlFlow<(), u32>) {
            let mut s = 0;
            let y = self.next_step(&mut s, x);
            (s, y)
        }
        fn next_step(&self, s: &mut u32, x: u32) -> ControlFlow<(), u32> {
            *s += x;
            if *s > self.0 {
                Break(())
            } else {
                Continue(*s)
            }
        }
        fn end(&self, s: u32) -> u32 {
            s
        }
    }
    fn ordered(
        v: Vec<u32>,
    ) -> impl crate::iter::Iterator<
        Item = u32,
        Contract = Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds, CanExitEarly>,
    > {
        declare::<crate::execution::Plain, _>(v, "a literal list")
    }

    #[test]
    fn through_yields_each_step_until_the_machine_stops() {
        let steps = Vec::from_iter_machine(ordered(vec![1, 2, 3, 4]).through(Tally(4)));
        assert_eq!(steps, [1, 3]);
    }

    #[test]
    fn run_stops_and_ends() {
        assert_eq!(Tally(99).fold_wrapped(ordered(vec![1, 2, 3])), Some(6));
        assert_eq!(Tally(2).fold_wrapped(ordered(vec![1, 2, 3])), Some(3)); // stopped at the second item
        assert_eq!(Tally(99).fold_wrapped(ordered(Vec::new())), None);
    }

    #[test]
    fn echo_is_the_identity_of_then() {
        let yields = |m: &dyn Fn(Vec<u32>) -> Vec<u32>| m(vec![1, 2, 3]);
        let plain = yields(&|v| Vec::from_iter_machine(ordered(v).through(Tally(99))));
        let left = yields(&|v| Vec::from_iter_machine(ordered(v).through(Then(Echo, Tally(99)))));
        let right = yields(&|v| Vec::from_iter_machine(ordered(v).through(Then(Tally(99), Echo))));
        assert_eq!((left.clone(), right), (plain.clone(), plain));
        assert_eq!(left, [1, 3, 6]);
    }

    #[test]
    fn then_is_associative() {
        let double = || Map(|x: u32| x * 2);
        let left = Vec::from_iter_machine(
            ordered(vec![1, 2, 3]).through(Then(Then(double(), Tally(99)), Echo)),
        );
        let right = Vec::from_iter_machine(
            ordered(vec![1, 2, 3]).through(Then(double(), Then(Tally(99), Echo))),
        );
        assert_eq!(left, right);
        assert_eq!(left, [2, 6, 12]);
    }

    #[test]
    fn then_feeds_the_yields_of_one_to_the_other() {
        let totals = Then(Tally(99), Tally(99)).fold_wrapped(ordered(vec![1, 2, 3]));
        assert_eq!(totals, Some((6, Some(1 + 3 + 6))));
    }

    #[test]
    fn then_gives_both_footnotes() {
        let both = Map(|x: u32| x + 1)
            .then(Tally(99))
            .fold_wrapped(ordered(vec![1, 2]));
        assert_eq!(both, Some(((), Some(5))));
    }

    #[test]
    fn find_stops_at_the_first_match() {
        // Read through a borrow, what a machine did not read is still there.
        let mut src = ordered(vec![1, 2, 3, 4]);
        let found = Find(|x: &u32| x % 2 == 0).fold_wrapped(&mut src);
        assert_eq!((found, Count.fold(src)), (Some(Some(2)), 2));
    }

    #[test]
    fn a_machine_that_needs_nothing_takes_any_std_iterator() {
        assert_eq!(Echo.fold_wrapped(from_std([7u8])), Some(()));
    }

    #[test]
    fn take_reads_one_past_n() {
        let mut src = ordered(vec![5, 6, 7, 8]);
        let got = Vec::from_iter_machine((&mut src).through(Take(2)));
        assert_eq!((got, Count.fold(src)), (vec![5, 6], 1));
    }

    #[test]
    fn pair_runs_two_machines_in_one_pass() {
        // The second stops at the 2; the first reads on.
        let both = Pair(Tally(99), Find(|x: &u32| *x == 2)).fold_wrapped(ordered(vec![1, 2, 3]));
        assert_eq!(both, Some((6, Some(2))));
    }

    #[cfg(feature = "std")]
    #[test]
    fn each_key_runs_one_state_per_key() {
        let src = declare::<crate::execution::Plain, _>(
            vec![('a', 1), ('b', 5), ('a', 2)],
            "a literal list",
        );
        let totals = each_key(Tally(99)).fold_wrapped(src).unwrap_or_default();
        assert_eq!((totals[&'a'], totals[&'b']), (3, 5));
    }

    #[test]
    fn each_folds_every_item() {
        use crate::fold::{FoldFrom, Sum};
        let rows = declare::<crate::execution::Plain, _>(
            vec![vec![1u32, 2], Vec::new(), vec![3]],
            "a literal list",
        );
        let rows = crate::iter::Iterator::map(rows, |r: Vec<u32>| {
            declare::<
                crate::execution::Provides<
                    RepeatsMatter,
                    AnyOrder,
                    crate::execution::AlwaysEnds,
                    crate::execution::CanExitEarly,
                >,
                _,
            >(r, "a literal vec: each item once, and it ends; `AnyOrder` is weaker than its written order")
        });
        let sums = Vec::from_iter_machine(rows.through(each(FoldFrom(Sum(0u32)))));
        assert_eq!(sums, [Sum(3), Sum(0), Sum(3)]);
    }

    #[test]
    fn an_erased_machine_keeps_its_contracts() {
        let chosen: Box<
            dyn Machine<
                u32,
                u32,
                State = u32,
                Yields = u32,
                InputContract = Strict,
                YieldContract = Keeps,
            >,
        > = Box::new(Tally(99));
        assert_eq!(chosen.fold_wrapped(ordered(vec![1, 2, 3])), Some(6));
    }

    #[test]
    fn endo_applies_updates_in_turn() {
        let updates = declare::<crate::execution::Plain, _>(
            vec![|s: &mut u32| *s += 2, |s: &mut u32| *s *= 10],
            "a literal list",
        );
        assert_eq!(Endo(1).fold_wrapped(updates), Some(30));
    }

    #[test]
    fn until_err_stops_at_the_first_error() {
        let mut items = declare::<crate::execution::Plain, _>(
            vec![Ok(1), Err("bad"), Ok(2), Err("worse")],
            "a literal list",
        );
        let got = Tally(99).until_err().fold_wrapped(&mut items);
        assert_eq!((got, Count.fold(items)), (Some(Err("bad")), 2));
        let fine = declare::<crate::execution::Plain, _>(
            vec![Ok::<u32, &str>(1), Ok(2)],
            "a literal list",
        );
        assert_eq!(Tally(99).until_err().fold_wrapped(fine), Some(Ok(3)));
    }

    #[test]
    fn errors_into_collects_every_error() {
        let items = || {
            declare::<crate::execution::Plain, _>(
                vec![Ok(1), Err("bad"), Ok(2), Err("worse")],
                "a literal list",
            )
        };
        let got = Tally(99).errors_into(Lengths).fold_wrapped(items());
        assert_eq!(got, Some(Err("bad".len() + "worse".len())));
        let fine = declare::<crate::execution::Plain, _>(
            vec![Ok::<u32, &str>(1), Ok(2)],
            "a literal list",
        );
        assert_eq!(
            Tally(99).errors_into(Lengths).fold_wrapped(fine),
            Some(Ok(3))
        );
    }
    /// The total length of the errors it is given.
    struct Lengths;
    impl Machine<&'static str, usize> for Lengths {
        type State = usize;
        type Yields = ();
        type InputContract = Strict;
        type YieldContract = Keeps;
        fn first_step(&self, e: &'static str) -> (usize, ControlFlow<(), ()>) {
            (e.len(), Continue(()))
        }
        fn next_step(&self, n: &mut usize, e: &'static str) -> ControlFlow<(), ()> {
            *n += e.len();
            Continue(())
        }
        fn end(&self, n: usize) -> usize {
            n
        }
    }

    /// A machine with a seed of its own, whose state's type has a unit. Its `fold` is
    /// `fold_wrapped` with the machine's answer for nothing, and never starts from `Vec::new()`.
    struct AfterHeader(u32);
    impl Machine<u32, Vec<u32>> for AfterHeader {
        type State = Vec<u32>;
        type Yields = ();
        type InputContract = Strict;
        type YieldContract = Folds;
        fn first_step(&self, t: u32) -> (Vec<u32>, ControlFlow<(), ()>) {
            (vec![self.0, t], Continue(()))
        }
        fn next_step(&self, s: &mut Vec<u32>, t: u32) -> ControlFlow<(), ()> {
            s.push(t);
            Continue(())
        }
        fn end(&self, s: Vec<u32>) -> Vec<u32> {
            s
        }
    }
    impl OfNothing<Vec<u32>> for AfterHeader {
        fn of_nothing(&self) -> Vec<u32> {
            vec![self.0]
        }
    }

    #[test]
    fn fold_is_run_with_the_answer_for_nothing() {
        assert_eq!(
            AfterHeader(9).fold_wrapped(ordered(vec![1, 2])),
            Some(vec![9, 1, 2])
        );
        assert_eq!(AfterHeader(9).fold(ordered(vec![1, 2])), vec![9, 1, 2]);
        assert_eq!(AfterHeader(9).fold(ordered(Vec::new())), vec![9]);
        // `each` folds each row the same way.
        let rows = declare::<crate::execution::Plain, _>(
            vec![vec![1u32], Vec::new()],
            "a literal vec: each item once, in its written order, and it ends",
        );
        let rows = crate::iter::Iterator::map(rows, |r: Vec<u32>| ordered(r));
        let folded = Vec::from_iter_machine(rows.through(each(AfterHeader(9))));
        assert_eq!(folded, [vec![9, 1], vec![9]]);
    }

    #[test]
    fn a_borrowed_state_is_a_state() {
        use crate::fold::Sum;
        let mut total = Sum(1u32);
        let mut lent = &mut total;
        lent.eat(2);
        MutatedBy::try_eat(&mut lent, 3).unwrap_or_else(|never| match never {});
        assert_eq!(total, Sum(6));
    }

    #[test]
    fn a_state_may_refuse() {
        /// What is left of a budget; a cost past it is refused.
        struct Budget(u32);
        impl MutatedBy<u32> for Budget {
            type Contract = Strict;
            type Error = u32;
            fn try_eat(&mut self, cost: u32) -> Result<(), u32> {
                self.0 = self.0.checked_sub(cost).ok_or(cost)?;
                Ok(())
            }
        }
        let mut budget = Budget(10);
        assert_eq!(budget.try_eat(3), Ok(()));
        assert_eq!(budget.try_eat(9), Err(9));
        assert_eq!(budget.0, 7); // the refused item was not eaten
                                 // Through a borrow, and inside a map of states, the refusal is the same.
        let mut lent = &mut budget;
        assert_eq!(
            <&mut Budget as MutatedBy<u32>>::try_eat(&mut lent, 8),
            Err(8)
        );
        assert_eq!(budget.0, 7);
    }

    /// Collects what a machine yields, for the tests above.
    trait FromIterMachine<T> {
        fn from_iter_machine<I: crate::iter::Iterator<Item = T>>(it: I) -> Self;
    }
    impl<T> FromIterMachine<T> for Vec<T> {
        fn from_iter_machine<I: crate::iter::Iterator<Item = T>>(mut it: I) -> Self {
            let mut v = Vec::new();
            let _ = drain(&mut it, |t| {
                v.push(t);
                Continue(())
            });
            v
        }
    }
}
