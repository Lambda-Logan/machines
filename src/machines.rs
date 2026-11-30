//! # `machines` — states, and machines that step them
//!
//! ```
//! use affine_cat::{fold::{count, max, Max}, machines::{Machine, Pair}, vec};
//! // A machine is behaviour; `fold_wrapped` reads a stream through it. `Pair` runs two in one pass.
//! assert_eq!(Pair(count(), max()).fold_wrapped(vec![3u32, 9, 4]), Some((3, Max(9))));
//! ```
//!
//! A state is changed by what it eats ([`MutatedBy`]); its `Contract` is the weakest
//! contract under which the result does not depend on how the input arrived. A state
//! with a unit ([`HasUnit`]) that eats its own kind is a [`Monoid`].
//!
//! A [`Machine`] is behaviour only: it holds no state, so it is shared through `&self`
//! and its state lives beside it. It is a Mealy machine that can stop:
//! * `first_step`: the first item makes the state, and may give something. No state exists
//!   before it: a driver that must hold one holds an `Option`, `None` until the first item
//!   (`iter::Through`, and [`Machine::fold_wrapped`]'s `None` for no items). Nothing on a machine
//!   makes a state from nothing, since a semigroup's state cannot be;
//! * `next_step`: each later item changes the state, and may give something;
//! * `end`: the state becomes the footnote.
//!
//! A machine states two contracts: `InputContract`, what it needs of its input, and
//! `YieldContract`, a [`ContractMorphism`] saying what its yields provide given what its
//! input provides. The footnote is only a footnote: it is not an item, and it takes no
//! part in composing or in the contract.
//!
//! A machine stops (`Break`) only to say it is done, never to report a failure. A machine
//! that can fail says so in its footnote, as a `Result`; none in this crate panics on its
//! own. When a closure it calls panics, the state is left as it was when the panic began.
//!
//! In Haskell: a machine is a Mealy machine that may halt (`Data.Machine.Mealy`), `then` is
//! `>>>`, [`Map`] is `arr`, [`Pair`] is `&&&` and [`EachSide`] is `+++`.
//!
//! Machines form a category: [`Compose::then`] composes and [`Echo`] is the identity on
//! yields (tested on one input: `then_is_associative`, `echo_is_the_identity_of_then`;
//! not proved).
//!
//! ## The arrow vocabulary
//! The ways to build a machine from machines live here once, and serve a pulled stream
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
//! Each is shown on a shape the ports met. A running count of the digits in a text, as
//! `semver` and `humantime` tokenize: a closure classifies, then a machine counts.
//! ```
//! use affine_cat::{execution::*, iter::declare, machines::{Map, Mealy}, prelude::*};
//! let text = || declare::<Plain, _>(*b"v1.20", "a text");
//! let digits = Map(|b: u8| u32::from(b.is_ascii_digit()))
//!     .then(Mealy(0u32, |n: &mut u32, d: u32| { *n += d; *n }));
//! let seen: affine_cat::collections::Vec<u32> = text().through(digits).collect();
//! assert_eq!(seen, affine_cat::vec![0, 1, 1, 2, 3]);
//! ```
//! The mean, in one pass, as `average`'s estimators combine: two folds side by side, and
//! one division at the end.
//! ```
//! use affine_cat::{execution::*, fold::{count, sum, Sum}, iter::declare, machines::Pair, prelude::*};
//! let readings = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([3u32, 1, 5], "one reading each");
//! let mean = Pair(count(), sum()).map_footnote(|(n, Sum(total))| total / n as u32);
//! assert_eq!(mean.fold_wrapped(readings), Some(3));
//! ```
//! The lines a diff deletes and inserts, counted apart, as `similar` reports them: each
//! side to its own machine, after the two are merged.
//! ```
//! use affine_cat::{execution::*, fold::count, iter::declare, machines::EachSide, prelude::*};
//! let deleted = declare::<Plain, _>(["a", "b"], "old lines");
//! let inserted = declare::<Plain, _>(["c"], "new lines");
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

/// A state changed by what it eats: a step `S × T → S`, which may refuse an item. This is
/// the trait a state implements; one that refuses nothing says `type Error = Infallible`,
/// and gets [`InfalliblyMutatedBy::eat`].
///
/// `Contract` is the weakest contract it accepts:
/// * it needs `ConsistentOrder` unless its steps commute;
/// * it needs `RepeatsMatter` unless eating the same item twice in a row changes nothing.
///
/// Both directions hold: a state's fold cannot tell apart the arrivals a contract calls the
/// same exactly when its step keeps those laws[^p1]. Idempotence × consistency says which monoid the arrivals form:
///
/// | | `ConsistentOrder` | `AnyOrder` |
/// |---|---|---|
/// | `RepeatsMatter` | the list contract[^p2] | a bag[^p3] |
/// | `Idempotent` | words with each run squashed to one ([`Stutters`])[^p4] | a set[^p5] |
///
/// and a state may claim a contract exactly when its step keeps that monoid's laws. The
/// fourth corner is not a band: 1 2 1 2 is not 1 2[^p6]; only a single
/// item again is absorbed.
///
/// The law of a refusal: `Err` means the item was not eaten, and the state holds the fold of
/// the items before it. A state that may have eaten part of a refused item (std's
/// `write_all`) says so in its docs, and is not offered that item again. A refusal that
/// depends on the state (a budget running out) sees the order of what came before, so a
/// fold into a state the caller keeps needs an order ([`crate::iter::Iterator::try_fold`])[^p7].
///
/// [^p1]: Proved in `agda/`: `Square.exact`, from `Square.sound` and `Square.complete`.
/// [^p2]: Proved in `agda/`: `Square.list-corner`.
/// [^p3]: Proved in `agda/`: `Square.bag-corner`.
/// [^p4]: Proved in `agda/`: `Square.stutter-exact`.
/// [^p5]: Proved in `agda/`: `Square.set-exact`.
/// [^p6]: Proved in `agda/`: `Square.not-a-band`.
/// [^p7]: Proved in `agda/`: `Kleisli.kept-sees-order`.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a state that eats `{Input}`",
    label = "a fold starts from a state, which eats each item",
    note = "a total: `items.fold(fold::Sum(0))`; a summary per key: `fold::FoldFrom::<BTreeMap<K, fold::Sum<u32>>>::unit()`",
    note = "a step with memory that is not a state: `.through(machines::Mealy(start, |state, item| ..))`",
    note = "a state of your own: implement `MutatedBy<{Input}>` (its `Contract` is a claim the compiler cannot check; see the `hazards` docs)"
)]
pub trait MutatedBy<Input> {
    /// What it needs of its input.
    type Contract: Clauses;
    /// Why an item was refused: `Infallible` for a state that refuses nothing.
    type Error;
    /// Eat one item, or refuse it.
    fn try_eat(&mut self, t: Input) -> Result<(), Self::Error>;
}

/// A state that refuses nothing: one whose `Error` has no values. It is given by one blanket
/// impl for every such [`MutatedBy`], and never implemented by hand.
///
/// (The other direction, `MutatedBy` as the base with a fallible trait given by blanket,
/// is refused by coherence (E0119) for any adapter generic in its item: "downstream crates
/// may implement" the base for it.)
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a state that eats `{Input}` and never refuses",
    label = "a fold starts from a state, which eats each item",
    note = "a total: `items.fold(fold::Sum(0))`; a summary per key: `fold::FoldFrom::<BTreeMap<K, fold::Sum<u32>>>::unit()`",
    note = "a step with memory that is not a state: `.through(machines::Mealy(start, |state, item| ..))`",
    note = "a state that may refuse is folded with `try_fold`; a state of your own implements `MutatedBy<{Input}>`"
)]
pub trait InfalliblyMutatedBy<Input>: MutatedBy<Input, Error = Infallible> {
    /// Eat one item.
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

/// A borrowed state is a state: what it eats, the state it borrows eats. Folding into
/// `&mut held` goes on from a state the caller keeps.
impl<T, S: MutatedBy<T> + ?Sized> MutatedBy<T> for &mut S {
    type Contract = S::Contract;
    type Error = S::Error;
    #[inline]
    fn try_eat(&mut self, t: T) -> Result<(), S::Error> {
        (**self).try_eat(t)
    }
}

/// The value that eating leaves unchanged: `unit().eat(x)` is `x` for a state that eats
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
/// item. A state with a unit starts as the unit eating it; a summary with no unit (`First`,
/// `Last`, `Max`, `Min`) is made from it, so `BTreeMap<K, First<T>>` needs no `Option`. Law:
/// `starts_from(t)` is the state that eating `t` would leave, had there been one before it
/// (for a unit: `unit().eat(t)`); a refusal makes nothing.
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

/// A state with a unit that eats its own kind: partial results merge.
///
/// No trait says more: `Sum` and `Product` together are a commutative semiring on each
/// number type of [`crate::fold::Plus`] and [`crate::fold::Times`] (tested:
/// `plus_and_times_are_a_commutative_semiring`), and `Min` with `Sum` is the tropical one
/// (shortest paths), each by its own summaries. A trait would wait for a combinator that
/// needs distributivity.
pub trait Monoid: HasUnit + InfalliblyMutatedBy<Self> + Sized {}
impl<S: HasUnit + InfalliblyMutatedBy<Self>> Monoid for S {}

/// A monoid where every value has an opposite: `x` eating `x.opposite()` is the unit.
pub trait HasOpposite: Monoid {
    /// The value that cancels this one.
    fn opposite(self) -> Self;
}

impl HasUnit for () {
    fn unit() {}
}
/// `()` eats `()`s: what std's `()` does when collected or extended. It needs nothing.
impl MutatedBy<()> for () {
    type Contract = Any;
    type Error = Infallible;
    fn try_eat(&mut self, (): ()) -> Result<(), Infallible> {
        Ok(())
    }
}
/// A summary without a unit gains one as an `Option`: `None` is the summary of nothing.
/// With the impl below this is the free unit on a state that merges (Haskell's
/// `Semigroup a => Monoid (Maybe a)`): whatever maps `S` into a monoid, keeping the merge,
/// maps `Option<S>` into it in one way, `None` to the unit[^p1]. "No item yet" is said this way throughout: a machine has no state
/// before its first item, and [`Machine::fold_wrapped`] answers `None` for no items.
///
/// [^p1]: Proved in `agda/`: `Unit.lift-hom`, `Unit.lift-unique`.
impl<S> HasUnit for Option<S> {
    fn unit() -> Self {
        None
    }
}
/// `Option<S>` merges as `S` does; `None` changes nothing.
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
/// Two states fed one stream: each eats its own copy of every item.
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
/// `Requires` and `Provides` are a Galois connection between contracts ordered by
/// [`Satisfies`]: at its best, `Requires<N> ≤ G` exactly when `N ≤ Provides<G>`, the left
/// adjoint asking the least of the input that gets the need through. It is the law
/// [`crate::base::RoundTripApprox`] states for values (`lower(a) ≤ b` ⟺ `a ≤ upper(b)`), at
/// the level of contracts.
pub trait ContractMorphism {
    /// An input contract under which the yields provide `N`: what `then` asks of the input
    /// so the next machine gets what it needs. `then` trusts it, so it must be sound: an
    /// input that meets `Requires<N>` gives yields that meet `N`. Where no input can, a
    /// clause is [`Refused`]. Best is the weakest (`Requires<N> ≤ G` exactly when
    /// `N ≤ Provides<G>`); a stronger one is safe but refuses more.
    type Requires<N: Clauses>: Clauses;
    /// What the yields provide when the input provides `G`.
    type Provides<G: Clauses>: Clauses;
}
/// Keeps every guarantee.
pub struct Keeps;
impl ContractMorphism for Keeps {
    type Requires<N: Clauses> = N;
    type Provides<G: Clauses> = G;
}
/// May change keys: keeps what is still true without the old keys[^p1].
///
/// [^p1]: Proved in `agda/`: `Keyed.rekey-demotes`.
pub struct Rekeys;
impl ContractMorphism for Rekeys {
    type Requires<N: Clauses> = Unrekeyed<N>;
    type Provides<G: Clauses> = Rekeyed<G>;
}
/// Keeps the keys of pairs and may change their values (`execution::Revalued`).
pub struct KeepsKeys;
impl ContractMorphism for KeepsKeys {
    type Requires<N: Clauses> = Unrevalued<N>;
    type Provides<G: Clauses> = Revalued<G>;
}
/// Changes only the finiteness clause, by a relation on its atoms (`execution::lattice::Rel`):
/// `Provides` is the relation's image, `Requires` its universal preimage, both made from the
/// one relation, so `Requires<N> ≤ G` exactly when `N ≤ Provides<G>`.
pub struct EndsBy<R>(P<R>);
impl<R: lattice::Relation> ContractMorphism for EndsBy<R> {
    type Requires<N: Clauses> = WithEnd<N, lattice::Preimage<R, N::Finiteness>>;
    type Provides<G: Clauses> = WithEnd<G, lattice::Image<R, G::Finiteness>>;
}
/// After `take(n)`: it ends if the input ends or is endless, and may stall if the input may
/// ([`lattice::Taking`]).
pub type Takes = EndsBy<lattice::Taking>;
/// After dropping items (`filter`): what never ends may stall searching for the next item
/// kept, and nothing that did not end ends ([`lattice::Filtering`]).
pub type Filters = EndsBy<lattice::Filtering>;
/// A machine that may stop (`Break`): over a stream that never ends its yields end at the
/// stop or go on; over one that may stall, the stop may come first ([`lattice::Stopping`]).
/// What a machine whose step can `Break` composes into its `YieldContract`.
pub type Stops = EndsBy<lattice::Stopping>;
/// Forgets the order across items. What follows it may not need an order:
/// ```compile_fail
/// use affine_cat::{execution::*, fold::last, iter::declare, machines::*};
/// let src = declare::<Plain, _>([(Side::Left, 1u8)], "a literal");
/// // The two sides' yields come in no promised order, so the last one is not an answer.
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
/// A machine whose answer is its footnote: its yields must be read to the end, so what
/// follows it may not stop early (`execution::Exits`). Cutting a fold short is refused:
/// ```compile_fail
/// use affine_cat::{execution::*, fold::{count, sum}, iter::{declare, Iterator}, machines::Machine};
/// let src = declare::<Plain, _>([3u32, 1, 4], "a literal array");
/// count().fold_wrapped(src.through(sum()).take(1));
/// ```
/// A scan may be cut short, since every prefix is an answer ([`crate::scan::Prefixes`]):
/// ```
/// use affine_cat::{execution::*, fold::{count, sum}, iter::{declare, Iterator}, machines::Machine, scan::Running};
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
/// `A`'s clauses, with `B`'s ending: for a machine whose yields are `A`'s but end when
/// another's do (`scan::Running(m)` ends as `m`'s yields end).
///
/// Law: every clause is computed on its own ([`crate::execution::Ending`] reads only the
/// finiteness), so where `A` and `B` are adjoint pairs, so is this.
pub struct EndsAs<A, B>(P<(A, B)>);
impl<A: ContractMorphism, B: ContractMorphism> ContractMorphism for EndsAs<A, B> {
    type Requires<N: Clauses> = WithEnd<A::Requires<N>, <B::Requires<N> as Clauses>::Finiteness>;
    type Provides<G: Clauses> = WithEnd<A::Provides<G>, <B::Provides<G> as Clauses>::Finiteness>;
}
/// `M`'s clauses, with the input's ending: for a machine that never stops though a part of
/// it may ([`ErrorsInto`]: a stopped lane gives `None`, and the stream goes on).
pub type KeepsEnding<M> = EndsAs<M, Keeps>;
/// Two morphisms read side by side: what both yields give together, the meet of the two in
/// every clause ([`lattice::GivenMeet`]), and what an input must give for both to meet a need,
/// the meet of the two pullbacks ([`lattice::NeedMeet`]). It is the total meet inside a
/// morphism that two machines on one input need ([`Pair`], [`EachSide`]).
///
/// Law: where `A` and `B` are adjoint pairs, so is this, on orders that say nothing per key:
/// `G ⊨ NeedMeet<RA N, RB N>` ⟺ `G ⊨ RA N` and `G ⊨ RB N` ⟺ `PA G ⊨ N` and `PB G ⊨ N` ⟺
/// `GivenMeet<PA G, PB G> ⊨ N`, each step a meet's universal property, clause by clause
/// (tested: `both_is_the_meet_of_two_morphisms`).
pub struct Both<A, B>(P<(A, B)>);
impl<A: ContractMorphism, B: ContractMorphism> ContractMorphism for Both<A, B> {
    type Requires<N: Clauses> = lattice::NeedMeet<A::Requires<N>, B::Requires<N>>;
    type Provides<G: Clauses> = lattice::GivenMeet<A::Provides<G>, B::Provides<G>>;
}
/// The finiteness of two machines' yields read side by side, each until it stops, as
/// [`Pair`] reads them: the pair yields while either part does, so it ends when both have,
/// stalls when either does, and is endless when one is and the other ends or is endless
/// ([`lattice::Merged`]), for each behaviour of the input. Its other clauses are the input's
/// (compose it with [`Both`] by [`EndsAs`]).
///
/// Law: `Provides` is computed per atom of the input, so it preserves unions, and `Requires`
/// is its universal preimage, made from the same per-atom images: they are adjoint. A part's
/// ending is read from its morphism on a probe that differs from the input only in its ending,
/// so this is exact where a part's ending depends only on its input's ending (every machine of
/// the crate).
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
/// A morphism applied inside each key, for a machine that needs `C` of each key's items.
/// Within a key: what the morphism provides, its exit policy too, so the yields of a fold per
/// key are read whole. Across keys: nothing, so what follows may not need an order:
/// ```compile_fail,E0277
/// use affine_cat::{fold::sum, machines::each_key, prelude::*, vec};
/// let pairs = vec![('a', 1u32), ('a', 2), ('b', 3)];
/// // error: only the whole of this stream is an answer, and this consumer reads part of it
/// let _ = pairs.into_iter().through(each_key::<char, _>(sum::<u32>())).any(|y| y.is_some());
/// ```
/// ```
/// use affine_cat::{fold::{sum, Sum}, machines::{each_key, Machine}, vec};
/// let pairs = vec![('a', 1u32), ('a', 2), ('b', 3)];
/// let totals = each_key::<char, _>(sum::<u32>()).fold_wrapped(pairs).unwrap();
/// assert_eq!((totals[&'a'], totals[&'b']), (Sum(3), Sum(3)));
/// ```
/// ```compile_fail
/// use affine_cat::{execution::*, fold::last, iter::declare, machines::*};
/// let src = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>(vec![('a', 1u32), ('b', 2)], "a map");
/// Then(each_key::<char, _>(Echo), last::<Option<(char, u32)>>()).fold_wrapped(src);
/// ```
pub struct InKey<S, C>(P<(S, C)>);
impl<S: ContractMorphism, C: Clauses> ContractMorphism for InKey<S, C> {
    /// Across keys nothing is kept, so what follows may not need an order.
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

/// A machine's answer for a stream of no items: the footnote of nothing.
///
/// No machine has a state before its first item, and none needs one: [`Machine::fold_wrapped`]
/// answers `None` for no items, the unit every answer gains as an `Option`. A machine that
/// has an answer of its own for no items (a total's zero, an empty `Vec`, a seeded
/// machine's seed) gives it here, and [`Machine::fold`] returns it in place of `None`. It is
/// an answer, not a state, so a machine whose state only an item can make (`Reduce` of
/// `Max`, `TakeFirst`) has none, and `fold` is not offered for it:
/// ```compile_fail
/// use affine_cat::{fold::max, prelude::*, vec};
/// // The largest of no items is not an item.
/// let _ = max::<u32>().fold(vec![3u32, 1]);
/// ```
/// The law: `of_nothing()` is what the machine means by no items. If the machine can also
/// be stepped from a state `s` that its author hands out, `end(s)` is `of_nothing()`.
#[diagnostic::on_unimplemented(
    message = "`{Self}` has no answer for no items, so it has no `fold`",
    label = "use `fold_wrapped`, which gives `None` for no items",
    note = "the largest, smallest or last of no items is not an item: `max().fold_wrapped(items)` gives an `Option`; `fold` is for machines with an answer for nothing (`sum`, `count`, `FoldFrom`)"
)]
pub trait OfNothing<Footnote> {
    /// The footnote for no items.
    fn of_nothing(&self) -> Footnote;
}

/// Behaviour that steps a state. See the module docs.
///
/// Promises:
/// * `YieldContract::Provides<G>` is true of what it yields whenever its input provides
///   `G`. So a machine whose step can `Break` does not keep `NeverEnds` (compose
///   [`Filters`] or [`Takes`]), and one that never stops does not claim a part's stop
///   ([`KeepsEnding`]): a fold relies on it to know whether it returns, and a server after
///   it on it to know its input never ended. The compiler cannot check it; `type
///   YieldContract` finds every place;
/// * if `InputContract` is weaker than [`Strict`], a later step cannot depend on what the
///   contract leaves open.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a machine that reads `{Input}`",
    label = "a machine steps a state, item by item",
    note = "a closure is a machine as `machines::Map(f)`; on a stream, `.map(f)` is clearer",
    note = "a step with memory: `machines::Mealy(start, |state, item| ..)`; a state that eats items is folded (`items.fold(state)`), or made a machine with `fold::FoldFrom(state)`"
)]
pub trait Machine<Input, Footnote = ()> {
    /// What it keeps between items.
    type State;
    /// What one step gives.
    type Yields;
    /// What it needs of its input.
    type InputContract: Clauses;
    /// What its yields provide, given what its input provides.
    type YieldContract: ContractMorphism;
    /// The first item: make the state, and give `Continue(y)`, or `Break` to want no more.
    fn first_step(&self, t: Input) -> (Self::State, ControlFlow<(), Self::Yields>);
    /// A later item.
    fn next_step(&self, state: &mut Self::State, t: Input) -> ControlFlow<(), Self::Yields>;
    /// The input is over, or the machine stopped.
    fn end(&self, state: Self::State) -> Footnote;

    /// Read an iterator until it ends or this machine stops. What the steps give is
    /// dropped; the footnote is the result, and `None` for an empty iterator.
    ///
    /// A fold is this machine, then a reader of its yields to the end: `self.then(r)`, where
    /// `r` needs [`Ends`]. So the input meets two needs: this machine's, and `Ends` pulled
    /// back through its `YieldContract` (`Requires<Ends>`), as [`Then`] pulls back the need
    /// of what follows. A machine that stops says so in its yields ([`Takes`], [`Filters`]),
    /// and then a stream that never ends may be its input:
    /// ```
    /// use affine_cat::{fold::take_first, iter::forever, machines::Machine};
    /// let naturals = forever(0u32, |n| (n, n + 1), "the n-th item, from n alone");
    /// assert_eq!(take_first().fold_wrapped(naturals), Some(0));
    /// ```
    /// A server needs a stream that never ends (`NeverEnds`), and stops (`Break`) on a
    /// shutdown item: its yields may end ([`Filters`]).
    /// ```
    /// use affine_cat::{execution::*, iter::forever, machines::{After, Folds, Machine, Stops}};
    /// use core::ops::ControlFlow::{self, Break, Continue};
    /// enum Request { Work(u32), Shutdown }
    /// struct Server;
    /// impl Machine<Request, u32> for Server {
    ///     type State = u32;
    ///     type Yields = ();
    ///     type InputContract = Needs<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>;
    ///     /// Its answer is its footnote, and it stops on `Shutdown`.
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
    /// let requests = forever(0u32, |n| (if n == 3 { Request::Shutdown } else { Request::Work(n) }, n + 1), "the n-th request, from n alone");
    /// assert_eq!(Server.fold_wrapped(requests), Some(0 + 1 + 2));
    /// ```
    /// A server fed a stream that ends is refused by its own need:
    /// ```compile_fail,E0277
    /// # use affine_cat::{execution::*, machines::{After, Folds, Machine, Stops}, vec};
    /// # use core::ops::ControlFlow::{self, Continue};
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
    /// A machine that never stops, over a stream that never ends, is refused by the reader:
    /// ```compile_fail,E0277
    /// use affine_cat::{fold::sum, iter::forever, machines::Machine};
    /// // error: this stream may give items for ever, and this consumer reads to the end
    /// let _ = sum::<u32>().fold(forever(1u32, |n| (n, n), "every step gives 1"));
    /// ```
    ///
    /// Laws: `Requires` is the left adjoint of `Provides` ([`ContractMorphism`]), so the
    /// input meets `Requires<Ends>` exactly when `items.through(self)` meets `Ends`, where the
    /// morphism is exact; and meeting two needs is meeting their meet ([`Stricter`]).
    ///
    /// To go on from a state, or to keep the state a run reached: pump the items into
    /// [`Machine::start_at`] (from a state) or [`Machine::unstarted`] (from none), and
    /// `open` the sink to take the machine and its state back. As a sink either needs what
    /// this does ([`FoldNeeds`]), so a faucet is pumped into it exactly where a fold reads it.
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

    /// This machine and a state for it, as one thing with the state inside: a
    /// [`BlackboxMachine`], and so a [`Sink`](crate::push_based::Sink) a faucet can be pumped
    /// into; and a machine of its own, which starts each run at a copy of the state. The state
    /// is often one the caller held, or one a first item made.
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

    /// This machine before any item, as one thing: its first item makes its state, as in
    /// `fold_wrapped`, and its footnote is `None` for no items. Nothing makes a state from nothing.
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

    /// `fold_wrapped`, with the machine's own answer for no items in place of `None`
    /// ([`OfNothing`]). A stream is no items, or a first item and the rest, so this is all an
    /// answer for nothing adds to `fold_wrapped`[^p1]: the two cannot
    /// disagree on a stream that has an item, since `fold` is `fold_wrapped` there. It never starts
    /// from the unit of the state's type, which a machine with a seed of its own (a header
    /// it writes first) would not start from.
    ///
    /// [^p1]: Proved in `agda/`: `Unit.fold-is-run-or-empty`.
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

/// How a seed folds: as a state that eats each item. Inferred, never written.
pub struct AsState;
/// How a seed folds: as a machine with footnote `F`. Inferred, never written.
pub struct AsMachine<F>(P<fn() -> F>);

/// What a stream folds into from a seed ([`crate::iter::Iterator::fold_from`]): a state, which
/// eats each item and is the answer (`Max(0)`, `Last(0)`, a map of summaries, `&mut held`), or
/// a machine with an answer for no items ([`OfNothing`]), whose footnote is the answer
/// (`count()`, `Pair(count(), sum())`). `How` ([`AsState`] or [`AsMachine`]) is inferred from
/// the seed's type.
///
/// A fold is the algebra, then a reader of what it yields to the end ([`Ends`]): the input
/// meets the algebra's need (`Need`) and `Ends` pulled back through what it yields
/// (`YieldContract::Requires<Ends>`). A state never stops, so it yields as its input ends
/// ([`Folds`]); a machine that stops (`take_first()`, a server) reads a stream that never ends.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a seed `fold_from` can fold `{T}` into",
    label = "a seed is a state that eats each item, or a machine with an answer for no items",
    note = "a state: `xs.fold_from(Max(0))`, `xs.fold_from(&mut held)`; one of your own implements `MutatedBy<{T}>`",
    note = "a machine with no answer for no items (`take_first()`, `max()`, `reduce()`): `m.or_none()` answers `None` for no items, `xs.fold_from(take_first().or_none())`",
    note = "a step with memory, an output per item: `xs.through(machines::Mealy(start, |state, item| ..))`"
)]
pub trait Algebra<T, How> {
    /// What it needs of its input.
    type Need: Clauses;
    /// What it yields, given what its input provides.
    type YieldContract: ContractMorphism;
    /// The answer.
    type Answer;
    /// Read `items` to their end, or until it stops: what `fold_from` runs.
    fn fold_all<I: Iterator<Item = T>>(self, items: I) -> Self::Answer;
}
impl<T, S: InfalliblyMutatedBy<T>> Algebra<T, AsState> for S {
    type Need = S::Contract;
    type YieldContract = Folds;
    type Answer = S;
    fn fold_all<I: Iterator<Item = T>>(mut self, mut items: I) -> S {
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
    fn fold_all<I: Iterator<Item = T>>(self, items: I) -> F {
        run(&self, items).unwrap_or_else(|| self.of_nothing())
    }
}
/// Read `items` through `m` until they end or it stops: `None` for no items.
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

/// What a stream is scanned by from a seed ([`crate::iter::Iterator::scan_from`]): a state,
/// read after every item (it is copied to be read, so it is `Clone` and [`Wysiwyg`]), or a
/// machine, whose footnote is read after every item ([`crate::scan::Running`]). `How` is
/// inferred, as for [`Algebra`].
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a seed `scan_from` can read after every `{T}`",
    label = "a seed is a state that eats each item (`Clone` and `Wysiwyg`, to be read), or a machine",
    note = "a state: `xs.scan_from(Max(0))`, `xs.scan_from(Sum(0))`; a machine: `xs.scan_from(max())`",
    note = "a step with memory, an output per item: `xs.through(machines::Mealy(start, |state, item| ..))`"
)]
pub trait Scanner<T, How> {
    /// What it gives after each item.
    type Answer;
    /// It as a machine.
    type Machine: Machine<T, Self::Answer>;
    /// It as a machine.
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

/// An algebra that needs no seed, for [`crate::iter::Iterator::fold`] and `scan`: a state with
/// a unit ([`HasUnit`]: `Sum`, `Product`, `Option<Max<_>>`, a map of summaries), folded from it
/// ([`crate::fold::FromUnit`]); or a machine that is its own unit, with an answer for no items
/// ([`crate::fold::Count`], `FromUnit`). `xs.fold::<S>()` is Haskell's `mconcat` (`foldMap`) by
/// the `Monoid` instance. A machine of your own may implement it, as `Count` does.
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
    /// The machine that folds from the unit.
    fn unital() -> Self::Machine;
}
impl<T, S: HasUnit + InfalliblyMutatedBy<T>> Unital<T> for S {
    type Answer = S;
    type Machine = crate::fold::FromUnit<S>;
    fn unital() -> crate::fold::FromUnit<S> {
        crate::fold::FoldFrom::unit()
    }
}

/// A machine with its state inside: [`Machine`]'s associated types, less `State`. It is what
/// an implementor writes when the state is the machine's own business, with [`step`], which
/// changes it in place; with no state type to name, it is also what `dyn` holds
/// ([`DynBlackbox`]). A faucet is given one as a [`crate::push_based::Sink`], whose
/// by-value face cannot be stepped after it stops.
///
/// A [`Machine`] and a blackbox machine are the same data held differently. A `Machine` is a
/// description, used through `&self` any number of times, its state beside it with the type
/// exposed, and no state until the first item: the exposed state is what lets a caller lend
/// a cache, pair two states, or checkpoint a run. A blackbox machine is one running thing
/// with its state inside. [`Machine::start_at`] makes one from a machine and a state for it;
/// [`Machine::unstarted`], from a machine that has no state yet. A borrowed state that eats
/// and refuses nothing, `&mut S`, is one already.
///
/// Its step may `Break`, so what it yields over its input is [`Stops`]: over a stream that
/// never ends, its yields end at the stop or, if the stop does not come, stall. That is the
/// yield contract of every blackbox machine, and so of every sink, through which a faucet
/// pulls back [`Ends`] ([`crate::push_based::SinkEnds`]); its [`Machine`] view, [`Pulled`],
/// says it. What is known more exactly is in `Contract`: a machine started at a state needs
/// what a fold through it needs ([`FoldNeeds`]), and a borrowed state needs its input to end
/// ([`AndEnds`]).
///
/// Laws: `Contract` is the weakest contract its input may have, as
/// [`Machine::InputContract`] is; and after `step` gives `Break`, it is ended, not stepped.
/// A sink cannot break the second; code that holds the machine itself, or a `dyn` one,
/// keeps it. Its answer is its `Footnote`, whoever ended it: it stopped, or the items ran
/// out. Where the two mean different things, the footnote is an enum that says so (a
/// fallible sink's is a `Result`, a search's an `Option`): either exit can carry either arm,
/// since a parser fails at the end of its input and a search succeeds early.
///
/// [`step`]: BlackboxMachine::step
pub trait BlackboxMachine<Input> {
    /// What one step gives: to a faucet, its heartbeat.
    type Yields;
    /// Its answer once finished, whether it stopped or the items ran out.
    type Footnote;
    /// What it needs of its input.
    type Contract: Clauses;
    /// One item: `Continue(y)`, or `Break` to want no more.
    fn step(&mut self, t: Input) -> ControlFlow<(), Self::Yields>;
    /// No more items, or it stopped.
    fn end(self) -> Self::Footnote
    where
        Self: Sized;
    /// [`end`](Self::end) for a boxed one, which is how a `dyn` machine is ended. Write
    /// `(*self).end()`.
    fn end_boxed(self: Box<Self>) -> Self::Footnote;
    /// The same machine, saying nothing per item: its heartbeat is `()`. A faucet that is
    /// known only as an [`Iterator`] (`impl Iterator`, or a type
    /// parameter) is a faucet for the heartbeat `()`, and pumps into this.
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
/// footnote `F`, and what it needs, `C`.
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
    /// The machine and its state again, to step by hand, lend or keep.
    pub fn open(self) -> (M, M::State) {
        (self.machine, self.state)
    }
}
/// What a fold through `M` needs of its input: `M`'s own need, met with [`Ends`] pulled back
/// through its yields ([`Stricter`]), the two bounds of [`Machine::fold_wrapped`] as one. It is
/// the need of `M` as a sink ([`StartAt`], [`Unstarted`]), so a faucet is pumped into it where
/// a fold reads it: a server that stops takes a stream that never ends, a total does not.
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
/// A machine started at a state, as a machine: each run starts at a copy of the state (as
/// [`Mealy`] starts at a copy of its seed), so a stream is pulled through it from there
/// (`items.through(m.start_at(s))`). Its yields are `M`'s, with `M`'s own `YieldContract`:
/// exact, where any other blackbox machine's view says only [`Stops`] ([`Pulled`]).
/// ```
/// use affine_cat::{machines::{Machine, Mealy}, prelude::*, vec};
/// let running = Mealy(0u32, |s: &mut u32, t: u32| { *s += t; *s });
/// let seen: affine_cat::collections::Vec<u32> = vec![1u32, 2].into_iter().through(running.start_at(10)).collect();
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

/// Any blackbox machine as a [`Machine`]: its state is the blackbox itself, and each run
/// starts at a copy of this one (as [`Mealy`] starts at a copy of its seed). Its step may
/// `Break`, so its yields are [`Stops`]: the yield contract of every blackbox machine, and of
/// every sink ([`crate::push_based::SinkEnds`]). A machine started at a state is a machine of
/// its own, with its machine's exact contract ([`StartAt`]).
///
/// It is a wrapper, not `impl Machine for B`: coherence refuses that blanket (E0119), since a
/// machine of the crate (`Then<A, B>`, `StartAt`) may be a blackbox machine too, downstream or
/// here, and stable Rust has no specialization to prefer the exact contract over `Stops`.
/// ```
/// use affine_cat::{base::Wysiwyg, execution::Strict, machines::{BlackboxMachine, Pulled}, prelude::*, vec};
/// use core::ops::ControlFlow::{self, Break, Continue};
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
/// let seen: affine_cat::collections::Vec<u32> =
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
/// makes the state; with no item there is none, and its footnote is `None`, as [`Machine::fold_wrapped`]
/// answers.
pub struct Unstarted<M: Machine<T, F>, T, F> {
    machine: M,
    state: Option<M::State>,
    of: P<fn(T) -> F>,
}
impl<M: Machine<T, F>, T, F> Unstarted<M, T, F> {
    /// The machine, and its state if an item made one.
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

/// One step of a machine that may not have started: the first item makes its state. This is
/// every machine's free start, `None`[^p1]; `iter::Through`, [`Then`] and
/// [`Unstarted`] step with it, and [`Machine::fold_wrapped`] is the fold from it.
///
/// [^p1]: Proved in `agda/`: `Unit.one-fold-none`.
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

/// A borrowed state that eats and refuses nothing is a blackbox machine: it gives nothing per
/// item, never stops, and its answer is the state the caller still holds. So a faucet pours
/// into a sink the caller holds (`items.pump_into(&mut total)`), which needs no unit. Since it
/// never stops, it needs what the state needs, and that its input ends ([`AndEnds`]).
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

/// What stopping at the first refusal adds to a state's need: what is eaten before it, and
/// which item is refused, depend on the order, and the rest is not read[^p1].
///
/// [^p1]: Proved in `agda/`: `Kleisli.kept-sees-order`.
pub type StopsAtErr = Needs<Idempotent, ConsistentOrder, AnyEnding, CanExitEarly>;

/// A state that may refuse, as a blackbox machine: it stops at the first refusal, and its
/// answer is the state, or the refusal ([`try_folding`]). The state is often lent
/// (`try_folding(&mut held)`), and then the caller keeps what was eaten before the refusal.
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
/// that accepts several kinds of item (`Take`, `Echo`, `Count`, `FoldFrom<Sum<_>>`), whose
/// input is known only once it runs. It is implemented for every type; the result is a
/// machine when its parts are.
pub trait Compose: Sized {
    /// This machine, then `b`: what this one yields goes into `b`. The footnote is both
    /// footnotes, side by side; `b`'s is `None` when this one never yielded. A pure step
    /// (`Map`, `Filter`) is usually clearer on the stream, where convenient:
    /// `sum().fold_wrapped(xs.map(f))` rather than `Map(f).then(sum())`, whose footnote carries `Map`'s
    /// `()`.
    fn then<B>(self, b: B) -> Then<Self, B> {
        Then(self, b)
    }
    /// The same machine with its footnote passed through `f`: the footnote's `map`, as a
    /// fold's result maps (`foldl`'s `Fold` is a functor). It changes nothing else, so the
    /// contracts are this machine's.
    /// ```
    /// use affine_cat::{execution::*, fold::{count, sum, Sum}, iter::declare, machines::Pair, prelude::*};
    /// let src = || declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([3u32, 1, 5], "one reading each");
    /// // The mean, in one pass: a count and a total, then one division.
    /// let mean = Pair(count(), sum()).map_footnote(|(n, Sum(total))| total / n as u32);
    /// assert_eq!(mean.fold_wrapped(src()), Some(3));
    /// ```
    fn map_footnote<F, G, H: Fn(F) -> G>(self, f: H) -> MapFootnote<Self, H, F> {
        MapFootnote(self, f, P)
    }

    /// Items are `Result`s, and the first `Err` stops them. On a machine, `Ok` items go to
    /// it and the first `Err` becomes the footnote. On a stream, it is the stream of the
    /// `Ok`s before the first `Err`, which ends it and is kept: [`UntilErr::end`] gives it.
    /// The rest is not read, so the input must be one that may be stopped (`CanExitEarly`).
    /// Like `filter`, it may end where its input never ends.
    ///
    /// Which `Ok`s come before the first `Err` depends on the order. In order, they are a
    /// prefix, and any consumer reads them. In no order (a `HashSet`), they are a part no
    /// order fixes ([`SoFar`] in the exit clause: what has arrived so far), and only a consumer that needs no order and may stop early reads
    /// them (`any`, `all`). Law: a consumer that is commutative (`AnyOrder`) and safe to stop
    /// early (`CanExitEarly`: its answer on a part is an answer) answers rightly for the part
    /// before the first `Err` in any arrival order, since that is one such part; any other
    /// consumer would answer for a part chosen by the arrival. A machine stops at the first
    /// `Err` it is given, so its form needs an order ([`StopsAtErr`]).
    /// ```
    /// use affine_cat::{fold::{sum, Sum}, prelude::*, vec};
    /// let parsed = || vec!["1", "2", "x", "4"].into_iter().map(|s| s.parse::<u32>());
    /// // A machine: the total of the `Ok`s, or the first `Err`.
    /// assert!(sum::<u32>().until_err().fold(parsed()).is_err());
    /// // A stream: the `Ok`s before the first `Err`; `end` gives the `Err`.
    /// let mut oks = parsed().until_err();
    /// assert_eq!((&mut oks).fold(Sum(0)), Sum(3));
    /// assert!(oks.end().is_err());
    /// ```
    /// Over a stream with no order, a consumer that is commutative and may stop early reads
    /// the `Ok`s before the first `Err`; one that reads to the end, or needs an order, is
    /// refused at the consumer:
    /// ```
    /// use affine_cat::{collections::HashSet, prelude::*};
    /// let parsed = HashSet::from([Ok(4u32), Ok(5), Err('x')]);
    /// assert!(parsed.into_iter().until_err().all(|n| n > 3));
    /// ```
    /// ```compile_fail,E0277
    /// use affine_cat::{collections::HashSet, fold::Sum, prelude::*};
    /// let parsed = HashSet::from([Ok(4u32), Ok(5), Err('x')]);
    /// // error: this stream is a part of a stream with no order (`SoFar`), and this consumer
    /// // needs the whole. A total of some part is not the total.
    /// let total = parsed.into_iter().until_err().fold(Sum(0));
    /// ```
    fn until_err<E>(self) -> UntilErr<Self, E> {
        UntilErr {
            inner: self,
            err: None,
        }
    }

    /// Items are `Result`s: `Ok` items go to this machine and every `Err` to `errors`. The
    /// footnote is this machine's footnote if there was no error, else the footnote of
    /// `errors`: every error, as with `Validated`. It never stops (a stopped machine's `Ok`s
    /// are dropped, and the errors go on), so its yields end as its input does
    /// ([`KeepsEnding`]):
    /// ```
    /// use affine_cat::{fold::{count, take_first}, machines::{Compose, Machine}, prelude::*, vec};
    /// let parsed = vec![Ok(1u32), Err('x'), Ok(2), Err('y')];
    /// assert_eq!(take_first().errors_into(count()).fold_wrapped(parsed), Some(Err(2)));
    /// ```
    /// ```compile_fail,E0277
    /// use affine_cat::{fold::{count, take_first}, iter::forever, machines::{Compose, Machine}};
    /// let oks = forever(0u32, |n| (Ok::<u32, char>(n), n + 1), "the n-th item, from n alone");
    /// // error: this stream may give items for ever, and this consumer reads to the end
    /// let _ = take_first().errors_into(count()).fold_wrapped(oks);
    /// ```
    fn errors_into<N>(self, errors: N) -> ErrorsInto<Self, N> {
        ErrorsInto(self, errors)
    }

    /// The same machine with `None` as its answer for no items, and `Some` of its footnote
    /// otherwise: the unit every answer gains as an `Option` (Haskell's `Maybe` over a
    /// semigroup), so a machine with no answer of its own for nothing is folded
    /// ([`Algebra`]). It changes nothing else.
    /// ```
    /// use affine_cat::{fold::{take_first, Max}, iter::forever, machines::Compose, prelude::*, vec};
    /// assert_eq!(forever(7u32, |n| (n, n + 1), "from n alone").fold_from(take_first().or_none()), Some(7));
    /// assert_eq!(vec![0u32; 0].into_iter().fold_from(take_first().or_none()), None);
    /// ```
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

/// A machine with its footnote mapped: [`Compose::map_footnote`].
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

/// `a.then(b)`. It needs what `a` needs, and what `a` must be given so that `b` gets what
/// it needs. `b` has no state until `a` first yields.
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
pub struct ErrorsInto<M, N>(M, N);
impl<T, E, F, FE, M: Machine<T, F>, N: Machine<E, FE>> Machine<Result<T, E>, Result<F, FE>>
    for ErrorsInto<M, N>
where
    M::InputContract: Stricter<N::InputContract>,
    <M::InputContract as Stricter<N::InputContract>>::Out: Clauses,
{
    type State = Validated<Stoppable<M::State>, Stoppable<N::State>>;
    type Yields = Option<M::Yields>;
    type InputContract = <M::InputContract as Stricter<N::InputContract>>::Out;
    /// `M`'s, but it never stops: a stopped `M` gives `None` and the errors go on, so its
    /// yields end as its input does ([`KeepsEnding`]).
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
                // The valid side's state moves next to the first error.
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

/// The state of [`ErrorsInto`]: no error yet, or the errors' state and the valid side's,
/// if it has started.
pub enum Validated<S, E> {
    /// Every item so far was `Ok`.
    Valid(S),
    /// At least one `Err`.
    Invalid(Option<S>, E),
}

/// A machine's state, and whether it has stopped: a stopped one is not stepped again.
/// [`Pair`]'s state is two of them; `Stoppable::new(s)` is one running at `s`.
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
/// Start a machine on its first item.
fn start_lane<T, F, M: Machine<T, F>>(m: &M, t: T) -> (Stoppable<M::State>, Option<M::Yields>) {
    let (state, flow) = m.first_step(t);
    let stopped = flow.is_break();
    (Stoppable { state, stopped }, continued(flow))
}
/// One step of the machine in `lane`, starting it if it has no state yet.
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
// parts do; a machine whose footnote says nothing says it of no items too.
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
/// Nothing in, so nothing reached `b`: its footnote is `None`, as when `a` never yields.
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
/// Nothing found.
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

/// Gives what it takes: the identity of `then`.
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
/// vocabulary). It has no state and never stops. It may change keys, so it provides only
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

/// Changes the values of pairs and keeps the keys, so it keeps every guarantee stated
/// about those keys[^p1]. A value may itself be a pair; what was
/// stated about the values' own keys is weakened as by `rekey` ([`KeepsKeys`]).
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

/// Keeps the items `f` says yes to; gives `None` for the others, so it yields once per
/// item. Dropping the `None`s (`iter::Iterator::only_some`) is what may stall.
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
/// [`Finite`], its step tabulated once. One class load and one cell load per item, no branch
/// on the state. Use it where a `match` on (state, input) is the hot loop: a lexer, a
/// validator, a parser's byte loop.
///
/// Classically a DFA is `(Q, Σ, δ, q₀, F)`, with `δ : Q × Σ → Q` and `F ⊆ Q`. Here:
/// * `Q` is `S: Finite`, `Σ` is `I: Finite`;
/// * `δ`, with an output `λ` on each transition (a Mealy machine), is
///   `step : S × I → S × ControlFlow<(), Y>`;
/// * a partial `δ`, or a dead state, is a cell that gives `Break`: the run stops there;
/// * `q₀` is `start`;
/// * `F ⊆ Q` is generalised to `done : S → F`, read when the input ends: acceptance is
///   `F = bool`;
/// * the input classes are the kernel of `i ↦ (s ↦ step(s, i))`: two inputs share a class
///   exactly when every state steps alike on them. They are derived, not supplied.
///
/// A Moore machine (an output `ρ` per state) embeds as `λ = ρ ∘ δ`:
/// `|s, i| { let t = δ(s, i); (t, Continue(ρ(t))) }`.
/// ```
/// use affine_cat::{collections::Seq, machines::{DfaMachine, Machine, MutatedBy, Stopped}};
/// use core::ops::ControlFlow::{Break, Continue};
/// // /ab*c/: a byte with no move goes to `Dead` and stops the run.
/// #[derive(Clone, Copy, PartialEq, Eq, Debug, affine_cat_derive::Finite)]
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
/// // Resumed at a state, it eats a run whole: the run's items, in order, on the table alone.
/// let mut at = (&dfa).start_at(dfa.start());
/// assert_eq!(at.try_eat(Seq::from(b"ab")), Ok(()));
/// assert_eq!(at.try_eat(Seq::from(b"bx")), Err(Stopped)); // `x` stops it: refused, untouched
/// assert_eq!(at.open().1, Q::A);
/// ```
///
/// * **Built** once, from a step ([`DfaMachine::tabulate`]) or from any machine with finite
///   state ([`DfaMachine::of`]: a [`Then`] or [`Pair`] of DFAs is one table). Shared through
///   `&self`; each run's state is an `S`.
/// * **Resumed** at any state with [`Machine::start_at`]: a sink, and a machine of its own.
/// * **Eats a run** ([`Seq`]) at a state, on the table alone: `Ok` when no item stops it, the
///   state then that after its items in order; else [`Stopped`], untouched (step the run's
///   items to the stop). The yields are dropped: eat runs where the answer is the state or
///   footnote. Runs come from `Seq::chunks` or `Seq::split_inclusive`.
/// * **Yields** are [`Stops`]: a cell may `Break`. Exact up to the decision still open on
///   finiteness: a stop that may never come counts as a stall ([`lattice::Stopping`]).
/// * **Sizes** are the types': classes `I::N`, rows `S::N`, each row the class count rounded
///   up to a power of two. A table past `2^24` cells, or an `I` past `2^16` values, is a
///   build error:
/// ```compile_fail,E0080
/// use affine_cat::machines::DfaMachine;
/// use core::ops::ControlFlow::Continue;
/// // error: a DfaMachine's input has at most 2^16 values, and its table at most 2^24 cells
/// let _ = DfaMachine::tabulate((0u8, false), |s, _: (u8, u8)| (s, Continue(())), |_| ());
/// ```
///
/// # Laws
/// For `d = DfaMachine::tabulate(start, step, done)`:
/// * **Table = function:** `d.next_step(&mut s, i)` gives `step(s, i)`'s flow and leaves
///   `step(s, i)`'s state in `s`; `d.end(s) = done(s)`; `d.first_step(i)` is `next_step` from
///   `start`, and `d.of_nothing() = done(start)`. Tested on all `S × I`.
/// * **Classes are the kernel:** `class(i) = class(j) ⇔ ∀ s. step(s, i) = step(s, j)`, so
///   every correct classing factors through this one (the coarsest)[^p1]. Tested on all pairs.
/// * **Action:** running `xs` then `ys` is running `xs ++ ys`[^p2]; so resuming at the state
///   after `xs` and reading `ys` is reading `xs ++ ys`[^p3].
/// * **Runs:** a run is eaten as its items in order when no cell breaks, and refused
///   untouched when one does[^p4]. Tested on every word up to length 6, in runs of 1, 2, 3.
/// * **Mealy trace:** with no `Break` in `xs`, the yields over `xs ++ ys` are those over `xs`,
///   then those over `ys` from the state after `xs`[^p5].
/// * **Closure:** `DfaMachine::of(&m, s)` is `m.start_at(s)` on every word, for `m` with
///   finite state. Tested for `Then` and `Pair` of DFAs on every word up to length 6 over a
///   small alphabet.
///
/// In Haskell: `foldl' step start` with `step` memoised (`Data.Machine.Mealy`, finite).
///
/// Category theory, exact: for finite `S`, `I`, the table is the iso
/// `Hom(S × I, X) ≅ X^{|S|·|I|}` at `X = S × (1 + Y)` (the first law). The classes are the
/// image factorisation `I ↠ I/ker κ ↣ (S × (1 + Y))^S` of the curried step `κ` (the second).
/// `feed` is a monoid homomorphism `I* → End(S)ᵒᵖ`. Finite sets are closed under `×` and
/// `1 + −`, and `Then`'s state is `S₁ × (1 + S₂)`, `Pair`'s `(2·S₁) × (2·S₂)`: so `of` applies
/// to any composite of DFAs, and changes its representation, not its behaviour (the closure
/// law). `S` is the user's, so not the minimal (Myhill–Nerode) one.
///
/// [^p1]: Proved in `agda/`: `Dfa.classes-are-positions`, `Dfa.kernel`, `Dfa.columns`.
/// [^p2]: Proved in `agda/`: `Action.feed-++`.
/// [^p3]: Proved in `agda/`: `Action.duplicate-resumes`.
/// [^p4]: Proved in `agda/`: `Dfa.walk-ok`, `Dfa.walk-refuses`, `Dfa.walk-++`.
/// [^p5]: Proved in `agda/`: `Dfa.trace-++`.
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

/// A run held an item on which the machine stops: a [`DfaMachine`] at a state refuses that
/// run untouched. Step its items ([`BlackboxMachine::step`]) to reach the stop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stopped;

/// Whether `from_index(index(x)) == x`, and `index(x) < N`, for every `x = from_index(i)`.
fn round_trips<X: Finite>() -> bool {
    use core::iter::Iterator as Std;
    Std::all(&mut (0..X::N), |i| {
        let x = X::from_index(i);
        x.index() < X::N && X::from_index(x.index()) == x
    })
}

impl<I: Finite, S: Finite, Y: Clone + PartialEq, F> DfaMachine<I, S, Y, F> {
    /// Tabulate `step` from every state on every input, and `done` on every state. Total:
    /// the types say every index is in range. The classes are derived (`I::N · S::N` calls of
    /// `step`). Panics if a `Finite` impl breaks its round trip.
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

    /// Tabulate a machine from a state: its `next_step` from every state, its `end` on every
    /// state. The table is `m.start_at(start)` (the closure law), so a machine built from
    /// DFAs is one table: a [`Then`] from `(a.start(), None)`, a [`Pair`] from
    /// `(Stoppable::new(a.start()), Stoppable::new(b.start()))`.
    /// ```
    /// use affine_cat::{machines::{DfaMachine, Machine, Then}, vec};
    /// use core::ops::ControlFlow::Continue;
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
    /// The start state: where `first_step` steps from, and a state to resume at.
    pub fn start(&self) -> S {
        self.start
    }
    /// The class of `i`: two inputs share one exactly when every state steps alike on them.
    #[inline(always)]
    fn class(&self, i: I) -> usize {
        usize::from(self.classes[i.index()])
    }
    #[inline(always)]
    fn cell(&self, s: S, i: I) -> &(S, ControlFlow<(), Y>) {
        &self.cells[(s.index() << self.shift) | self.class(i)]
    }
    /// The state after `items` from `s`, on the jump table; `None` if a cell breaks.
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
/// A DFA at a state eats a run of items whole, on the table, as eating them in order
/// (`feed-++`); a run with an item that stops it is refused untouched ([`Stopped`]). The
/// yields are dropped. Its need is the DFA's: each item once, in order, and so is the run's.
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

/// A Mealy machine from a function: the state starts as a copy of the first field and the
/// function steps it. Any step is allowed, so it needs the strongest contract, and an
/// iterator that promises nothing is refused:
/// ```compile_fail
/// use affine_cat::{iter::from_std, machines::{Machine, Mealy}};
/// Mealy(0, |s: &mut u32, x: u32| { *s += x; *s }).fold_wrapped(from_std([1, 2, 3]));
/// ```
/// ```
/// use affine_cat::{execution::*, iter::declare, machines::{Machine, Mealy}};
/// let ordered = declare::<Plain, _>([1, 2, 3], "a literal array");
/// assert_eq!(Mealy(0, |s: &mut u32, x: u32| { *s += x; *s }).fold_wrapped(ordered), Some(()));
/// ```
/// Each run starts from a copy of the seed, which is [`Wysiwyg`], so one run cannot see
/// what another did to a shared part of it. Its state is the seed's type, whatever unit that
/// type has: [`Machine::fold`] is `fold_wrapped` with the machine's own answer for no items, never a
/// fold from the unit of the state's type.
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

/// Pairs each item with its position. It is `fold::Count` read after every item,
/// so the two differ only in exit policy: positions are right on any prefix, a count only
/// at the end. Positions need every item once, in order.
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
/// (0, x). An item again right after itself gets the number it already had and changes
/// nothing[^p1], so repeats are allowed.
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

/// Counts within each key: the n-th value of key k becomes (k, (n, value)). One counter
/// per key, so the numbers do not depend on how keys interleave[^p1].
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

/// The first `n` items. A machine learns it is done only when the next item arrives, so it
/// reads item n + 1 and drops it (`iter::Iterator::take` reads exactly `n`). It may stop
/// early, so its input must allow that. It stops, so its yields end ([`Takes`]): a fold of it,
/// or of it then a fold, reads a stream that never ends.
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
/// both. Never neither: when neither gives, both have stopped.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum These<A, B> {
    /// Only the first gave (the second has stopped).
    This(A),
    /// Only the second gave (the first has stopped).
    That(B),
    /// Both gave.
    Both(A, B),
}
impl<A, B> These<A, B> {
    /// What each gave, as two options; not both `None`.
    pub fn options(self) -> (Option<A>, Option<B>) {
        match self {
            These::This(a) => (Some(a), None),
            These::That(b) => (None, Some(b)),
            These::Both(a, b) => (Some(a), Some(b)),
        }
    }
    /// Two options as these, or `None` when neither gave.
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
/// the other does to its copy. It needs what both need. Each step gives what both give
/// ([`These`]: a side that has stopped gives nothing); it stops when both have stopped; its
/// footnote is both footnotes.
///
/// It stops when both parts have, so a server after it is refused: the server would read
/// what ended when the pair stopped.
/// ```compile_fail,E0277
/// # use affine_cat::{execution::*, fold::take_first, iter::forever, machines::{After, Compose, Folds, Machine, Pair, Stops, Take}};
/// # use core::ops::ControlFlow::{self, Continue};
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
/// let naturals = forever(0u32, |n| (n, n + 1), "the n-th item, from n alone");
/// // error: no stream meets this consumer's finiteness clause (`Refused`)
/// let _ = Pair(take_first(), Take(2)).then(Server).fold_wrapped(naturals);
/// ```
/// It yields while either part does, so a server beside a summary over a stream that never
/// ends never stops yielding unless the server does, and the summary's yields never end:
/// reading the pair to the end is refused, as the summary alone is.
/// ```compile_fail,E0277
/// # use affine_cat::{execution::*, fold::count, iter::forever, machines::{After, Folds, Machine, Pair, Stops}};
/// # use core::ops::ControlFlow::{self, Break, Continue};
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
/// let requests = forever(1u32, |n| (n, n + 1), "the n-th request");
/// // error: this stream may give items for ever, and this consumer reads to the end
/// let _ = Pair(Server, count()).fold_wrapped(requests);
/// ```
/// Beside a part that stops, it is read ([`Longer`]):
/// ```
/// # use affine_cat::{execution::*, fold::take_first, iter::forever, machines::{After, Folds, Machine, Pair, Stops}};
/// # use core::ops::ControlFlow::{self, Break, Continue};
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
/// let requests = forever(1u32, |n| (n, n + 1), "the n-th request");
/// assert_eq!(Pair(Server, take_first()).fold_wrapped(requests), Some((1 + 2, 1)));
/// ```
/// Over a stream that ends, the server's own need refuses it:
/// ```compile_fail,E0277
/// # use affine_cat::{execution::*, fold::count, machines::{After, Folds, Machine, Pair, Stops}, vec};
/// # use core::ops::ControlFlow::{self, Break, Continue};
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
/// Its yields give what both parts' give together ([`Both`]): where both may be cut short, so
/// may the pair,
/// ```
/// use affine_cat::{machines::{Echo, Pair}, prelude::*, vec};
/// let pairs = vec![3u32, 1, 4].into_iter().through(Pair(Echo, Echo));
/// assert_eq!(pairs.take(2).count(), 2);
/// ```
/// and where a part is a fold, the pair's yields are read whole:
/// ```compile_fail,E0277
/// use affine_cat::{fold::sum, machines::{Echo, Pair}, prelude::*, vec};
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
    /// One pair per item, not keyed by the old key ([`Rekeys`]); what both parts' yields give
    /// together ([`Both`]), and it yields while either part does ([`Longer`]).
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
/// What a step gave, if it went on.
fn continued<Y>(flow: ControlFlow<(), Y>) -> Option<Y> {
    match flow {
        Continue(y) => Some(y),
        Break(()) => None,
    }
}
/// One step of a started machine that may have stopped.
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
/// is skipped (`None`); the others go on. The footnote is a map of footnotes, keyed by the
/// first of equal keys to arrive, so keys are [`StableEq`].
#[cfg(feature = "std")]
pub struct EachKey<K, M>(pub M, P<fn() -> K>);
/// One state per key.
#[cfg(feature = "std")]
pub fn each_key<K, M>(m: M) -> EachKey<K, M> {
    EachKey(m, P)
}
#[cfg(feature = "std")]
impl<K: StableEq + Hash + Clone, V, F, M: Machine<V, F>>
    Machine<(K, V), std::collections::HashMap<K, F>> for EachKey<K, M>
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

/// After `merge`: `left` reads the left items and `right` the right ones. A side that
/// stopped is skipped. It needs, within each side, what both machines need; it provides
/// only idempotence and ending. A side that saw no item has no footnote.
/// ```compile_fail,E0277
/// use affine_cat::{fold::sum, machines::EachSide, prelude::*, vec};
/// let sides = vec![1u32, 2, 3].into_iter().merge(vec![10u32, 20]);
/// // error: only the whole of this stream is an answer, and this consumer reads part of it
/// let _ = sides.through(EachSide(sum::<u32>(), sum::<u32>())).any(|y| y.is_some());
/// ```
/// Where both sides may be cut short, so may what they yield together ([`Both`]):
/// ```
/// use affine_cat::{machines::{EachSide, Echo}, prelude::*, vec};
/// let sides = vec![1u32, 2, 3].into_iter().merge(vec![10u32, 20]);
/// assert!(sides.through(EachSide(Echo, Echo)).any(|y| y.is_some()));
/// ```
#[derive(Clone, Copy, Debug)]
pub struct EachSide<L, R>(pub L, pub R);
impl<T, FL, FR, L: Machine<T, FL>, R: Machine<T, FR, Yields = L::Yields>>
    Machine<(Side, T), (Option<FL>, Option<FR>)> for EachSide<L, R>
where
    L::InputContract: Stricter<R::InputContract>,
    <L::InputContract as Stricter<R::InputContract>>::Out: Clauses,
{
    type State = (Option<Stoppable<L::State>>, Option<Stoppable<R::State>>);
    type Yields = Option<(Side, L::Yields)>;
    type InputContract = Keyed<<L::InputContract as Stricter<R::InputContract>>::Out>;
    /// What both sides' yields give together ([`Both`]), in no order across the sides
    /// ([`Unordered`]). It never stops by itself, so its yields end as its input does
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

/// A fold per item, the rank operator: each item is a collection, and the machine it holds
/// folds that collection ([`Machine::fold`]). It yields the machine's answer
/// for each item, so it is a [`Map`] whose function is that fold, and needs and provides
/// what `Map` does. Each item must give what the machine needs, and must end:
/// ```compile_fail
/// use affine_cat::{collections::Vec, execution::*, fold::FoldFrom, iter::declare, machines::each, prelude::*, vec};
/// // A `Vec` with the list contract records the order, and these rows come in none.
/// let row = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([1u32, 2], "readings in no order");
/// vec![row].into_iter().through(each(FoldFrom(Vec::<u32>::new())));
/// ```
/// Its machine must have an answer for no items ([`OfNothing`]); for one that starts from
/// its first item (`Reduce`), map each item through its `fold_wrapped`: `map(|row| reduce().fold_wrapped(row))`.
///
/// The machine's footnote is the yield, not a field of `Each`'s value, so `Each` names it as
/// a type parameter, which [`each`] infers.
pub struct Each<M, F>(M, P<fn() -> F>);
/// A fold per item.
pub fn each<M, F>(m: M) -> Each<M, F> {
    Each(m, P)
}
impl<I: IntoIterator, F, M: Machine<I::Item, F> + OfNothing<F>> Machine<I> for Each<M, F>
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

/// A state that eats updates: each item is a function, applied in turn, starting from a
/// copy of the field, which is [`Wysiwyg`] for the reason given for [`Mealy`]. Any update is
/// allowed, so it needs the strongest contract. Every other fold is this one after a `map`
/// of its items to updates[^p1], and that `map` is the only one that gives
/// the same fold[^p2]: `Endo` over a stream of updates is the Cayley
/// view of a fold, and segments given as items of a stream become ordinary items whose
/// order and retries the contract checks. Its answer for no updates is the seed:
/// ```
/// use affine_cat::{execution::*, iter::declare, machines::{Endo, Machine}};
/// let none = declare::<Plain, _>(Vec::<fn(&mut u32)>::new(), "nothing");
/// assert_eq!(Endo(5u32).fold(none), 5);
/// ```
///
/// [^p1]: Proved in `agda/`: `Cayley.endo-hom`.
/// [^p2]: Proved in `agda/`: `Cayley.endo-unique`.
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
/// No updates: the seed.
impl<S: Wysiwyg + Clone> OfNothing<S> for Endo<S> {
    fn of_nothing(&self) -> S {
        self.0.clone()
    }
}

/// The first item that passes a test; it stops there. A later repeat cannot matter, so it
/// needs a consistent order only, and it may stop early. Its answer is its footnote, and it
/// stops when it finds, so its yields may end where its input never does: it searches a
/// stream that never ends, as `filter` then `first` does, and never returns if nothing passes.
/// ```
/// use affine_cat::{iter::forever, machines::{Find, Machine}};
/// let naturals = forever(0u32, |n| (n, n + 1), "the n-th item, from n alone");
/// assert_eq!(Find(|n: &u32| *n == 3).fold_wrapped(naturals), Some(Some(3)));
/// ```
/// A server after it would read what ended when `Find` stopped:
/// ```compile_fail,E0277
/// # use affine_cat::{execution::*, iter::forever, machines::{After, Compose, Find, Folds, Machine, Stops}};
/// # use core::ops::ControlFlow::{self, Break, Continue};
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
/// let naturals = forever(0u32, |n| (n, n + 1), "the n-th item, from n alone");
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
/// from what it has seen, not from when items arrive, so it is consistent when both
/// inputs are.
/// * `start` makes the state before any item, since the tee chooses the first side;
/// * `wants` says which side to read next;
/// * `left(None)` or `right(None)`: that side has ended. It must not want an ended side
///   again; when both have ended, it ends.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a tee that reads `{L}` and `{R}`",
    label = "`through_tee` takes a machine with two inputs",
    note = "two sorted streams into one: `merge_sorted`; both sides in no promised order, each with its side: `merge`, then `through(EachSide(left, right))`"
)]
pub trait Tee<L, R, Footnote = ()> {
    /// What it keeps between items.
    type State;
    /// What one step gives.
    type Yields;
    /// What it needs of the left input.
    type Left: Clauses;
    /// What it needs of the right input.
    type Right: Clauses;
    /// What it gives when its two inputs together provide `G` (`execution::Interleaved`).
    type Provides<G: Clauses>: Clauses;
    /// The state before any item.
    fn start(&self) -> Self::State;
    /// The side to read next.
    fn wants(&self, state: &Self::State) -> Side;
    /// One left item, or the left side ended.
    fn left(&self, state: &mut Self::State, l: Option<L>) -> ControlFlow<(), Self::Yields>;
    /// One right item, or the right side ended.
    fn right(&self, state: &mut Self::State, r: Option<R>) -> ControlFlow<(), Self::Yields>;
    /// Both inputs are over, or it stopped.
    fn end(&self, state: Self::State) -> Footnote;
}

/// The tee behind `merge_sorted`: gives the smaller head, the left one at a tie. It holds
/// at most one item from each side, and gives every item before both sides have ended.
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

// std's containers and texts as states. A std container claims nothing afterwards (it has
// no contract), so it needs nothing; the doppelgängers in `collections` carry what they ate.
// A set's own order must be the same in every session (`StableOrd`). A text records the
// order and the number of its pieces, and reading it back provides `Text`, so it needs the
// strongest contract.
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
/// A text eats pieces of text: `char`s, `&char`s, `&str`s, `String`s, `Box<str>`s and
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
        /// An OS string eats OS strings, as std's `OsString: FromIterator` does.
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
/// A path eats its components in order, as std's `PathBuf: FromIterator` does.
#[cfg(feature = "std")]
impl<P: AsRef<std::path::Path>> MutatedBy<P> for std::path::PathBuf {
    type Contract = Strict;
    type Error = Infallible;
    fn try_eat(&mut self, p: P) -> Result<(), Infallible> {
        self.push(p);
        Ok(())
    }
}

// std's sinks as states. A formatter is only ever lent: others wrote to it before and will
// after, so it is folded into in place (`items.try_fold(f)`) and has no unit. Its order is
// its content: `Strict`.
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

    /// `Both` gives the meet of two yields and pulls a need back to the meet of the two needs.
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
        Seq::<u8, crate::execution::Plain>::declare(w, "a test word")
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

    /// Law: resuming at the state after `xs` and reading `ys` is reading `xs ++ ys`: its
    /// yields are those over `xs`, then those after (the Mealy trace), and the footnote is one.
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

    /// Eating a run is eating its items in order (`feed-++`); a run with an item that stops
    /// the machine is refused untouched, so the state is that before the run.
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
                    let runs =
                        Seq::<u8, crate::execution::Plain>::declare(w, "a test word").chunks(n);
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
            >(r, "a row to be summed")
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

    /// A machine with a seed of its own, whose state's type has a unit: `fold` is `fold_wrapped`, with
    /// the machine's answer for nothing, and never starts from `Vec::new()`.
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
        let rows = declare::<crate::execution::Plain, _>(vec![vec![1u32], Vec::new()], "two rows");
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
