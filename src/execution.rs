//! # `execution` — the contract a stream declares about how it runs
//!
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{collections::HashSet, fold::{Last, Sum}};
//! // `vec!` carries the list contract: it declares an order, so it has a last item.
//! assert_eq!(vec![2u32, 2, 87].into_iter().fold(Last(0)), Last(87));
//! // A set declares no order, and a total requires none.
//! assert_eq!(HashSet::from([2u32, 87]).into_iter().fold(Sum(0)), Sum(89));
//! ```
//!
//! Take the stream `[2, 2, 87]`. Which other streams count as the same answer depends on what
//! the stream means, and on the laws of whatever reads it. A contract states which.
//!
//! * `[2, 2, 87]` is only `[2, 2, 87]`. This is the strictest contract, and the plainest.
//!   Every item arrives once, in the same order on every run, and a reader reads it to the
//!   end. Most consumers require it.
//! * `[2, 2, 87]` = `[2, 87]` = `[2, 87, 87, 87]`, but not `[87, 2]`: a step may be retried
//!   ([`Stutters`]). The question is not whether there are duplicates. The question is
//!   whether duplication means anything. Where it does, each `2` is a different 2. A retried
//!   step is the same event delivered again at once. Block replay is not this contract:
//!   at-least-once redelivery after a crash gives `[2, 87, 2, 87]`, which no named contract
//!   covers yet.
//! * `[2, 2, 87]` = `[87, 2, 2]` = `[2, 87, 2]`, but not `[87, 2]` or `[2, 87]`: duplicates
//!   mean something and order does not. A tally of costs to be summed reads this way, as do
//!   the ages of everyone in a room and a bag of words.
//! * `[2, 2, 87]` is not `[2, 2]`. `[2, 2]` is still a valid answer, and nothing downstream
//!   is wrong: a reader may stop early.
//! * `[2, 2, 87]` = `[2, 87, 2, 2, 2, 2]` = `[87, 2]` = `[2, 87]`: a set. The user IDs that
//!   opted out of a mailing list read this way, where the order and the duplication come
//!   from the database.
//!
//! So a contract is four clauses, one type each.
//!
//! * `Idempotence`: [`RepeatsMatter`], or [`Idempotent`]. `Idempotent` means a step may be
//!   retried, so its item arrives again right after itself. Equal items from different steps
//!   are not repeats.
//! * `Consistency`: [`ConsistentOrder`], [`AnyOrder`], or [`Per`] for streams of pairs.
//!   `ConsistentOrder` means the same order on every run. That order need not be sorted.
//! * `Finiteness`: the set of what a stream may do ([`Fin`]): end, stall, or go on for ever.
//!   A stall is a call that never returns. [`AlwaysEnds`] is {end}, and [`NeverEnds`] is {for
//!   ever}. [`EndsOrStalls`] is {end, stall}: what a source the crate cannot see gives, and
//!   what reading to the end accepts. [`AnyEnding`] is all three, and as a requirement it
//!   asks nothing.
//! * `ExitPolicy`: [`CanExitEarly`], [`MustFinish`], or [`SoFar`]. `CanExitEarly` means every
//!   prefix is a valid answer, so whoever reads the stream may stop early. `MustFinish` means
//!   only the whole stream is a valid answer, and stopping early gives a wrong answer.
//!   `SoFar` is what has arrived so far: a part an arrival chose, such as what `until_err`
//!   leaves of an unordered stream. A running total can exit early, and a total must finish.
//!
//! As a requirement, the exit clause reads the other way round. [`AnyExit`] asks nothing.
//! `MustFinish` requires the whole, so it refuses `SoFar`. `CanExitEarly` may stop early, so
//! it reads `SoFar`. [`EveryPrefix`] requires both.
//!
//! A stored stream has finished and is held whole. For it, the exit clause is about any part
//! of it, read from either end. Under `CanExitEarly`, a part read from the back (the last
//! item) is as much an answer as one read from the front. Under `MustFinish`, neither is. So
//! reading a stored stream in reverse keeps its contract.
//!
//! [`Provides`] and [`Needs`] are two names for one type, [`Execution`]. Write `Provides`
//! where something gives items, and `Needs` where something takes them. [`Satisfies`]
//! compares the two, and a stronger contract never hurts.
//!
//! **Read a `Needs` right.** In a `Needs`, each clause names the weakest stream accepted:
//! `Idempotent`, `AnyOrder`, `AnyEnding` and `AnyExit` accept every stream. So
//! [`Any`] = `Needs<Idempotent, AnyOrder, AnyEnding, AnyExit>` requires nothing, and
//! [`Strict`] = `Needs<RepeatsMatter, ConsistentOrder, AnyEnding, AnyExit>` requires each
//! item once, in order. The finiteness of a requirement is the set of behaviours it accepts.
//! `AlwaysEnds` accepts a stream that ends. `EndsOrStalls` accepts one that ends or waits,
//! and `NeverEnds` accepts one that never ends.
//!
//! Contracts with a name of their own:
//!
//! * [`Plain`] — the list contract: what arrays and `vec!` provide.
//! * [`Text`] — the same, for texts.
//! * [`Stutters`] — in order, and repeats are noise.
//! * [`ByHand`] — a hand-written `Vec`: it ends, and it declares nothing of repeats or order.
//!
//! Requirements with a name of their own:
//!
//! * [`Any`] — nothing at all.
//! * [`Counted`] — each item once, in any order.
//! * [`InOrder`] — an order, where repeats may be noise: the requirement of [`Stutters`].
//! * [`Strict`] — each item once, in order.
//! * [`Ends`] — only that the stream ends.
//! * [`MayStop<U, C>`](MayStop) — a search: `U` and `C`, and a reader may stop early.
//!
//! ## A refusal, and the three ways to fix it
//!
//! Apply a running total to readings that arrive in no fixed order, and the compiler rejects
//! the pair:
//!
//! ```text
//! error[E0277]: this stream has no order that is the same on every run, and this consumer needs one
//!   --> src/main.rs:11:48
//!    |
//! 11 |     let _: Vec<_> = readings.through(Running(sum())).collect();
//!    |                              ------- ^^^^^^^^^^^^^^ needs `ConsistentOrder`; the stream gives `AnyOrder`
//!    |
//!    = note: a `HashSet`, `HashMap`, channel or environment has no order: sort it
//!            (`.sorted()`), collect a `BTreeSet`/`BTreeMap`, or keep it unordered
//!            (`Vec::from_stream`, a set, a total)
//! ```
//!
//! Read the three parts in this order. The `message` names the clause that failed, in words.
//! The `label` names the two types: what the consumer requires, and what the stream declares.
//! The `note` lists the ways out. Here there are three, and each one is a decision about the
//! program rather than about the types.
//!
//! 1. Give the stream an order. `.sorted()` builds one from the content, the same whatever
//!    the arrival, and the sorted stream declares `ConsistentOrder`.
//! 2. Hold an order from the start. A `BTreeSet` or a `BTreeMap` declares `ConsistentOrder`,
//!    where a `HashSet` or a `HashMap` declares `AnyOrder`.
//! 3. Keep the stream unordered, and ask for an answer that requires no order. Examples are
//!    a total, a count, a set, `max`, `min`, `any`, `all` and `Vec::from_stream`.
//!
//! The first two fixes cost work at run time. The third costs nothing, and it is the right
//! fix wherever the order was never part of the answer.
//!
//! One trait reports each clause: [`IdempotenceMetBy`], [`OrderMetBy`], [`EndingMetBy`] and
//! [`ExitMetBy`]. Every refusal of a contract comes from one of those four. [`Satisfies`] is
//! the bound that asks all four at once.
//!
//! ## Laws
//!
//! A contract is a set of equations on sequences, and a stream's meaning is its class under
//! them. The free monoid is the list, the free commutative monoid is the bag, and the free
//! semilattice is the set. Those are three of the four corners of idempotence × order: the
//! list contract (Haskell's `[a]`), the bag and the set. The fourth corner is words with each
//! run squashed to one, which is not a band (`Square.not-a-band`). `Square.list-corner` and
//! `Square.set-exact` give the classes of the list and the set. `Square.bag-corner` proves only
//! that two blocks commute. `Square.stutter-exact` gives the classes of the fourth corner over
//! lists of naturals; for other items, it is argued. That the first three are free is argued,
//! not proved.
//!
//! [`Satisfies`] is the refinement order: one contract refines another when it is at least as
//! strong in every clause. So it is the product of four orders, one per clause. Idempotence
//! is a chain. Unkeyed order is a chain, and keyed orders ([`Per`]) can be incomparable: no
//! order holds between `Per<AnyOrder, ConsistentOrder>` and `Per<ConsistentOrder, AnyOrder>`.
//! `Meet` models one level of `Per`; nested `Per` is argued. Finiteness is the powerset
//! lattice of {ends, stalls, never} under
//! inclusion ([`Fin`]). The exit clause is two bits ([`Exits`]). Every meet is total
//! ([`lattice`]; `Lattice.meet-exact`, `Lattice.needMeet-exact`).
//!
//! An adapter's effect on finiteness is a relation on atoms. Its image is what the adapter
//! provides. Its universal preimage is what it requires. The two form a Galois
//! connection: an adapter's output contract and its input requirement determine each other.
//! `Lattice.galois` proves it for every relation. The test `image_and_preimage_are_adjoint`
//! checks it on the crate's types.
//!
//! Chaining two streams gives no behaviour that neither of them gives. So a requirement met
//! by each stream is met by the chain, and [`Plain`] is the unit of chaining. In every clause
//! but finiteness the converse holds too (`Meet.each⇒chained-meets`,
//! `Meet.chained-meets⇒each`, `Meet.plain-is-unit`). The proof models finiteness as the
//! powerset of the three atoms (`Lattice.Fin`). It models the exit clause as two bits
//! (`Lattice.Given`), and `SoFar` is the point `Lattice.prefixG`.
//!
//! A chain whose first stream stalls or never ends hides the second
//! (`Meet.chained-not-meet`). So `Plain` is not the top of the order. A server requires a
//! stream that never ends, and `Plain` does not declare one (`Meet.plain-is-not-top`).
//!
//! The traits at the end of this module compute what two streams provide together
//! ([`Chained`], [`Zipped`], [`Merged`], [`Flattened`], [`Interleaved`], [`Joined`]).
//!
//! A footnote on a claim names the lemma of the proof corpus in `agda/` that proves it, one
//! module per file. `agda/README.md` states how to check them. A claim with no footnote is
//! argued, or tested where a test is named.

use core::marker::PhantomData as P;

/// The contract vocabulary is the crate's own. Every trait of this module that computes or
/// compares contracts has this private supertrait. So no type outside the crate can declare
/// itself a contract, or declare one contract stronger than another. A contract is stated
/// only where the crate's traits make it a law: implementing [`crate::iter::Iterator`],
/// [`crate::iter::IntoIterator`] or [`crate::machines::MutatedBy`].
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::execution::*;
/// struct Mine;
/// impl Clauses for Mine {
///     type Idempotence = RepeatsMatter;
///     type Consistency = ConsistentOrder;
///     type Finiteness = AlwaysEnds;
///     type ExitPolicy = CanExitEarly;
/// }
/// ```
/// A relation between contracts is the crate's on both sides. A type outside the crate is
/// not a clause that a requirement accepts:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::execution::*;
/// struct MyOrder;
/// impl OrderMetBy<MyOrder> for ConsistentOrder {}
/// ```
/// Nor is a keyed level built on one a contract:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::execution::*;
/// struct MyOrder;
/// type Mine = Provides<RepeatsMatter, Per<Per<MyOrder, MyOrder>, MyOrder>, AlwaysEnds, CanExitEarly>;
/// fn contract<G: Clauses>() {}
/// contract::<Mine>();
/// ```
pub(crate) mod sealed {
    pub trait Sealed {}
    /// The given side of a relation is the crate's too.
    pub trait Over<Given> {}
    impl<N: Sealed, Given: Sealed> Over<Given> for N {}
    macro_rules! sealed { ($($t:ty),*) => { $(impl Sealed for $t {})* } }
    sealed!(
        super::RepeatsMatter,
        super::Idempotent,
        super::ConsistentOrder,
        super::AnyOrder,
        super::Halts,
        super::Stalls,
        super::Endless,
        super::MustFinish,
        super::CanExitEarly,
        super::SoFar,
        super::AnyExit,
        super::EveryPrefix,
        super::Refused,
        super::lattice::Yes,
        super::lattice::No
    );
    impl<K, V> Sealed for super::Per<K, V> {}
    impl<H, S, E> Sealed for super::Fin<H, S, E> {}
    impl<A, B, C> Sealed for super::lattice::Rel<A, B, C> {}
    impl<U, C, F, E> Sealed for super::Execution<U, C, F, E> {}
}

/// A contract: one type per clause.
///
/// You never write `Execution` itself. Write [`Provides`] where something gives items, and
/// [`Needs`] where something takes them. Both are aliases of this type, so one type carries
/// a contract whichever side states it, and [`Satisfies`] compares the two sides.
///
/// # Laws
/// A contract is a point of a product of four orders, one per clause, and [`Satisfies`] is
/// that product order. The clauses are independent: a meet is taken clause by clause, and
/// every meet is total ([`lattice::GivenMeet`], [`lattice::NeedMeet`]). In the idempotence
/// and order clauses, the contract a state may claim is exactly the set of equations its step
/// keeps[^p1]. For a stream of pairs, the order across keys is free exactly when steps for
/// different keys commute[^p2].
///
/// [^p1]: Proved in `agda/`: `Square.Laws.exact`.
/// [^p2]: Proved in `agda/`: `Square.Keyed.keyed-sound`, `Square.Keyed.keyed-complete`.
pub struct Execution<Idempotence, Consistency, Finiteness, ExitPolicy>(
    P<(Idempotence, Consistency, Finiteness, ExitPolicy)>,
);

/// Every item arrives once.
///
/// Declare it where each event reaches the stream one time. Examples are an array, a `vec!` and the
/// rows of a query that cannot redeliver. Require it where a second arrival changes the answer: a
/// count, a total, a product, a position. Without it, a count includes a retried delivery twice,
/// and a total comes out too large.
///
/// A consumer that requires `RepeatsMatter` refuses a stream that declares [`Idempotent`]:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, iter::declare};
/// // It stands for a set's members, from a source that may deliver one twice.
/// let ids = declare::<Provides<Idempotent, AnyOrder, AlwaysEnds, CanExitEarly>, _>([7u32, 7, 9], "a literal array: each of its three items arrives once, in its written order; `Idempotent, AnyOrder` is weaker");
/// // error: items of this stream may arrive more than once (a count of a set's rows)
/// let n = ids.count();
/// ```
///
/// # Laws
/// With [`ConsistentOrder`], `RepeatsMatter` is the list corner. Two arrivals are the same
/// exactly when they are equal[^p1]. So the classes are the lists, and the list is the free
/// monoid. A step extends in exactly one way to an action of the lists[^p2]: that is the
/// universal property of the free monoid, in action form. With [`AnyOrder`] it is the bag
/// corner, and its classes form a commutative monoid[^p3]. That those classes are the bags,
/// the free commutative monoid, is argued, not proved.
///
/// It is the stronger of the two idempotence values: it satisfies both requirements, where
/// `Idempotent` satisfies only its own ([`IdempotenceMetBy`]).
///
/// [^p1]: Proved in `agda/`: `Square.list-corner`.
/// [^p2]: Proved in `agda/`: `Action.feed-unique`.
/// [^p3]: Proved in `agda/`: `Square.bag-corner`.
pub struct RepeatsMatter;
/// A step may be retried: its item arrives again, right after itself.
///
/// Declare it where a source may deliver the same event twice: a redelivered message, a set's
/// members, a reconnecting client. The answers that read it are the ones a repeat cannot
/// change: `max`, `min`, `any`, `all`, and in order `first`, `last`, `find`.
///
/// What repeats is a step, not a value: equal items from different steps are not repeats. A
/// retry that spans several steps also moves items, so it is a change of order as well
/// ([`AnyOrder`]). With that, a repeat may come at any later point: under `Idempotent` and
/// `AnyOrder`, an earlier copy of what comes later is the same arrival[^p1].
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, iter::declare};
/// let _ = declare::<Provides<Idempotent, AnyOrder, AlwaysEnds, CanExitEarly>, _>([1u8], "a literal array, each item once in its written order: `Idempotent, AnyOrder` is weaker").max();
/// ```
///
/// # Laws
/// With [`AnyOrder`], `Idempotent` is the set corner. Two arrivals are the same exactly when
/// they have the same members[^p2]. So the classes are the finite sets. That the set is the
/// free semilattice is argued, not proved. With [`ConsistentOrder`] it is the stuttering
/// corner, which is words with each run squashed to one. That is proved over lists of
/// naturals, and argued for other items. That corner is not a band[^p3].
///
/// It is the weaker of the two idempotence values, so every stream meets a requirement of
/// `Idempotent` ([`IdempotenceMetBy`]).
///
/// [^p1]: Proved in `agda/`: `Square.absorb`.
/// [^p2]: Proved in `agda/`: `Square.set-exact`.
/// [^p3]: Proved in `agda/`: `Square.stutter-exact` (over lists of naturals),
///     `Square.not-a-band`.
pub struct Idempotent;
/// The same order on every run.
///
/// Declare it where the order comes from the content and not from an arrival. Examples are
/// an array, a `vec!`, a `BTreeSet`, a `BTreeMap` and the bytes of a file. The order need not
/// be sorted. It
/// must only be the same on every run. Require it where the answer reads the order: `first`,
/// `last`, `position`, `step_by`, `skip`, a running fold. Without it, the answer changes
/// between runs, and no test reliably catches it.
///
/// `step_by` requires `ConsistentOrder`, and a `HashSet` declares [`AnyOrder`]:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::collections::HashSet;
/// let ids = HashSet::from([1u32, 2, 3, 4]);
/// // error: this stream has no order that is the same on every run
/// let _ = ids.into_iter().step_by(2);
/// ```
///
/// # Laws
/// The order clause is a two-element chain, and `ConsistentOrder` is its stronger value: it
/// satisfies both requirements ([`OrderMetBy`]). With [`RepeatsMatter`] it names the list
/// corner, where two arrivals are the same only when they are equal[^p1]. A step extends in
/// exactly one way to an action of the lists[^p2]. That the list is the free monoid is
/// argued, not proved.
/// `Per<ConsistentOrder, ConsistentOrder>` is this same value, read on a stream of pairs
/// ([`Per`]).
///
/// [^p1]: Proved in `agda/`: `Square.list-corner`.
/// [^p2]: Proved in `agda/`: `Action.feed-unique`.
pub struct ConsistentOrder;
/// No order that is the same on every run.
///
/// Declare it where the arrival chooses the order: a `HashSet`, a `HashMap`, a channel, the
/// environment, a directory. An `AnyOrder` stream still answers every question that the order
/// cannot change: a total, a count, a set, `max`, `min`, `any`, `all`. The questions it
/// refuses are the ones [`ConsistentOrder`] names, and such a refusal has
/// [three fixes](crate::execution#a-refusal-and-the-three-ways-to-fix-it).
///
/// # Laws
/// `AnyOrder` is the weaker value of the order chain, so every stream meets a requirement of
/// `AnyOrder` ([`OrderMetBy`]). With [`RepeatsMatter`] it names the bag corner, whose
/// classes form a commutative monoid[^p1]. With [`Idempotent`] it names the set corner, whose
/// classes are exactly the finite sets[^p2]. That these are the free commutative monoid and
/// the free semilattice is argued, not proved. A stop that an arrival places in an `AnyOrder`
/// stream leaves [`SoFar`], not a prefix ([`Cutting`]).
///
/// [^p1]: Proved in `agda/`: `Square.bag-corner`.
/// [^p2]: Proved in `agda/`: `Square.set-exact`.
pub struct AnyOrder;
/// Consistency of a stream of pairs: across keys, and within one key.
/// `WithinKey` may itself be a `Per`: one answer per level.
pub struct Per<AcrossKeys, WithinKey>(P<(AcrossKeys, WithinKey)>);
/// The finiteness clause: the set of behaviours a stream may show, one bit each.
///
/// [`Halts`] is "it gives `None` after finitely many items". [`Stalls`] is "it gives finitely
/// many items, then a call never returns". Three sources do that: a filter over an endless
/// stream that finds nothing more, a channel whose sender is still held, and a reader
/// waiting. [`Endless`] is "it gives infinitely many items, one at every call". Each slot
/// holds its atom or [`No`], and the named sets are aliases ([`AlwaysEnds`], [`NeverEnds`],
/// [`AnyEnding`], ...).
///
/// Where a stream declares the set, the set states what the stream may do. Where a consumer
/// requires it, the set states what the consumer accepts. The requirement is met when the
/// declared set is inside the required one.
///
/// A fold reads to the end ([`Ends`] = {ends, stalls}), so it refuses what may go on for ever.
/// `filter` of a stream that never ends never ends either: it stalls or goes on.
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::iter::forever;
/// let evens = forever(0u32, |n| (n, n.wrapping_add(1)), "the step reads only its seed and always returns: 0, 1, 2, ..., wrapping at `u32::MAX`").filter(|n| n % 2 == 0);
/// // error: this stream may give items for ever, and this consumer reads to the end
/// let _ = evens.count();
/// ```
/// Taken first, it ends, or stalls if nothing more passes, and a fold reads it:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::iter::forever;
/// let evens = forever(0u32, |n| (n, n.wrapping_add(1)), "the step reads only its seed and always returns: 0, 1, 2, ..., wrapping at `u32::MAX`").filter(|n| n % 2 == 0);
/// assert_eq!(evens.take(3).count(), 3);
/// ```
/// `cycle` of a stream that ends goes on for ever unless it is empty:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// // error: this stream may give items for ever, and this consumer reads to the end
/// let _ = vec![1u8, 2].into_iter().cycle().count();
/// ```
/// A claim may declare anything ([`AnyEnding`]), and it may not declare nothing
/// ([`Refused`], [`GivenEnding`]).
///
/// # Laws
/// Finiteness is the powerset lattice of {ends, stalls, never} under inclusion. So it has
/// eight values, and every meet and join is total ([`lattice::Intersection`],
/// [`lattice::Union`]; `Lattice.meet-exact`, `Lattice.join-exact`).
///
/// An adapter's effect on it is a relation on the three atoms ([`lattice::Rel`]). The image of that
/// relation is what the adapter provides. Its universal preimage is what the adapter requires. The
/// two form a Galois connection, so each one determines the other. `Lattice.galois` proves it for
/// every relation, and the test `image_and_preimage_are_adjoint` checks it on the crate's types.
pub struct Fin<Halts, Stalls, Endless>(P<(Halts, Stalls, Endless)>);
/// The atom "gives `None` after finitely many items", in the first slot of [`Fin`].
pub struct Halts;
/// The atom "gives finitely many items, then a call never returns", in the second slot of
/// [`Fin`].
pub struct Stalls;
/// The atom "gives infinitely many items, one at every call", in the third slot of [`Fin`].
pub struct Endless;
pub use lattice::No;
/// {ends}: known to end. What a stored stream, an array, a range and `unfold_ending` give.
pub type AlwaysEnds = Fin<Halts, No, No>;
/// {never}: it gives an item at every call, for ever. `forever`, a `RangeFrom`,
/// `iter::repeat` and a listener's connections declare it. As a requirement it accepts only a
/// stream that never ends: a server, which answers only by stopping. [`Satisfies`] shows both
/// sides of such a requirement.
pub type NeverEnds = Fin<No, No, Endless>;
/// {ends, stalls, never}: anything. As a requirement it asks nothing about ending.
///
/// A claim may declare it, and whoever reads the stream then meets what it requires:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, iter::declare};
/// let any = declare::<Provides<RepeatsMatter, ConsistentOrder, AnyEnding, CanExitEarly>, _>([1u8], "a literal array: it ends, and `AnyEnding` is weaker");
/// assert_eq!(any.first(), Some(1));
/// ```
pub type AnyEnding = Fin<Halts, Stalls, Endless>;
/// {ends, stalls}: it ends, or after its last item a call does not return. What reading to the
/// end accepts ([`Ends`]): it returns, or waits on what the stream waits on.
///
/// It is what a source gives whose code the crate cannot see. Examples are another crate's
/// iterator ([`crate::iter::from_unseen`]), std's `from_fn` and `successors`, `unfold`'s step,
/// a channel's senders, a reader of the operating system, and a directory. The crate counts
/// as a stall whatever such a source does after its last item that is not `None`. From here,
/// the end it waits for does not come, whether the other side blocks or goes on for ever.
///
/// The crate gives `Endless` only where it is known: `forever`, `RangeFrom`, `iter::repeat`,
/// `repeat_with`, a listener's connections, and these through `from_std`. So a fold refuses
/// what is known to go on for ever, and it reads what is not known to. `take(n)` of a source
/// is still `EndsOrStalls`, which no server accepts.
pub type EndsOrStalls = Fin<Halts, Stalls, No>;
/// {ends, never}: every call returns: it ends or goes on for ever. What `cycle` gives of a
/// stream that ends (it ends only if empty).
pub type NeverStalls = Fin<Halts, No, Endless>;
/// {stalls, never}: it never gives `None`: what `filter` leaves of a stream that never ends.
pub type StallsOrEndless = Fin<No, Stalls, Endless>;
/// {stalls}: finitely many items, then it waits for ever: what `filter` leaves of a stream
/// that stalls.
pub type AlwaysStalls = Fin<No, Stalls, No>;
/// The exit clause. Where a stream declares it, only the whole stream is an answer, and
/// stopping early gives a wrong answer. A fold's provisional totals are such a stream. Where
/// a consumer requires it, the consumer reads the whole stream, so it refuses [`SoFar`]. That
/// is what reading to the end asks ([`Ends`]).
///
/// A fold's yields are an answer only whole, so no reader of them may stop early:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::fold::sum;
/// let mut totals = vec![3u32, 1].into_iter().through(sum());
/// // error: only the whole of this stream is an answer, and this consumer reads part of it
/// let _ = totals.by_ref().any(|t| t > 3);
/// ```
///
/// # Laws
/// The exit clause is two bits, truncatable and whole ([`Exits`]). `MustFinish` is "not
/// truncatable, whole" where a stream declares it, and "whole required" where a consumer
/// requires it. For a fold's yields the crate computes the bits rather than choosing them.
/// [`lattice::Folded`] drops the truncatable bit and keeps the whole bit of the input, and
/// [`lattice::Unfolded`] is its universal preimage (`Lattice.folded-galois`; the test
/// `the_exit_clause_is_two_bits`). A fold's answer requires the whole stream, because the
/// last item of a prefix is not the last item of the stream (`ExitPolicy.last-prefix-wrong`).
pub struct MustFinish;
/// The exit clause. Where a stream declares it, every prefix is an answer. So whoever reads
/// it may stop early, and nothing downstream is wrong: `[2, 2]` is a valid answer of
/// `[2, 2, 87]`. Where a consumer requires it, the consumer may stop reading early (`first`,
/// `take`, `any`), so it refuses [`MustFinish`] and reads [`SoFar`].
///
/// `all` requires `CanExitEarly`, because it may stop at the first no. So it reads a part
/// that an arrival cut short ([`SoFar`]):
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::collections::HashSet;
/// let parsed = HashSet::from([Ok(4u32), Ok(5), Err('x')]);
/// assert!(parsed.into_iter().until_err().all(|n| n > 3)); // every `Ok` read is above 3
/// ```
///
/// # Laws
/// `CanExitEarly` is both bits of [`Exits`] set: truncatable, and whole. It is therefore the
/// strongest value a stream can declare, and it satisfies every requirement but [`Refused`].
/// The meet of the requirements `CanExitEarly` and [`MustFinish`] is [`EveryPrefix`]
/// ([`lattice::ExitStricter`]; `Lattice.needMeet-exact`, `Lattice.rust-exit₁`; the test
/// `the_exit_clause_is_two_bits`). A reader that stops early reads a prefix, and the first
/// item of a non-empty prefix is the first item of the stream (`ExitPolicy.first-prefix-exact`).
pub struct CanExitEarly;
/// The exit clause, declared only: what has arrived so far of another stream, cut where a
/// stop fell in no fixed order. The `Ok`s of an unordered stream before its first `Err`
/// ([`crate::machines::Compose::until_err`]) are such a part, and so is what `take_while` or
/// `take` leaves of one.
///
/// Which part it is depends on an arrival order the input does not fix. So reading it whole
/// gives the answer of some part. A consumer that requires the whole refuses it:
/// [`MustFinish`] in its requirement, as `count`, `sum`, `collect` and every fold have. A
/// consumer that may stop early reads it, because its answer on any part is an answer
/// ([`CanExitEarly`] in its requirement: `any`, `all`). Its finiteness is what the stop
/// leaves, as in order.
///
/// Law: take a consumer whose answer on a part is right and does not depend on order. Then
/// the part before the first stop, in any arrival order, is one such part. In every arrival
/// of the input's class, the cut is a part of that class (`Couplings.Cut.cut-is-a-part`).
/// Two arrivals of one class may cut to different parts (`Couplings.cut-depends-on-arrival`).
/// So the cut keeps the truncatable bit and drops the whole bit (`Couplings.cutting-bits`).
///
/// Which `Err` cut it is not read back (`UntilErr::end` requires an order): in no order it is
/// an arrival's choice. In order, `all_then_end` gives both:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// let parsed = vec![Ok(4u32), Ok(5), Err('x'), Ok(1)];
/// assert_eq!(parsed.into_iter().until_err().all_then_end(|n| n > 3), (true, Err('x')));
/// ```
/// A consumer that reads to the end refuses it, by the exit clause:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::collections::HashSet;
/// let parsed = HashSet::from([Ok(4u32), Ok(5), Err('x')]);
/// // error: this stream is a part of a stream with no order (`SoFar`), and this consumer needs the whole
/// let n = parsed.into_iter().until_err().count();
/// ```
pub struct SoFar;
/// The exit clause. As a requirement it asks nothing, and every stream meets it. Where a
/// stream declares it, neither the whole nor a part is an answer. That is what a fold yields
/// over [`SoFar`]: provisional answers, for some part.
pub struct AnyExit;
/// A requirement only: a consumer that may stop early and requires the whole. Only a stream
/// every prefix of which is an answer, the whole included, meets it ([`CanExitEarly`]
/// declared). It is the meet of the requirements [`MustFinish`] and [`CanExitEarly`].
pub struct EveryPrefix;
/// A requirement that no stream meets, in any clause.
///
/// It is what is left where something that must be read to its end feeds something that may
/// stop early: a fold, then `take`. It is also what is left where something that forgets the
/// order feeds something that requires one. A claim may not declare it, because no stream
/// gives it ([`GivenEnding`]):
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, iter::declare};
/// // error: `Refused` is no behaviour at all: no stream gives it
/// let _ = declare::<Provides<RepeatsMatter, ConsistentOrder, Refused, CanExitEarly>, _>([1u8], "a literal array: it ends, so `Refused` is false of it");
/// ```
pub struct Refused;

/// The arithmetic under the finiteness and exit clauses.
///
/// You never name these types in application code. The crate computes a clause in bits, and
/// reads the bits back as one of the named values you do write ([`AlwaysEnds`],
/// [`MustFinish`], ...). Read this module where generic code must state what the crate
/// computes, and where you check a law.
///
/// # Laws
/// A clause is a few bits ([`Yes`], [`No`], with `And`, `Or`, `Not`), and each named value is
/// what one combination of bits reads as. The crate computes the bits and does not tabulate
/// them. So every meet and every image is total: there is no table of pairs, and no pair is
/// left out.
///
/// Finiteness is the powerset lattice of three atoms under inclusion, so [`Union`] is its
/// join and [`Intersection`] its meet (`Lattice.join-exact`, `Lattice.meet-exact`). The exit
/// clause is two bits, so [`ExitAnd`] is the weaker of two declarations and [`ExitStricter`]
/// the meet of two requirements (`Lattice.givenAnd-exact`, `Lattice.needMeet-exact`). An
/// adapter is a relation on the atoms ([`Rel`]). [`Image`] with [`Preimage`] form a Galois
/// connection: `Image<R, F> ⊆ N` exactly when `F ⊆ Preimage<R, N>`. `Lattice.galois` proves
/// it for every relation, and the test `image_and_preimage_are_adjoint` checks it here.
///
/// [`Union`]: lattice::Union
/// [`Intersection`]: lattice::Intersection
/// [`ExitAnd`]: lattice::ExitAnd
/// [`ExitStricter`]: lattice::ExitStricter
/// [`Rel`]: lattice::Rel
/// [`Image`]: lattice::Image
/// [`Preimage`]: lattice::Preimage
pub mod lattice {
    use super::*;
    /// A bit that is set.
    pub struct Yes;
    /// A bit that is not set.
    pub struct No;
    /// A bit: [`Yes`] or [`No`]. The other items read bits back as a clause's named values.
    pub trait Bit: sealed::Sealed {
        /// Both set.
        type And<B: Bit>: Bit;
        /// Either set.
        type Or<B: Bit>: Bit;
        /// The other bit.
        type Not: Bit;
        /// With `Self` as the truncatable bit: the exit value given, whole or not.
        #[doc(hidden)]
        type GivenExit<W: Bit>: Exits;
        /// With `Self` as the whole bit, once truncatable.
        #[doc(hidden)]
        type GivenTruncatable: Exits;
        /// With `Self` as the whole bit, not truncatable.
        #[doc(hidden)]
        type GivenUntruncatable: Exits;
        /// With `Self` as the refused bit: the exit value required.
        #[doc(hidden)]
        type NeedExit<T: Bit, W: Bit>: Exits;
        /// With `Self` as the needs-truncatable bit.
        #[doc(hidden)]
        type NeedT<W: Bit>: Exits;
        /// With `Self` as the needs-whole bit, truncatable needed.
        #[doc(hidden)]
        type NeedTW: Exits;
        /// With `Self` as the needs-whole bit, truncatable not needed.
        #[doc(hidden)]
        type NeedW: Exits;
        /// This bit in the first slot of [`Fin`]: [`Halts`] or [`No`].
        type AsHalts: HaltsSlot;
        /// This bit in the second slot: [`Stalls`] or [`No`].
        type AsStalls: StallsSlot;
        /// This bit in the third slot: [`Endless`] or [`No`].
        type AsEndless: EndlessSlot;
        /// With `Self` as the halts bit: the set of behaviours, as its named value ([`Refused`]
        /// for none).
        #[doc(hidden)]
        type Build<S: Bit, E: Bit>: Ending;
        /// With `Self` as the stalls bit, halts not set.
        #[doc(hidden)]
        type BuildNoHalts<E: Bit>: Ending;
        /// With `Self` as the endless bit, neither halts nor stalls set.
        #[doc(hidden)]
        type BuildAlone: Ending;
    }
    impl Bit for Yes {
        type And<B: Bit> = B;
        type Or<B: Bit> = Yes;
        type Not = No;
        type GivenExit<W: Bit> = W::GivenTruncatable;
        type GivenTruncatable = CanExitEarly;
        type GivenUntruncatable = MustFinish;
        type NeedExit<T: Bit, W: Bit> = Refused;
        type NeedT<W: Bit> = W::NeedTW;
        type NeedTW = EveryPrefix;
        type NeedW = MustFinish;
        type AsHalts = Halts;
        type AsStalls = Stalls;
        type AsEndless = Endless;
        type Build<S: Bit, E: Bit> = Fin<Halts, S::AsStalls, E::AsEndless>;
        type BuildNoHalts<E: Bit> = Fin<No, Stalls, E::AsEndless>;
        type BuildAlone = Fin<No, No, Endless>;
    }
    impl Bit for No {
        type And<B: Bit> = No;
        type Or<B: Bit> = B;
        type Not = Yes;
        type GivenExit<W: Bit> = W::GivenUntruncatable;
        type GivenTruncatable = SoFar;
        type GivenUntruncatable = AnyExit;
        type NeedExit<T: Bit, W: Bit> = T::NeedT<W>;
        type NeedT<W: Bit> = W::NeedW;
        type NeedTW = CanExitEarly;
        type NeedW = AnyExit;
        type AsHalts = No;
        type AsStalls = No;
        type AsEndless = No;
        type Build<S: Bit, E: Bit> = S::BuildNoHalts<E>;
        type BuildNoHalts<E: Bit> = E::BuildAlone;
        type BuildAlone = Refused;
    }
    /// The first slot of [`Fin`]: [`Halts`] or [`No`].
    pub trait HaltsSlot: sealed::Sealed {
        /// Whether it is set.
        type Bit: Bit;
    }
    /// The second slot of [`Fin`]: [`Stalls`] or [`No`].
    pub trait StallsSlot: sealed::Sealed {
        /// Whether it is set.
        type Bit: Bit;
    }
    /// The third slot of [`Fin`]: [`Endless`] or [`No`].
    pub trait EndlessSlot: sealed::Sealed {
        /// Whether it is set.
        type Bit: Bit;
    }
    impl HaltsSlot for No {
        type Bit = No;
    }
    impl HaltsSlot for Halts {
        type Bit = Yes;
    }
    impl StallsSlot for No {
        type Bit = No;
    }
    impl StallsSlot for Stalls {
        type Bit = Yes;
    }
    impl EndlessSlot for No {
        type Bit = No;
    }
    impl EndlessSlot for Endless {
        type Bit = Yes;
    }
    /// `A` and `B`.
    pub type And<A, B> = <A as Bit>::And<B>;
    /// `A` or `B`.
    pub type Or<A, B> = <A as Bit>::Or<B>;
    /// Not `A`.
    pub type Not<A> = <A as Bit>::Not;

    /// The exit value a stream declares, from its bits: `T`, stopping early harms nothing;
    /// `W`, it is not an arrival-chosen part.
    pub type GivenExit<T, W> = <T as Bit>::GivenExit<W>;
    /// The exit value a consumer requires, from its requirement bits; `X`, nothing meets it.
    pub type NeedExit<T, W, X> = <X as Bit>::NeedExit<T, W>;
    /// What two streams give together, read as one: `chain`, `zip`, `merge`, side by side. A
    /// part is an answer of both only if it is an answer of each, and so for the whole
    /// (`Lattice.givenAnd-exact`).
    pub type ExitAnd<A, B> = GivenExit<
        And<<A as Exits>::Truncatable, <B as Exits>::Truncatable>,
        And<<A as Exits>::Whole, <B as Exits>::Whole>,
    >;
    /// The meet of two requirements: what both require.
    pub type ExitStricter<A, B> = NeedExit<
        Or<<A as Exits>::NeedsTruncatable, <B as Exits>::NeedsTruncatable>,
        Or<<A as Exits>::NeedsWhole, <B as Exits>::NeedsWhole>,
        Or<<A as Exits>::Refuses, <B as Exits>::Refuses>,
    >;
    /// A fold's yields over a stream that gives `E`. They are provisional answers, so a part of
    /// them is no answer. Whole, they are an answer exactly when the input was
    /// (`Lattice.folded-galois`).
    pub type Folded<E> = GivenExit<No, <E as Exits>::Whole>;
    /// What a stream must declare before a fold so that its yields meet `N`: the universal
    /// preimage of [`Folded`]. A requirement that may stop early is met by no fold's yields.
    pub type Unfolded<N> = NeedExit<
        No,
        <N as Exits>::NeedsWhole,
        Or<<N as Exits>::Refuses, <N as Exits>::NeedsTruncatable>,
    >;
    /// A stream cut where a stop fell in no fixed order. It is a part, and a part of it is
    /// still a part: `SoFar`, if the input may be stopped (`Couplings.Cut.cut-is-a-part`,
    /// `Couplings.Cut.cut-prefix`, `Couplings.cutting-bits`).
    pub type Parted<E> = GivenExit<<E as Exits>::Truncatable, No>;

    // The finiteness clause: a set of behaviours, one bit per atom.
    type H<F> = <F as Ending>::Halts;
    type S<F> = <F as Ending>::Stalls;
    type E<F> = <F as Ending>::Endless;
    /// The set with these bits, as its named value.
    pub type Set<H, S, E> = <H as Bit>::Build<S, E>;
    /// Either set's behaviours: what two streams may do, as one may (the weaker of two
    /// declarations).
    pub type Union<A, B> = Set<Or<H<A>, H<B>>, Or<S<A>, S<B>>, Or<E<A>, E<B>>>;
    /// Both sets' behaviours: what two requirements both accept (their meet).
    pub type Intersection<A, B> = Set<And<H<A>, H<B>>, And<S<A>, S<B>>, And<E<A>, E<B>>>;
    /// Whether every behaviour of `A` is in `B`, as a bit.
    pub type Subset<A, B> = And<Or<Not<H<A>>, H<B>>, And<Or<Not<S<A>>, S<B>>, Or<Not<E<A>>, E<B>>>>;
    /// The behaviours of `F` that a bit lets through: `F` if `B`, else none.
    pub type Gate<B, F> = Set<And<B, H<F>>, And<B, S<F>>, And<B, E<F>>>;

    /// An adapter's finiteness, as a relation on atoms. It states what the output may do when
    /// the input halts (`FromHalts`), stalls (`FromStalls`) or is endless (`FromEndless`). The
    /// crate makes both the image ([`Image`], what the output gives) and the universal
    /// preimage ([`Preimage`]) from it, so the two cannot drift. The preimage is what the input
    /// must declare for a requirement to hold after the adapter.
    pub struct Rel<FromHalts, FromStalls, FromEndless>(P<(FromHalts, FromStalls, FromEndless)>);
    /// What [`Rel`] states, read.
    pub trait Relation: sealed::Sealed {
        /// What the output may do when the input halts.
        type FromHalts: Ending;
        /// When the input stalls.
        type FromStalls: Ending;
        /// When the input is endless.
        type FromEndless: Ending;
    }
    impl<A: Ending, B: Ending, C: Ending> Relation for Rel<A, B, C> {
        type FromHalts = A;
        type FromStalls = B;
        type FromEndless = C;
    }
    type Hs<R> = <R as Relation>::FromHalts;
    type Ss<R> = <R as Relation>::FromStalls;
    type Es<R> = <R as Relation>::FromEndless;
    /// The image of `F` under `R`: every behaviour the output may show, for a behaviour of the
    /// input in `F`.
    pub type Image<R, F> = Union<Gate<H<F>, Hs<R>>, Union<Gate<S<F>, Ss<R>>, Gate<E<F>, Es<R>>>>;
    /// The universal preimage of `N` under `R`: the input behaviours every output of which is
    /// in `N`. `Image<R, F> ⊆ N` exactly when `F ⊆ Preimage<R, N>`.
    pub type Preimage<R, N> = Set<Subset<Hs<R>, N>, Subset<Ss<R>, N>, Subset<Es<R>, N>>;

    /// `take(n)`, and a machine that stops after `n`. An end ends. A stall may come before the
    /// `n`-th item or not. An endless stream gives its `n` items and ends.
    pub type Taking = Rel<AlwaysEnds, EndsOrStalls, AlwaysEnds>;
    /// `filter`, and whatever drops items. An end ends, and a stall stalls. An endless stream
    /// may keep giving, or stall in its search for the next item it keeps; it never ends.
    pub type Filtering = Rel<AlwaysEnds, AlwaysStalls, StallsOrEndless>;
    /// A machine that may stop: `take_while`, `until_err`, `Find`, a dead state, a server's
    /// shutdown. An end ends. A stall may come before the stop or not. An endless stream ends
    /// at the stop.
    ///
    /// Whether the stop comes is the step's, which the crate cannot see. So the crate counts a
    /// stop that does not come as a stall, as for a source ([`EndsOrStalls`]). A fold therefore
    /// reads a server's or a search's yields over a stream that never ends. The crate does not
    /// feed them to a server, since they may end.
    pub type Stopping = Rel<AlwaysEnds, EndsOrStalls, EndsOrStalls>;
    /// `cycle`: an empty stream ends, any other that ends goes on for ever; a stall stalls.
    pub type Cycling = Rel<NeverStalls, AlwaysStalls, NeverEnds>;
    /// What keeps every behaviour.
    pub type Keeping = Rel<AlwaysEnds, AlwaysStalls, NeverEnds>;

    /// `a.chain(b)`: `a`, then `b` if `a` ends.
    pub type Chained<A, B> =
        Set<And<H<A>, H<B>>, Or<S<A>, And<H<A>, S<B>>>, Or<E<A>, And<H<A>, E<B>>>>;
    /// `a.zip(b)`: it ends when either does, and a stall on either side stalls it. It is
    /// endless only when both are. `zip` reads `a` first, so `b` ending first also ends it.
    pub type Zipped<A, B> = Set<Or<H<A>, H<B>>, Or<S<A>, S<B>>, And<E<A>, E<B>>>;
    /// Two streams read in turn until both end: `merge`, a tee, or two machines side by side
    /// that each go on until they stop (`machines::Pair`). It ends when both do, and it stalls
    /// when either does. It is endless when one is endless and the other ends or is endless too.
    pub type Merged<A, B> =
        Set<And<H<A>, H<B>>, Or<S<A>, S<B>>, Or<And<E<A>, Or<H<B>, E<B>>>, And<E<B>, H<A>>>>;
    /// `flat_map`: each item of `O` read as a stream of `I`, to its end. It ends if the outer
    /// stream does (an empty one does whatever the inner streams do). It stalls where either
    /// stalls, or where an endless outer stream gives only empty streams. It is endless where an
    /// inner stream is, or where an endless outer stream keeps giving items.
    pub type Flattened<O, I> =
        Set<H<O>, Or<S<O>, Or<S<I>, And<E<O>, H<I>>>>, Or<E<I>, And<E<O>, H<I>>>>;

    // Whole contracts: total meets, clause by clause.
    type U<G> = <G as Clauses>::Idempotence;
    type C<G> = <G as Clauses>::Consistency;
    type F<G> = <G as Clauses>::Finiteness;
    type X<G> = <G as Clauses>::ExitPolicy;
    /// The weaker of two declarations, clause by clause: what is true of both. Total, so it
    /// may be written inside a `machines::ContractMorphism`. A keyed order reads as what it
    /// still provides without its keys (`AfterRekey::Out`), so it is exact on orders that
    /// state nothing per key.
    pub type GivenMeet<A, B> = Execution<
        <U<A> as IdempotenceClause>::Weaker<U<B>>,
        <<C<A> as AfterRekey>::Out as FlatOrder>::Weaker<<C<B> as AfterRekey>::Out>,
        Union<F<A>, F<B>>,
        ExitAnd<X<A>, X<B>>,
    >;
    /// The meet of two requirements, clause by clause: what meets both. Total, as
    /// [`GivenMeet`]. A keyed order reads as what it requires at every level
    /// (`AfterRekey::Says`). So it is exact on orders that state nothing per key, and never
    /// weaker than either requirement.
    pub type NeedMeet<A, B> = Execution<
        <U<A> as IdempotenceClause>::Stricter<U<B>>,
        <<C<A> as AfterRekey>::Says as FlatOrder>::Stricter<<C<B> as AfterRekey>::Says>,
        Intersection<F<A>, F<B>>,
        ExitStricter<X<A>, X<B>>,
    >;
}
use lattice::{Bit, Yes};

/// The idempotence clause: [`RepeatsMatter`] or [`Idempotent`].
///
/// It bounds [`Clauses::Idempotence`], and so the first parameter of `iter::declare`. The
/// bound is there so that a misplaced clause is refused at the claim, with a message, and not
/// wherever the stream is next read. Without it the blanket `Idempotent: IdempotenceMetBy<G>`
/// takes anything.
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, iter::declare};
/// // error: `AnyOrder` is not an idempotence clause
/// let _ = declare::<Provides<AnyOrder, AnyOrder, AlwaysEnds, CanExitEarly>, _>([1u8], "a literal array, each item once in its written order").max();
/// ```
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not an idempotence clause",
    label = "expected `RepeatsMatter` or `Idempotent` here",
    note = "`declare::<crate::execution::Provides<Idempotence, Consistency, crate::execution::AlwaysEnds, crate::execution::CanExitEarly>, _>`: first `RepeatsMatter` or `Idempotent`, then `ConsistentOrder`, `AnyOrder` or `Per<..>`"
)]
pub trait IdempotenceClause: sealed::Sealed {
    /// The weaker of two declarations: a repeat may come if either declares that it may.
    type Weaker<B: IdempotenceClause>: IdempotenceClause;
    /// The meet of two requirements: each item once if either requires it.
    type Stricter<B: IdempotenceClause>: IdempotenceClause;
}
impl IdempotenceClause for RepeatsMatter {
    type Weaker<B: IdempotenceClause> = B;
    type Stricter<B: IdempotenceClause> = RepeatsMatter;
}
impl IdempotenceClause for Idempotent {
    type Weaker<B: IdempotenceClause> = Idempotent;
    type Stricter<B: IdempotenceClause> = B;
}

// The order of contracts, one trait per clause. `Need: XMetBy<Given>` holds when what a
// stream declares in that clause is at least what the consumer requires. The four are one
// order (componentwise); they are four traits mainly so that a refusal names its clause in
// words: rustc reports the innermost unmet bound, so one shared trait gave one message for
// all four.

/// The idempotence clause of the contract order: `Need: IdempotenceMetBy<Given>`. It exists
/// for its error message; use [`Satisfies`].
#[diagnostic::on_unimplemented(
    message = "items of this stream may arrive more than once, and this consumer sees each arrival",
    label = "needs each item once (`{Self}`); the stream says a repeat means nothing (`{Given}`)",
    note = "ask what a repeat cannot change: `max`, `min`, `any`, `all`, and in order `first`, `last`, `find`; a stream read through a borrow (`by_ref`, `&mut it`) is read again later, which a repeat changes, so read it by value (`first`, `UntilErr::all_then_end`)",
    note = "for the members, collect a set (`BTreeSet`; `HashSet` of `StableEq` items); a set also merges equal items that were not retries: [2, 87, 2] in order is 3 events and 2 members",
    note = "a `Vec` filled by hand (`Vec<T, ByHand>`) and `iter::from_unseen` say items may repeat; `iter::declare` says otherwise only if the source really gives each item once"
)]
pub trait IdempotenceMetBy<Given>: sealed::Sealed {}
/// The order clause of the contract order: `Need: OrderMetBy<Given>`. It has a trait for
/// each error message; use [`Satisfies`].
pub trait OrderMetBy<Given>: sealed::Sealed + sealed::Over<Given> {}
impl<N: OrderMetAtAll + OrderAsNeeded<G>, G> OrderMetBy<G> for N {}
/// An order requirement that accepts some order: not [`Refused`]. It exists for its error
/// message.
#[diagnostic::on_unimplemented(
    message = "no stream meets this consumer's order clause (`Refused`)",
    label = "an order was given up before this consumer, and this consumer reads in order",
    note = "`EachSide` and `each_key` make streams in no order that is the same on every run, so what follows them may not read in order (`last`, `first`, `find`): read it in no order (`max`, `any`, a total, a set), or give it an order first (`.sorted()`)"
)]
pub trait OrderMetAtAll: sealed::Sealed {}
impl OrderMetAtAll for AnyOrder {}
impl OrderMetAtAll for ConsistentOrder {}
impl<K, V> OrderMetAtAll for Per<K, V> {}
/// The order clause when the requirement accepts some order. It exists for its error message.
#[diagnostic::on_unimplemented(
    message = "this stream has no order that is the same on every run, and this consumer needs one",
    label = "needs `{Self}`; the stream gives `{Given}`",
    note = "a `HashSet`, `HashMap`, channel or environment has no order: sort it (`.sorted()`), collect a `BTreeSet`/`BTreeMap`, or keep it unordered (`Vec::from_stream`, a set, a total)",
    note = "keyed (`Per<..>`): collecting pairs into a map keeps the last value per key, which needs each key's values in order; to merge them instead, fold into a map of summaries (`fold::FoldFrom::unit()`)",
    note = "stopping at the first refusal (`try_fold`, `try_folding`) also needs an order: which item is refused first depends on it"
)]
pub trait OrderAsNeeded<Given>: sealed::Sealed + sealed::Over<Given> {}
/// The finiteness clause of the contract order: `Need: EndingMetBy<Given>`, which holds when
/// `Given ⊆ Need`. Each atom has its own trait for its own error message; use [`Satisfies`].
pub trait EndingMetBy<Given>: sealed::Sealed {}
impl<N: Ending, G: Ending> EndingMetBy<G> for N
where
    lattice::Or<lattice::Or<N::Halts, N::Stalls>, N::Endless>: EndingMetAtAll,
    G::Endless: EndlessAsNeeded<N::Endless>,
    G::Stalls: StallsAsNeeded<N::Stalls>,
    G::Halts: HaltsAsNeeded<N::Halts>,
{
}
/// A finiteness requirement that accepts some behaviour: not [`Refused`]. It exists for its
/// error message.
#[diagnostic::on_unimplemented(
    message = "no stream meets this consumer's finiteness clause (`Refused`)",
    label = "something that may stop feeds something that needs a stream that never ends",
    note = "a server needs a stream that never ends; what may stop before it (`Find`, `take`, `take_while`, `Pair` of parts that stop, a DFA with a dead state) gives one that may end: give the server the stream itself, and stop inside the server"
)]
pub trait EndingMetAtAll: sealed::Sealed {}
impl EndingMetAtAll for Yes {}
/// The endless atom of the finiteness clause. It exists for its error message.
// ste-exception(5): rustc prints this for code it rejects, so the present tense ("it never
// returns") states something false about a program that does not run.
#[diagnostic::on_unimplemented(
    message = "this stream may give items for ever, and this consumer reads to the end: it would never return",
    label = "the finiteness clause: this stream may be endless (`Endless` in its `Fin<..>`)",
    note = "a fold runs its machine over the input and reads what it yields to the end (`Ends`): over a stream that never ends, only a machine whose yields end does (`take_first()`, `Take`, a server whose `YieldContract` says it stops); in order, take a prefix first (`.take(n)`) or read with a reader that stops (`first`, `find`); in no order (a socket's incoming connections), `any`, `all`, or a server's `fold_wrapped`; pumped, into a sink that may stop (`server.start_at(state)`, a `BlackboxMachine` of your own), not a state (`&mut total`)",
    note = "`unfold` may never end: if its step reaches `None`, say so with `unfold_ending`; `from_std` of `0..`, `repeat` or `repeat_with` never ends: take a prefix (`.take(n)`); `filter`, `take_while` and `cycle` of a stream that never ends may never end either"
)]
pub trait EndlessAsNeeded<Need>: sealed::Sealed {}
impl<G: Bit> EndlessAsNeeded<Yes> for G {}
impl EndlessAsNeeded<No> for No {}
/// The stalls atom of the finiteness clause. It exists for its error message.
#[diagnostic::on_unimplemented(
    message = "this stream may stall (a call that never returns), and this consumer needs every call to return",
    label = "the finiteness clause: this stream may stall (`Stalls` in its `Fin<..>`)",
    note = "`filter` (and `skip_while`, `flat_map`) of a stream that never ends stalls when nothing more passes; a channel or a reader waits; a server needs a stream that gives an item at every call: give it the stream itself, and filter inside it",
    note = "`Refused` in a need is met by no stream: something that may stop (`Find`, `take`, `take_while`, a DFA with a dead state) feeds something that needs a stream that never ends (a server)"
)]
pub trait StallsAsNeeded<Need>: sealed::Sealed {}
impl<G: Bit> StallsAsNeeded<Yes> for G {}
impl StallsAsNeeded<No> for No {}
/// The halts atom of the finiteness clause. It exists for its error message.
#[diagnostic::on_unimplemented(
    message = "this stream may end, and this consumer needs one that never ends",
    label = "the finiteness clause: this stream may end (`Halts` in its `Fin<..>`)",
    note = "`NeverEnds` in a need is met only by a stream that never ends: a server, which answers only by stopping; feed it `forever`, a `RangeFrom` or a listener's connections",
    note = "`Refused` in a need is met by no stream: something that may stop (`Find`, `take`, `take_while`, a DFA with a dead state) feeds something that needs a stream that never ends (a server); give the server the stream itself"
)]
pub trait HaltsAsNeeded<Need>: sealed::Sealed {}
impl<G: Bit> HaltsAsNeeded<Yes> for G {}
impl HaltsAsNeeded<No> for No {}
/// A finiteness a stream can declare: a set of behaviours that is not empty. A claim
/// ([`crate::iter::declare`], `Seq::declare`) is refused [`Refused`].
#[diagnostic::on_unimplemented(
    message = "`{Self}` is no behaviour at all: no stream gives it",
    label = "a stream gives at least one of `Halts`, `Stalls`, `Endless`",
    note = "`Refused` is a need that no stream meets; what a stream gives says what it may do: `AlwaysEnds`, `NeverEnds`, `EndsOrStalls`, `AnyEnding`, ..."
)]
pub trait GivenEnding: sealed::Sealed {}
macro_rules! given_endings { ($($h:ident $s:ident $e:ident;)*) => { $(impl GivenEnding for Fin<$h, $s, $e> {})* } }
given_endings! {
    Halts No No; No Stalls No; No No Endless; Halts Stalls No;
    Halts No Endless; No Stalls Endless; Halts Stalls Endless;
}
/// The exit clause of the contract order: `Need: ExitMetBy<Given>`, bit by bit. Each bit has
/// its own trait for its own error message; use [`Satisfies`].
pub trait ExitMetBy<Given>: sealed::Sealed {}
impl<N: Exits, G: Exits> ExitMetBy<G> for N
where
    N::Refuses: ExitMetAtAll,
    G::Truncatable: TruncatableAsNeeded<N::NeedsTruncatable>,
    G::Whole: WholeAsNeeded<N::NeedsWhole>,
{
}
/// The truncatable bit of the exit clause. It exists for its error message.
#[diagnostic::on_unimplemented(
    message = "only the whole of this stream is an answer, and this consumer reads part of it",
    label = "the exit clause: this consumer may stop early, and this stream is an answer only whole (`MustFinish`)",
    note = "a fold's answer is right only at the end: for an answer after every item, use `.through(scan::Running(fold))`; for the answer, `fold.fold_wrapped(items)`"
)]
pub trait TruncatableAsNeeded<Need>: sealed::Sealed {}
impl<G: Bit> TruncatableAsNeeded<No> for G {}
impl TruncatableAsNeeded<Yes> for Yes {}
/// The whole bit of the exit clause. It exists for its error message.
#[diagnostic::on_unimplemented(
    message = "this stream is a part of a stream with no order (`SoFar`), and this consumer needs the whole",
    label = "the exit clause: which part depends on an arrival order the stream does not fix",
    note = "only an answer that is right on any part, in any order, reads it: a consumer that needs no order and may stop early (`any`, `all`)",
    note = "for a whole answer, give the stream an order first (`.sorted()`) and stop in that order, or keep every `Err` (`machine.errors_into(errors)`)",
    note = "in generic code that reads to the end, pin the bit: `I::Contract: Clauses<ExitPolicy: Exits<Whole = lattice::Yes>>`"
)]
pub trait WholeAsNeeded<Need>: sealed::Sealed {}
impl<G: Bit> WholeAsNeeded<No> for G {}
impl WholeAsNeeded<Yes> for Yes {}
/// The refused bit of the exit clause. It exists for its error message.
#[diagnostic::on_unimplemented(
    message = "no stream meets this consumer's exit clause (`Refused`)",
    label = "something that must be read to its end is followed by something that stops early",
    note = "a fold's yields are an answer only whole: read them whole (`fold_wrapped`), or read the fold after every item (`.through(scan::Running(fold))`), which may be cut short"
)]
pub trait ExitMetAtAll: sealed::Sealed {}
impl ExitMetAtAll for No {}
macro_rules! met { ($tr:ident: $($a:ident <= $b:ident),*) => { $(impl $tr<$b> for $a {})* } }
met!(IdempotenceMetBy: RepeatsMatter <= RepeatsMatter);
met!(OrderAsNeeded: ConsistentOrder <= ConsistentOrder);
// The weakest requirement of each clause accepts every value of it, by one impl each, so that
// generic code over a contract with that clause unknown still meets it.
impl<G> IdempotenceMetBy<G> for Idempotent {}
impl<G: sealed::Sealed> OrderAsNeeded<G> for AnyOrder {}
impl<K, V> OrderAsNeeded<ConsistentOrder> for Per<K, V> {}
// The keyed impls are stated on `OrderMetBy`, so that generic code that bounds the public
// relation componentwise reaches them.
impl<K: OrderMetBy<K2>, V: OrderMetBy<V2>, K2, V2> OrderAsNeeded<Per<K2, V2>> for Per<K, V> {}
/// `Per<AnyOrder, AnyOrder>` is `AnyOrder`.
impl<K: OrderMetBy<AnyOrder>, V: OrderMetBy<AnyOrder>> OrderAsNeeded<AnyOrder> for Per<K, V> {}
/// `Per<ConsistentOrder, ConsistentOrder>` is `ConsistentOrder`.
impl<K, V> OrderAsNeeded<Per<K, V>> for ConsistentOrder where
    ConsistentOrder: OrderMetBy<K> + OrderMetBy<V>
{
}

/// The weaker of two declarations.
pub trait And<B>: sealed::Sealed {
    /// The weaker declaration.
    type Out;
}
macro_rules! and { ($($a:ident & $b:ident = $out:ident),*) => { $(impl And<$b> for $a { type Out = $out; })* } }
and!(
    Idempotent & Idempotent = Idempotent,
    Idempotent & RepeatsMatter = Idempotent,
    RepeatsMatter & Idempotent = Idempotent,
    RepeatsMatter & RepeatsMatter = RepeatsMatter,
    AnyOrder & AnyOrder = AnyOrder,
    AnyOrder & ConsistentOrder = AnyOrder,
    ConsistentOrder & AnyOrder = AnyOrder,
    ConsistentOrder & ConsistentOrder = ConsistentOrder
);
impl<K, V> And<Per<K, V>> for AnyOrder {
    type Out = AnyOrder;
}
impl<K, V> And<AnyOrder> for Per<K, V> {
    type Out = AnyOrder;
}
impl<K, V> And<Per<K, V>> for ConsistentOrder {
    type Out = Per<K, V>;
}
impl<K, V> And<ConsistentOrder> for Per<K, V> {
    type Out = Per<K, V>;
}
impl<K: And<K2>, V: And<V2>, K2, V2> And<Per<K2, V2>> for Per<K, V> {
    type Out = Per<K::Out, V::Out>;
}

/// The stricter of two requirements: what an input must declare so that both are met. The
/// crate computes it where one input feeds two consumers (`Pair`), and where it feeds a
/// consumer and whatever comes after it (`then`).
///
/// # Laws
/// Contracts are a lattice, clause by clause, ordered by [`Satisfies`]. `Stricter` is its
/// meet on requirements. [`And`], with [`lattice::Union`] and [`lattice::ExitAnd`], is the
/// weaker of two declarations.
///
/// Take a requirement that each of two streams meets. One stream and then the other meets it too,
/// because [`Chained`] gives no behaviour that neither gives. So a stream folded in segments
/// carries no record of what came before (`iter::Iterator::fold`), and [`Plain`] is the unit of
/// chaining. In every clause but finiteness the converse holds too[^p1].
///
/// [^p1]: Proved in `agda/`: `Meet.each⇒chained-meets` in every clause, and
/// `Meet.chained-meets⇒each` in idempotence, order and exit. The model's finiteness is the
/// powerset of three atoms (`Lattice.Fin`). Its exit clause is two bits (`Lattice.Given`),
/// and `SoFar` is the point `Lattice.prefixG`. `Meet.plain-is-unit` proves the unit.
pub trait Stricter<B>: sealed::Sealed {
    /// The stricter requirement.
    type Out;
}
macro_rules! stricter { ($($a:ident | $b:ident = $out:ident),*) => { $(impl Stricter<$b> for $a { type Out = $out; })* } }
stricter!(
    Idempotent | Idempotent = Idempotent,
    Idempotent | RepeatsMatter = RepeatsMatter,
    RepeatsMatter | Idempotent = RepeatsMatter,
    RepeatsMatter | RepeatsMatter = RepeatsMatter,
    AnyOrder | AnyOrder = AnyOrder,
    AnyOrder | ConsistentOrder = ConsistentOrder,
    ConsistentOrder | AnyOrder = ConsistentOrder,
    ConsistentOrder | ConsistentOrder = ConsistentOrder,
    Refused | Refused = Refused,
    Refused | AnyOrder = Refused,
    Refused | ConsistentOrder = Refused,
    AnyOrder | Refused = Refused,
    ConsistentOrder | Refused = Refused
);
impl<K, V> Stricter<Refused> for Per<K, V> {
    type Out = Refused;
}
impl<K, V> Stricter<Per<K, V>> for Refused {
    type Out = Refused;
}
impl<K, V> Stricter<Per<K, V>> for AnyOrder {
    type Out = Per<K, V>;
}
impl<K, V> Stricter<AnyOrder> for Per<K, V> {
    type Out = Per<K, V>;
}
impl<K, V> Stricter<Per<K, V>> for ConsistentOrder {
    type Out = ConsistentOrder;
}
impl<K, V> Stricter<ConsistentOrder> for Per<K, V> {
    type Out = ConsistentOrder;
}
impl<K: Stricter<K2>, V: Stricter<V2>, K2, V2> Stricter<Per<K2, V2>> for Per<K, V> {
    type Out = Per<K::Out, V::Out>;
}
impl<U1: Stricter<U2>, C1: Stricter<C2>, F1: Ending, E1: Exits, U2, C2, F2: Ending, E2: Exits>
    Stricter<Execution<U2, C2, F2, E2>> for Execution<U1, C1, F1, E1>
where
    C1::Out: AfterRekey,
{
    type Out =
        Execution<U1::Out, C1::Out, lattice::Intersection<F1, F2>, lattice::ExitStricter<E1, E2>>;
}

/// A consistency that does not mention keys, so `map` keeps it.
#[diagnostic::on_unimplemented(
    message = "the consistency of this stream is stated per key, and `map` may change the key",
    label = "use `map_values(f)` to keep the keys, or `rekey(f)` to give up what was stated per key",
    note = "`rekey(f)` is `map(f)` for entries whose keys may change: write `.rekey(f)` where `.map(f)` was",
    note = "in generic code, pin the order: `I::Contract: Clauses<Consistency = ConsistentOrder>` (or `AnyOrder`); `NotKeyed` holds exactly where `rekey(f)` changes nothing"
)]
pub trait NotKeyed: sealed::Sealed {}
impl NotKeyed for AnyOrder {}
impl NotKeyed for ConsistentOrder {}

/// How a `Per` consistency reads once the keys may have changed[^p1].
///
/// The possible arrivals are unchanged. What changes is the reading: "consistent within each
/// key" spoke about the old keys.
///
/// [^p1]: Proved in `agda/`: `Keyed.rekey-demotes`.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not an order clause",
    label = "expected `ConsistentOrder`, `AnyOrder` or `Per<..>` here",
    note = "`declare::<crate::execution::Provides<Idempotence, Consistency, crate::execution::AlwaysEnds, crate::execution::CanExitEarly>, _>`: first `RepeatsMatter` or `Idempotent`, then `ConsistentOrder`, `AnyOrder` or `Per<..>`"
)]
pub trait AfterRekey: sealed::Sealed {
    /// What the stream still declares: `ConsistentOrder` if every level did, else `AnyOrder`.
    type Out: AfterRekey<Out = Self::Out> + FlatOrder;
    /// The weakest the stream must be before `rekey` so that `Out` holds after it.
    type Before: AfterRekey;
    /// What it requires at every level: `AnyOrder` if every level is `AnyOrder`, else
    /// `ConsistentOrder`.
    type Says: FlatOrder;
    /// After the values change and the keys stay (`map_values`): the outer level is kept. A
    /// value may itself be a pair, so what was declared about the values' own keys reads as
    /// it does after a change of keys.
    type Revalued: AfterRekey;
    /// The weakest the stream must be before the values change so that `Revalued` holds.
    type Unrevalued: AfterRekey;
    /// The weakest the stream must be before a machine that forgets the order, so that
    /// `Self` holds after it. `AnyOrder` stays, and anything that requires an order is
    /// [`Refused`].
    type Unordered: AfterRekey;
}
/// An order clause that states nothing per key: [`ConsistentOrder`], [`AnyOrder`] or
/// [`Refused`].
///
/// Every order clause reads as one of these three. It reads as what it still provides after
/// the keys change (`AfterRekey::Out`, weaker), or as what it requires at every level
/// (`AfterRekey::Says`, stronger). On these three the meets are total.
pub trait FlatOrder: AfterRekey {
    /// The weaker of two declarations.
    type Weaker<B: FlatOrder>: FlatOrder;
    /// The meet of two requirements.
    type Stricter<B: FlatOrder>: FlatOrder;
    /// The meet with `ConsistentOrder`.
    #[doc(hidden)]
    type InOrder: FlatOrder;
}
impl FlatOrder for ConsistentOrder {
    type Weaker<B: FlatOrder> = B;
    type Stricter<B: FlatOrder> = B::InOrder;
    type InOrder = ConsistentOrder;
}
impl FlatOrder for AnyOrder {
    type Weaker<B: FlatOrder> = AnyOrder;
    type Stricter<B: FlatOrder> = B;
    type InOrder = ConsistentOrder;
}
impl FlatOrder for Refused {
    type Weaker<B: FlatOrder> = B;
    type Stricter<B: FlatOrder> = Refused;
    type InOrder = Refused;
}
impl AfterRekey for AnyOrder {
    type Out = AnyOrder;
    type Before = AnyOrder;
    type Says = AnyOrder;
    type Revalued = AnyOrder;
    type Unrevalued = AnyOrder;
    type Unordered = AnyOrder;
}
impl AfterRekey for ConsistentOrder {
    type Out = ConsistentOrder;
    type Before = ConsistentOrder;
    type Says = ConsistentOrder;
    type Revalued = ConsistentOrder;
    type Unrevalued = ConsistentOrder;
    type Unordered = Refused;
}
/// Nothing meets it before or after.
impl AfterRekey for Refused {
    type Out = Refused;
    type Before = Refused;
    type Says = Refused;
    type Revalued = Refused;
    type Unrevalued = Refused;
    type Unordered = Refused;
}
impl<V: AfterRekey> AfterRekey for Per<ConsistentOrder, V> {
    type Out = V::Out;
    type Before = ConsistentOrder;
    type Says = ConsistentOrder;
    type Revalued = Per<ConsistentOrder, V::Out>;
    type Unrevalued = Per<ConsistentOrder, V::Before>;
    type Unordered = Refused;
}
impl<V: AfterRekey> AfterRekey for Per<AnyOrder, V> {
    type Out = AnyOrder;
    type Before = V::Says;
    type Says = V::Says;
    type Revalued = Per<AnyOrder, V::Out>;
    type Unrevalued = Per<AnyOrder, V::Before>;
    /// Safe, and possibly stricter than it must be: an order within keys is not kept.
    type Unordered = Refused;
}
/// Keyed levels answer the weakest or the strongest: safe, and possibly stricter than they
/// must be. Each level must be an order clause itself.
impl<K, W, V: AfterRekey> AfterRekey for Per<Per<K, W>, V>
where
    Per<K, W>: AfterRekey,
{
    type Out = AnyOrder;
    type Before = ConsistentOrder;
    type Says = ConsistentOrder;
    type Revalued = AnyOrder;
    type Unrevalued = ConsistentOrder;
    type Unordered = Refused;
}

/// The clauses of a contract.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a contract",
    label = "expected `Provides<..>` or `Needs<..>` (four clauses) here",
    note = "a contract is `Provides<Idempotence, Consistency, Finiteness, ExitPolicy>`, or a name for one (`Plain`, `Text`, `Stutters`, `ByHand`; as a need, `Strict`, `Counted`, `InOrder`, `Ends`, `Any`)"
)]
pub trait Clauses: sealed::Sealed {
    /// [`RepeatsMatter`] or [`Idempotent`].
    type Idempotence: IdempotenceClause;
    /// [`ConsistentOrder`], [`AnyOrder`] or [`Per`].
    type Consistency: AfterRekey;
    /// A set of behaviours ([`Fin`]): [`AlwaysEnds`], [`NeverEnds`], [`EndsOrStalls`], ...
    type Finiteness: Ending;
    /// [`MustFinish`], [`CanExitEarly`] or [`SoFar`]; in a requirement, also [`AnyExit`] or
    /// [`EveryPrefix`].
    type ExitPolicy: Exits;
}
impl<U: IdempotenceClause, C: AfterRekey, F: Ending, E: Exits> Clauses for Execution<U, C, F, E> {
    type Idempotence = U;
    type Consistency = C;
    type Finiteness = F;
    type ExitPolicy = E;
}

/// What something gives: the contract on the giving side.
///
/// Write it where a stream, a collection or an adapter states what is true of its items. All
/// four clauses are stated, in this order: idempotence, consistency, finiteness, exit policy.
/// An unstated clause is a claim, so there is no short form.
///
/// A stream that declares each item once, in no fixed order, answers a count, a total and a
/// largest:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, iter::declare};
/// let readings = || declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([3u32, 1, 4], "a literal array, each item once in its written order: `AnyOrder` is weaker");
/// assert_eq!(readings().count(), 3);
/// assert_eq!(readings().sum::<u64>(), 8);
/// assert_eq!(readings().max(), Some(4));
/// ```
///
/// # Laws
/// `Provides` and [`Needs`] are one type, [`Execution`], so a contract is the same object on
/// both sides of a check. That lets an adapter's two sides be compared. It does not by itself
/// make them adjoint.
///
/// In the finiteness clause, what an adapter provides is the image of what its input
/// provides along a relation. What it requires is the universal preimage of what its output
/// must meet. For a relation stated exactly, the two form a Galois connection.
/// `Lattice.galois` proves it for every relation on the finiteness powerset. The test
/// `image_and_preimage_are_adjoint` checks it on the crate's types. An adapter that requires
/// more than the preimage is sound and not adjoint (`machines::ContractMorphism`). In the idempotence and
/// order clauses, a state may claim a contract exactly when its step keeps that contract's
/// equations[^p1]. For order across keys, the equation is that steps for different keys
/// commute[^p2].
///
/// [^p1]: Proved in `agda/`: `Square.Laws.exact`.
/// [^p2]: Proved in `agda/`: `Square.Keyed.keyed-sound`, `Square.Keyed.keyed-complete`.
pub type Provides<Idempotence, Consistency, Finiteness, ExitPolicy> =
    Execution<Idempotence, Consistency, Finiteness, ExitPolicy>;
/// What something takes: the contract on the taking side.
///
/// Write it where a consumer, a state or a machine states what it requires of the items it
/// reads. All four clauses are stated, as for [`Provides`]. Read each clause as the weakest
/// stream accepted, so `Needs<Idempotent, AnyOrder, AnyEnding, AnyExit>` ([`Any`]) requires
/// nothing at all.
///
/// `last` requires an order ([`InOrder`]), and a bag declares none:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, iter::declare};
/// let readings = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([3u32, 1], "a literal array, each item once in its written order: `AnyOrder` is weaker");
/// // error: this stream has no order that is the same on every run (the last of a bag)
/// let n = readings.last();
/// ```
///
/// # Laws
/// [`Satisfies`] orders requirements, and that order has all meets. [`Stricter`] is the meet,
/// clause by clause, and it is total ([`lattice::NeedMeet`]). So two consumers fed from one
/// input have a single stricter requirement, and the compiler computes it rather than taking
/// it on trust. A requirement that each of two streams meets is met by their chain. [`Plain`]
/// is the unit of chaining[^p1].
///
/// [^p1]: Proved in `agda/`: `Meet.each⇒chained-meets`, `Meet.plain-is-unit`.
pub type Needs<Idempotence, Consistency, Finiteness, ExitPolicy> =
    Execution<Idempotence, Consistency, Finiteness, ExitPolicy>;
/// The list contract: what arrays and `vec!` provide.
///
/// It is the strongest contract a finite stream declares. Every item arrives once, in the
/// same order on every run. The stream ends, and every prefix is an answer. Start here. A
/// literal, an array and a `vec!` carry `Plain`, so every method reads them. A stream loses
/// clauses only where a real source or a real adapter takes them away.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::fold::Last;
/// assert_eq!(IntoIterator::into_iter([2u32, 2, 87]).fold(Last(0)), Last(87));
/// ```
///
/// # Laws
/// `Plain` is the list corner of the idempotence × order square. Two arrivals are the same
/// exactly when they are equal[^p1]. So the classes are the lists. The list is the free
/// monoid: a step extends in exactly one way to an action of the lists[^p4]. `Plain` is
/// also the unit of chaining: `a.chain(b)` under `Plain` on either side gives the other
/// side's contract unchanged[^p2]. It is not the top of the whole order, because a server
/// requires a stream that never ends, which `Plain` does not declare[^p3].
///
/// [^p1]: Proved in `agda/`: `Square.list-corner`.
/// [^p2]: Proved in `agda/`: `Meet.plain-is-unit`.
/// [^p3]: Proved in `agda/`: `Meet.plain-is-not-top`.
/// [^p4]: Proved in `agda/`: `Action.feed-unique`.
pub type Plain = Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds, CanExitEarly>;
/// Requires nothing: repeats, any order, any ending, and it reads to the end.
pub type Any = Needs<Idempotent, AnyOrder, AnyEnding, AnyExit>;
/// Requires the strongest: every item once, the same order on every run.
pub type Strict = Needs<RepeatsMatter, ConsistentOrder, AnyEnding, AnyExit>;
/// Requires the stream to end, and to be whole (not [`SoFar`]); nothing else. It is what
/// reading to the end asks: the last step of a fold, which reads what its machine yields to
/// the end (`machines::Machine::fold_wrapped`).
pub type Ends = Needs<Idempotent, AnyOrder, EndsOrStalls, MustFinish>;
/// A contract that meets [`Ends`], stated by its bits. Generic code can carry it as one bound
/// (`I::Contract: MeetsEnds`). A contract meets it when its stream does not go on for ever and
/// is whole.
/// Rust implies the bits of a supertrait's associated types, so a bound on this is a bound on
/// both.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::execution::*;
/// fn biggest<I: IntoIterator<Item = u32>>(xs: I) -> Option<u32>
/// where
///     I::Contract: MeetsEnds,
/// {
///     xs.into_iter().max()
/// }
/// assert_eq!(biggest(vec![1u32, 5]), Some(5));
/// ```
pub trait MeetsEnds:
    Clauses<Finiteness: Ending<Endless = No>, ExitPolicy: Exits<Whole = Yes>>
{
}
impl<G: Clauses<Finiteness: Ending<Endless = No>, ExitPolicy: Exits<Whole = Yes>>> MeetsEnds for G {}
/// `N`, and [`Ends`]: their meet. It is total, and exact on every order, because `Ends` asks
/// nothing of repeats or order. So `N`'s clauses stay as they are, a keyed one too. It
/// is what a state requires as a sink (`&mut state`), which reads to the end and never
/// stops.
pub type AndEnds<N> = Execution<
    <N as Clauses>::Idempotence,
    <N as Clauses>::Consistency,
    lattice::Intersection<<N as Clauses>::Finiteness, EndsOrStalls>,
    lattice::ExitStricter<<N as Clauses>::ExitPolicy, MustFinish>,
>;
/// Requires each item once, in any order: what a count or a total requires. It is the bag
/// corner, whose classes form a commutative monoid (`agda/`: `Square.bag-corner`). That they
/// are the bags, the free commutative monoid, is argued, not proved.
pub type Counted = Needs<RepeatsMatter, AnyOrder, AnyEnding, AnyExit>;
/// Requires an order, where a repeat may be noise: what `last` requires. It is exactly the
/// requirement of the corner [`Stutters`] names: an order, with repeats as noise. It asks
/// nothing of ending or exit, so that corner has no second name as a requirement.
pub type InOrder = Needs<Idempotent, ConsistentOrder, AnyEnding, AnyExit>;
/// The stuttering corner, declared: order matters and repeats are noise.
/// `[2, 2, 87]` = `[2, 87]` = `[2, 87, 87, 87]`, but not `[87, 2]`: a step may be retried, so
/// its item arrives again at once (the same event delivered again at once). Otherwise it is
/// as [`Plain`]: it ends, and a part is an answer. Its requirement is [`InOrder`]. That
/// these are exactly its classes is proved over lists of naturals (`Square.stutter-exact`),
/// and argued for other items.
///
/// The idempotence clause stays [`Idempotent`]: with [`AnyOrder`] the corner is not
/// stuttering but a set. This is not at-least-once redelivery after a crash. That replays a
/// block (`[2, 87, 2, 87]`), which stuttering does not equate with `[2, 87]`[^p1], and no
/// named contract covers it yet.
///
/// [^p1]: Proved in `agda/`: `Square.not-a-band`.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, fold::Last, iter::declare};
/// let ids = declare::<Stutters, _>([2u32, 2, 87], "a literal array, each item once in its written order: `Stutters` is weaker, and it reads the second 2 as a retry");
/// assert_eq!(ids.fold(Last(0)), Last(87));
/// ```
pub type Stutters = Provides<Idempotent, ConsistentOrder, AlwaysEnds, CanExitEarly>;
/// Requires `U` and `C`, and that a reader may stop early: what a search requires (`first`,
/// `find`, `nth`). `MayStop<RepeatsMatter, ConsistentOrder>` is what a position requires.
pub type MayStop<U, C> = Needs<U, C, AnyEnding, CanExitEarly>;
/// What a container filled by hand provides. Its items come in whatever order they were
/// written, possibly more than once for one event, to its end. Like every iterator read
/// through [`crate::iter::from_std`], it may be read in part.
///
/// A write by hand is not a step of a stream, so this is all such a container can claim. It is
/// the contract under which the crate's containers offer `push`, `insert`, `sort` and the
/// rest ([`crate::collections`]).
pub type ByHand = Provides<Idempotent, AnyOrder, AlwaysEnds, CanExitEarly>;
/// What reading a text provides: every piece once, in the text's order, to its end. A part
/// is an answer, for example the first word or the first three lines. That a text's order is
/// its content is a policy, argued in [`crate::std_iters`]. Every reader of a text in memory
/// (`str`, `String`, `char`, paths) provides this. So this alias is the one place where the
/// crate decides it.
pub type Text = Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds, CanExitEarly>;
/// What a map of summaries requires of its pairs when one summary requires `G`: consistency
/// only within a key[^p1].
///
/// [^p1]: Proved in `agda/`: `Keyed.MapOfStates.key-order-irrelevant`.
pub type Keyed<G> = Needs<
    <G as Clauses>::Idempotence,
    Per<AnyOrder, <G as Clauses>::Consistency>,
    <G as Clauses>::Finiteness,
    <G as Clauses>::ExitPolicy,
>;
/// `G` after the keys may have changed.
pub type Rekeyed<G> = Provides<
    <G as Clauses>::Idempotence,
    <<G as Clauses>::Consistency as AfterRekey>::Out,
    <G as Clauses>::Finiteness,
    <G as Clauses>::ExitPolicy,
>;
/// What must hold before the keys change so that `N` holds after.
pub type Unrekeyed<N> = Execution<
    <N as Clauses>::Idempotence,
    <<N as Clauses>::Consistency as AfterRekey>::Before,
    <N as Clauses>::Finiteness,
    <N as Clauses>::ExitPolicy,
>;
/// `G` after the values of its pairs may have changed, their keys kept.
pub type Revalued<G> = Provides<
    <G as Clauses>::Idempotence,
    <<G as Clauses>::Consistency as AfterRekey>::Revalued,
    <G as Clauses>::Finiteness,
    <G as Clauses>::ExitPolicy,
>;
/// What must hold before the values change so that `N` holds after.
pub type Unrevalued<N> = Execution<
    <N as Clauses>::Idempotence,
    <<N as Clauses>::Consistency as AfterRekey>::Unrevalued,
    <N as Clauses>::Finiteness,
    <N as Clauses>::ExitPolicy,
>;
/// The finiteness clause: three bits, one per behaviour a stream may show (see [`Fin`]).
/// Every operation on it is a set operation on the bits ([`lattice`]), so it is total.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a finiteness clause",
    label = "expected `AlwaysEnds`, `NeverEnds`, `AnyEnding` or another `Fin<..>` here",
    note = "`declare::<crate::execution::Provides<Idempotence, Consistency, Finiteness, ExitPolicy>, _>`: the third clause says whether it ends"
)]
pub trait Ending: sealed::Sealed {
    /// It may give `None` after finitely many items.
    type Halts: Bit;
    /// It may give finitely many items, then a call that never returns.
    type Stalls: Bit;
    /// It may give infinitely many items, one at every call.
    type Endless: Bit;
}
impl<H: lattice::HaltsSlot, S: lattice::StallsSlot, E: lattice::EndlessSlot> Ending
    for Fin<H, S, E>
{
    type Halts = H::Bit;
    type Stalls = S::Bit;
    type Endless = E::Bit;
}
/// How the exit clause reads after a stop the arrival places: the first `Err`, the first no
/// of `take_while`, or the `n`-th arrival.
///
/// The order clause decides. In order, what is left is a prefix, which is the whole of what
/// it stands for, so the exit clause is kept. In no order, it is a part that no order fixes
/// ([`SoFar`]). This is where the order clause and the exit clause meet.
pub trait Cutting: sealed::Sealed {
    /// The exit clause after the stop.
    type Exit<E: Exits>: Exits;
}
impl Cutting for ConsistentOrder {
    type Exit<E: Exits> = E;
}
impl Cutting for AnyOrder {
    type Exit<E: Exits> = lattice::Parted<E>;
}
/// In order across keys: a prefix.
impl<V> Cutting for Per<ConsistentOrder, V> {
    type Exit<E: Exits> = E;
}
/// In no order across keys: a part.
impl<V> Cutting for Per<AnyOrder, V> {
    type Exit<E: Exits> = lattice::Parted<E>;
}
/// Keyed levels: a part, the safe answer.
impl<K, W, V> Cutting for Per<Per<K, W>, V> {
    type Exit<E: Exits> = lattice::Parted<E>;
}
/// The `Ok`s of a stream that provides `G`, before its first `Err`: [`BeforeStop`].
pub type OksBeforeErr<G> = BeforeStop<G>;
/// What a stream that provides `G` gives before a stop the arrival places (`until_err`'s
/// first `Err`, `take_while`'s first no). It ends where a stop may ([`lattice::Stopping`]),
/// and in no order it is a part ([`Cutting`]).
pub type BeforeStop<G> = Execution<
    <G as Clauses>::Idempotence,
    <G as Clauses>::Consistency,
    lattice::Image<lattice::Stopping, <G as Clauses>::Finiteness>,
    <<G as Clauses>::Consistency as Cutting>::Exit<<G as Clauses>::ExitPolicy>,
>;

/// No behaviour: the requirement no stream meets.
impl Ending for Refused {
    type Halts = No;
    type Stalls = No;
    type Endless = No;
}

/// The exit clause: two bits a stream declares, and what a requirement asks of them.
///
/// | value | declared: truncatable, whole | required: truncatable, whole |
/// |---|---|---|
/// | [`CanExitEarly`] | yes, yes | yes, no: it may stop early |
/// | [`MustFinish`] | no, yes | no, yes: it requires the whole |
/// | [`SoFar`] | yes, no | (as `CanExitEarly`) |
/// | [`AnyExit`] | no, no | no, no: asks nothing |
/// | [`EveryPrefix`] | (as `CanExitEarly`) | yes, yes |
/// | [`Refused`] | (none) | no stream meets it |
///
/// Truncatable means stopping early harms nothing, so every prefix is an answer. Whole means
/// it is not a part an arrival chose. A requirement is met when the stream declares every bit
/// the requirement asks for. The meet of two requirements asks for what either of them asks
/// for ([`lattice::ExitStricter`]).
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not an exit-policy clause",
    label = "expected `CanExitEarly` or `MustFinish` here",
    note = "`declare::<crate::execution::Provides<Idempotence, Consistency, Finiteness, ExitPolicy>, _>`: the last clause says whether a part is an answer"
)]
pub trait Exits: sealed::Sealed {
    /// Declared: stopping early harms nothing.
    type Truncatable: Bit;
    /// Declared: not a part an arrival chose.
    type Whole: Bit;
    /// Required: truncatable.
    type NeedsTruncatable: Bit;
    /// Required: whole.
    type NeedsWhole: Bit;
    /// Required: what no stream declares.
    type Refuses: Bit;
}
macro_rules! exits { ($($t:ident: $tg:ident $wg:ident, $tn:ident $wn:ident $x:ident;)*) => { $(
    impl Exits for $t {
        type Truncatable = $tg;
        type Whole = $wg;
        type NeedsTruncatable = $tn;
        type NeedsWhole = $wn;
        type Refuses = $x;
    }
)* } }
exits! {
    CanExitEarly: Yes Yes, Yes No No;
    MustFinish: No Yes, No Yes No;
    SoFar: Yes No, Yes No No;
    AnyExit: No No, No No No;
    EveryPrefix: Yes Yes, Yes Yes No;
    Refused: No No, Yes Yes Yes;
}

/// The first `n` arrivals of a stream that provides `G` (`take(n)`): they end as
/// [`lattice::Taking`] states, and in no order they are a part ([`Cutting`]).
pub type Taken<G> = Execution<
    <G as Clauses>::Idempotence,
    <G as Clauses>::Consistency,
    lattice::Image<lattice::Taking, <G as Clauses>::Finiteness>,
    <<G as Clauses>::Consistency as Cutting>::Exit<<G as Clauses>::ExitPolicy>,
>;
/// `G` with another finiteness.
pub type WithEnd<G, Finiteness> = Execution<
    <G as Clauses>::Idempotence,
    <G as Clauses>::Consistency,
    Finiteness,
    <G as Clauses>::ExitPolicy,
>;
/// What the values of one key provide, when the stream provides `G` and a consumer that
/// requires `N` within each key accepted it.
pub type WithinKey<G, N> = Execution<
    <G as Clauses>::Idempotence,
    <N as Clauses>::Consistency,
    <G as Clauses>::Finiteness,
    <G as Clauses>::ExitPolicy,
>;

/// An order that comes from the content, is the same in every session, and where equal means
/// "cannot be told apart". A table index and an address are not such an order.
#[diagnostic::on_unimplemented(
    message = "`{Self}` has no order that is the same in every session",
    label = "needs `StableOrd`",
    note = "`max`, `min`, `sorted` and B-tree keys keep the first of equals, so equal must mean \"cannot be told apart\", and the order must come from the content",
    note = "floats are not `Ord`; integers, chars, strings and tuples of them are `StableOrd`, and a type of your own can be (a claim: see the `hazards` docs)"
)]
pub trait StableOrd: Ord + StableEq {}
macro_rules! stable { ($($t:ty)*) => { $(impl StableEq for $t {} impl StableOrd for $t {})* } }
stable!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize bool char str alloc::string::String);
/// A reference orders as what it points to.
impl<T: ?Sized + StableOrd> StableOrd for &T {}
impl<T: ?Sized + StableEq> StableEq for &T {}
impl<A: StableOrd, B: StableOrd> StableOrd for (A, B) {}
impl<A: StableEq, B: StableEq> StableEq for (A, B) {}
impl<A: StableOrd, B: StableOrd, C: StableOrd> StableOrd for (A, B, C) {}
impl<A: StableEq, B: StableEq, C: StableEq> StableEq for (A, B, C) {}
impl<A: StableOrd, B: StableOrd, C: StableOrd, D: StableOrd> StableOrd for (A, B, C, D) {}
impl<A: StableEq, B: StableEq, C: StableEq, D: StableEq> StableEq for (A, B, C, D) {}
impl<T: StableOrd, const N: usize> StableOrd for [T; N] {}
impl<T: StableEq, const N: usize> StableEq for [T; N] {}
impl<T: StableOrd> StableOrd for [T] {}
impl<T: StableEq> StableEq for [T] {}
impl<T: StableOrd> StableOrd for alloc::vec::Vec<T> {}
impl<T: StableEq> StableEq for alloc::vec::Vec<T> {}
impl<T: StableOrd> StableOrd for Option<T> {}
impl<T: StableEq> StableEq for Option<T> {}
impl<T: StableOrd> StableOrd for core::cmp::Reverse<T> {}
impl<T: StableEq> StableEq for core::cmp::Reverse<T> {}
// From the audit of every `Ord` type in std (core, alloc, std). Left out, on purpose:
// `Path`, `PathBuf` and their components (equality normalizes: `a/b` == `a//b`, yet the
// texts differ); `Cell`, `RefCell` (interior mutability); std's `Rc`, `Arc` (the shared
// count shows); raw pointers, `NonNull`, fn pointers (addresses); `TypeId` (an arbitrary
// order). Allocation details (a `Vec`'s capacity, a `VecDeque`'s split, a `Cow`'s variant)
// are not content, as for `String` above.
stable!(() core::cmp::Ordering core::convert::Infallible core::time::Duration core::ffi::CStr
    core::net::IpAddr core::net::Ipv4Addr core::net::Ipv6Addr core::net::SocketAddr
    core::net::SocketAddrV4 core::net::SocketAddrV6 core::marker::PhantomPinned
    alloc::ffi::CString);
impl StableOrd for core::panic::Location<'_> {}
impl StableEq for core::panic::Location<'_> {}
impl<T: ?Sized> StableOrd for core::marker::PhantomData<T> {}
impl<T: ?Sized> StableEq for core::marker::PhantomData<T> {}
impl<T: ?Sized + StableOrd> StableOrd for &mut T {}
impl<T: ?Sized + StableEq> StableEq for &mut T {}
impl<T: StableOrd, E: StableOrd> StableOrd for Result<T, E> {}
impl<T: StableEq, E: StableEq> StableEq for Result<T, E> {}
impl<T: StableOrd> StableOrd for core::task::Poll<T> {}
impl<T: StableEq> StableEq for core::task::Poll<T> {}
impl<T: StableOrd> StableOrd for core::num::Wrapping<T> {}
impl<T: StableEq> StableEq for core::num::Wrapping<T> {}
impl<T: StableOrd> StableOrd for core::num::Saturating<T> {}
impl<T: StableEq> StableEq for core::num::Saturating<T> {}
impl<T: StableOrd> StableOrd for core::mem::ManuallyDrop<T> {}
impl<T: StableEq> StableEq for core::mem::ManuallyDrop<T> {}
stable!(core::num::NonZeroU8 core::num::NonZeroU16 core::num::NonZeroU32 core::num::NonZeroU64
    core::num::NonZeroU128 core::num::NonZeroUsize core::num::NonZeroI8 core::num::NonZeroI16
    core::num::NonZeroI32 core::num::NonZeroI64 core::num::NonZeroI128 core::num::NonZeroIsize);
impl<T: ?Sized + StableOrd> StableOrd for alloc::boxed::Box<T> {}
impl<T: ?Sized + StableEq> StableEq for alloc::boxed::Box<T> {}
impl<B: ?Sized + StableOrd + alloc::borrow::ToOwned> StableOrd for alloc::borrow::Cow<'_, B> {}
impl<B: ?Sized + StableEq + alloc::borrow::ToOwned> StableEq for alloc::borrow::Cow<'_, B> {}
impl<T: StableOrd> StableOrd for alloc::collections::LinkedList<T> {}
impl<T: StableEq> StableEq for alloc::collections::LinkedList<T> {}
impl<T: StableOrd> StableOrd for alloc::collections::VecDeque<T> {}
impl<T: StableEq> StableEq for alloc::collections::VecDeque<T> {}
impl<T: StableOrd> StableOrd for alloc::collections::BTreeSet<T> {}
impl<T: StableEq> StableEq for alloc::collections::BTreeSet<T> {}
impl<K: StableOrd, V: StableOrd> StableOrd for alloc::collections::BTreeMap<K, V> {}
impl<K: StableEq, V: StableEq> StableEq for alloc::collections::BTreeMap<K, V> {}
/// Tuples order lexicographically, as std's do, up to std's twelve.
macro_rules! stable_tuples {
    ($($t:ident)+) => {
        impl<$($t: StableEq),+> StableEq for ($($t,)+) {}
        impl<$($t: StableOrd),+> StableOrd for ($($t,)+) {}
    };
}
stable_tuples!(A B C D E);
stable_tuples!(A B C D E F);
stable_tuples!(A B C D E F G);
stable_tuples!(A B C D E F G H);
stable_tuples!(A B C D E F G H I);
stable_tuples!(A B C D E F G H I J);
stable_tuples!(A B C D E F G H I J K);
stable_tuples!(A B C D E F G H I J K L);
#[cfg(feature = "std")]
stable!(std::ffi::OsStr std::ffi::OsString std::time::Instant std::time::SystemTime
    std::io::ErrorKind);

/// An equality where equal means "cannot be told apart": what a hashed set or map requires of
/// the keys it is fed. Of equal keys it keeps the first to arrive. So where equal keys can be
/// told apart (equal up to case), the arrival decides which one it keeps. A B-tree asks
/// [`StableOrd`] for the same reason, and every `StableOrd` type is `StableEq` (a supertrait:
/// an `impl StableOrd` comes with an `impl StableEq`).
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::HashSet, execution::*, iter::declare};
/// type Bag = Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>;
/// let names: HashSet<&str> = declare::<Bag, _>(["a", "A", "a"], "a literal array: each of its three items arrives once, in its written order; `AnyOrder` is weaker").collect();
/// assert_eq!(names.len(), 2);
/// ```
/// A key equal up to case is refused. `["A", "a"]` and `["a", "A"]` are one bag, and the set
/// keeps `"A"` or `"a"` by the arrival:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::HashSet, execution::*, iter::declare};
/// #[derive(Debug, Clone, Copy)]
/// struct Ci(&'static str);
/// impl PartialEq for Ci { fn eq(&self, o: &Self) -> bool { self.0.eq_ignore_ascii_case(o.0) } }
/// impl Eq for Ci {}
/// impl ::machines::mtd::hash::Hash for Ci { fn hash<H: ::machines::mtd::hash::Hasher>(&self, h: &mut H) { self.0.to_ascii_lowercase().hash(h) } }
/// type Bag = Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>;
/// // error: `Ci` has no equality under which equal means "cannot be told apart"
/// let x: HashSet<Ci> = declare::<Bag, _>([Ci("A"), Ci("a")], "a literal array: each of its two items arrives once, in its written order; `AnyOrder` is weaker").collect();
/// ```
/// Law: `a == b` implies that no function of the value tells `a` from `b`. Then a set of a
/// bag is the same set in every arrival order. This is argued, not proved in `agda/`.
#[diagnostic::on_unimplemented(
    message = "`{Self}` has no equality under which equal means \"cannot be told apart\"",
    label = "needs `StableEq`",
    note = "a hashed set or map fed a stream keeps the first of equal keys to arrive; where equal keys can be told apart, which one it keeps depends on the arrival",
    note = "key it by what equality compares (`s.to_ascii_lowercase()` for a key equal up to case; a path by its text, `p.into_os_string()`); every `StableOrd` type is `StableEq`; a type of your own whose equality is identity can be (`impl StableEq for T {{}}`, a claim: see the `hazards` docs)",
    note = "in generic code, ask `T: StableEq + Hash` where you asked `T: Eq + Hash`"
)]
pub trait StableEq: Eq {}
/// A type's identity: equal ids are the same type. Its order is arbitrary, so it is not
/// [`StableOrd`].
impl StableEq for core::any::TypeId {}

/// What the stream declares meets what the consumer requires.
///
/// This is the one bound the design rests on. `Given: Satisfies<Need>` holds when the
/// contract `Given` is at least as strong as the contract `Need`, in all four clauses. Every
/// method that asks something of its input carries this bound. So a wrong pair is a compile
/// error and not a wrong answer at run time. A stronger contract never hurts: a stream may
/// declare more than its reader requires.
///
/// Generic code pins only the clauses it cares about. A contract that pins two clauses
/// (`G: Clauses<Idempotence = RepeatsMatter, Consistency = ConsistentOrder>`) meets every
/// requirement that asks no more of the other two.
///
/// A server requires a stream that never ends, and `forever` declares one. [`Any`] requires
/// nothing, so it accepts both that stream and a `vec!`:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, iter::forever};
/// fn needs_endless<I: IntoIterator>(_: I) where I::Contract: Satisfies<Needs<Idempotent, AnyOrder, NeverEnds, AnyExit>> {}
/// fn needs_nothing<I: IntoIterator>(_: I) where I::Contract: Satisfies<Any> {}
/// needs_endless(forever(0u8, |n| (n, n), "every step gives the seed"));
/// needs_nothing(forever(0u8, |n| (n, n), "every step gives the seed"));
/// needs_nothing(vec![1u8]);
/// ```
/// A stream that may end does not meet that requirement:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::execution::*;
/// fn needs_endless<I: IntoIterator>(_: I) where I::Contract: Satisfies<Needs<Idempotent, AnyOrder, NeverEnds, AnyExit>> {}
/// needs_endless(vec![1u8]); // this stream may end, and this consumer needs one that never ends
/// ```
/// Each refusal names the clause that failed, and its notes list the fixes
/// ([three ways](crate::execution#a-refusal-and-the-three-ways-to-fix-it)).
///
/// # Laws
/// `Satisfies` is the refinement order on contracts: the product of the four clause orders,
/// compared componentwise. Idempotence is a two-element chain. Unkeyed order is a two-element
/// chain, and keyed orders ([`Per`]) can be incomparable. Finiteness is the
/// powerset lattice of {ends, stalls, never} under inclusion. A requirement is met when the
/// declared set is inside the required one ([`Fin`]). The exit clause is two bits
/// ([`Exits`]).
///
/// Every meet is total ([`lattice`]; `Lattice.meet-exact`, `Lattice.needMeet-exact`). Four traits
/// report the order, one clause each: [`IdempotenceMetBy`], [`OrderMetBy`], [`EndingMetBy`] and
/// [`ExitMetBy`].
///
/// The order is sound rather than a matter of taste. A contract is a set of equations on
/// sequences. In the idempotence and order clauses, a state may declare a contract exactly
/// when its step keeps those equations[^p1]. A requirement that each of two streams meets is
/// met by their chain. [`Plain`] is the unit of chaining. In every clause but finiteness the
/// converse holds too[^p2]. `Plain` is not the top of the order, because a server requires a
/// stream that never ends[^p3].
///
/// [^p1]: Proved in `agda/`: `Square.Laws.exact`; per key, `Square.Keyed.keyed-sound` and
/// `Square.Keyed.keyed-complete`.
/// [^p2]: Proved in `agda/`: `Meet.each⇒chained-meets`, `Meet.chained-meets⇒each`,
/// `Meet.plain-is-unit`.
/// [^p3]: Proved in `agda/`: `Meet.plain-is-not-top`.
pub trait Satisfies<Need>: sealed::Sealed {}
impl<G: Clauses, U2, C2, F2, E2> Satisfies<Execution<U2, C2, F2, E2>> for G
where
    U2: IdempotenceMetBy<G::Idempotence>,
    C2: OrderMetBy<G::Consistency>,
    F2: EndingMetBy<G::Finiteness>,
    E2: ExitMetBy<G::ExitPolicy>,
{
}

// No `Empty` (the contract of no items) is needed: for `Chained` and `Satisfies` it is
// `Plain`, which is the unit of `Chained` (`Meet.plain-is-unit`). `Plain` is not the top of
// the order: a server's requirement of `NeverEnds` is met by no stream that ends
// (`Meet.plain-is-not-top`).

/// `chain`: one stream, then the other. Only what both declare.
#[diagnostic::on_unimplemented(
    message = "what `{Self}` and `{B}` give together (`chain`) is not known here",
    label = "these two contracts are not combined here",
    note = "in generic code, state it: `A::Contract: Chained<B::Contract>`, or pin the clauses you need by equality (`Clauses<Idempotence = RepeatsMatter, ..>`)"
)]
pub trait Chained<B>: sealed::Sealed {
    /// What the two give together.
    type Contract: Clauses;
}
impl<
        U1: And<U2, Out: IdempotenceClause>,
        C1: And<C2>,
        F1: Ending,
        E1: Exits,
        U2,
        C2,
        F2: Ending,
        E2: Exits,
    > Chained<Execution<U2, C2, F2, E2>> for Execution<U1, C1, F1, E1>
where
    C1::Out: AfterRekey,
{
    type Contract = Execution<U1::Out, C1::Out, lattice::Chained<F1, F2>, lattice::ExitAnd<E1, E2>>;
}

/// `zip`: pairs by position. Both sides must have no retries and a consistent order, and so
/// does the result. It ends as [`lattice::Zipped`] states, which is when either side ends,
/// unless a side may stall first. The longer side is cut short.
#[diagnostic::on_unimplemented(
    message = "what `{Self}` and `{B}` give together (`zip`) is not known here",
    label = "these two contracts are not combined here",
    note = "in generic code, state it: `A::Contract: Zipped<B::Contract>`, or pin the clauses you need by equality (`Clauses<Idempotence = RepeatsMatter, ..>`)"
)]
pub trait Zipped<B>: sealed::Sealed {
    /// What the two give together.
    type Contract: Clauses;
}
impl<U1, C1, F1: Ending, E1: Exits, U2, C2, F2: Ending, E2: Exits> Zipped<Execution<U2, C2, F2, E2>>
    for Execution<U1, C1, F1, E1>
{
    type Contract = Execution<
        RepeatsMatter,
        ConsistentOrder,
        lattice::Zipped<F1, F2>,
        lattice::ExitAnd<E1, E2>,
    >;
}

/// `merge`: all items of both, each with its side as key, interleaved in a way the contract
/// does not state. Each side's contract holds within its key, and nothing holds across the
/// two[^p1].
///
/// [^p1]: Proved in `agda/`: `Keyed.merge-any`, `Keyed.merge-any-order`.
#[diagnostic::on_unimplemented(
    message = "what `{Self}` and `{B}` give together (`merge`) is not known here",
    label = "these two contracts are not combined here",
    note = "in generic code, state it: `A::Contract: Merged<B::Contract>`, or pin the clauses you need by equality (`Clauses<Idempotence = RepeatsMatter, ..>`)"
)]
pub trait Merged<B>: sealed::Sealed {
    /// What the two give together.
    type Contract: Clauses;
}
impl<
        U1: And<U2, Out: IdempotenceClause>,
        C1: And<C2>,
        F1: Ending,
        E1: Exits,
        U2,
        C2,
        F2: Ending,
        E2: Exits,
    > Merged<Execution<U2, C2, F2, E2>> for Execution<U1, C1, F1, E1>
where
    C1::Out: AfterRekey,
{
    type Contract = Execution<
        U1::Out,
        Per<AnyOrder, C1::Out>,
        lattice::Merged<F1, F2>,
        lattice::ExitAnd<E1, E2>,
    >;
}

/// `flat_map`: each item becomes a stream, read to its end before the next item.
/// It has no retries if neither has any. It is consistent if both are consistent as a whole,
/// and it drops a consistency stated per key. It ends if both end, and it may be cut short if
/// both may.
///
/// A retry of an outer item repeats all of its inner items, a retry of several steps. So if
/// the outer stream may repeat, the stream keeps no order ([`RetryBlocks`]). The proof covers
/// the value a state folds to[^p1]. The type-level computation is tested, not proved.
///
/// [^p1]: Proved in `agda/`: `Updates.Flattened.flattened-any-order`,
/// `Updates.Flattened.flattened-retry`, `Updates.block-retry-needs-order`.
#[diagnostic::on_unimplemented(
    message = "what `{Self}` and `{B}` give together (`flat_map` or `flatten`) is not known here",
    label = "these two contracts are not combined here",
    note = "in generic code, state it: `I::Contract: Flattened<<I::Item as IntoIterator>::Contract>`, or pin the clauses you need by equality (`Clauses<Idempotence = RepeatsMatter, ..>`)"
)]
pub trait Flattened<B>: sealed::Sealed {
    /// What the two give together.
    type Contract: Clauses;
}
impl<
        U1: And<U2, Out: IdempotenceClause>,
        C1: AfterRekey,
        F1: Ending,
        E1: Exits,
        U2,
        C2: AfterRekey,
        F2: Ending,
        E2: Exits,
    > Flattened<Execution<U2, C2, F2, E2>> for Execution<U1, C1, F1, E1>
where
    C1::Out: And<C2::Out>,
    U1: RetryBlocks<<C1::Out as And<C2::Out>>::Out>,
{
    type Contract = Execution<
        U1::Out,
        <U1 as RetryBlocks<<C1::Out as And<C2::Out>>::Out>>::Order,
        lattice::Flattened<F1, F2>,
        lattice::ExitAnd<E1, E2>,
    >;
}

/// The order left when each step gives a block of items. A retried step repeats its whole
/// block, which moves items. So a stream that may repeat keeps no order
/// (`Updates.block-retry-needs-order`).
pub trait RetryBlocks<C>: sealed::Sealed {
    /// The order after.
    type Order: AfterRekey;
}
impl<C: AfterRekey> RetryBlocks<C> for RepeatsMatter {
    type Order = C;
}
impl<C> RetryBlocks<C> for Idempotent {
    type Order = AnyOrder;
}

/// Two streams read by a `Tee` in an order it chooses from what it has seen. No retries if
/// neither has any; consistent if both are consistent as a whole; ends if both end; may
/// be cut short if both may.
#[diagnostic::on_unimplemented(
    message = "what `{Self}` and `{B}` give together (`through_tee` or `merge_sorted`) is not known here",
    label = "these two contracts are not combined here",
    note = "in generic code, state it: `A::Contract: Interleaved<B::Contract>`, or pin the clauses you need by equality (`Clauses<Idempotence = RepeatsMatter, ..>`)"
)]
pub trait Interleaved<B>: sealed::Sealed {
    /// What the two give together.
    type Contract: Clauses;
}
impl<
        U1: And<U2, Out: IdempotenceClause>,
        C1: AfterRekey,
        F1: Ending,
        E1: Exits,
        U2,
        C2: AfterRekey,
        F2: Ending,
        E2: Exits,
    > Interleaved<Execution<U2, C2, F2, E2>> for Execution<U1, C1, F1, E1>
where
    C1::Out: And<C2::Out>,
    <C1::Out as And<C2::Out>>::Out: AfterRekey,
{
    type Contract = Execution<
        U1::Out,
        <C1::Out as And<C2::Out>>::Out,
        lattice::Merged<F1, F2>,
        lattice::ExitAnd<E1, E2>,
    >;
}

/// `join`: every pair of values that share a key. The pairs are the same in every arrival
/// order; their order is not. A retried row repeats only its own pairs, so the pairs may
/// repeat exactly when a side may ([`And`]). Under `AnyOrder`, a repeat anywhere is the same
/// arrival[^p1]. So the join of two sets is a set. Tested on two arrival orders
/// (`join_pairs_do_not_depend_on_arrival`), not proved.
///
/// [^p1]: Proved in `agda/`: `Square.absorb`.
#[diagnostic::on_unimplemented(
    message = "what `{Self}` and `{B}` give together (`join`) is not known here",
    label = "these two contracts are not combined here",
    note = "in generic code, state it: `A::Contract: Joined<B::Contract>`, or pin the clauses you need by equality (`Clauses<Idempotence = RepeatsMatter, ..>`)"
)]
pub trait Joined<B>: sealed::Sealed {
    /// What the two give together.
    type Contract: Clauses;
}
impl<
        U1: And<U2, Out: IdempotenceClause>,
        C1,
        F1: Ending,
        E1: Exits,
        U2,
        C2,
        F2: Ending,
        E2: Exits,
    > Joined<Execution<U2, C2, F2, E2>> for Execution<U1, C1, F1, E1>
{
    type Contract = Execution<
        U1::Out,
        AnyOrder,
        lattice::Image<lattice::Filtering, lattice::Merged<F1, F2>>,
        lattice::ExitAnd<E1, E2>,
    >;
}

#[cfg(test)]
mod tests {
    use super::StableOrd;

    fn stable<T: ?Sized + StableOrd>() {}

    /// `NeverEnds` in a need means never ends; `AnyEnding` asks nothing.
    #[test]
    fn a_need_of_never_ends_is_met_only_by_never_ends() {
        use super::*;
        fn meets<G: Satisfies<N>, N>() {}
        meets::<
            Provides<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>,
            Needs<Idempotent, AnyOrder, NeverEnds, AnyExit>,
        >();
        meets::<Plain, Needs<Idempotent, AnyOrder, AnyEnding, AnyExit>>();
        meets::<Provides<RepeatsMatter, ConsistentOrder, AnyEnding, CanExitEarly>, Any>();
        meets::<Provides<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>, Any>();
        meets::<Provides<RepeatsMatter, ConsistentOrder, EndsOrStalls, CanExitEarly>, Ends>();
        // The meet of two needs is the intersection: `AnyEnding` is the unit; `NeverEnds`
        // with an end is refused.
        use core::marker::PhantomData as P;
        fn same<A, B>(_: P<(A, B)>)
        where
            A: Same<B>,
        {
        }
        trait Same<B> {}
        impl<A> Same<A> for A {}
        same::<lattice::Intersection<AnyEnding, EndsOrStalls>, EndsOrStalls>(P);
        same::<lattice::Intersection<NeverEnds, AlwaysEnds>, Refused>(P);
        same::<lattice::Intersection<NeverEnds, AnyEnding>, NeverEnds>(P);
        same::<lattice::Union<AlwaysEnds, NeverEnds>, NeverStalls>(P);
        // Reading to the end, pulled back through `take`, `filter` or a stop.
        type Pre<R> = lattice::Preimage<R, EndsOrStalls>;
        same::<Pre<lattice::Taking>, AnyEnding>(P);
        same::<Pre<lattice::Filtering>, EndsOrStalls>(P);
        same::<Pre<lattice::Stopping>, AnyEnding>(P);
        // What `filter`, `take_while` and `cycle` give of a stream that never ends.
        same::<lattice::Image<lattice::Filtering, NeverEnds>, StallsOrEndless>(P);
        same::<lattice::Image<lattice::Stopping, NeverEnds>, EndsOrStalls>(P);
        same::<lattice::Preimage<lattice::Stopping, NeverEnds>, Refused>(P);
        same::<lattice::Image<lattice::Taking, AnyEnding>, EndsOrStalls>(P);
        same::<lattice::Image<lattice::Cycling, AlwaysEnds>, NeverStalls>(P);
        same::<lattice::Zipped<AlwaysEnds, NeverEnds>, AlwaysEnds>(P);
        same::<lattice::Merged<AlwaysEnds, NeverEnds>, NeverEnds>(P);
        same::<lattice::Chained<NeverEnds, AlwaysEnds>, NeverEnds>(P);
        same::<lattice::Flattened<NeverEnds, AlwaysEnds>, StallsOrEndless>(P);
    }

    /// Every relation's image and preimage are a Galois connection: `Image<R, F> ⊆ N` exactly
    /// when `F ⊆ Preimage<R, N>`, for all 8 × 8 sets.
    #[test]
    fn image_and_preimage_are_adjoint() {
        use super::lattice::*;
        use super::*;
        trait Value {
            const V: bool;
        }
        impl Value for Yes {
            const V: bool = true;
        }
        impl Value for No {
            const V: bool = false;
        }
        fn adjoint<R: Relation, F: Ending, N: Ending>() -> bool
        where
            Subset<Image<R, F>, N>: Value,
            Subset<F, Preimage<R, N>>: Value,
        {
            <Subset<Image<R, F>, N> as Value>::V == <Subset<F, Preimage<R, N>> as Value>::V
        }
        macro_rules! all {
            ($r:ty; $($f:ty),*) => { $( all!(@ $r, $f; Refused, AlwaysEnds, AlwaysStalls, NeverEnds, EndsOrStalls, NeverStalls, StallsOrEndless, AnyEnding); )* };
            (@ $r:ty, $f:ty; $($n:ty),*) => { $( assert!(adjoint::<$r, $f, $n>()); )* };
        }
        macro_rules! every {
            ($($r:ty),*) => { $( all!($r; Refused, AlwaysEnds, AlwaysStalls, NeverEnds, EndsOrStalls, NeverStalls, StallsOrEndless, AnyEnding); )* };
        }
        every!(Taking, Filtering, Stopping, Cycling, Keeping);
    }

    /// The exit clause: needs met bit by bit, and the meet of two needs requires both.
    #[test]
    fn the_exit_clause_is_two_bits() {
        use super::*;
        fn meets<G: Satisfies<N>, N>() {}
        type With<E> = Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds, E>;
        type Need<E> = Needs<Idempotent, AnyOrder, AnyEnding, E>;
        meets::<With<CanExitEarly>, Need<EveryPrefix>>();
        meets::<With<CanExitEarly>, Need<MustFinish>>();
        meets::<With<MustFinish>, Need<MustFinish>>();
        meets::<With<SoFar>, Need<CanExitEarly>>();
        meets::<With<AnyExit>, Need<AnyExit>>();
        fn same<A, B>(_: core::marker::PhantomData<(A, B)>)
        where
            A: Same<B>,
        {
        }
        trait Same<B> {}
        impl<A> Same<A> for A {}
        use core::marker::PhantomData as P;
        same::<lattice::ExitStricter<MustFinish, CanExitEarly>, EveryPrefix>(P);
        same::<lattice::ExitStricter<AnyExit, CanExitEarly>, CanExitEarly>(P);
        same::<lattice::ExitStricter<Refused, AnyExit>, Refused>(P);
        same::<lattice::ExitAnd<CanExitEarly, SoFar>, SoFar>(P);
        same::<lattice::ExitAnd<MustFinish, SoFar>, AnyExit>(P);
        same::<lattice::Folded<CanExitEarly>, MustFinish>(P);
        same::<lattice::Folded<SoFar>, AnyExit>(P);
        same::<lattice::Unfolded<CanExitEarly>, Refused>(P);
        same::<lattice::Unfolded<MustFinish>, MustFinish>(P);
        same::<lattice::Parted<CanExitEarly>, SoFar>(P);
    }

    #[test]
    fn the_std_audit_compiles() {
        stable::<()>();
        stable::<core::time::Duration>();
        stable::<Result<u8, alloc::string::String>>();
        stable::<alloc::boxed::Box<str>>();
        stable::<alloc::borrow::Cow<'static, str>>();
        stable::<alloc::collections::BTreeMap<u8, alloc::vec::Vec<char>>>();
        stable::<core::net::SocketAddr>();
        stable::<core::num::NonZeroU32>();
        stable::<(u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8)>();
        #[cfg(feature = "std")]
        stable::<std::ffi::OsString>();
    }
}
