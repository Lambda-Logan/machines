//! # `push_based` — a [`Faucet`] gives its items to a [`Sink`]
//!
//! Use this module when the source drives the run. A callback API, a parser that emits, and a
//! stream fed in parts are three such sources. A [`Faucet`] is a push source, and a [`Sink`] is a push consumer.
//! The machines and the states are the same as for a pull, and the source calls you.
//!
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{fold::Sum, push_based::Faucet};
//! let mut total = Sum(0u32);
//! assert!(vec![1u32, 2, 3].into_iter().pump_into(&mut total).is_continue());
//! assert!(vec![4u32].into_iter().pump_into(&mut total).is_continue());
//! assert_eq!(total, Sum(10));
//! ```
//!
//! Three things, and who writes which:
//!
//! * a [`BlackboxMachine`] is a machine with its state inside: [`Machine`]'s associated
//!   types, less `State`. It is what an implementor writes, with `step`, which changes it in
//!   place. With no state type to name, it is also what `dyn` holds
//!   ([`DynBlackbox`](crate::machines::DynBlackbox));
//! * a [`Sink`] is the by-value face of a blackbox machine. [`consume`] takes the sink, and
//!   it hands the sink back only while the sink takes more items. A sink that stopped
//!   therefore cannot be given another item. Every blackbox machine is a sink and nothing else is: the trait is
//!   sealed, and a [`Faucet`], which is given a sink, cannot reach `step`;
//! * a [`Faucet`] has items, and it gives them to a sink it is handed, by value. What a sink
//!   gives back for each item is the per-item reply (`HeartBeat`). Most push sources ignore
//!   the reply, and are a `Faucet` for every reply. One that reads the reply is a `Faucet`
//!   for that one reply. Every [`Iterator`] is a `Faucet` that ignores the reply.
//!
//! A sink has one answer when it is finished, its `Footnote`. The answer is the same whoever
//! ended it: the sink stopped, or the items ran out. [`pump_into`] gives `Break(footnote)`
//! for the first. It gives `Continue(sink)` for the second, and the sink comes back to take
//! more items or to be ended ([`finish`]). [`ended`] collapses the two. Where the two
//! endings mean different things, the `Footnote` is an enum that tells them apart.
//!
//! An iterator of a known type is a `Faucet` for every reply. One known only as an
//! [`Iterator`] (`impl Iterator`, or a type parameter `I: Iterator`) is a `Faucet` for the
//! reply `()`, since `Iterator: Faucet` names one. Mute a sink with a reply of its own
//! first, with [`BlackboxMachine::muted`].
//!
//! [`Machine::start_at`] makes a blackbox machine from a [`Machine`] and a state for it.
//! [`Machine::unstarted`] makes one from a machine with no state yet. A borrowed state that
//! refuses nothing, `&mut S`, is one already. A state that may refuse is one through
//! [`try_folding`](crate::machines::try_folding).
//!
//! [`pump_into`] runs a fold, driven from the push source. The `Faucet` meets the sink's
//! requirement, and [`Ends`] pulled back through what the sink yields ([`SinkEnds`]), as a
//! fold's input does ([`Machine::fold_wrapped`]). A machine started at a state requires what
//! its fold requires. A `Faucet` that never ends therefore goes to a server that stops, and
//! not to a total.
//!
//! ## Laws
//! `xs` given to a machine put in front of a sink is `xs.through(m)` given to the sink[^p1].
//! A push and a pull are one fold, driven from either end.
//!
//! ## What the compiler refuses
//! The compiler checks the contract where the `Faucet` meets the sink. Items in no declared
//! order do not go into a sink that requires them in order:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{machines::Mealy, push_based::Faucet};
//! let running = Mealy(0u32, |s: &mut u32, t: u32| { *s += t; *s });
//! let _ = ::machines::mtd::iter::from_std([2u32, 3]).pump_into(running.start_at(1));
//! ```
//!
//! You do not write a sink by hand. You write a blackbox machine:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::ops::ControlFlow::{self, Continue};
//! use ::machines::mtd::push_based::Sink;
//! struct Rogue;
//! impl Sink<u32> for Rogue {
//!     type HeartBeat = ();
//!     type Footnote = ();
//!     type Contract = ::machines::mtd::execution::Any;
//!     fn consume(self, _: u32) -> ControlFlow<(), ((), Self)> { Continue(((), self)) }
//!     fn finish(self) {}
//! }
//! ```
//!
//! The caller hands a sink to a `Faucet`, and a sink has no `step`:
//! ```compile_fail,E0599
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::execution::{Clauses, Plain, Satisfies};
//! use ::machines::mtd::ops::ControlFlow::{self, Continue};
//! use ::machines::mtd::push_based::{Faucet, Sink, SinkEnds};
//! struct Once(u32);
//! impl Faucet for Once {
//!     type Item = u32;
//!     type Contract = Plain;
//!     fn pump_into<K, Need>(self, mut sink: K) -> ControlFlow<K::Footnote, K>
//!     where
//!         K: Sink<u32, HeartBeat = (), Contract = Need>,
//!         Need: Clauses,
//!         Plain: Satisfies<Need> + Satisfies<SinkEnds>,
//!     {
//!         let _ = sink.step(self.0);
//!         Continue(sink)
//!     }
//! }
//! ```
//!
//! [`consume`]: Sink::consume
//! [`finish`]: Sink::finish
//! [`pump_into`]: Faucet::pump_into
//!
//! ## What replaced the pushed encodings
//! `data::Visit` (a visitor that pushes into a state), `data::FromIter`, `data::accumulate`
//! and all of `cps` were three spellings of this module, and they are gone. Read this table
//! if you are moving code off them.
//!
// ste-exception(section 5): the old crate name belongs here, not only in the README's
// installation note. A reader moving code off these names must know which released crate to
// read on docs.rs, and no paraphrase gives that.
//! Those four names were public. This library was published as `affine-cat` up to version
//! 0.3.0, and the documentation of `affine-cat` 0.3.0 carries each of the four.
//!
//! One row records a name that was never public. `Promises` is in no public item of that
//! release. The row stays because the row below it answers the same question: what carries
//! the contract now.
//!
//! | was | is |
//! |---|---|
//! | `Visit::visit(input, &mut k)` | a [`Faucet`]: `pump_into(sink)` |
//! | `FromIter.visit(items, k)` | every [`Iterator`] is a `Faucet` |
//! | `Promises<Input>` (never public) | the `Faucet`'s `Contract` |
//! | `accumulate(&mut v, input)` | `input.fold(state)` ([`Iterator::fold`]), or `pump_into(&mut state)` |
//! | `cps::Piece::run(env, a, k)` | a `Faucet` over `a`'s items; the environment is the sink's state, or a `&mut` the `Faucet` holds |
//! | a continuation that stops (`Break`) | a sink whose step gives `Break` |
//! | a continuation that answers (`walkdir`'s "skip this directory") | a per-item reply the `Faucet` reads |
//!
//! [^p1]: Proved in `agda/` for machines that do not stop (`PushFeed.Transducer.through-is-pull`);
//!     tested for ones that do (`through_is_pull_for_a_machine_that_stops`).

#[cfg(doc)]
use crate::execution::Ends;
use crate::execution::{AnyEnding, AnyOrder, Clauses, Idempotent, MustFinish, Needs, Satisfies};
use crate::iter::Iterator;
pub use crate::machines::BlackboxMachine;
#[cfg(doc)]
use crate::machines::Machine;
#[cfg(doc)]
use crate::machines::Stops;
use crate::sealing::Sealed;
use core::ops::ControlFlow::{self, Break, Continue};

mod sealed {
    pub trait Sealed<T> {}
    impl<T, B: super::BlackboxMachine<T>> Sealed<T> for B {}
}

/// The by-value face of a [`BlackboxMachine`], and what a [`Faucet`] is given.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a sink of `{T}`",
    label = "a `Faucet` gives its items to a `Sink`",
    note = "a sink is not written by hand: implement `BlackboxMachine<{T}>`, and it is a sink; \
            a `Machine` and its state are one with `machine.start_at(state)`, and a borrowed \
            state that refuses nothing, `&mut state`, is one already"
)]
pub trait Sink<T>: Sized + sealed::Sealed<T> {
    /// The per-item reply: what the sink gives back for each item it takes, which is the
    /// machine's `Yields`.
    type HeartBeat;
    /// The answer the sink gives when it is finished.
    type Footnote;
    /// What the sink requires of the `Faucet`.
    type Contract: Clauses;
    /// Takes one item. `Continue` hands the sink back with its per-item reply. `Break` gives
    /// the sink's `Footnote`, and the sink is gone.
    fn consume(self, t: T) -> ControlFlow<Self::Footnote, (Self::HeartBeat, Self)>;
    /// Ends the sink: no more items. (Not `end`: a blackbox machine has that, and both names
    /// are in scope where the code that made the sink ends it.)
    fn finish(self) -> Self::Footnote;
}

impl<T, B: BlackboxMachine<T>> Sink<T> for B {
    type HeartBeat = B::Yields;
    type Footnote = B::Footnote;
    type Contract = B::Contract;
    #[inline]
    fn consume(mut self, t: T) -> ControlFlow<B::Footnote, (B::Yields, Self)> {
        match self.step(t) {
            Continue(y) => Continue((y, self)),
            Break(()) => Break(self.end()),
        }
    }
    #[inline]
    fn finish(self) -> B::Footnote {
        self.end()
    }
}

/// A push source: it has items, and it gives them to a sink. `HeartBeat` is the per-item
/// reply it reads back from the sink. A `Faucet` that ignores the reply is one for every
/// reply, as every [`Iterator`] is. `Item` and `Contract` are what an iterator gives and
/// what it declares.
///
/// `pump_into` is by value: it uses the `Faucet` up, and the sink comes back only if it did
/// not stop. It moves a large sink at each item, so lend a large state (`&mut state`)
/// instead of giving it.
#[diagnostic::on_unimplemented(
    message = "`{Self}` does not implement `Faucet`: it has no items with a contract",
    label = "needs `Faucet`",
    note = "an iterator of your own is two impls: `faucet_by_pull! {{ [] {Self} => Item, Contract; }}`, then `impl Iterator for {Self} {{ fn next(..) }}`",
    note = "a std iterator has no contract: `iter::from_std(it)` (the contract of its type), `iter::from_unseen(it)` for another crate's (it declares `std_iters::Unseen` with no reason string: it may retry, in no order, it ends or stalls, and a reader may stop early), or `iter::declare` (a claim, with its reason)"
)]
pub trait Faucet<HeartBeat = ()> {
    /// What it gives.
    type Item;
    /// What it declares about the items.
    type Contract: Clauses;
    /// Gives the sink every item. It stops when the sink stops, with `Break` and the sink's
    /// `Footnote`. It stops when the items run out, with `Continue` and the sink, which then
    /// takes more items or is ended. A type parameter, `Need`, names what the sink requires,
    /// so the compiler checks the `Faucet`'s contract against it.
    ///
    /// The `Faucet` meets two requirements, as a fold's input does: the sink's, and [`Ends`]
    /// pulled back through what the sink yields ([`SinkEnds`]). A machine started at a state
    /// requires what its fold requires. A server that stops on a shutdown item therefore
    /// takes a stream that never ends:
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, iter::forever, machines::{After, Folds, Stops}, push_based::Faucet};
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
    /// assert!(matches!(requests.pump_into(Server.start_at(0)), Break(3)));
    /// ```
    /// A sink that totals never stops, so it requires its `Faucet` to end:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{fold::Sum, iter::forever, push_based::Faucet};
    /// let mut total = Sum(0u32);
    /// // error: this stream may give items for ever, and this consumer reads to the end
    /// let _ = forever(1u32, |n| (n, n), "every step gives 1").pump_into(&mut total);
    /// ```
    fn pump_into<K, Need>(self, sink: K) -> ControlFlow<K::Footnote, K>
    where
        Self: Sized,
        K: Sink<Self::Item, HeartBeat = HeartBeat, Contract = Need>,
        Need: Clauses,
        Self::Contract: Satisfies<Need> + Satisfies<SinkEnds>;
}

/// What a `Faucet` must give so that [`Faucet::pump_into`] returns: [`Ends`] pulled back
/// through what a sink yields. That is [`Stops`] for every sink, since a sink's step may
/// `Break`. The blackbox machine's [`Machine`] view, [`Pulled`](crate::machines::Pulled),
/// declares that. So this requires only that the `Faucet` be whole. A `Faucet` that never
/// ends goes through, and a stop that does not come counts as a stall
/// ([`crate::execution::lattice::Stopping`]). A sink's `Contract` holds what the sink knows
/// more exactly: there, a total rejects a `Faucet` that never ends.
///
/// This is the second requirement of [`Faucet::pump_into`]. Generic code that gives items to
/// a sink carries it as a bound.
///
/// # Laws
/// It is `<Stops as ContractMorphism>::Requires<Ends>`, written out (tested:
/// `sink_ends_is_ends_pulled_back_through_stops`). It is one contract, and not a projection
/// on the sink. The compiler normalises a projection in a `Faucet`'s bounds through the
/// blanket impl, wherever an impl does not restate it. Coherence gives every sink that one
/// impl.
pub type SinkEnds = Needs<Idempotent, AnyOrder, AnyEnding, MustFinish>;

/// Returns the sink's `Footnote`, however the run ended: the sink's own, or the one it gives
/// at [`Sink::finish`].
pub fn ended<K: Sink<T>, T>(flow: ControlFlow<K::Footnote, K>) -> K::Footnote {
    match flow {
        Break(footnote) => footnote,
        Continue(sink) => sink.finish(),
    }
}

/// Drives a sink from an iterator: reads an item, gives it to the sink, until either one is
/// done. Every [`Iterator`] writes this for [`Faucet::pump_into`]
/// ([`crate::faucet_by_pull`]).
///
/// It has the bounds of `pump_into`: the iterator meets the sink's `Contract` and
/// [`SinkEnds`]. So a call by its full path cannot give a sink items that do not meet its
/// requirement. A list in no order does not go into a `Vec`, which keeps the order:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::HashSet, push_based::pull};
/// let mut v: Vec<u32> = Vec::new();
/// // error: this stream has no order that is the same on every run, and this consumer needs one
/// let _ = pull(HashSet::from([1u32, 2, 3]).into_iter(), &mut v);
/// ```
#[inline]
pub fn pull<I: Iterator, K: Sink<I::Item>>(mut items: I, mut sink: K) -> ControlFlow<K::Footnote, K>
where
    I::Contract: Satisfies<K::Contract> + Satisfies<SinkEnds>,
{
    // allow(loop): this drives a sink from every iterator; `iter::drain` lends its state,
    // and a sink moves.
    loop {
        let Some(t) = items.next(Sealed::new()) else {
            return Continue(sink);
        };
        let (_, next) = sink.consume(t)?;
        sink = next;
    }
}

/// Implements [`Faucet`] for an iterator, for every per-item reply, driven by its `next`
/// ([`pull`]). Every [`Iterator`] requires this impl beside its own, since
/// `Iterator: Faucet`. Give the impl's parameters (with no trailing comma), the type, its
/// items and its contract, and its bounds after `where`:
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
/// let left: Vec<u32> = Countdown(3).collect();
/// assert_eq!(left, vec![2, 1, 0]);
/// ```
#[macro_export]
macro_rules! faucet_by_pull {
    ($([$($g:tt)*] $t:ty => $item:ty, $c:ty $(, where [$($w:tt)*])?;)*) => { $(
        $crate::faucet_by_pull! { @one [$($g)*] [__H] $t => $item, $c, where [$($($w)*)?] }
    )* };
    (@one [] [$h:ident] $($rest:tt)*) => {
        $crate::faucet_by_pull! { @impl [$h] $($rest)* }
    };
    (@one [$($g:tt)+] [$h:ident] $($rest:tt)*) => {
        $crate::faucet_by_pull! { @impl [$($g)+, $h] $($rest)* }
    };
    (@impl [$($g:tt)*] $t:ty => $item:ty, $c:ty, where [$($w:tt)*]) => {
        impl<$($g)*> $crate::push_based::Faucet<__H> for $t where $($w)* {
            type Item = $item;
            type Contract = $c;
            #[inline]
            fn pump_into<__K, __N>(self, sink: __K) -> ::core::ops::ControlFlow<__K::Footnote, __K>
            where
                Self: ::core::marker::Sized,
                __K: $crate::push_based::Sink<$item, HeartBeat = __H, Contract = __N>,
                __N: $crate::execution::Clauses,
                $c: $crate::execution::Satisfies<__N>
                    + $crate::execution::Satisfies<$crate::push_based::SinkEnds>,
            {
                $crate::push_based::pull(self, sink)
            }
        }
    };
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
    use crate::execution::{
        AlwaysEnds, CanExitEarly, ConsistentOrder, Plain, Provides, RepeatsMatter, Strict,
    };
    use crate::fold::{sum, Sum};
    use crate::iter::declare;
    use crate::machines::{try_folding, DynBlackbox, Machine, Mealy, Stops};
    use alloc::boxed::Box;

    type Ordered = crate::iter::Iter<
        alloc::vec::IntoIter<u32>,
        Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds, CanExitEarly>,
    >;
    fn ordered(v: Vec<u32>) -> Ordered {
        declare::<crate::execution::Plain, _>(v, "a literal list")
    }

    /// What a `Faucet` must give a sink is `Ends` pulled back through `Stops`.
    #[test]
    fn sink_ends_is_ends_pulled_back_through_stops() {
        use crate::machines::ContractMorphism;
        let _: core::marker::PhantomData<SinkEnds> = core::marker::PhantomData::<
            <Stops as ContractMorphism>::Requires<crate::execution::Ends>,
        >;
    }

    /// An iterator known only as `impl Iterator` is a `Faucet` for the per-item reply `()`,
    /// and a sink with a reply of its own is muted.
    #[test]
    fn an_opaque_iterator_pumps_into_a_deaf_sink() {
        fn opaque() -> impl Iterator<Item = u32, Contract = Ordered2> {
            ordered(alloc::vec![5, 3])
        }
        type Ordered2 = Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds, CanExitEarly>;
        let flow = opaque().pump_into(MaxUpTo(9).start_at(1).muted());
        assert_eq!(ended(flow), 5);
    }

    /// A semigroup machine that stops: the largest item, until one reaches the limit.
    struct MaxUpTo(u32);
    impl Machine<u32, u32> for MaxUpTo {
        type State = u32;
        type Yields = u32;
        type InputContract = Strict;
        type YieldContract = Stops;
        fn first_step(&self, t: u32) -> (u32, ControlFlow<(), u32>) {
            (t, if t >= self.0 { Break(()) } else { Continue(t) })
        }
        fn next_step(&self, s: &mut u32, t: u32) -> ControlFlow<(), u32> {
            *s = (*s).max(t);
            if *s >= self.0 {
                Break(())
            } else {
                Continue(*s)
            }
        }
        fn end(&self, s: u32) -> u32 {
            s
        }
    }

    #[test]
    fn a_sink_handed_back_is_pumped_again_then_ended() {
        let Continue(k) = ordered(alloc::vec![5, 3]).pump_into(MaxUpTo(9).start_at(1)) else {
            panic!("it stopped")
        };
        let Continue(k) = ordered(alloc::vec![7]).pump_into(k) else {
            panic!("it stopped")
        };
        assert_eq!(k.finish(), 7);
    }

    #[test]
    fn a_sink_that_stops_gives_its_footnote_and_is_gone() {
        let flow = ordered(alloc::vec![5, 9, 100]).pump_into(MaxUpTo(9).start_at(1));
        assert!(matches!(flow, Break(9)));
    }

    #[test]
    fn a_machine_with_no_state_yet_starts_on_its_first_item() {
        // No items: no state, and no answer, as `fold_wrapped` gives.
        let none = ended(ordered(Vec::new()).pump_into(MaxUpTo(9).unstarted()));
        assert_eq!(none, None);
        // Pumped twice, from no state: the run over the two.
        let Continue(k) = ordered(alloc::vec![4]).pump_into(MaxUpTo(9).unstarted()) else {
            panic!("it stopped")
        };
        let both = ended(ordered(alloc::vec![2, 6]).pump_into(k));
        assert_eq!(both, MaxUpTo(9).fold_wrapped(ordered(alloc::vec![4, 2, 6])));
    }

    #[test]
    fn a_borrowed_state_is_a_sink() {
        let mut total = Sum(0u32);
        assert!(ordered(alloc::vec![1, 2, 3])
            .pump_into(&mut total)
            .is_continue());
        assert!(ordered(alloc::vec![4]).pump_into(&mut total).is_continue());
        assert_eq!(total, Sum(10));
    }

    #[test]
    fn a_state_that_refuses_stops_the_pump() {
        struct Budget(u32);
        impl crate::machines::MutatedBy<u32> for Budget {
            type Contract = Strict;
            type Error = u32;
            fn try_eat(&mut self, cost: u32) -> Result<(), u32> {
                self.0 = self.0.checked_sub(cost).ok_or(cost)?;
                Ok(())
            }
        }
        let mut budget = Budget(10);
        let flow = ordered(alloc::vec![3, 9, 1]).pump_into(try_folding(&mut budget));
        assert!(matches!(flow, Break(Err(9))));
        assert_eq!(budget.0, 7);
    }

    #[test]
    fn a_dyn_blackbox_names_no_state() {
        // As a sink it requires what its fold requires: `Strict`, and a whole stream.
        type Need = crate::execution::Needs<
            RepeatsMatter,
            ConsistentOrder,
            crate::execution::AnyEnding,
            crate::execution::MustFinish,
        >;
        let mut boxed: DynBlackbox<'_, u32, u32, u32, Need> = Box::new(MaxUpTo(9).start_at(1));
        assert!(matches!(boxed.step(4), Continue(4)));
        assert!(matches!(boxed.step(2), Continue(4)));
        // A boxed one is a sink too.
        let rest = ordered(alloc::vec![8]).pump_into(boxed);
        assert_eq!(ended(rest), 8);
    }

    /// `PushFeed.Transducer.through-is-pull`, for a machine that stops: the items given to the
    /// machine in front of a sink are the machine's yields given to the sink.
    #[test]
    fn through_is_pull_for_a_machine_that_stops() {
        let pulled = ordered(alloc::vec![1, 2, 3, 4])
            .through(MaxUpTo(3))
            .fold(Sum(0u32));
        let mut pushed = Sum(0u32);
        let mut lane = MaxUpTo(3).unstarted();
        let _ = ordered(alloc::vec![1, 2, 3, 4]).pump_into(Echoing {
            machine: &mut lane,
            sink: &mut pushed,
        });
        assert_eq!(pulled, pushed);
        assert_eq!(pulled, Sum(1 + 2));
    }
    /// A machine in front of a sink, as a blackbox machine of its own: what this test pushes
    /// through.
    struct Echoing<'a, M, S> {
        machine: &'a mut M,
        sink: &'a mut S,
    }
    impl<M: BlackboxMachine<u32, Yields = u32>> BlackboxMachine<u32> for Echoing<'_, M, Sum<u32>> {
        type Yields = ();
        type Footnote = ();
        type Contract = M::Contract;
        fn step(&mut self, t: u32) -> ControlFlow<(), ()> {
            let y = self.machine.step(t)?;
            crate::machines::InfalliblyMutatedBy::eat(self.sink, y);
            Continue(())
        }
        fn end(self) {}
        fn end_boxed(self: Box<Self>) {}
    }

    /// A `Faucet` that reads the per-item reply: it counts down, and skips ahead to the
    /// sink's last reply.
    struct Countdown(u32);
    impl Faucet<u32> for Countdown {
        type Item = u32;
        type Contract = Plain;
        fn pump_into<K, Need>(self, mut sink: K) -> ControlFlow<K::Footnote, K>
        where
            K: Sink<u32, HeartBeat = u32, Contract = Need>,
            Need: Clauses,
            Plain: Satisfies<Need> + Satisfies<SinkEnds>,
        {
            let mut at = self.0;
            // allow(loop): a test `Faucet` that reads what the sink replies.
            while at > 0 {
                let (said, next) = sink.consume(at)?;
                sink = next;
                at = said.min(at - 1);
            }
            Continue(sink)
        }
    }

    /// Replies "skip to half of that", and keeps what it was given.
    struct Halver(Vec<u32>);
    impl BlackboxMachine<u32> for Halver {
        type Yields = u32;
        type Footnote = Vec<u32>;
        type Contract = Strict;
        fn step(&mut self, t: u32) -> ControlFlow<(), u32> {
            self.0.push(t);
            Continue(t / 2)
        }
        fn end(self) -> Vec<u32> {
            self.0
        }
        fn end_boxed(self: Box<Self>) -> Vec<u32> {
            (*self).end()
        }
    }

    #[test]
    fn a_faucet_can_read_what_the_sink_says() {
        let Continue(k) = Countdown(20).pump_into(Halver(Vec::new())) else {
            panic!("it stopped")
        };
        assert_eq!(k.finish(), [20, 10, 5, 2, 1]);
    }

    /// A running total as a sink: its per-item reply is each total so far.
    #[test]
    fn a_machine_with_a_state_is_a_sink() {
        let running = Mealy(0u32, |s: &mut u32, t: u32| {
            *s += t;
            *s
        });
        let Continue(k) = ordered(alloc::vec![1, 2]).pump_into(running.start_at(10)) else {
            panic!("it stopped")
        };
        let (_, state) = k.open();
        assert_eq!(state, 13);
        let _ = sum::<u32>();
    }
}
