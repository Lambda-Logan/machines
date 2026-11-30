//! # `push_based` — a faucet pumps its items into a sink
//!
//! Use it when the source drives: a callback API, a parser that emits, a stream fed in parts.
//! The same machines and states as pulling; the source calls you.
//!
//! ```
//! use affine_cat::{fold::Sum, prelude::*, push_based::Faucet, vec};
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
//! * a [`Sink`] is the by-value face of a blackbox machine: [`consume`] takes the sink and
//!   hands it back only if it wants more, so a sink that stopped cannot be given another
//!   item. Every blackbox machine is a sink and nothing else is: the trait is sealed, and a
//!   faucet, which is given a sink, cannot reach `step`;
//! * a [`Faucet`] has items and pumps them into a sink it is handed, by value. What a sink
//!   gives per item goes back to the faucet as a heartbeat; most faucets ignore it and are a
//!   faucet for every heartbeat, and one that reads it is a faucet for that one. Every
//!   [`Iterator`] is a faucet that ignores it.
//!
//! A sink has one answer when it is finished, its `Footnote`, whoever ended it: it stopped,
//! or the items ran out. [`pump_into`] gives `Break(footnote)` for the first and
//! `Continue(sink)` for the second, the sink handed back to be pumped again or ended
//! ([`finish`]); [`ended`] collapses the two. Where the two endings mean different things,
//! the footnote is an enum that says so.
//!
//! An iterator of a known type is a faucet for every heartbeat. One known only as an
//! [`Iterator`] (`impl Iterator`, or a type parameter `I: Iterator`) is a faucet for the
//! heartbeat `()`, since `Iterator: Faucet` names one; a sink that says something is pumped
//! from it muted ([`BlackboxMachine::muted`]).
//!
//! A [`Machine`] and a state for it make a blackbox machine with [`Machine::start_at`]; a
//! machine with no state yet, with [`Machine::unstarted`]; a borrowed state that refuses
//! nothing, `&mut S`, is one already, and a state that may refuse is one through
//! [`try_folding`](crate::machines::try_folding).
//!
//! Pumping is a fold driven from the faucet: the faucet meets the sink's need, and [`Ends`]
//! pulled back through what the sink yields ([`SinkEnds`]), as a fold's input does
//! ([`Machine::fold_wrapped`]). A machine started at a state needs what its fold needs, so a
//! faucet that never ends is pumped into a server that stops, and not into a total.
//!
//! **The law**: pumping `xs` into a machine put in front of a sink is pumping
//! `xs.through(m)` into the sink[^p1]. Pushing and pulling are one fold, driven from either
//! end.
//!
//! The contract is checked where the faucet meets the sink. Items in no promised order do
//! not go into a sink that needs them in order:
//! ```compile_fail
//! use affine_cat::machines::{Machine, Mealy};
//! use affine_cat::push_based::Faucet;
//! let running = Mealy(0u32, |s: &mut u32, t: u32| { *s += t; *s });
//! let _ = affine_cat::iter::from_std([2u32, 3]).pump_into(running.start_at(1));
//! ```
//!
//! A sink is not written by hand; a blackbox machine is:
//! ```compile_fail
//! use affine_cat::push_based::Sink;
//! use core::ops::ControlFlow::{self, Continue};
//! struct Rogue;
//! impl Sink<u32> for Rogue {
//!     type HeartBeat = ();
//!     type Footnote = ();
//!     type Contract = affine_cat::execution::Any;
//!     fn consume(self, _: u32) -> ControlFlow<(), ((), Self)> { Continue(((), self)) }
//!     fn finish(self) {}
//! }
//! ```
//!
//! A faucet is given a sink, and a sink has no `step`:
//! ```compile_fail
//! use affine_cat::execution::{Clauses, Plain, Satisfies};
//! use affine_cat::push_based::{Faucet, Sink, SinkEnds};
//! use core::ops::ControlFlow::{self, Continue};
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
//! `data::Visit` (a visitor that pushes into an accumulator), `data::FromIter`, its
//! `Promises`, `data::accumulate` and all of `cps` were three spellings of this module, and
//! are gone:
//!
//! | was | is |
//! |---|---|
//! | `Visit::visit(input, &mut k)` | a [`Faucet`]: `pump_into(sink)` |
//! | `FromIter.visit(items, k)` | every [`Iterator`] is a faucet |
//! | `Promises<Input>` | the faucet's `Contract` |
//! | `accumulate(&mut v, input)` | `input.fold(state)` ([`Iterator::fold`]), or `pump_into(&mut state)` |
//! | `cps::Piece::run(env, a, k)` | a faucet over `a`'s items; the environment is the sink's state, or a `&mut` the faucet holds |
//! | a continuation that says stop (`Break`) | a sink whose step gives `Break` |
//! | a continuation that answers (`walkdir`'s "skip this directory") | a heartbeat the faucet reads |
//!
//! [^p1]: Proved in `agda/` for machines that do not stop (`PushFeed.through-is-pull`); tested
//!     for ones that do (`through_is_pull_for_a_machine_that_stops`).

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
    label = "a faucet is pumped into a sink",
    note = "a sink is not written by hand: implement `BlackboxMachine<{T}>`, and it is a sink; \
            a `Machine` and its state are one with `machine.start_at(state)`, and a borrowed \
            state that refuses nothing, `&mut state`, is one already"
)]
pub trait Sink<T>: Sized + sealed::Sealed<T> {
    /// What it gives back for each item it takes: the machine's `Yields`.
    type HeartBeat;
    /// Its answer once finished.
    type Footnote;
    /// What it needs of the faucet.
    type Contract: Clauses;
    /// Take one item. `Continue` hands the sink back with its heartbeat; `Break` is its
    /// footnote, and the sink is gone.
    fn consume(self, t: T) -> ControlFlow<Self::Footnote, (Self::HeartBeat, Self)>;
    /// No more items. (Not `end`: a blackbox machine has that, and both are in scope where a
    /// sink is ended by the code that made it.)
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

/// Something with items, which pumps them into a sink. `HeartBeat` is what it reads back from
/// the sink after each item; a faucet that ignores it is a faucet for every one, as every
/// [`Iterator`] is. `Item` and `Contract` are what an iterator gives and promises.
///
/// `pump_into` is by value: a faucet is used up, and the sink comes back only if it did not
/// stop. A large sink is moved at each item, so a large state is better lent (`&mut state`)
/// than given.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a faucet: it has no items with a contract",
    label = "not a faucet",
    note = "an iterator of your own is two impls: `faucet_by_pull! {{ [] {Self} => Item, Contract; }}`, then `impl Iterator for {Self} {{ fn next(..) }}`",
    note = "a std iterator has no contract: `iter::from_std(it)` (the contract of its type), `iter::from_unseen(it)` for another crate's (it promises nothing), or `iter::declare` (it claims something)"
)]
pub trait Faucet<HeartBeat = ()> {
    /// What it gives.
    type Item;
    /// What it promises about the items.
    type Contract: Clauses;
    /// Give the sink every item, until it stops (`Break` with its footnote) or the items run
    /// out (`Continue` with the sink, to be pumped again or ended). The sink's need is named
    /// by a type parameter, `Need`, so the faucet's contract can be checked against it.
    ///
    /// The faucet meets two needs, as a fold's input does: the sink's, and [`Ends`] pulled
    /// back through what the sink yields ([`SinkEnds`]). A machine started at a state needs
    /// what its fold needs, so a server that stops on a shutdown item takes a stream that
    /// never ends:
    /// ```
    /// use affine_cat::{execution::*, iter::forever, machines::{After, Folds, Machine, Stops}, push_based::Faucet};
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
    /// assert!(matches!(requests.pump_into(Server.start_at(0)), Break(3)));
    /// ```
    /// A sink that sums never stops, so it needs its faucet to end:
    /// ```compile_fail,E0277
    /// use affine_cat::{fold::Sum, iter::forever, push_based::Faucet};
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

/// What a faucet must give so that pumping returns: [`Ends`] pulled back through what a sink
/// yields. That is [`Stops`] for every sink, since its step may `Break` (as a blackbox
/// machine's [`Machine`] view, [`Pulled`](crate::machines::Pulled), says), so this asks only
/// that the faucet be whole: one that never ends is let through, a stop that does not come
/// being counted as a stall ([`crate::execution::lattice::Stopping`]). What a sink knows more
/// exactly is in its `Contract`: a total refuses a faucet that never ends there. The second
/// need of [`Faucet::pump_into`]; generic code that pumps carries it as a bound.
///
/// It is `<Stops as ContractMorphism>::Requires<Ends>` (tested:
/// `sink_ends_is_ends_pulled_back_through_stops`), written out: one contract, not a projection
/// on the sink, since a projection in a faucet's bounds is normalized through the blanket
/// impl wherever an impl does not restate it, and coherence gives every sink that one impl.
pub type SinkEnds = Needs<Idempotent, AnyOrder, AnyEnding, MustFinish>;

/// The footnote, however the pumping ended: the sink's own, or the one it gives when ended.
pub fn ended<K: Sink<T>, T>(flow: ControlFlow<K::Footnote, K>) -> K::Footnote {
    match flow {
        Break(footnote) => footnote,
        Continue(sink) => sink.finish(),
    }
}

/// The push driver of an iterator: read an item, give it to the sink, until either is done.
/// What every [`Iterator`] writes for [`Faucet::pump_into`] ([`crate::faucet_by_pull`]).
#[inline]
pub fn pull<I: Iterator, K: Sink<I::Item>>(
    mut items: I,
    mut sink: K,
) -> ControlFlow<K::Footnote, K> {
    // allow(loop): the push driver of every iterator; `iter::drain` lends its state, and a
    // sink is moved.
    loop {
        let Some(t) = items.next(Sealed::new()) else {
            return Continue(sink);
        };
        let (_, next) = sink.consume(t)?;
        sink = next;
    }
}

/// `Faucet` for an iterator, for every heartbeat, driven by its `next` ([`pull`]): the impl an
/// [`Iterator`] needs beside its own, since `Iterator: Faucet`. Give the impl's parameters
/// (with no trailing comma), the type, its items and its contract, and its bounds after
/// `where`:
/// ```
/// use affine_cat::{execution::*, faucet_by_pull, iter::Iterator, prelude::*, sealing::Sealed};
/// struct Countdown(u32);
/// faucet_by_pull! { [] Countdown => u32, Plain; }
/// impl Iterator for Countdown {
///     fn next(&mut self, _: Sealed) -> Option<u32> {
///         self.0 = self.0.checked_sub(1)?;
///         Some(self.0)
///     }
/// }
/// let left: affine_cat::collections::Vec<u32> = Countdown(3).collect();
/// assert_eq!(left, affine_cat::vec![2, 1, 0]);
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
                Self: Sized,
                __K: $crate::push_based::Sink<$item, HeartBeat = __H, Contract = __N>,
                __N: $crate::execution::Clauses,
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

    /// What a faucet must give a sink is `Ends` pulled back through `Stops`.
    #[test]
    fn sink_ends_is_ends_pulled_back_through_stops() {
        use crate::machines::ContractMorphism;
        let _: core::marker::PhantomData<SinkEnds> = core::marker::PhantomData::<
            <Stops as ContractMorphism>::Requires<crate::execution::Ends>,
        >;
    }

    /// An iterator known only as `impl Iterator` is a faucet for the heartbeat `()`: a sink
    /// that says something is muted.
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
        // No items: no state, and no answer, as `fold_wrapped` says.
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
        // As a sink it needs what its fold does: `Strict`, and a whole stream.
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

    /// `through-is-pull`, for a machine that stops: pumping into the machine in front of a
    /// sink is pumping the machine's yields into the sink.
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

    /// A faucet that reads the heartbeat: it counts down, and skips ahead to whatever the
    /// sink last said.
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
            // allow(loop): a test faucet that reads what the sink says.
            while at > 0 {
                let (said, next) = sink.consume(at)?;
                sink = next;
                at = said.min(at - 1);
            }
            Continue(sink)
        }
    }

    /// Says "skip to half of that", and keeps what it was given.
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

    /// A running total as a sink: its heartbeat is each total so far.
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
