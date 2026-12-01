//! # `scan` — a fold read after every item
//!
//! [`Running`] reads the fold after every item, and its last yield is the fold. It turns any
//! machine into one that yields its answer after every item: the same summaries as
//! [`crate::fold`], as a stream. The scan keeps its input's exit clause. Where every prefix
//! of the input is an answer (`CanExitEarly`), every prefix of the scan is one too, so a
//! reader may stop early. A fold must be read to the end.
//!
//! A step's answer depends on the order so far. So a scan requires a consistent order even
//! when the fold does not (`FoldScan.tally-sees-order`, `FoldScan.total-ignores-order`). A
//! retry in place repeats a prefix's answer. So a scan requires no more of retries than the
//! fold does. `Running(max())` reads a stream that may repeat, and `Running(count())` does
//! not.
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{execution::*, fold::{max, Max}, iter::declare, scan::Running};
//! let highs: Vec<Max<u32>, Stutters> = declare::<Stutters, _>([2u32, 2, 87], "a literal array, each item once in its written order: `Stutters` is weaker, and it reads the second 2 as a retry").through(Running(max())).collect();
//! assert_eq!(highs.last(), Some(&Max(87)));
//! ```
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{execution::*, fold::count, iter::declare, scan::Running};
//! // error: items of this stream may arrive more than once, and this consumer sees each arrival
//! let _ = declare::<Stutters, _>([2u32, 2, 87], "a literal array, each item once in its written order: `Stutters` is weaker, and it reads the second 2 as a retry").through(Running(count()));
//! ```
//!
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{execution::*, fold::{sum, Sum}, iter::declare, scan::Running};
//! let ticks = declare::<Plain, _>([3u32, 1, 4], "a literal array: each item once, in its written order");
//! let running: Vec<Sum<u32>> = ticks.through(Running(sum())).collect();
//! assert_eq!(running, [Sum(3), Sum(4), Sum(8)]);
//! ```
//!
//! ## Laws
//! A Moore comonad is the structure of a running fold: it reads the fold after every item.
//! `Running` is read as that comonad's extend, read at every step; that reading is argued.
//! In the model, the readout of `dup m` after any items is the readout of `m` after them
//! (`MooreComonad.scan-last`). The comonad laws hold in the model (`MooreComonad.counit-l`,
//! `MooreComonad.counit-r`, `MooreComonad.coassoc`). That the comonad is cofree is not
//! proved.
//!
//! A part of a scan answers for a part of its input, so a scan keeps its input's exit
//! clause. Over a fold's provisional totals (`MustFinish`), a running maximum is provisional
//! too, and the compiler refuses it where the reader cuts it short:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{fold::{max, sum}, scan::Running};
//! let totals = vec![3u32, 1, 4].into_iter().through(sum::<u32>());
//! // error: only the whole of this stream is an answer, and this consumer reads part of it
//! let _ = totals.through(Running(max())).take(1).count();
//! ```
//! Over the stream itself a reader cuts it short, as before:
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{fold::max, scan::Running};
//! let highs = vec![3u32, 1, 4].into_iter().through(Running(max()));
//! assert_eq!(highs.take(2).count(), 2);
//! ```
//!
//! A running total sees the order, so the compiler refuses a stream that declares none:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{execution::*, fold::sum, iter::declare, scan::Running};
//! let readings = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([3u32, 1, 4], "a literal array, each item once in its written order: `AnyOrder` is weaker");
//! readings.through(Running(sum()));
//! ```

use crate::base::Wysiwyg;
use crate::execution::*;
use crate::machines::{ContractMorphism, EndsAs, Machine};
use core::ops::ControlFlow::{self, Break, Continue};

/// A scan's yields: the answer for every prefix of the input. Its exit clause is its
/// input's. Where every prefix of the input is an answer ([`CanExitEarly`]), so is every
/// prefix of the scan. Where a fold's yields are provisional ([`MustFinish`]), so are the
/// scan's.
pub struct Prefixes;
impl ContractMorphism for Prefixes {
    type Requires<N: Clauses> = N;
    type Provides<G: Clauses> = G;
}

/// A machine read after every item: each step yields what `end` gives for the items so far.
/// When the machine stops, the step that stopped it still yields, and the next item ends the
/// scan. Its final value is the machine's, for everything it read. `Running` copies the
/// state after each step, so the state is [`Wysiwyg`]: a read of a copy cannot change it.
#[derive(Clone, Copy, Debug, Default)]
pub struct Running<M>(pub M);
impl<T, F, M: Machine<T, F>> Machine<T, F> for Running<M>
where
    M::State: Wysiwyg + Clone,
    M::InputContract: Stricter<InOrder>,
    <M::InputContract as Stricter<InOrder>>::Out: Clauses,
{
    /// The machine's state, and whether it has stopped.
    type State = (M::State, bool);
    type Yields = F;
    /// An order, and what `M` requires. Law: the prefixes of two stutter-equal words are
    /// stutter-equal, one for one in order, so the answers are a stutter of each other.
    type InputContract = <M::InputContract as Stricter<InOrder>>::Out;
    /// Its exit clause is its input's ([`Prefixes`]), and it yields until `M` stops: its
    /// yields end as `M`'s do.
    type YieldContract = EndsAs<Prefixes, M::YieldContract>;
    fn first_step(&self, t: T) -> (Self::State, ControlFlow<(), F>) {
        let (s, flow) = self.0.first_step(t);
        let answer = self.0.end(s.clone());
        ((s, flow.is_break()), Continue(answer))
    }
    fn next_step(&self, (s, stopped): &mut Self::State, t: T) -> ControlFlow<(), F> {
        if *stopped {
            return Break(());
        }
        *stopped = self.0.next_step(s, t).is_break();
        Continue(self.0.end(s.clone()))
    }
    fn end(&self, (s, _): Self::State) -> F {
        self.0.end(s)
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
    use crate::fold::{Last, Max, Reduce, Sum, TakeFirst};
    use crate::iter::{declare, Iterator as _};

    fn ordered() -> impl crate::iter::Iterator<
        Item = u32,
        Contract = Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds, CanExitEarly>,
    > {
        declare::<crate::execution::Plain, _>([3u32, 9, 4], "a literal array")
    }
    fn all<I: crate::iter::Iterator>(it: I) -> Vec<I::Item> {
        let mut v = Vec::new();
        let _ = crate::iter::drain(&mut { it }, |t| {
            v.push(t);
            Continue(())
        });
        v
    }

    #[test]
    fn a_scan_then_its_last_value_is_the_fold() {
        let fold = Reduce::<Max<u32>>::new().fold_wrapped(ordered());
        let last = Reduce::<Last<Max<u32>>>::new()
            .fold_wrapped(ordered().through(Running(Reduce::<Max<u32>>::new())));
        assert_eq!(last.map(|l| l.0), fold);
    }

    #[test]
    fn a_scan_gives_every_prefix() {
        assert_eq!(
            all(ordered().through(Running(Reduce::<Sum<u32>>::new()))),
            [Sum(3), Sum(12), Sum(16)]
        );
    }

    #[test]
    fn a_scan_of_a_machine_that_stops_gives_its_answer_once() {
        assert_eq!(all(ordered().through(Running(TakeFirst))), [3]);
    }
}
