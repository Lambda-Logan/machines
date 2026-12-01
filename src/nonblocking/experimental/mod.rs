//! # Effects: concurrent in the world, ordered at the fold
//!
//! This module is experimental. The crate's version guarantee does not cover it, and any
//! name in it can change in any release. It sits behind the `experimental` feature, which
//! needs `std`, the `machines-plan` proc macro and Rust 1.88. Read it as a design under
//! test, and not as a stable interface.
//!
//! The module does three things.
//!
//! * It runs an app's effects side by side in the world. It gives each answer to the fold
//!   that asked for it, in the order that the fold requires.
//! * It states every effect of an app in one line, so the compiler ties each request to the
//!   type of its answer.
//! * It compiles straight-line code with waits into a state machine whose state is plain
//!   data, which a reader can print, keep and resume.
//!
//! [The design][design] names the witness of each law. [The Agda][agda] holds the proofs,
//! and [`check.sh`][check] checks them. Three more documents sit beside the design.
//! [AGDA.md][agda-md] reports on the proofs. [PRIOR-WORK.md][prior] covers the prior work.
//! [MVC.md][mvc] records what Gabriella Gonzalez's `mvc` library taught this module. The
//! tests are [`tests/experimental_*.rs`][tests], and the examples are
//! [`examples/experimental_*.rs`][examples].
//!
//! [design]: https://github.com/Lambda-Logan/machines/blob/main/src/nonblocking/experimental/docs/DESIGN.md
//! [agda]: https://github.com/Lambda-Logan/machines/blob/main/src/nonblocking/experimental/agda
//! [check]: https://github.com/Lambda-Logan/machines/blob/main/src/nonblocking/experimental/agda/check.sh
//! [agda-md]: https://github.com/Lambda-Logan/machines/blob/main/src/nonblocking/experimental/docs/AGDA.md
//! [prior]: https://github.com/Lambda-Logan/machines/blob/main/src/nonblocking/experimental/docs/PRIOR-WORK.md
//! [mvc]: https://github.com/Lambda-Logan/machines/blob/main/src/nonblocking/experimental/docs/MVC.md
//! [tests]: https://github.com/Lambda-Logan/machines/blob/main/tests
//! [examples]: https://github.com/Lambda-Logan/machines/blob/main/examples
//! [spine]: https://github.com/Lambda-Logan/machines/blob/main/src/nonblocking/experimental/agda/Spine.agda
//! [plans-agda]: https://github.com/Lambda-Logan/machines/blob/main/src/nonblocking/experimental/agda/Plans.agda
//! [tuners-agda]: https://github.com/Lambda-Logan/machines/blob/main/src/nonblocking/experimental/agda/Tuners.agda
//!
//! Five small pieces. Each is one idea.
//!
//! 1. **A protocol** ([`protocol!`]): every effect of an app is one line. The line gives a
//!    variant of the request enum, the same variant of the answer enum, and one typed method
//!    of the app's `World` trait. A world is one `impl World`: it answers every request of
//!    the protocol, and it cannot answer with the wrong variant. A mock world is one more
//!    `impl World`.
//! 2. **A runner** ([`SinBin`]`<(Seq, Req), (Seq, Got)>`, in [`sin_bin`]): where a world
//!    runs. [`inline`] runs it on this thread, in an arrival order a seed chooses ([`Pick`]),
//!    which suits a test. [`threads`] runs it on real threads. A runner gives each answer back
//!    with the number its request came with, and reads nothing into that number. The number
//!    is the asking machine's own, and two machines may use the same one.
//! 3. **[`Ordered`]** (the in-order adapter), at the machine: the logic's requests carry the
//!    numbers it asked under. Answers arrive in any order, any number of times, and the
//!    adapter gives each to the logic once, in the order the logic asked. Plainly, logic
//!    that needs order becomes a machine that needs nothing of arrival order. Algebraically,
//!    the adapter is the adjoint that turns the one need into the other
//!    ([`Spine.agda`][spine], `Spine.ordered-adjoint`). Its window bounds what is asked and not
//!    yet given back. [`Raced`] is its counterpart for logic that needs no order, with no
//!    buffer and no waiting behind a slow answer.
//! 4. **Tuners**, at the runner: [`Capped`] and [`Cached`]. A tuner changes how many
//!    requests run at once, or how many reach the world. It changes no result only under
//!    conditions. A cap changes no result if the queries commute ([`Plans.agda`][plans-agda]:
//!    `Plans.Core.Sound.capped-is-seq`, under `QueriesCommute`). A cache changes no result
//!    if the world is pure and fixed, and the cache holds only answers that the world gave
//!    ([`Tuners.agda`][tuners-agda]: `Tuners.Cached.cached-invisible`). Against a world with
//!    state, a cache can change the result (`Tuners.Stateful`).
//! 5. **A wiring** ([`Wiring`], [`Port`]): several machines as one app. The router is one
//!    total `match` on the answer enum, and each arm unwraps an answer and gives it to a
//!    port.
//!
//! [`Effects`] is the loop: start what was asked, give back what arrived, until nothing is
//! outstanding. [`map_async`] is the same reorder buffer for a pipeline with no feedback.
//!
//! Each protocol line has a [`Kind`]. A `query` reads the world. A `commute` changes the
//! world in any order. A `command` changes it in order, as a barrier. The kind decides three
//! things:
//!
//! * What runs side by side: everything but a command.
//! * What may be cached: a query, between two commands.
//! * What may be cancelled: a query whose answer no one can take.
//!
//! The kinds are claims the compiler does not check. Test a protocol under a runner that
//! reverses the arrival order.
//!
//! Which answer came first is not something the crate's contracts can say. A contract speaks
//! of the order and the repeats of a fold's input, and arrival order is neither of those.
//! So the loop carries that need instead. [`Effects`] runs only logic marked blind to
//! arrival order ([`OrderBlind`]). Logic that races ([`Racing`], or a plan with `first!`)
//! runs only under [`Recorded`], which keeps a [`Log`] that [`replay`] checks request by
//! request.
//!
//! The compiler rejects logic that needs order, unless an adapter puts its answers in order:
//!
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{execution::*, machines::BlackboxMachine, push_based::Faucet};
//! use ::machines::mtd::ops::ControlFlow::{self, Continue};
//! use ::machines::mtd::nonblocking::experimental::*;
//! struct Journal(Vec<u32, ByHand>);
//! impl BlackboxMachine<u32> for Journal {
//!     type Yields = Option<u32>;
//!     type Footnote = Vec<u32, ByHand>;
//!     type Contract = Strict;
//!     fn step(&mut self, t: u32) -> ControlFlow<(), Option<u32>> { self.0.push(t); Continue(None) }
//!     fn end(self) -> Vec<u32, ByHand> { self.0 }
//!     fn end_boxed(self: Box<Self>) -> Vec<u32, ByHand> { self.0 }
//! }
//! let (logic, asks) = Raced::start(Journal(Vec::new()), [1u32]); // Ordered::start(.., 8, ..) compiles
//! let bin = sin_bin::Inline::new(|(s, r): (Seq, u32)| (s, r), sin_bin::Pick::Fifo);
//! let _ = Effects::new(bin, asks).pump_into(logic);
//! ```
// This crate is `no_std`; this module needs std (threads, `Rc`, `Box<dyn ..>`), so it names
// std's prelude items itself.
use std::boxed::Box;
use std::format;
use std::string::String;
use std::vec;
use std::vec::Vec;

pub mod sin_bin;

pub use self::sin_bin::{Inline, Pick, SinBin, Threads};
use crate::collections::{BTreeMap as Map, Vec as List};
use crate::execution::*;
use crate::iter::drain;
use crate::machines::BlackboxMachine;
use crate::push_based::{Faucet, Sink, SinkEnds};
use core::marker::PhantomData;
use core::ops::ControlFlow::{self, Break, Continue};
use std::cell::Cell;
use std::collections::{BTreeMap, VecDeque};
use std::rc::Rc;

/// A request's number: its place in the order its machine asked.
pub type Seq = u64;

// ------------------------------------------------------------------ what the loop reads whole

/// What a list of requests or first inputs must give, where this module reads it whole. It
/// gives each item once, in order `C`, and it ends. A request given twice runs twice, so a
/// repeat is never noise here.
///
/// Plainly, the list must be what the logic asked, read whole, in the order the logic
/// requires. Algebraically, it is `Needs<RepeatsMatter, C, EndsOrStalls, MustFinish>`, the
/// meet of [`Counted`], the order `C` and [`Ends`] (argued).
pub type Batch<C> = Needs<RepeatsMatter, C, EndsOrStalls, MustFinish>;

/// The order that machine `M` requires of its input `T`.
pub type OrderOf<M, T> = <<M as BlackboxMachine<T>>::Contract as Clauses>::Consistency;

/// What a machine yields in one step, as this module reads it: a list of requests that meets
/// [`Batch`]`<C>`. A crate `Vec`, an array and an `Option` are such lists. A std `Vec`
/// claims nothing, so it is not one.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a list of requests that this module can read whole",
    label = "each request must come once, in the order the logic requires, to an end",
    note = "yield a `machines::collections::Vec` (`machines::vec![..]`), an array or an `Option`"
)]
pub trait Yielded<C>: crate::iter::IntoIterator {}
impl<C, Y: crate::iter::IntoIterator> Yielded<C> for Y where Y::Contract: Satisfies<Batch<C>> {}

/// Gives each item of `xs` to `f`, in the order `xs` gives them. This is the module's one
/// read of a crate list.
fn read_all<I: crate::iter::IntoIterator>(xs: I, mut f: impl FnMut(I::Item)) {
    let _ = drain(&mut crate::iter::IntoIterator::into_iter(xs), |x| {
        f(x);
        Continue(())
    });
}

/// The asks of one step, as a list. Each number comes once, and the list ends. The order
/// can come from an answer's arrival, so the list claims no order: [`OnceEach`] (argued).
fn numbered<R>(asks: Vec<(Seq, R)>) -> List<(Seq, R), OnceEach> {
    List::filled_by(asks)
}

// ------------------------------------------------------------------ the reorder buffer

/// Items by number, given out in order, each once. A number already given, or given twice,
/// is dropped: at-least-once delivery in any order comes out exactly once, in order.
struct Reorder<T> {
    head: Seq,
    slots: VecDeque<Option<T>>, // slot i is number head + i
}
impl<T> Reorder<T> {
    fn new() -> Self {
        Reorder {
            head: 0,
            slots: VecDeque::new(),
        }
    }
    fn expect(&mut self) {
        self.slots.push_back(None);
    }
    fn put(&mut self, seq: Seq, t: T) {
        let slot = seq
            .checked_sub(self.head)
            .and_then(|i| self.slots.get_mut(i as usize));
        if let Some(slot @ None) = slot {
            *slot = Some(t);
        }
    }
    fn take(&mut self) -> Option<T> {
        self.slots.front()?.as_ref()?;
        self.head += 1;
        self.slots.pop_front().flatten()
    }
}

// ------------------------------------------------------------------ machines that ask

/// A machine that asks for effects, as the loop sees it: answers come numbered, requests go
/// out numbered. [`Ordered`] and [`Raced`] are the two.
pub trait Asker<T, R>: BlackboxMachine<(Seq, T), Yields = List<(Seq, R), OnceEach>> {}
impl<T, R, M: BlackboxMachine<(Seq, T), Yields = List<(Seq, R), OnceEach>>> Asker<T, R> for M {}

/// Logic that needs order, made into a machine that needs none. Answers are given to `M` once
/// each, in the order `M` asked, whatever order and however often they arrive. At most
/// `window` requests are asked and not yet given back; the rest wait, unasked. An answer that
/// never comes holds back every later one: a stall, never a wrong order.
pub struct Ordered<M, T, R> {
    logic: M,
    window: usize,
    asked: Seq,
    answers: Reorder<T>,
    waiting: VecDeque<R>,
    stopped: bool,
}
impl<M: BlackboxMachine<T>, T, R> Ordered<M, T, R>
where
    M::Yields: Yielded<OrderOf<M, T>, Item = R>,
{
    /// The machine, given `first` (its inputs that answer nothing), and what it asks first.
    ///
    /// The logic reads `first` before any answer, so `first` must meet what the logic
    /// requires, and end ([`AndEnds`]). The answers reach the logic in the order it asked. So
    /// what it yields must keep the order that the logic requires ([`Yielded`]).
    pub fn start<I>(logic: M, window: usize, first: I) -> (Self, List<(Seq, R), OnceEach>)
    where
        I: crate::iter::IntoIterator<Item = T>,
        I::Contract: Satisfies<AndEnds<M::Contract>>,
    {
        assert!(window > 0, "a window of 0 asks nothing");
        let mut it = Ordered {
            logic,
            window,
            asked: 0,
            answers: Reorder::new(),
            waiting: VecDeque::new(),
            stopped: false,
        };
        read_all(first, |t| it.give(t));
        let asks = it.ask();
        (it, asks)
    }
    fn give(&mut self, t: T) {
        if !self.stopped {
            match self.logic.step(t) {
                Continue(more) => read_all(more, |r| self.waiting.push_back(r)),
                Break(()) => self.stopped = true,
            }
        }
    }
    fn ask(&mut self) -> List<(Seq, R), OnceEach> {
        let room = self
            .window
            .saturating_sub(self.answers.slots.len())
            .min(self.waiting.len());
        let asks: Vec<_> = self
            .waiting
            .drain(..room)
            .zip(self.asked..)
            .map(|(r, seq)| (seq, r))
            .collect();
        asks.iter().for_each(|_| self.answers.expect());
        self.asked += asks.len() as Seq;
        numbered(asks)
    }
}
impl<M: BlackboxMachine<T>, T, R> BlackboxMachine<(Seq, T)> for Ordered<M, T, R>
where
    M::Yields: Yielded<OrderOf<M, T>, Item = R>,
{
    type Yields = List<(Seq, R), OnceEach>;
    type Footnote = M::Footnote;
    /// Nothing of order or repeats; of ending and exit, what the logic needs.
    type Contract = Needs<
        Idempotent,
        AnyOrder,
        <M::Contract as Clauses>::Finiteness,
        <M::Contract as Clauses>::ExitPolicy,
    >;
    fn step(&mut self, (seq, t): (Seq, T)) -> ControlFlow<(), List<(Seq, R), OnceEach>> {
        self.answers.put(seq, t);
        // allow(loop): drain what is now in order.
        while let Some(t) = self.answers.take() {
            self.give(t);
        }
        if self.stopped {
            return Break(());
        }
        Continue(self.ask())
    }
    fn end(self) -> M::Footnote {
        self.logic.end()
    }
    fn end_boxed(self: Box<Self>) -> M::Footnote {
        self.logic.end()
    }
}

/// Logic that needs no order, asking: answers are given as they arrive. Its need is the
/// logic's own, so logic that does need order is refused where this is run.
pub struct Raced<M>(M, bool, Seq);
impl<M> Raced<M> {
    /// The machine, given `first` (its inputs that answer nothing), and what it asks first.
    ///
    /// The logic reads `first` before any answer, so `first` must meet what the logic
    /// requires, and end ([`AndEnds`]). The answers reach the logic as they arrive. So what
    /// it yields may come in any order, each request once ([`Yielded`]).
    pub fn start<T, R, I>(logic: M, first: I) -> (Self, List<(Seq, R), OnceEach>)
    where
        M: BlackboxMachine<T>,
        M::Yields: Yielded<AnyOrder, Item = R>,
        I: crate::iter::IntoIterator<Item = T>,
        I::Contract: Satisfies<AndEnds<M::Contract>>,
    {
        let mut it = Raced(logic, false, 0);
        let mut asks = Vec::new();
        read_all(first, |t| it.give(t, &mut asks));
        (it, numbered(asks))
    }
    fn give<T, R>(&mut self, t: T, asks: &mut Vec<(Seq, R)>)
    where
        M: BlackboxMachine<T>,
        M::Yields: crate::iter::IntoIterator<Item = R>,
    {
        if self.1 {
            return;
        }
        match self.0.step(t) {
            Continue(more) => read_all(more, |r| {
                asks.push((self.2, r));
                self.2 += 1;
            }),
            Break(()) => self.1 = true,
        }
    }
}
impl<M: BlackboxMachine<T>, T, R> BlackboxMachine<(Seq, T)> for Raced<M>
where
    M::Yields: Yielded<AnyOrder, Item = R>,
{
    type Yields = List<(Seq, R), OnceEach>;
    type Footnote = M::Footnote;
    type Contract = M::Contract;
    fn step(&mut self, (_, t): (Seq, T)) -> ControlFlow<(), List<(Seq, R), OnceEach>> {
        let mut asks = Vec::new();
        self.give(t, &mut asks);
        if self.1 {
            return Break(());
        }
        Continue(numbered(asks))
    }
    fn end(self) -> M::Footnote {
        self.0.end()
    }
    fn end_boxed(self: Box<Self>) -> M::Footnote {
        self.0.end()
    }
}

// ------------------------------------------------------------------ what a protocol line claims

/// What a protocol line claims about its operation. There are three properties, and they
/// are independent of each other (Kammar and Plotkin, POPL 2012, Fig. 7). The operation
/// commutes. It may be dropped. Two asks of it give one answer. Each kind claims a set of
/// the three.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Kind {
    /// Reads the world and changes nothing. A query claims all three properties. It
    /// commutes with every `query` and `commute` line, so it runs side by side with them.
    /// An orphaned query may be cancelled. A repeat between two commands may be answered
    /// from a cache.
    Query,
    /// Changes the world in a way that commutes with every `query` and `commute` line. A
    /// counter is one, and an insert into a set is one. A `commute` line runs side by side
    /// with those lines. The loop never cancels one and never caches one, because dropping
    /// or merging one changes the world.
    Commute,
    /// Changes the world in order. A command is a barrier on its resource ([`Res`]). It
    /// starts once everything asked before it on that resource is answered. Nothing asked
    /// after it on that resource starts before it is answered. Lines on other resources go
    /// on. The loop never cancels a command and never caches one. A request with no
    /// protocol line counts as a command.
    Command,
}
/// The part of the world a protocol line touches: `command(stdin) NextLine(..)`. Lines on
/// different resources commute, whatever their kinds. A kind orders lines within one
/// resource alone. A line that names no resource is on [`Res::WORLD`], so the lines with no
/// resource are ordered among themselves as their kinds say. A named resource is a claim,
/// as a kind is: the line touches nothing that another resource's lines touch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Res(pub &'static str);
impl Res {
    /// The resource of every line that names none.
    pub const WORLD: Res = Res("world");
}
/// A request that knows its kind, and the resource it touches. Written by [`protocol!`]; for
/// a request type of your own, one line.
pub trait Kinded {
    /// What its protocol line claims.
    fn kind(&self) -> Kind;
    /// What part of the world it touches; [`Res::WORLD`] unless its line names one.
    fn res(&self) -> Res {
        Res::WORLD
    }
}
/// A plain value used as a request with no protocol, in a test or a pipeline. It counts as
/// a command, the kind that claims nothing.
macro_rules! no_protocol {
    ($($t:ty),*) => {$(impl Kinded for $t { fn kind(&self) -> Kind { Kind::Command } })*};
}
no_protocol!(
    u8,
    u16,
    u32,
    u64,
    usize,
    i8,
    i16,
    i32,
    i64,
    isize,
    String,
    ()
);

// ------------------------------------------------------------------ the loop

/// What a world gives back. Every answer comes once: the loop gives each request's answer
/// at most once, whatever the runner does. They come in the order the race gave. The stream
/// ends when nothing is outstanding, which logic that keeps asking never reaches, and an
/// answer that never comes stalls it. The order is not the same on every run, recorded or
/// not. A recorded run adds a log, and its result is a function of that log ([`replay`]),
/// not of an order.
pub type Arrivals = Provides<RepeatsMatter, AnyOrder, AnyEnding, CanExitEarly>;

/// What logic asks after a step, as the loop reads it. It asks for requests to start, each
/// with its kind. It also names its orphans: the requests whose answers no one can take any
/// more.
pub trait Beat<Req> {
    /// The requests to start, with their kinds. Also the numbers of the requests no one can
    /// take the answer of.
    fn split(self) -> (Vec<(Seq, Req, Kind)>, Vec<Seq>);
}
/// A machine's requests ([`Ordered`], [`Raced`], a wiring): each has the kind its protocol
/// line gives it, and none is an orphan.
impl<Req: Kinded> Beat<Req> for Vec<(Seq, Req)> {
    fn split(self) -> (Vec<(Seq, Req, Kind)>, Vec<Seq>) {
        (
            self.into_iter()
                .map(|(s, r)| (s, r.kind(), r))
                .map(|(s, k, r)| (s, r, k))
                .collect(),
            Vec::new(),
        )
    }
}
/// The same requests, in a crate list: each has the kind its protocol line gives it, and
/// none is an orphan.
///
/// The list must give each request once (`G` meets [`Batch`]`<AnyOrder>`), because a
/// request given twice runs twice. A list filled by hand may repeat, so it is not one:
///
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::vec::Vec as List;
/// use ::machines::mtd::execution::ByHand;
/// use ::machines::mtd::nonblocking::experimental::*;
/// let asks: List<(Seq, u32), ByHand> = List::new();
/// let bin = Inline::new(|(s, r): (Seq, u32)| (s, r), Pick::Fifo);
/// let _ = Effects::new(bin, asks);
/// ```
impl<Req: Kinded, G: Satisfies<Batch<AnyOrder>>> Beat<Req> for List<(Seq, Req), G> {
    fn split(self) -> (Vec<(Seq, Req, Kind)>, Vec<Seq>) {
        self.into_items().split()
    }
}
/// Logic whose answer cannot depend on which answer came first.
#[derive(Clone, Copy, Debug)]
pub struct Blind;
/// Logic whose answer depends on which answer came first (`first!`, [`Racing`]).
#[derive(Clone, Copy, Debug)]
pub struct Races;
/// What plans and [`Racing`] ask: requests with their kinds, orphans, and whether the logic
/// races (`R`: [`Blind`] or [`Races`]).
#[derive(Debug)]
pub struct Asks<Req, R> {
    /// Requests to start: the logic's number, the request, its kind.
    pub start: Vec<(Seq, Req, Kind)>,
    /// Requests already started whose answers no one can take: the loop cancels the queries.
    pub orphans: Vec<Seq>,
    race: PhantomData<R>,
}
impl<Req, R> Asks<Req, R> {
    /// What to start, and what is orphaned.
    pub fn new(start: Vec<(Seq, Req, Kind)>, orphans: Vec<Seq>) -> Self {
        Asks {
            start,
            orphans,
            race: PhantomData,
        }
    }
}
impl<Req, R> Beat<Req> for Asks<Req, R> {
    fn split(self) -> (Vec<(Seq, Req, Kind)>, Vec<Seq>) {
        (self.start, self.orphans)
    }
}
/// What the unrecorded loop accepts: the asks of logic that cannot see which answer came
/// first. Plainly, race logic needs to know the order things happened in, and this trait
/// says that need on the loop instead of in a contract. Algebraically, that need is not an
/// order in the contract lattice, because the lattice speaks of sameness across runs
/// (`agda-effects`, `Race.Example.recorded-not-consistent`).
#[diagnostic::on_unimplemented(
    message = "this logic depends on which answer came first, and this loop does not record arrivals",
    label = "it races (`first!`, or `Racing`)",
    note = "run it `Effects::recorded`: what it answers is then a function of the log, and `replay` gives it again"
)]
pub trait OrderBlind<Req>: Beat<Req> {}
impl<Req: Kinded> OrderBlind<Req> for Vec<(Seq, Req)> {}
impl<Req: Kinded, G: Satisfies<Batch<AnyOrder>>> OrderBlind<Req> for List<(Seq, Req), G> {}
impl<Req> OrderBlind<Req> for Asks<Req, Blind> {}

/// One event of a recorded run, in the logic's numbers.
#[derive(Clone, Debug, PartialEq)]
pub enum Event<Req, Got> {
    /// The logic asked for this request, under this number.
    Asked(Seq, Req),
    /// This answer arrived for the request of this number.
    Arrived(Seq, Got),
}
/// A recorded run: what the logic asked and what it was given, in the order of this run.
/// Each event comes once. Another run may give another order, as [`Arrivals`] says, so the
/// log claims no order across runs. [`replay`] reads it whole, in the order it was written.
pub type Log<Req, Got> = List<Event<Req, Got>, LogOrder>;
/// What a [`Log`] provides: each event once, in an order that may change between runs, to
/// an end. Plainly, it is [`Arrivals`] that ends. Algebraically, it is
/// `WithEnd<Arrivals, AlwaysEnds>` (argued).
pub type LogOrder = WithEnd<Arrivals, AlwaysEnds>;
/// What a list of requests that this module gives provides: each request once, to an end.
/// The order can change between runs, because an answer's arrival can decide it. So read
/// the list as a bag: count it, or fold it with a fold that needs no order. A fold that
/// needs order, and `first`, `last` and `get`, do not compile on it. Sort it into a set
/// for a test that compares two runs. Algebraically, it is `WithEnd<Arrivals, AlwaysEnds>`,
/// as [`LogOrder`] is (argued).
///
/// So a fold that needs order does not compile on what [`Raced`] asks first. Here the asks
/// come from a set, in the set's order:
///
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::HashSet, fold::Last};
/// use ::machines::mtd::machines::Echo;
/// use ::machines::mtd::nonblocking::experimental::Raced;
/// let (_logic, asks) = Raced::start(Echo.start_at(()), [HashSet::from([1u32, 2])]);
/// let _ = asks.into_iter().map(|(_, r)| r).fold(Last(0u32));
/// ```
///
/// Nor does `first` on what a plan's ledger started:
///
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::nonblocking::experimental::*;
/// let mut cx = Cx::<u32, u32>::default();
/// let _ = cx.requests().first();
/// ```
pub type OnceEach = WithEnd<Arrivals, AlwaysEnds>;

#[doc(hidden)]
pub trait Tape<Req, Got> {
    fn asked(&mut self, seq: Seq, req: &Req);
    fn arrived(&mut self, seq: Seq, got: &Got);
}
impl<Req, Got> Tape<Req, Got> for () {
    fn asked(&mut self, _: Seq, _: &Req) {}
    fn arrived(&mut self, _: Seq, _: &Got) {}
}
// The loop writes each event once, as it happens: what `LogOrder` claims (argued).
impl<Req: Clone, Got: Clone> Tape<Req, Got> for &mut Log<Req, Got> {
    fn asked(&mut self, seq: Seq, req: &Req) {
        self.appended(Event::Asked(seq, req.clone()))
    }
    fn arrived(&mut self, seq: Seq, got: &Got) {
        self.appended(Event::Arrived(seq, got.clone()))
    }
}

/// The requests the world is running. This table belongs to the loop, and not to the app. A
/// plan keeps its own record of what it awaits, in its [`Cx`]. The loop gives each request its
/// own number at the runner, because the logic's numbers may repeat. Two ports of a wiring
/// each number from 0. So the loop does not give a second answer for one request.
struct Flights<Req> {
    next: Seq,
    by_id: BTreeMap<Seq, Flight<Req>>,
}
struct Flight<Req> {
    seq: Seq,
    req: Req,
    kind: Kind,
    /// Someone can still take its answer.
    wanted: bool,
}
impl<Req: Clone> Flights<Req> {
    fn start<Got, B: SinBin<(Seq, Req), (Seq, Got)>>(
        &mut self,
        bin: &mut B,
        asks: Vec<(Seq, Req, Kind)>,
        tape: &mut impl Tape<Req, Got>,
    ) {
        asks.into_iter().for_each(|(seq, req, kind)| {
            let id = self.next;
            self.next += 1;
            tape.asked(seq, &req);
            self.by_id.insert(
                id,
                Flight {
                    seq,
                    req: req.clone(),
                    kind,
                    wanted: true,
                },
            );
            bin.start((id, req));
        });
    }
    /// An answer arrived: for whom, if anyone still wants it.
    fn land(&mut self, id: Seq) -> Option<Seq> {
        self.by_id.remove(&id).filter(|f| f.wanted).map(|f| f.seq)
    }
    /// No one can take these answers. The loop cancels a query, because dropping a query
    /// changes nothing. A `commute` line and a command still run, so that the world is what
    /// the logic asked for. The loop gives neither answer to anyone.
    fn orphan<Got, B: SinBin<(Seq, Req), (Seq, Got)>>(&mut self, bin: &mut B, seqs: &[Seq]) {
        let ids: Vec<Seq> = self
            .by_id
            .iter()
            .filter(|(_, f)| f.wanted && seqs.contains(&f.seq))
            .map(|(id, _)| *id)
            .collect();
        ids.into_iter().for_each(|id| self.drop_one(bin, id));
    }
    fn drop_one<Got, B: SinBin<(Seq, Req), (Seq, Got)>>(&mut self, bin: &mut B, id: Seq) {
        let Some(f) = self.by_id.get_mut(&id) else {
            return;
        };
        f.wanted = false;
        if f.kind == Kind::Query {
            let req = f.req.clone();
            self.by_id.remove(&id);
            bin.cancel(&(id, req));
        }
    }
    /// The logic has stopped: cancel the queries, and wait for what changes the world.
    fn finish<Got, B: SinBin<(Seq, Req), (Seq, Got)>>(&mut self, bin: &mut B) {
        let ids: Vec<Seq> = self.by_id.keys().copied().collect();
        ids.into_iter().for_each(|id| self.drop_one(bin, id));
        // allow(loop): a drain until nothing that changes the world is outstanding.
        while !self.by_id.is_empty() {
            let Some((id, _)) = bin.next() else { return };
            self.by_id.remove(&id);
        }
    }
}

fn drive<B, Req, Got, H, K>(
    mut bin: B,
    (first, orphaned): (Vec<(Seq, Req, Kind)>, Vec<Seq>),
    mut sink: K,
    mut tape: impl Tape<Req, Got>,
) -> ControlFlow<K::Footnote, K>
where
    B: SinBin<(Seq, Req), (Seq, Got)>,
    Req: Clone,
    H: Beat<Req>,
    K: Sink<(Seq, Got), HeartBeat = H>,
{
    let mut fl = Flights {
        next: 0,
        by_id: BTreeMap::new(),
    };
    fl.start(&mut bin, first, &mut tape);
    fl.orphan(&mut bin, &orphaned); // a plan may finish while it is being started
                                    // allow(loop): the driver of a faucet that reads what the sink says.
    loop {
        let Some((id, got)) = bin.next() else {
            return Continue(sink);
        };
        let Some(seq) = fl.land(id) else { continue };
        tape.arrived(seq, &got);
        match sink.consume((seq, got)) {
            Continue((beat, next)) => {
                sink = next;
                let (start, orphans) = beat.split();
                fl.orphan(&mut bin, &orphans);
                fl.start(&mut bin, start, &mut tape);
            }
            Break(footnote) => {
                fl.finish(&mut bin);
                return Break(footnote);
            }
        }
    }
}

/// The loop: start what was asked, give back what arrived, until nothing is outstanding.
/// The loop cancels an orphaned query. When the logic stops, the loop waits for what
/// changes the world.
///
/// `T` is what the loop records. With `T = ()` the loop records nothing, and it admits only
/// logic blind to arrival order. With `T` a [`Log`] the loop records every request and every
/// arrival, it admits any logic, and [`replay`] gives the run again.
///
/// There is one loop. What it records is the loop's business, and not the logic's, as
/// Gabriella Gonzalez's `mvc` library keeps recording out of the model.
pub struct Effects<B, Req, Got, T = ()>(
    B,
    Vec<(Seq, Req, Kind)>,
    Vec<Seq>,
    T,
    PhantomData<fn() -> Got>,
);
/// The loop with a log ([`Effects::recorded`]).
pub type Recorded<'l, B, Req, Got> = Effects<B, Req, Got, &'l mut Log<Req, Got>>;
impl<B: SinBin<(Seq, Req), (Seq, Got)>, Req, Got> Effects<B, Req, Got> {
    /// `asks`: what the logic asked when it was started.
    pub fn new(bin: B, asks: impl OrderBlind<Req>) -> Self {
        let (start, orphans) = asks.split();
        Effects(bin, start, orphans, (), PhantomData)
    }
    /// Returns the same loop, which writes every request and every arrival to `log`, in the
    /// logic's numbers. This is the loop for logic whose answer depends on which answer came
    /// first. What it gives is no more ordered than what `new` gives ([`Arrivals`]). What it
    /// adds is the log.
    ///
    /// The call is a claim: `log` is a full record of this run. The caller declares three
    /// facts, and nothing checks them:
    ///
    /// - `log` is empty when the loop starts.
    /// - Only this loop writes to `log` while the loop runs.
    /// - The logic reads the world and the schedule only through the answers that it takes.
    ///   It reads no clock, no random source and no shared state.
    ///
    /// `lawful_reasoning` states why each fact holds for this call, or why the call does not
    /// use the log for a replay. If the claim is false, [`replay`] of this log may return
    /// `Err(i)` or a different answer.
    ///
    /// Plainly, with the claim true, the log is enough to run the logic again. Algebraically,
    /// the logic's state after a live run is a fold of its step over the log (`agda-effects`,
    /// `Race.Loop.live-is-replay`). Two live runs with one log end in one state
    /// (`Race.replay-determined`). [`replay`] runs the same logic from the log.
    pub fn recorded<'l>(
        bin: B,
        asks: impl Beat<Req>,
        log: &'l mut Log<Req, Got>,
        lawful_reasoning: &'static str,
    ) -> Recorded<'l, B, Req, Got> {
        crate::iter::claimed(lawful_reasoning);
        let (start, orphans) = asks.split();
        Effects(bin, start, orphans, log, PhantomData)
    }
}
/// Which logic a record admits. A loop that records nothing admits only logic blind to
/// which answer came first. A loop that keeps a log admits any logic, because the logic's
/// answer is then a function of the log.
#[diagnostic::on_unimplemented(
    message = "this logic depends on which answer came first, and this loop does not record arrivals",
    label = "it races (`first!`, or `Racing`)",
    note = "run it `Effects::recorded`: what it answers is then a function of the log, and `replay` gives it again"
)]
pub trait Admits<Req, H> {}
impl<Req, H: OrderBlind<Req>> Admits<Req, H> for () {}
impl<Req, Got, H: Beat<Req>> Admits<Req, H> for &mut Log<Req, Got> {}
impl<Req: Clone, Got, H, B, T> Faucet<H> for Effects<B, Req, Got, T>
where
    H: Beat<Req>,
    T: Tape<Req, Got> + Admits<Req, H>,
    B: SinBin<(Seq, Req), (Seq, Got)>,
{
    type Item = (Seq, Got);
    type Contract = Arrivals;
    fn pump_into<K, Need>(self, sink: K) -> ControlFlow<K::Footnote, K>
    where
        K: Sink<(Seq, Got), HeartBeat = H, Contract = Need>,
        Need: Clauses,
        Arrivals: Satisfies<Need> + Satisfies<SinkEnds>,
    {
        let Effects(bin, start, orphans, tape, _) = self;
        drive(bin, (start, orphans), sink, tape)
    }
}
// ------------------------------------------------------------------ worlds and bins

/// A request enum that world `W` answers. Written by [`protocol!`], for every world of the
/// app's `World` trait; not by hand.
pub trait Request<W>: Sized {
    /// The answer enum of the protocol.
    type Got;
    /// Run the request against the world: the one total match, written by [`protocol!`].
    fn answered_by(self, world: &W) -> Self::Got;
}
/// A world run on this thread. Answers arrive in the order `pick` says. This suits a test,
/// where one seed is one schedule.
pub fn inline<W, Req: Request<W>>(
    world: W,
    pick: Pick,
) -> impl SinBin<(Seq, Req), (Seq, Req::Got)> {
    Inline::new(
        move |(seq, req): (Seq, Req)| (seq, req.answered_by(&world)),
        pick,
    )
}
/// A world run on one thread per request; answers arrive as they finish.
pub fn threads<W, Req>(world: W) -> impl SinBin<(Seq, Req), (Seq, Req::Got)>
where
    W: Send + Sync + 'static,
    Req: Request<W> + Send + 'static,
    Req::Got: Send + 'static,
{
    Threads::new(move |(seq, req): (Seq, Req)| (seq, req.answered_by(&world)))
}

/// An app's effects, one line each: `kind Variant(Request) -> Answer = method;`. The kind is
/// `query`, `commute` or `command` ([`Kind`]). The macro gives five things:
///
/// * The request enum.
/// * The answer enum, with the same variants.
/// * `From<Request>` for the request enum.
/// * The kind of each request.
/// * A trait with one typed method per effect.
///
/// Whatever implements that trait answers the request enum ([`Request`]), through a total
/// match that no one writes by hand.
///
/// A kind may name the resource the line touches: `command(stdin) NextLine(NextLine) ->
/// String = next_line;` ([`Res`]). The line is then ordered against lines on the same
/// resource alone.
///
/// The kinds and the resources are claims about the world, and the compiler checks neither.
/// Test them: run a plan under a runner that answers in reverse, and compare the two runs.
#[macro_export]
macro_rules! protocol {
    (
        $(#[$rm:meta])* $rv:vis enum $Req:ident;
        $(#[$gm:meta])* $gv:vis enum $Got:ident;
        $wv:vis trait $World:ident {
            $($kind:ident $(($res:ident))? $Var:ident($R:ty) -> $A:ty = $method:ident;)+
        }
    ) => {
        $(#[$rm])* $rv enum $Req { $($Var($R)),+ }
        $(#[$gm])* $gv enum $Got { $($Var($A)),+ }
        $(impl ::core::convert::From<$R> for $Req { fn from(r: $R) -> Self { $Req::$Var(r) } })+
        $wv trait $World { $(fn $method(&self, req: $R) -> $A;)+ }
        /// A borrowed world is a world: a test keeps the mock to read its ledger after.
        impl<__MachinesW: $World + ?::core::marker::Sized> $World for &__MachinesW { $(fn $method(&self, req: $R) -> $A { (**self).$method(req) })+ }
        $(impl $crate::nonblocking::experimental::Asked<$Got> for $R {
            type Answer = $A;
            const KIND: $crate::nonblocking::experimental::Kind = $crate::__kind!($kind);
            const RES: $crate::nonblocking::experimental::Res = $crate::__res!($($res)?);
            fn from_got(got: $Got) -> $A {
                #[allow(unreachable_patterns)]
                match got { $Got::$Var(a) => a, _ => ::core::unreachable!("an answer filed under another request's slot") }
            }
        })+
        impl $crate::nonblocking::experimental::Kinded for $Req {
            fn kind(&self) -> $crate::nonblocking::experimental::Kind {
                match self { $($Req::$Var(_) => $crate::__kind!($kind)),+ }
            }
            fn res(&self) -> $crate::nonblocking::experimental::Res {
                match self { $($Req::$Var(_) => $crate::__res!($($res)?)),+ }
            }
        }
        impl<__MachinesW: $World> $crate::nonblocking::experimental::Request<__MachinesW> for $Req {
            type Got = $Got;
            fn answered_by(self, world: &__MachinesW) -> $Got {
                match self { $($Req::$Var(r) => $Got::$Var(world.$method(r))),+ }
            }
        }
    };
}

/// [`protocol!`] is exported at the crate's root, as every exported `macro_rules!` is; it is
/// here too, so a glob import of this module brings it.
pub use crate::protocol;

/// A protocol line starts with its kind: `query`, `commute` or `command` ([`Kind`]).
#[doc(hidden)]
#[macro_export]
macro_rules! __kind {
    (query) => {
        $crate::nonblocking::experimental::Kind::Query
    };
    (commute) => {
        $crate::nonblocking::experimental::Kind::Commute
    };
    (command) => {
        $crate::nonblocking::experimental::Kind::Command
    };
    ($other:tt) => {
        ::core::compile_error!("a protocol line starts with `query`, `commute` or `command`")
    };
}
/// After the kind, a resource may be named: `command(stdin)`.
#[doc(hidden)]
#[macro_export]
macro_rules! __res {
    () => {
        $crate::nonblocking::experimental::Res::WORLD
    };
    ($r:ident) => {
        $crate::nonblocking::experimental::Res(::core::stringify!($r))
    };
}

// ------------------------------------------------------------------ tuners, at the runner

/// At most `cap` requests running; the rest queue. The logic cannot tell.
pub struct Capped<B, T> {
    bin: B,
    cap: usize,
    running: usize,
    queued: VecDeque<T>,
    peak: Rc<Cell<usize>>,
}
impl<B, T> Capped<B, T> {
    /// At most `cap` of `bin`'s requests running at once.
    pub fn new(bin: B, cap: usize) -> Self {
        assert!(cap > 0, "a cap of 0 runs nothing");
        Capped {
            bin,
            cap,
            running: 0,
            queued: VecDeque::new(),
            peak: Rc::default(),
        }
    }
    /// The most that ever ran at once.
    pub fn peak(&self) -> Rc<Cell<usize>> {
        self.peak.clone()
    }
}
impl<B: SinBin<T, A>, T: PartialEq, A> SinBin<T, A> for Capped<B, T> {
    fn start(&mut self, req: T) {
        if self.running < self.cap {
            self.running += 1;
            self.peak.set(self.peak.get().max(self.running));
            self.bin.start(req);
        } else {
            self.queued.push_back(req);
        }
    }
    fn next(&mut self) -> Option<A> {
        let got = self.bin.next()?;
        self.running -= 1;
        self.refill::<A>();
        Some(got)
    }
    fn cancel(&mut self, req: &T) -> bool {
        if let Some(i) = self.queued.iter().position(|q| q == req) {
            self.queued.remove(i);
            return true;
        }
        let gone = self.bin.cancel(req);
        if gone {
            self.running -= 1;
            self.refill::<A>();
        }
        gone
    }
}
impl<B, T: PartialEq> Capped<B, T> {
    fn refill<A>(&mut self)
    where
        B: SinBin<T, A>,
    {
        if let Some(req) = self.queued.pop_front() {
            self.start(req);
        }
    }
}

/// One input or output per distinct query, between the commands on its resource ([`Res`]).
/// A repeat is answered from the cache, or it joins the one already running.
///
/// The cache shares a `query` alone, and only while no command runs on its resource. It
/// drops a resource's entries when a command on that resource starts, and again when that
/// command ends. It keeps an answer only when no command on its resource started or ended
/// while the query ran. A `commute` line and a command always reach the world.
///
/// Why this rule, and not a tag of its own? The property "asking it twice gives one answer"
/// cannot be checked one operation at a time. Kammar and Plotkin give the counterexample
/// (POPL 2012, Thm 13): on one cell, `lookup` and `update` are each idempotent, and
/// `lookup` then `update` is not. The property holds for a query that is idempotent and
/// commutes with everything between the two asks. That is what a `query` claims, and the
/// emptying at a command is what makes it so.
///
/// The claim that `lawful_reasoning` records: the world answers a query the same way each
/// time, until a command on its resource runs.
pub struct Cached<B, Req, Got> {
    bin: B,
    cache: BTreeMap<Req, Got>,
    /// By this cache's own numbers: a request's number is its asker's, and two may coincide.
    running: BTreeMap<Seq, Running<Req>>,
    /// The shared query running for each request, in this epoch.
    joined: BTreeMap<Req, Seq>,
    ready: VecDeque<(Seq, Got)>,
    /// Per resource: counts the starts and ends of its commands.
    epoch: BTreeMap<Res, u64>,
    /// Per resource: its commands running.
    commands: BTreeMap<Res, usize>,
    ios: Rc<Cell<usize>>,
}
struct Running<Req> {
    req: Req,
    kind: Kind,
    res: Res,
    epoch: u64,
    shared: bool,
    askers: Vec<Seq>,
}
impl<B, Req: Ord, Got> Cached<B, Req, Got> {
    /// A cache in front of `bin`. `lawful_reasoning` says why the world's queries may be
    /// shared, as [`Cached`] sets out.
    pub fn new(bin: B, lawful_reasoning: &'static str) -> Self {
        crate::iter::claimed(lawful_reasoning);
        Cached {
            bin,
            cache: BTreeMap::new(),
            running: BTreeMap::new(),
            joined: BTreeMap::new(),
            ready: VecDeque::new(),
            epoch: BTreeMap::new(),
            commands: BTreeMap::new(),
            ios: Rc::default(),
        }
    }
    /// How many requests reached the world.
    pub fn ios(&self) -> Rc<Cell<usize>> {
        self.ios.clone()
    }
    fn epoch(&self, r: Res) -> u64 {
        self.epoch.get(&r).copied().unwrap_or(0)
    }
    fn quiet(&self, r: Res) -> bool {
        self.commands.get(&r).map_or(true, |n| *n == 0)
    }
}
impl<B: SinBin<(Seq, Req), (Seq, Got)>, Req: Ord + Clone + Kinded, Got: Clone> Cached<B, Req, Got> {
    fn launch(&mut self, seq: Seq, req: Req, shared: bool) {
        let io = self.ios.get() as Seq;
        self.ios.set(self.ios.get() + 1);
        let (kind, res) = (req.kind(), req.res());
        if shared {
            self.joined.insert(req.clone(), io);
        }
        let epoch = self.epoch(res);
        self.running.insert(
            io,
            Running {
                req: req.clone(),
                kind,
                res,
                epoch,
                shared,
                askers: vec![seq],
            },
        );
        self.bin.start((io, req));
    }
    /// A command on `r` starts or ends: what was read of `r` is stale.
    fn flush(&mut self, r: Res) {
        self.cache.retain(|q, _| q.res() != r);
        self.joined.retain(|q, _| q.res() != r);
        *self.epoch.entry(r).or_default() += 1;
    }
}
impl<B: SinBin<(Seq, Req), (Seq, Got)>, Req: Ord + Clone + Kinded, Got: Clone>
    SinBin<(Seq, Req), (Seq, Got)> for Cached<B, Req, Got>
{
    fn start(&mut self, (seq, req): (Seq, Req)) {
        let r = req.res();
        match req.kind() {
            Kind::Query if self.quiet(r) => {
                if let Some(got) = self.cache.get(&req) {
                    self.ready.push_back((seq, got.clone()));
                } else if let Some(r) = self
                    .joined
                    .get(&req)
                    .and_then(|io| self.running.get_mut(io))
                {
                    r.askers.push(seq);
                } else {
                    self.launch(seq, req, true);
                }
            }
            Kind::Query | Kind::Commute => self.launch(seq, req, false),
            Kind::Command => {
                self.flush(r);
                *self.commands.entry(r).or_default() += 1;
                self.launch(seq, req, false);
            }
        }
    }
    fn next(&mut self) -> Option<(Seq, Got)> {
        // allow(loop): an answer that no one asked for any more is not passed on.
        loop {
            if let Some(r) = self.ready.pop_front() {
                return Some(r);
            }
            let (io, got) = self.bin.next()?;
            let Some(r) = self.running.remove(&io) else {
                continue;
            };
            if r.shared && self.joined.get(&r.req) == Some(&io) {
                self.joined.remove(&r.req);
            }
            if r.kind == Kind::Command {
                self.commands.entry(r.res).and_modify(|n| *n -= 1);
                self.flush(r.res);
            }
            if r.shared && r.epoch == self.epoch(r.res) && self.quiet(r.res) {
                self.cache.insert(r.req.clone(), got.clone());
            }
            self.ready
                .extend(r.askers.into_iter().map(|seq| (seq, got.clone())));
        }
    }
    fn cancel(&mut self, (seq, req): &(Seq, Req)) -> bool {
        if let Some(i) = self.ready.iter().position(|(s, _)| s == seq) {
            self.ready.remove(i);
            return true;
        }
        let Some((&io, r)) = self
            .running
            .iter_mut()
            .find(|(_, r)| &r.req == req && r.askers.contains(seq))
        else {
            return false;
        };
        r.askers.retain(|s| s != seq);
        if r.askers.is_empty() && r.kind == Kind::Query && self.bin.cancel(&(io, req.clone())) {
            self.running.remove(&io);
            if self.joined.get(req) == Some(&io) {
                self.joined.remove(req);
            }
        }
        true
    }
}

// ------------------------------------------------------------------ several machines, one app

/// What a router gives requests to. `N` is the app's need, so a port can check it.
pub struct Outbox<Req, N>(Vec<(Seq, Req)>, PhantomData<N>);

/// A machine's place in an app: running, or done with its footnote.
pub struct Port<M: BlackboxMachine<(Seq, T)>, T>(Option<M>, Option<M::Footnote>);
impl<M: BlackboxMachine<(Seq, T)>, T> Port<M, T> {
    /// Put a started machine ([`Ordered::start`], [`Raced::start`]) in place; `out` takes
    /// what it asked first.
    pub fn new<R, Req: From<R>, N>(
        (machine, asks): (M, List<(Seq, R), OnceEach>),
        out: &mut Outbox<Req, N>,
    ) -> Self
    where
        M: Asker<T, R>,
        N: Stricter<M::Contract, Out = N>,
    {
        out.0
            .extend(asks.into_items().into_iter().map(|(s, r)| (s, r.into())));
        Port(Some(machine), None)
    }
    /// Give the machine an answer; `out` takes what it asks next. `N: Stricter<its need,
    /// Out = N>` reads: whatever meets the app's need meets this machine's.
    pub fn give<R, Req: From<R>, N>(&mut self, seq: Seq, t: impl Into<T>, out: &mut Outbox<Req, N>)
    where
        M: Asker<T, R>,
        N: Stricter<M::Contract, Out = N>,
    {
        let Some(mut machine) = self.0.take() else {
            return;
        };
        match machine.step((seq, t.into())) {
            Continue(asks) => {
                out.0
                    .extend(asks.into_items().into_iter().map(|(s, r)| (s, r.into())));
                self.0 = Some(machine);
            }
            Break(()) => self.1 = Some(machine.end()),
        }
    }
    /// The machine's footnote, if it stopped; else it is ended now.
    pub fn finish(self) -> M::Footnote {
        match (self.0, self.1) {
            (Some(machine), _) => machine.end(),
            (None, Some(footnote)) => footnote,
            (None, None) => unreachable!("a port holds its machine or its footnote"),
        }
    }
}

/// An app: its ports, and one total `match` from each answer to the ports it is for.
///
/// The app's need is at least each port's. With a sum for a port, `Counted` is accepted:
///
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, machines::BlackboxMachine};
/// use ::machines::mtd::ops::ControlFlow::{self, Continue};
/// use ::machines::mtd::nonblocking::experimental::*;
/// struct Sum(u32);
/// impl BlackboxMachine<u32> for Sum {
///     type Yields = Option<u32>;
///     type Footnote = u32;
///     type Contract = Counted;
///     fn step(&mut self, t: u32) -> ControlFlow<(), Option<u32>> { self.0 += t; Continue(None) }
///     fn end(self) -> u32 { self.0 }
///     fn end_boxed(self: Box<Self>) -> u32 { self.0 }
/// }
/// struct App(Port<Raced<Sum>, u32>);
/// impl Wiring for App {
///     type Req = u32;
///     type Got = u32;
///     type Contract = Counted;
///     type Footnote = u32;
///     fn route(&mut self, seq: Seq, got: u32, out: &mut Outbox<u32, Counted>) { self.0.give(seq, got, out) }
///     fn finish(self) -> u32 { self.0.finish() }
/// }
/// ```
///
/// `Any` admits repeats, and a sum counts them, so the compiler rejects `Any`:
///
/// ```compile_fail,E0271
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, machines::BlackboxMachine};
/// use ::machines::mtd::ops::ControlFlow::{self, Continue};
/// use ::machines::mtd::nonblocking::experimental::*;
/// struct Sum(u32);
/// impl BlackboxMachine<u32> for Sum {
///     type Yields = Option<u32>;
///     type Footnote = u32;
///     type Contract = Counted;
///     fn step(&mut self, t: u32) -> ControlFlow<(), Option<u32>> { self.0 += t; Continue(None) }
///     fn end(self) -> u32 { self.0 }
///     fn end_boxed(self: Box<Self>) -> u32 { self.0 }
/// }
/// struct App(Port<Raced<Sum>, u32>);
/// impl Wiring for App {
///     type Req = u32;
///     type Got = u32;
///     type Contract = Any;
///     type Footnote = u32;
///     fn route(&mut self, seq: Seq, got: u32, out: &mut Outbox<u32, Any>) { self.0.give(seq, got, out) }
///     fn finish(self) -> u32 { self.0.finish() }
/// }
/// ```
pub trait Wiring: Sized {
    /// The protocol's request enum.
    type Req;
    /// The protocol's answer enum.
    type Got;
    /// What the app needs of its arrivals: as strict as its strictest port (checked at each
    /// [`Port::give`]).
    type Contract: Clauses;
    /// What the app gives when it ends.
    type Footnote;
    /// Give the answer to request `seq` to the port it is for: one total `match` on `got`.
    fn route(&mut self, seq: Seq, got: Self::Got, out: &mut Outbox<Self::Req, Self::Contract>);
    /// End every port, and gather their footnotes.
    fn finish(self) -> Self::Footnote;
}
/// A wiring as one machine, and what its ports asked first.
pub struct Wired<W>(W);
/// What an outbox collected, as a list. Each port puts each of its asks in once, and the
/// list ends. A port can ask in an order that arrivals choose, so the list claims no order:
/// [`OnceEach`] (argued).
pub type Sent<Req> = List<(Seq, Req), OnceEach>;
fn sent<Req, N>(out: Outbox<Req, N>) -> Sent<Req> {
    List::filled_by(out.0)
}
/// Build an app. `build` puts each started machine in its port, and the outbox collects
/// what the machines ask first.
pub fn wire<W: Wiring>(
    build: impl FnOnce(&mut Outbox<W::Req, W::Contract>) -> W,
) -> (Wired<W>, Sent<W::Req>) {
    let mut out = Outbox(Vec::new(), PhantomData);
    let app = build(&mut out);
    (Wired(app), sent(out))
}
impl<W: Wiring> BlackboxMachine<(Seq, W::Got)> for Wired<W> {
    type Yields = Sent<W::Req>;
    type Footnote = W::Footnote;
    type Contract = W::Contract;
    fn step(&mut self, (seq, got): (Seq, W::Got)) -> ControlFlow<(), Sent<W::Req>> {
        let mut out = Outbox(Vec::new(), PhantomData);
        self.0.route(seq, got, &mut out);
        Continue(sent(out))
    }
    fn end(self) -> W::Footnote {
        self.0.finish()
    }
    fn end_boxed(self: Box<Self>) -> W::Footnote {
        self.0.finish()
    }
}

// ------------------------------------------------------------------ a pipeline, no feedback

/// `xs.map(f)`, where the world computes `f`: up to `window` items in flight at once, answers
/// in the order of `xs`. It reads `xs` no further ahead than the window. `xs` is a crate
/// source: a range, an array or a crate collection, for example.
pub fn map_async<I, B, Got>(xs: I, bin: B, window: usize) -> MapAsync<I::IntoIter, B, Got>
where
    I: crate::iter::IntoIterator,
    B: SinBin<(Seq, I::Item), (Seq, Got)>,
{
    assert!(window > 0, "a window of 0 asks nothing");
    MapAsync {
        xs: crate::iter::IntoIterator::into_iter(xs),
        bin,
        window,
        asked: 0,
        answers: Reorder::new(),
    }
}
/// The pipeline [`map_async`] gives: an iterator of answers in the order of the inputs.
pub struct MapAsync<I, B, Got> {
    xs: I,
    bin: B,
    window: usize,
    asked: Seq,
    answers: Reorder<Got>,
}
impl<I: crate::iter::Iterator, B: SinBin<(Seq, I::Item), (Seq, Got)>, Got> core::iter::Iterator
    for MapAsync<I, B, Got>
{
    type Item = Got;
    fn next(&mut self) -> Option<Got> {
        // allow(loop): a pull driver.
        loop {
            // allow(loop): fill the window from the input, as far as it goes.
            while self.answers.slots.len() < self.window {
                let Some(x) =
                    crate::iter::Iterator::next(&mut self.xs, crate::sealing::Sealed::new())
                else {
                    break;
                };
                self.bin.start((self.asked, x));
                self.asked += 1;
                self.answers.expect();
            }
            if let Some(got) = self.answers.take() {
                return Some(got);
            }
            let (seq, got) = self.bin.next()?;
            self.answers.put(seq, got);
        }
    }
}

// ------------------------------------------------------------------ simulated time

/// A world run on a virtual clock. Each request takes the time `latency` says, and answers
/// arrive in order of finishing, with ties broken by asking order. One seed is one
/// schedule, latencies included, so a deadline means something in a test. The world answers
/// a request when that request finishes. So a request cancelled before then never reaches
/// the world, and a cancel here is atomic.
pub struct Sim<W, Req: Request<W>> {
    world: W,
    latency: Latency<Req>,
    rng: Rng,
    now: Rc<Cell<u64>>,
    started: u64,
    due: std::collections::BinaryHeap<core::cmp::Reverse<(u64, u64)>>,
    waiting: BTreeMap<u64, (Seq, Req)>,
}
type Latency<Req> = Box<dyn FnMut(&Req, &mut Rng) -> u64>;
/// A generator (xorshift64*): the impure side may be as random as it likes, from a seed.
pub struct Rng(u64);
impl Rng {
    /// A generator seeded with `seed`.
    pub fn new(seed: u64) -> Self {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    /// A number in `0..n`.
    pub fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) % n.max(1)
    }
}
impl<W, Req: Request<W>> Sim<W, Req> {
    /// A simulated world. Each request takes `latency(req, rng)` units of virtual time, and
    /// it runs when it completes.
    pub fn new(world: W, seed: u64, latency: impl FnMut(&Req, &mut Rng) -> u64 + 'static) -> Self {
        Sim {
            world,
            latency: Box::new(latency),
            rng: Rng::new(seed),
            now: Rc::default(),
            started: 0,
            due: Default::default(),
            waiting: BTreeMap::new(),
        }
    }
    /// The virtual clock: the time of the last answer given.
    pub fn clock(&self) -> Rc<Cell<u64>> {
        self.now.clone()
    }
}
impl<W, Req: Request<W>> SinBin<(Seq, Req), (Seq, Req::Got)> for Sim<W, Req> {
    fn start(&mut self, (seq, req): (Seq, Req)) {
        let at = (self.latency)(&req, &mut self.rng);
        let id = self.started;
        self.started += 1;
        self.due.push(core::cmp::Reverse((self.now.get() + at, id)));
        self.waiting.insert(id, (seq, req));
    }
    fn next(&mut self) -> Option<(Seq, Req::Got)> {
        // allow(loop): a cancelled request's turn passes.
        loop {
            let core::cmp::Reverse((at, id)) = self.due.pop()?;
            if let Some((seq, req)) = self.waiting.remove(&id) {
                self.now.set(at);
                return Some((seq, req.answered_by(&self.world)));
            }
        }
    }
    fn cancel(&mut self, (seq, _): &(Seq, Req)) -> bool {
        let id = self
            .waiting
            .iter()
            .find(|(_, (s, _))| s == seq)
            .map(|(id, _)| *id);
        id.is_some_and(|id| self.waiting.remove(&id).is_some())
    }
}

// ------------------------------------------------------------------ order within a key

/// Logic that needs order within a key, and none across keys
/// (`Per<AnyOrder, ConsistentOrder>`). Each key's answers reach the logic in the order that
/// key asked, while the keys run side by side. A slow answer holds back its own key alone.
///
/// The compiler rejects logic that needs one order across keys. Such logic needs
/// [`Ordered`]:
///
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, machines::BlackboxMachine};
/// use ::machines::mtd::ops::ControlFlow::{self, Continue};
/// struct Trail(Vec<u32, ByHand>);
/// impl BlackboxMachine<(u8, u32)> for Trail {
///     type Yields = Option<(u8, u32)>;
///     type Footnote = Vec<u32, ByHand>;
///     type Contract = Strict;
///     fn step(&mut self, (_, t): (u8, u32)) -> ControlFlow<(), Self::Yields> { self.0.push(t); Continue(None) }
///     fn end(self) -> Vec<u32, ByHand> { self.0 }
///     fn end_boxed(self: Box<Self>) -> Vec<u32, ByHand> { self.0 }
/// }
/// let _ = ::machines::mtd::nonblocking::experimental::Keyed::start(Trail(Vec::new()), [(1u8, 1u32)]);
/// ```
pub struct Keyed<M, K, T, R> {
    logic: M,
    asked: Seq,
    owner: BTreeMap<Seq, (K, Seq)>,
    keys: BTreeMap<K, (Seq, Reorder<T>)>,
    stopped: bool,
    _r: PhantomData<fn() -> R>,
}
/// What [`Keyed`] gives the logic: each answer once; within a key, in asking order.
pub type KeyOrder = Per<AnyOrder, ConsistentOrder>;
impl<M, K: Ord + Clone, T, R> Keyed<M, K, T, R>
where
    M: BlackboxMachine<(K, T)>,
    M::Yields: Yielded<OrderOf<M, (K, T)>, Item = (K, R)>,
    <M::Contract as Clauses>::Consistency: OrderMetBy<KeyOrder>,
{
    /// The machine, given `first` (its keyed inputs that answer nothing), and what it asks first.
    ///
    /// The logic reads `first` before any answer, so `first` must meet what the logic
    /// requires, and end ([`AndEnds`]). Within a key, the answers reach the logic in the
    /// order it asked. So what it yields must keep the order that the logic requires
    /// ([`Yielded`]).
    pub fn start<I>(logic: M, first: I) -> (Self, List<(Seq, R), OnceEach>)
    where
        I: crate::iter::IntoIterator<Item = (K, T)>,
        I::Contract: Satisfies<AndEnds<M::Contract>>,
    {
        let mut it = Keyed {
            logic,
            asked: 0,
            owner: BTreeMap::new(),
            keys: BTreeMap::new(),
            stopped: false,
            _r: PhantomData,
        };
        let mut asks = Vec::new();
        read_all(first, |kt| it.give(kt, &mut asks));
        (it, numbered(asks))
    }
    fn give(&mut self, kt: (K, T), asks: &mut Vec<(Seq, R)>) {
        if self.stopped {
            return;
        }
        let more = match self.logic.step(kt) {
            Continue(more) => more,
            Break(()) => {
                self.stopped = true;
                return;
            }
        };
        read_all(more, |(k, r)| {
            let (n, buf) = self
                .keys
                .entry(k.clone())
                .or_insert_with(|| (0, Reorder::new()));
            buf.expect();
            self.owner.insert(self.asked, (k, *n));
            *n += 1;
            asks.push((self.asked, r));
            self.asked += 1;
        })
    }
}
impl<M, K: Ord + Clone, T, R> BlackboxMachine<(Seq, T)> for Keyed<M, K, T, R>
where
    M: BlackboxMachine<(K, T)>,
    M::Yields: Yielded<OrderOf<M, (K, T)>, Item = (K, R)>,
    <M::Contract as Clauses>::Consistency: OrderMetBy<KeyOrder>,
{
    type Yields = List<(Seq, R), OnceEach>;
    type Footnote = M::Footnote;
    type Contract = Needs<
        Idempotent,
        AnyOrder,
        <M::Contract as Clauses>::Finiteness,
        <M::Contract as Clauses>::ExitPolicy,
    >;
    fn step(&mut self, (seq, t): (Seq, T)) -> ControlFlow<(), List<(Seq, R), OnceEach>> {
        let Some((k, n)) = self.owner.remove(&seq) else {
            return Continue(List::new());
        }; // a repeat
        let mut asks = Vec::new();
        let Some((_, buf)) = self.keys.get_mut(&k) else {
            return Continue(List::new());
        };
        buf.put(n, t);
        let ready: Vec<T> = core::iter::from_fn(|| buf.take()).collect();
        ready
            .into_iter()
            .for_each(|t| self.give((k.clone(), t), &mut asks));
        if self.stopped {
            return Break(());
        }
        Continue(numbered(asks))
    }
    fn end(self) -> M::Footnote {
        self.logic.end()
    }
    fn end_boxed(self: Box<Self>) -> M::Footnote {
        self.logic.end()
    }
}

// ------------------------------------------------------------------ logic about the race

/// The recorded run again, from its log, with no world and no clock.
///
/// # Errors
/// `Err(i)` says that event `i` is not what this run did there. The logic asked for another
/// request, or for another number, or for less, or for more. It changed since the recording.
pub fn replay<M, Req, Got, A, H>(
    log: &Log<Req, Got>,
    (logic, asks): (M, A),
) -> Result<M::Footnote, usize>
where
    M: BlackboxMachine<(Seq, Got), Yields = H>,
    A: Beat<Req>,
    H: Beat<Req>,
    Req: PartialEq,
    Got: Clone,
{
    let log = log.items();
    let mut at = 0;
    let mut logic = logic;
    let expect = |at: &mut usize, asks: Vec<(Seq, Req, Kind)>| -> Result<(), usize> {
        asks.into_iter()
            .try_for_each(|(seq, req, _)| match log.get(*at) {
                Some(Event::Asked(s, r)) if *s == seq && *r == req => {
                    *at += 1;
                    Ok(())
                }
                _ => Err(*at),
            })
    };
    expect(&mut at, asks.split().0)?;
    // allow(loop): a walk over a log, with an early return for divergence.
    loop {
        match log.get(at) {
            None => return Ok(logic.end()),
            Some(Event::Asked(..)) => return Err(at),
            Some(Event::Arrived(seq, got)) => {
                at += 1;
                match logic.step((*seq, got.clone())) {
                    Continue(beat) => expect(&mut at, beat.split().0)?,
                    Break(()) => return Ok(logic.end()),
                }
            }
        }
    }
}

/// A machine whose answer depends on which answer came first, and which declares that.
/// Answers reach it as they arrive, as [`Raced`] gives them. Its asks carry the mark
/// [`Races`], so only [`Recorded`] runs it. Its need of order drops to `AnyOrder`: it
/// accepts every order, and its answer is a function of the order it got.
///
/// # Examples
/// Recorded, it runs:
///
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, machines::BlackboxMachine, push_based::Faucet};
/// use ::machines::mtd::ops::ControlFlow::{self, Break, Continue};
/// use ::machines::mtd::nonblocking::experimental::*;
/// #[derive(Clone, Debug, PartialEq)] pub struct Ping(pub u32);
/// protocol! {
///     #[derive(Clone, Debug, PartialEq)] pub enum Req;
///     #[derive(Clone, Debug)] pub enum Got;
///     pub trait World { query Ping(Ping) -> u32 = ping; }
/// }
/// struct Echo;
/// impl World for Echo { fn ping(&self, Ping(n): Ping) -> u32 { n } }
/// /// Asks two pings, keeps whichever answers first.
/// struct FirstOf(Option<u32>);
/// impl BlackboxMachine<Got> for FirstOf {
///     type Yields = Option<Req>;
///     type Footnote = Option<u32>;
///     type Contract = Strict;
///     fn step(&mut self, Got::Ping(n): Got) -> ControlFlow<(), Option<Req>> { self.0 = Some(n); Break(()) }
///     fn end(self) -> Option<u32> { self.0 }
///     fn end_boxed(self: Box<Self>) -> Option<u32> { self.0 }
/// }
/// fn main() {
///     let (logic, _) = Racing::start(FirstOf(None), []);
///     let asks = Asks::<Req, Races>::new(vec![(0, Req::Ping(Ping(1)), Kind::Query), (1, Req::Ping(Ping(2)), Kind::Query)].into_std(), Vec::<Seq>::new().into_std());
///     let bin = inline(Echo, Pick::Lifo);
///     let mut log = Log::new();
///     let first = ::machines::mtd::push_based::ended::<_, (Seq, Got)>(Effects::recorded(bin, asks, &mut log, "the log is new, only this loop writes it, and FirstOf reads nothing but the answers it takes").pump_into(logic));
///     assert_eq!(first, Some(2));
/// }
/// ```
///
/// Unrecorded, the compiler rejects it:
///
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, machines::BlackboxMachine, push_based::Faucet};
/// use ::machines::mtd::ops::ControlFlow::{self, Break, Continue};
/// use ::machines::mtd::nonblocking::experimental::*;
/// #[derive(Clone, Debug, PartialEq)] pub struct Ping(pub u32);
/// protocol! {
///     #[derive(Clone, Debug, PartialEq)] pub enum Req;
///     #[derive(Clone, Debug)] pub enum Got;
///     pub trait World { query Ping(Ping) -> u32 = ping; }
/// }
/// struct Echo;
/// impl World for Echo { fn ping(&self, Ping(n): Ping) -> u32 { n } }
/// /// Asks two pings, keeps whichever answers first.
/// struct FirstOf(Option<u32>);
/// impl BlackboxMachine<Got> for FirstOf {
///     type Yields = Option<Req>;
///     type Footnote = Option<u32>;
///     type Contract = Strict;
///     fn step(&mut self, Got::Ping(n): Got) -> ControlFlow<(), Option<Req>> { self.0 = Some(n); Break(()) }
///     fn end(self) -> Option<u32> { self.0 }
///     fn end_boxed(self: Box<Self>) -> Option<u32> { self.0 }
/// }
/// fn main() {
///     let (logic, _) = Racing::start(FirstOf(None), []);
///     let asks = Asks::<Req, Races>::new(vec![(0, Req::Ping(Ping(1)), Kind::Query), (1, Req::Ping(Ping(2)), Kind::Query)].into_std(), Vec::<Seq>::new().into_std());
///     let bin = inline(Echo, Pick::Lifo);
///     let _ = Effects::new(bin, asks).pump_into(logic);
/// }
/// ```
pub struct Racing<M>(Raced<M>);
fn kinded<R: Kinded>(asks: List<(Seq, R), OnceEach>) -> Asks<R, Races> {
    Asks::new(
        asks.into_items()
            .into_iter()
            .map(|(s, r)| (s, r.kind(), r))
            .map(|(s, k, r)| (s, r, k))
            .collect(),
        Vec::new(),
    )
}
impl<M> Racing<M> {
    /// Its requests are a protocol's. When it stops, the loop cancels each query still in
    /// flight. The loop waits for each request in flight that changes the world.
    ///
    /// `first` and what the logic yields meet the bounds of [`Raced::start`].
    pub fn start<T, R: Kinded, I>(logic: M, first: I) -> (Self, Asks<R, Races>)
    where
        M: BlackboxMachine<T>,
        M::Yields: Yielded<AnyOrder, Item = R>,
        I: crate::iter::IntoIterator<Item = T>,
        I::Contract: Satisfies<AndEnds<M::Contract>>,
    {
        let (raced, asks) = Raced::start(logic, first);
        (Racing(raced), kinded(asks))
    }
}
impl<M: BlackboxMachine<T>, T, R: Kinded> BlackboxMachine<(Seq, T)> for Racing<M>
where
    M::Yields: Yielded<AnyOrder, Item = R>,
{
    type Yields = Asks<R, Races>;
    type Footnote = M::Footnote;
    type Contract = Needs<
        <M::Contract as Clauses>::Idempotence,
        AnyOrder,
        <M::Contract as Clauses>::Finiteness,
        <M::Contract as Clauses>::ExitPolicy,
    >;
    fn step(&mut self, t: (Seq, T)) -> ControlFlow<(), Asks<R, Races>> {
        match self.0.step(t) {
            Continue(asks) => Continue(kinded(asks)),
            Break(()) => Break(()),
        }
    }
    fn end(self) -> M::Footnote {
        self.0.end()
    }
    fn end_boxed(self: Box<Self>) -> M::Footnote {
        self.0.end()
    }
}

/// An app of one machine: its answers are the protocol's, converted to the machine's input.
pub struct Solo<M, T>(M, PhantomData<fn(T)>);
/// Put a started machine ([`Ordered::start`], [`Raced::start`], [`Keyed::start`]) alone in an
/// app.
pub fn solo<M, T, A>((machine, asks): (M, A)) -> (Solo<M, T>, A) {
    (Solo(machine, PhantomData), asks)
}
impl<G: Into<T>, T, M: BlackboxMachine<(Seq, T)>> BlackboxMachine<(Seq, G)> for Solo<M, T> {
    type Yields = M::Yields;
    type Footnote = M::Footnote;
    type Contract = M::Contract;
    fn step(&mut self, (seq, got): (Seq, G)) -> ControlFlow<(), M::Yields> {
        self.0.step((seq, got.into()))
    }
    fn end(self) -> M::Footnote {
        self.0.end()
    }
    fn end_boxed(self: Box<Self>) -> M::Footnote {
        self.0.end()
    }
}

// ------------------------------------------------------------------ plans: what `plan!` targets

/// The macro rejects code whose meaning it cannot keep in each copy of the body. This plan
/// compiles, and each change below makes it a compile error.
///
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::nonblocking::experimental::*;
/// #[derive(Clone, Debug)]
/// pub struct Ping;
/// protocol! {
///     #[derive(Clone, Debug)] pub enum Req;
///     #[derive(Clone, Debug)] pub enum Got;
///     pub trait World { query Ping(Ping) -> () = ping; }
/// }
/// plan! {
///     fn p(name: String) -> usize in Req, Got {
///         let n: usize = name.len();
///         let kept: String = name;
///         ask!(Ping);
///         assert!(n > 0, "a name");
///         kept.len()
///     }
/// }
/// # fn main() {}
/// ```
///
/// A `#[cfg]` or a `#[cfg_attr]` in a plan body:
///
/// ```compile_fail
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// # use ::machines::mtd::nonblocking::experimental::*;
/// # #[derive(Clone, Debug)]
/// # pub struct Ping;
/// # protocol! {
/// #     #[derive(Clone, Debug)] pub enum Req;
/// #     #[derive(Clone, Debug)] pub enum Got;
/// #     pub trait World { query Ping(Ping) -> () = ping; }
/// # }
/// plan! {
///     fn p() -> u32 in Req, Got {
///         #[cfg(any())]
///         ask!(Ping);
///         7
///     }
/// }
/// # fn main() {}
/// ```
///
/// A macro that is not in the list of the `plan!` docs, outside a closure. The plan cannot
/// see a `return` inside it:
///
/// ```compile_fail
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// # use ::machines::mtd::nonblocking::experimental::*;
/// # #[derive(Clone, Debug)]
/// # pub struct Ping;
/// # protocol! {
/// #     #[derive(Clone, Debug)] pub enum Req;
/// #     #[derive(Clone, Debug)] pub enum Got;
/// #     pub trait World { query Ping(Ping) -> () = ping; }
/// # }
/// macro_rules! fail { () => { return None } }
/// plan! {
///     fn p() -> Option<u32> in Req, Got {
///         fail!();
///         ask!(Ping);
///         Some(7)
///     }
/// }
/// # fn main() {}
/// ```
///
/// A name with a drop, bound without a written type, with a wait before the end of its
/// scope. The plan does not keep it, so it drops at the wait:
///
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// # use ::machines::mtd::nonblocking::experimental::*;
/// # #[derive(Clone, Debug)]
/// # pub struct Ping;
/// # protocol! {
/// #     #[derive(Clone, Debug)] pub enum Req;
/// #     #[derive(Clone, Debug)] pub enum Got;
/// #     pub trait World { query Ping(Ping) -> () = ping; }
/// # }
/// plan! {
///     fn p(name: String) -> usize in Req, Got {
///         let n: usize = name.len();
///         let kept = name;
///         ask!(Ping);
///         n
///     }
/// }
/// # fn main() {}
/// ```
pub use machines_plan::plan;

/// One request's place in a plan instance: where the loop files its answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Slot(pub u32);

/// A request started with `spawn!`, whose answer is waited on later with `wait!`. Typed by
/// the request, so its answer's type is known: `<R as Asked<Got>>::Answer`.
///
/// A handle is not `Copy`. It is the one claim on its answer, so the compiler's move check
/// knows when no one can wait for it any more. That check runs on the copy of the plan that
/// the compiler checks and nothing runs. `first!` uses the check: it consumes a side given
/// by value, and it releases that side's losers.
pub struct Handle<R>(Slot, PhantomData<fn() -> R>);
impl<R> Handle<R> {
    /// Where its answer is filed.
    pub fn slot(&self) -> Slot {
        self.0
    }
}
/// The plan's state is data. A copy of it, with a copy of its `Cx`, resumes the same way.
/// Only that copy may clone a handle. Plan code cannot: `Handle` is not `Clone` to plan
/// code, because the checked copy of the plan moves it.
impl<R> Clone for Handle<R> {
    fn clone(&self) -> Self {
        Handle(self.0, PhantomData)
    }
}
impl<R> core::fmt::Debug for Handle<R> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Handle({})", self.0 .0)
    }
}
impl<R> PartialEq for Handle<R> {
    fn eq(&self, o: &Self) -> bool {
        self.0 == o.0
    }
}

/// A request type, and the type of its answer in the protocol's answer enum. Written by
/// [`protocol!`] for each line; this is what lets an answer's type follow from its question.
pub trait Asked<Got>: Sized {
    /// The answer's type.
    type Answer;
    /// What its protocol line claims ([`Kind`]).
    const KIND: Kind;
    /// What part of the world it touches ([`Res`]).
    const RES: Res = Res::WORLD;
    /// Read the answer out of the answer enum. Only ever given the variant of its own line.
    fn from_got(got: Got) -> Self::Answer;
}

/// What a plan can wait for: one answer, all of several (in the order they were asked), or
/// a fold over several ([`Folding`]). `ready` may take answers in: a fold reads them as they
/// come, and is ready when it stops.
pub trait Waitable<Req, Got> {
    /// What waiting gives.
    type Out;
    /// Whether it can be taken now; a fold reads what has arrived.
    fn ready(&mut self, cx: &mut Cx<Req, Got>) -> bool;
    /// Take it.
    fn take(self, cx: &mut Cx<Req, Got>) -> Self::Out;
}
impl<R: Asked<Got>, Req: Clone, Got> Waitable<Req, Got> for Handle<R> {
    type Out = R::Answer;
    fn ready(&mut self, cx: &mut Cx<Req, Got>) -> bool {
        cx.filed(self.0)
    }
    fn take(self, cx: &mut Cx<Req, Got>) -> R::Answer {
        cx.take::<R>(self.0)
    }
}
impl<R: Asked<Got>, Req: Clone, Got> Waitable<Req, Got> for Vec<Handle<R>> {
    type Out = Vec<R::Answer>;
    fn ready(&mut self, cx: &mut Cx<Req, Got>) -> bool {
        self.iter().all(|h| cx.filed(h.0))
    }
    fn take(self, cx: &mut Cx<Req, Got>) -> Vec<R::Answer> {
        self.into_iter().map(|h| cx.take::<R>(h.0)).collect()
    }
}
/// The answers of a crate list of handles, in the list's order: what `each!` waits for.
/// Each answer takes its handle's place. Plainly, the answers keep the list's order. An
/// answer can be a pair with a key of its own, so an order per key does not carry over. The
/// answers claim `G` with the keys forgotten, [`Rekeyed`], as the crate's `map` does
/// (argued).
impl<R: Asked<Got>, Req: Clone, Got, G: Clauses> Waitable<Req, Got> for List<Handle<R>, G> {
    type Out = List<R::Answer, Rekeyed<G>>;
    fn ready(&mut self, cx: &mut Cx<Req, Got>) -> bool {
        self.items().iter().all(|h| cx.filed(h.0))
    }
    fn take(self, cx: &mut Cx<Req, Got>) -> List<R::Answer, Rekeyed<G>> {
        List::<Handle<R>, G>::rekeyed(
            self.into_items()
                .into_iter()
                .map(|h| cx.take::<R>(h.0))
                .collect(),
        )
    }
}

/// `each!(xs, |x| Request(..))`: asks `ask` of each item of `xs`, and starts each request
/// with `spawn`. It gives the handles in the order of `xs`. Only `plan!` calls this.
///
/// `xs` must give each item once, in one order, to an end ([`Batch`]`<ConsistentOrder>`).
/// The handles then form a list in that order. So `wait!` gives the answers in that order.
#[doc(hidden)]
pub fn __each<I, Q, H>(
    xs: I,
    mut ask: impl FnMut(I::Item) -> Q,
    mut spawn: impl FnMut(Q) -> H,
) -> List<H>
where
    I: crate::iter::IntoIterator,
    I::Contract: Satisfies<Batch<ConsistentOrder>>,
{
    let mut handles = Vec::new();
    read_all(xs, |x| handles.push(spawn(ask(x))));
    // One handle for each item, in the order of `xs`, which meets the list contract.
    List::filled_by(handles)
}

// ------------------------------------------------------------------ a fold over many answers

/// `each!(xs, |x| Request(..), fold)` starts every request together, and gives their
/// answers to `fold`. The `fold` is a machine over answers, and it may stop early. When it
/// stops, the plan releases what the fold has not read ([`Cx::forsake`]), and the loop
/// cancels each query among those.
///
/// The fold's own contract says in what order the fold reads, so the plan stays blind to
/// arrival order either way. Take a fold that needs no order (`AnyOrder`) and does not need
/// the whole of its input. Such a fold accepts a part that an arrival chose: `CanExitEarly`
/// or `AnyExit`. It reads answers as they arrive. `any`, `all` and a sum are the examples.
/// Plainly, the part that arrived is enough for it. Algebraically, this is the crate's law
/// for `until_err`: such a consumer answers rightly for whatever part arrived. Any other
/// fold reads the answers in the order asked, and stops after a prefix. `find` is one: it
/// gives the first match in asking order.
///
/// The plan's state keeps the fold's state, erased. The `let` names what the fold answers:
/// `let found: bool = each!(..)`.
pub struct Folding<Req, Got, O>(Box<dyn Feed<Req, Got, O>>);
impl<Req, Got, O> Clone for Folding<Req, Got, O> {
    fn clone(&self) -> Self {
        Folding(self.0.clone_box())
    }
}
impl<Req, Got, O> core::fmt::Debug for Folding<Req, Got, O> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.0.show(f)
    }
}
#[doc(hidden)]
pub trait Feed<Req, Got, O> {
    fn feed(&mut self, cx: &mut Cx<Req, Got>) -> bool;
    fn finish(self: Box<Self>, cx: &mut Cx<Req, Got>) -> O;
    fn clone_box(&self) -> Box<dyn Feed<Req, Got, O>>;
    fn show(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result;
}
struct FoldOver<R, M> {
    open: Vec<Handle<R>>,
    fold: M,
    stopped: bool,
    arrival: bool,
}
impl<R, M: Clone> Clone for FoldOver<R, M> {
    fn clone(&self) -> Self {
        FoldOver {
            open: self.open.clone(),
            fold: self.fold.clone(),
            stopped: self.stopped,
            arrival: self.arrival,
        }
    }
}
impl<Req, Got, R, M> Feed<Req, Got, M::Footnote> for FoldOver<R, M>
where
    Req: Clone + 'static,
    Got: 'static,
    R: Asked<Got> + 'static,
    M: BlackboxMachine<R::Answer> + Clone + core::fmt::Debug + 'static,
{
    fn feed(&mut self, cx: &mut Cx<Req, Got>) -> bool {
        // allow(loop): read what is filed, in the fold's order, until it stops or must wait.
        while !self.stopped && !self.open.is_empty() {
            let next = if self.arrival {
                self.open
                    .iter()
                    .enumerate()
                    .filter_map(|(i, h)| cx.arrival(h.slot()).map(|n| (n, i)))
                    .min()
                    .map(|(_, i)| i)
            } else {
                cx.filed(self.open[0].slot()).then_some(0)
            };
            let Some(i) = next else { return false };
            let h = self.open.remove(i);
            let answer = cx.take::<R>(h.slot());
            self.stopped = self.fold.step(answer).is_break();
        }
        true
    }
    fn finish(self: Box<Self>, cx: &mut Cx<Req, Got>) -> M::Footnote {
        self.open.iter().for_each(|h| cx.forsake(h.slot()));
        self.fold.end()
    }
    fn clone_box(&self) -> Box<dyn Feed<Req, Got, M::Footnote>> {
        Box::new(self.clone())
    }
    fn show(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "{:?} over {} open, in {} order",
            self.fold,
            self.open.len(),
            if self.arrival { "arrival" } else { "asking" }
        )
    }
}
impl<Req: Clone + 'static, Got: 'static, O> Folding<Req, Got, O> {
    /// A fold over the answers of `open`, in the order its contract says. [`Folding`] sets
    /// out which order that is.
    ///
    /// The answers are a list, and a list ends. So the fold must accept a stream that ends
    /// ([`Plain`] meets its contract). A fold that needs a stream that never ends, as a
    /// server does, does not compile here:
    ///
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::ops::ControlFlow::{self, Continue};
    /// use ::machines::mtd::execution::*;
    /// use ::machines::mtd::machines::BlackboxMachine;
    /// use ::machines::mtd::nonblocking::experimental::*;
    /// #[derive(Clone, Debug)]
    /// struct Server(u32);
    /// impl BlackboxMachine<u32> for Server {
    ///     type Yields = ();
    ///     type Footnote = u32;
    ///     type Contract = Needs<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>;
    ///     fn step(&mut self, n: u32) -> ControlFlow<(), ()> { self.0 += n; Continue(()) }
    ///     fn end(self) -> u32 { self.0 }
    ///     fn end_boxed(self: Box<Self>) -> u32 { self.0 }
    /// }
    /// #[derive(Clone, Debug, PartialEq)]
    /// pub struct Fetch(pub u32);
    /// protocol! {
    ///     #[derive(Clone, Debug)] pub enum Req;
    ///     #[derive(Clone, Debug)] pub enum Got;
    ///     pub trait World { query Fetch(Fetch) -> u32 = fetch; }
    /// }
    /// let _ = Folding::<Req, Got, u32>::new::<Fetch, _>(vec![], Server(0));
    /// ```
    pub fn new<R, M>(open: List<Handle<R>>, fold: M) -> Self
    where
        R: Asked<Got> + 'static,
        M: BlackboxMachine<R::Answer, Footnote = O> + Clone + core::fmt::Debug + 'static,
        M::Contract: Clauses,
        Plain: Satisfies<M::Contract>,
        <<M::Contract as Clauses>::Consistency as AfterRekey>::Says: __OrderFree,
        <<M::Contract as Clauses>::ExitPolicy as Exits>::NeedsWhole: __Set,
    {
        let arrival =
            <<<M::Contract as Clauses>::Consistency as AfterRekey>::Says as __OrderFree>::FREE
                && !<<<M::Contract as Clauses>::ExitPolicy as Exits>::NeedsWhole as __Set>::SET;
        Folding(Box::new(FoldOver {
            open: open.into_items(),
            fold,
            stopped: false,
            arrival,
        }))
    }
}
impl<Req, Got, O> Waitable<Req, Got> for Folding<Req, Got, O> {
    type Out = O;
    fn ready(&mut self, cx: &mut Cx<Req, Got>) -> bool {
        self.0.feed(cx)
    }
    fn take(self, cx: &mut Cx<Req, Got>) -> O {
        self.0.finish(cx)
    }
}
#[doc(hidden)]
pub trait __OrderFree {
    const FREE: bool;
}
impl __OrderFree for AnyOrder {
    const FREE: bool = true;
}
impl __OrderFree for ConsistentOrder {
    const FREE: bool = false;
}
impl __OrderFree for Refused {
    const FREE: bool = false;
}
#[doc(hidden)]
pub trait __Set {
    const SET: bool;
}
impl __Set for lattice::Yes {
    const SET: bool = true;
}
impl __Set for lattice::No {
    const SET: bool = false;
}

/// Is any answer `true` of `pred`? Reads as answers arrive, and stops at the first that is.
pub fn any<A, F: Fn(&A) -> bool + Clone>(pred: F) -> AnyOf<F> {
    AnyOf(pred, false)
}
/// Are all answers `true` of `pred`? Reads as answers arrive, and stops at the first that is
/// not.
pub fn all<A, F: Fn(&A) -> bool + Clone>(pred: F) -> AllOf<F> {
    AllOf(pred, true)
}
/// The first answer, in the order asked, that `pred` is `true` of. Reads in asking order, so
/// it waits for the answers before the match.
pub fn find<A, F: Fn(&A) -> bool + Clone>(pred: F) -> FindOf<F, A> {
    FindOf(pred, None)
}
#[derive(Clone)]
/// The fold [`any`] gives.
pub struct AnyOf<F>(F, bool);
#[derive(Clone)]
/// The fold [`all`] gives.
pub struct AllOf<F>(F, bool);
#[derive(Clone)]
/// The fold [`find`] gives.
pub struct FindOf<F, A>(F, Option<A>);
impl<F> core::fmt::Debug for AnyOf<F> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "any(..) = {}", self.1)
    }
}
impl<F> core::fmt::Debug for AllOf<F> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "all(..) = {}", self.1)
    }
}
impl<F, A: core::fmt::Debug> core::fmt::Debug for FindOf<F, A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "find(..) = {:?}", self.1)
    }
}
/// May stop early, reads in no order, repeats change nothing.
type Searching = Needs<Idempotent, AnyOrder, AnyEnding, CanExitEarly>;
impl<A, F: Fn(&A) -> bool> BlackboxMachine<A> for AnyOf<F> {
    type Yields = ();
    type Footnote = bool;
    type Contract = Searching;
    fn step(&mut self, a: A) -> ControlFlow<(), ()> {
        self.1 = (self.0)(&a);
        if self.1 {
            Break(())
        } else {
            Continue(())
        }
    }
    fn end(self) -> bool {
        self.1
    }
    fn end_boxed(self: Box<Self>) -> bool {
        self.1
    }
}
impl<A, F: Fn(&A) -> bool> BlackboxMachine<A> for AllOf<F> {
    type Yields = ();
    type Footnote = bool;
    type Contract = Searching;
    fn step(&mut self, a: A) -> ControlFlow<(), ()> {
        self.1 = (self.0)(&a);
        if self.1 {
            Continue(())
        } else {
            Break(())
        }
    }
    fn end(self) -> bool {
        self.1
    }
    fn end_boxed(self: Box<Self>) -> bool {
        self.1
    }
}
impl<A, F: Fn(&A) -> bool> BlackboxMachine<A> for FindOf<F, A> {
    type Yields = ();
    type Footnote = Option<A>;
    /// Which match is first depends on the order: it reads in the order asked.
    type Contract = Needs<RepeatsMatter, ConsistentOrder, AnyEnding, CanExitEarly>;
    fn step(&mut self, a: A) -> ControlFlow<(), ()> {
        if (self.0)(&a) {
            self.1 = Some(a);
            Break(())
        } else {
            Continue(())
        }
    }
    fn end(self) -> Option<A> {
        self.1
    }
    fn end_boxed(self: Box<Self>) -> Option<A> {
        self.1
    }
}

/// One side of `first!`: a handle, or several. The side that wins gives its answer; a
/// collection drops the winner, so what is left can race again.
///
/// `first!` consumes a side given by value, as `select!` drops a future given by value. The
/// plan releases what is left of that side ([`Cx::forsake`]). So the loop cancels a losing
/// query, and that query stops holding back the next command. `first!` keeps a side given as
/// `&mut side`.
///
/// The compiler's move check says which handles are dead. It runs on the plan as written,
/// against handles that cannot be copied. So the compiler rejects a wait on a consumed
/// side:
///
/// ```compile_fail,E0382
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::nonblocking::experimental::*;
/// #[derive(Clone, Debug, PartialEq)] pub struct A(pub u32);
/// #[derive(Clone, Debug, PartialEq)] pub struct B(pub u32);
/// protocol! {
///     #[derive(Clone, Debug)] pub enum Req;
///     #[derive(Clone, Debug)] pub enum Got;
///     pub trait World { query A(A) -> u32 = a; query B(B) -> u32 = b; }
/// }
/// plan! {
///     pub fn p(n: u32) -> u32 in Req, Got {
///         let a: Handle<A> = spawn!(A(n));
///         let b: Handle<B> = spawn!(B(n));
///         let _ = first!(a, b);
///         let late = wait!(b); // `&mut b` above keeps it
///         late
///     }
/// }
/// fn main() {}
/// ```
///
/// The compiler also rejects a copy kept to wait on later:
///
/// ```compile_fail,E0599
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::nonblocking::experimental::*;
/// #[derive(Clone, Debug, PartialEq)] pub struct A(pub u32);
/// #[derive(Clone, Debug, PartialEq)] pub struct B(pub u32);
/// protocol! {
///     #[derive(Clone, Debug)] pub enum Req;
///     #[derive(Clone, Debug)] pub enum Got;
///     pub trait World { query A(A) -> u32 = a; query B(B) -> u32 = b; }
/// }
/// plan! {
///     pub fn p(n: u32) -> u32 in Req, Got {
///         let a: Handle<A> = spawn!(A(n));
///         let b: Handle<B> = spawn!(B(n));
///         let spare: Handle<B> = b.clone();
///         let _ = first!(a, b);
///         let late = wait!(spare);
///         late
///     }
/// }
/// fn main() {}
/// ```
pub trait Racer<Req, Got> {
    /// What the side gives when it wins.
    type Won;
    /// The slots of this side's requests.
    fn slots(&self, out: &mut Vec<Slot>);
    /// This side won with the answer in `slot`: take it.
    fn win(&mut self, slot: Slot, cx: &mut Cx<Req, Got>) -> Self::Won;
    /// A side given to `first!` by value, after the race: no one can wait for what is left.
    fn forsake(self, cx: &mut Cx<Req, Got>)
    where
        Self: Sized,
        Req: Clone,
    {
        let mut s = Vec::new();
        self.slots(&mut s);
        s.into_iter().for_each(|s| cx.forsake(s));
    }
}
/// Of the requests of `a` and `b`, the slot whose answer arrived first. `first!` calls it.
#[doc(hidden)]
pub fn __first_of<Req: Clone, Got, A: Racer<Req, Got>, B: Racer<Req, Got>>(
    a: &A,
    b: &B,
    cx: &Cx<Req, Got>,
) -> Option<Slot> {
    let mut s = Vec::new();
    a.slots(&mut s);
    b.slots(&mut s);
    cx.first_of(&s)
}
/// Whether `won` is the slot of a request of `a`. `first!` calls it.
#[doc(hidden)]
pub fn __won_by<Req, Got, A: Racer<Req, Got>>(a: &A, won: Slot) -> bool {
    let mut s = Vec::new();
    a.slots(&mut s);
    s.contains(&won)
}
impl<R: Asked<Got>, Req: Clone, Got> Racer<Req, Got> for Handle<R> {
    type Won = R::Answer;
    fn slots(&self, out: &mut Vec<Slot>) {
        out.push(self.0)
    }
    fn win(&mut self, slot: Slot, cx: &mut Cx<Req, Got>) -> R::Answer {
        cx.take::<R>(slot)
    }
}
/// A side lent with `&mut`: it races, and is kept.
impl<T: Racer<Req, Got>, Req, Got> Racer<Req, Got> for &mut T {
    type Won = T::Won;
    fn slots(&self, out: &mut Vec<Slot>) {
        (**self).slots(out)
    }
    fn win(&mut self, slot: Slot, cx: &mut Cx<Req, Got>) -> T::Won {
        (**self).win(slot, cx)
    }
    fn forsake(self, _: &mut Cx<Req, Got>)
    where
        Self: Sized,
        Req: Clone,
    {
    }
}
impl<R: Asked<Got>, Req: Clone, Got> Racer<Req, Got> for Vec<Handle<R>> {
    type Won = R::Answer;
    fn slots(&self, out: &mut Vec<Slot>) {
        out.extend(self.iter().map(Handle::slot))
    }
    fn win(&mut self, slot: Slot, cx: &mut Cx<Req, Got>) -> R::Answer {
        self.retain(|h| h.0 != slot);
        cx.take::<R>(slot)
    }
}
/// A crate list of handles races as the std `Vec` does. The winner leaves the list.
impl<R: Asked<Got>, Req: Clone, Got, G> Racer<Req, Got> for List<Handle<R>, G> {
    type Won = R::Answer;
    fn slots(&self, out: &mut Vec<Slot>) {
        out.extend(self.items().iter().map(Handle::slot))
    }
    fn win(&mut self, slot: Slot, cx: &mut Cx<Req, Got>) -> R::Answer {
        let mut rest = core::mem::replace(self, List::new()).into_items();
        rest.retain(|h| h.0 != slot);
        // The rest keep their order, and each comes once: `G` still holds (argued).
        *self = List::filled_by(rest);
        cx.take::<R>(slot)
    }
}
/// What `first!(a, b)` gives: the answer of whichever side came first. A sum, matched whole.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Either<L, R> {
    /// The first side came first.
    Left(L),
    /// The second side came first.
    Right(R),
}

/// One place a plan can wait, and where it can go from there: the plan's graph, known
/// before it runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepInfo {
    /// The block the plan waits in.
    pub id: u32,
    /// What it waits for, in the words of its source.
    pub label: &'static str,
    /// The places it can wait next.
    pub next: &'static [u32],
    /// Whether the plan can finish from here.
    pub may_finish: bool,
}
/// A plan's graph in Graphviz form.
pub fn dot(name: &str, steps: &[StepInfo]) -> String {
    let mut s = format!("digraph {name} {{\n");
    // allow(loop): a printer
    for st in steps {
        s.push_str(&format!(
            "  s{} [label=\"{}\"];\n",
            st.id,
            st.label.replace('"', "'")
        ));
        st.next
            .iter()
            .for_each(|n| s.push_str(&format!("  s{} -> s{n};\n", st.id)));
        if st.may_finish {
            s.push_str(&format!("  s{} -> done;\n", st.id));
        }
    }
    s.push_str("}\n");
    s
}

/// A plan instance's ledger: what it asked, what it awaits, what the loop filed for it, and
/// what it released. This is app state, and not the world's. It is plain data, and a copy of
/// it resumes with a copy of the plan's own state. The table of requests the world is
/// running belongs to the loop and the runner, and a plan never reads it.
#[derive(Clone, Debug)]
pub struct Cx<Req, Got> {
    next: u32,
    out: Vec<(Slot, Req, Kind)>,
    held: VecDeque<(Slot, Req, Kind)>, // asked, not yet started: behind a command, or a command
    /// Started and not answered: what the plan awaits. The loop keeps its own table of the
    /// requests the world is running, in `Flights`.
    awaiting: BTreeMap<Slot, Kind>,
    /// The resource each request touches.
    res: BTreeMap<Slot, Res>,
    /// The command running on each resource.
    commands: BTreeMap<Res, Slot>,
    pending: BTreeMap<Slot, Req>,
    filed: BTreeMap<Slot, (u64, Got)>,
    spent: std::collections::BTreeSet<Slot>,
    /// Released, and still running: the ledger keeps no answer for it.
    unwanted: std::collections::BTreeSet<Slot>,
    /// Released while in flight, and a query: for the loop to cancel.
    cancel: Vec<Slot>,
    arrivals: u64,
}
impl<Req, Got> Default for Cx<Req, Got> {
    fn default() -> Self {
        Cx {
            next: 0,
            out: Vec::new(),
            held: VecDeque::new(),
            awaiting: Default::default(),
            res: BTreeMap::new(),
            commands: BTreeMap::new(),
            pending: BTreeMap::new(),
            filed: BTreeMap::new(),
            spent: Default::default(),
            unwanted: Default::default(),
            cancel: Vec::new(),
            arrivals: 0,
        }
    }
}
impl<Req: Clone, Got> Cx<Req, Got> {
    /// Start a request. The loop files its answer under the handle's slot.
    pub fn spawn<R: Into<Req> + Asked<Got>>(&mut self, r: R) -> Handle<R> {
        let slot = Slot(self.next);
        self.next += 1;
        let req = r.into();
        self.pending.insert(slot, req.clone());
        self.res.insert(slot, R::RES);
        self.held.push_back((slot, req, R::KIND));
        self.release();
        Handle(slot, PhantomData)
    }
    /// Start what may start, resource by resource, in program order within each resource.
    /// A `query` or a `commute` request starts up to the resource's next command. A command
    /// starts once nothing asked before it on its resource is still running or waiting.
    /// Nothing on a resource starts while a command runs on that resource. Other resources
    /// go on.
    fn release(&mut self) {
        let res_of = |s: &Slot, m: &BTreeMap<Slot, Res>| m.get(s).copied().unwrap_or(Res::WORLD);
        // Resources with something earlier still held; with a command earlier still held or
        // just started; with something started in this pass.
        let (mut waiting, mut waiting_command, mut started) = (
            std::collections::BTreeSet::new(),
            std::collections::BTreeSet::new(),
            std::collections::BTreeSet::new(),
        );
        let mut start = Vec::new();
        self.held
            .iter()
            .enumerate()
            .for_each(|(i, (slot, _, kind))| {
                let r = res_of(slot, &self.res);
                let busy = self.commands.contains_key(&r);
                let go = match kind {
                    Kind::Command => {
                        !busy
                            && !waiting.contains(&r)
                            && !started.contains(&r)
                            && !self.awaiting.keys().any(|f| res_of(f, &self.res) == r)
                    }
                    _ => !busy && !waiting_command.contains(&r),
                };
                if go && *kind == Kind::Command {
                    // Once started, it is running: nothing after it on `r` starts in this pass.
                    waiting_command.insert(r);
                }
                if go {
                    started.insert(r);
                    start.push(i);
                } else {
                    waiting.insert(r);
                    if *kind == Kind::Command {
                        waiting_command.insert(r);
                    }
                }
            });
        start
            .into_iter()
            .rev()
            .filter_map(|i| self.held.remove(i))
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .for_each(|(slot, req, kind)| {
                self.awaiting.insert(slot, kind);
                if kind == Kind::Command {
                    self.commands.insert(res_of(&slot, &self.res), slot);
                }
                self.out.push((slot, req, kind));
            });
    }
    /// File an answer. A second answer for a slot, or one for a slot never asked, is dropped.
    pub fn file(&mut self, slot: Slot, got: Got) {
        if self.awaiting.remove(&slot).is_some() {
            self.pending.remove(&slot);
            self.commands.retain(|_, s| *s != slot);
            self.arrivals += 1;
            if !self.unwanted.remove(&slot) {
                self.filed.insert(slot, (self.arrivals, got));
            }
            self.release();
        }
    }
    /// Release a request: no one takes its answer any more. The loop drops a query, either
    /// by never sending it or by cancelling it, so that query no longer holds back a
    /// command. A request that changes the world still runs, and it still holds back the
    /// next command. Program order is about the world, and not about who reads the answer.
    pub fn forsake(&mut self, slot: Slot) {
        if !self.spent.insert(slot) {
            return;
        }
        self.filed.remove(&slot);
        let kind = self
            .held
            .iter()
            .chain(&self.out)
            .find(|(s, _, _)| *s == slot)
            .map(|(_, _, k)| *k)
            .or_else(|| self.awaiting.get(&slot).copied());
        match kind {
            Some(Kind::Query) => {
                let sent = !self.out.iter().any(|(s, _, _)| *s == slot);
                self.held.retain(|(s, _, _)| *s != slot);
                self.out.retain(|(s, _, _)| *s != slot);
                self.pending.remove(&slot);
                if self.awaiting.remove(&slot).is_some() && sent {
                    self.cancel.push(slot);
                }
                self.release();
            }
            Some(_) => {
                self.unwanted.insert(slot);
            }
            None => {}
        }
    }
    /// Queries let go while in flight, since the last call: the loop cancels them. Each comes
    /// once. The order is not part of the contract ([`OnceEach`]), because the answer that
    /// wins a `first!` decides which query the plan lets go.
    pub fn cancelled(&mut self) -> List<Slot, OnceEach> {
        // Each slot is let go once (`spent`), and the list ends: `OnceEach` (argued).
        List::filled_by(core::mem::take(&mut self.cancel))
    }
    /// Whether an answer is filed under `slot`.
    pub fn filed(&self, slot: Slot) -> bool {
        self.filed.contains_key(&slot)
    }
    /// When the answer filed under `slot` arrived, counted in this instance's arrivals.
    pub fn arrival(&self, slot: Slot) -> Option<u64> {
        self.filed.get(&slot).map(|(n, _)| *n)
    }
    /// The answer filed under `slot`, as the answer to `R`.
    pub fn take<R: Asked<Got>>(&mut self, slot: Slot) -> R::Answer {
        let (_, got) = self
            .filed
            .remove(&slot)
            .expect("a wait resumed before its answer was filed");
        self.spent.insert(slot);
        R::from_got(got)
    }
    /// Of `slots`, the one whose answer arrived first and has not been taken.
    pub fn first_of(&self, slots: &[Slot]) -> Option<Slot> {
        slots
            .iter()
            .filter_map(|s| self.filed.get(s).map(|(n, _)| (*n, *s)))
            .min()
            .map(|(_, s)| s)
    }
    /// The requests started since the last call, with their kinds. Each comes once. Within
    /// one resource ([`Res`]), they come in the order the plan asked (argued). Across
    /// resources, the order depends on when the answers arrive: a command holds back only
    /// its own resource. So the list claims no order ([`OnceEach`]).
    pub fn requests(&mut self) -> List<(Slot, Req, Kind), OnceEach> {
        // Each request starts once, and the list ends: `OnceEach` (argued).
        List::filled_by(core::mem::take(&mut self.out))
    }
    /// The instance has finished, and no one can take its answers. The ledger releases every
    /// open request ([`Cx::forsake`]).
    pub fn abandon(&mut self) {
        let open: Vec<Slot> = (0..self.next)
            .map(Slot)
            .filter(|s| !self.spent.contains(s))
            .collect();
        open.into_iter().for_each(|s| self.forsake(s));
    }
    /// Asked and not yet started.
    pub fn held(&self) -> usize {
        self.held.len()
    }
    /// What this instance asked and has not been answered: what it owes if it stalls. The
    /// requests come in the order asked, each once.
    pub fn waiting_on(&self) -> List<Req> {
        // A map read in slot order, and slots rise in the order asked: the list contract
        // (argued).
        List::filled_by(self.pending.values().cloned().collect())
    }
}

/// A plan's state, as generated by [`plan!`]: it runs until it finishes or waits.
pub trait Plan: Sized {
    /// The protocol's request enum.
    type Req: Clone;
    /// The protocol's answer enum.
    type Got;
    /// What the plan answers.
    type Out;
    /// What the plan needs of the order of arrivals: nothing ([`Any`]). A plan that races
    /// accepts every order too; what it needs instead is a log ([`Races`]).
    type Contract: Clauses;
    /// [`Races`] if the plan, or a plan it calls, uses `first!`; else [`Blind`].
    type Races;
    /// Run until the plan finishes (`Some`) or waits (`None`).
    fn run(&mut self, cx: &mut Cx<Self::Req, Self::Got>) -> Option<Self::Out>;
    /// Where the plan is, in the words of its source: `charge = ask!(Charge), line 12`.
    fn at(&self) -> String;
    /// Every place the plan can wait, and what can follow each.
    fn steps() -> &'static [StepInfo];
}
#[doc(hidden)]
pub type __PlanContract = Any;
#[doc(hidden)]
pub trait __RaceOr<B> {
    type Out;
}
impl __RaceOr<Blind> for Blind {
    type Out = Blind;
}
impl __RaceOr<Races> for Blind {
    type Out = Races;
}
impl<B> __RaceOr<B> for Races {
    type Out = Races;
}
#[doc(hidden)]
pub type __Either<A, B> = <A as __RaceOr<B>>::Out;
#[doc(hidden)]
pub type __Meet<A, B> = crate::execution::lattice::NeedMeet<A, B>;
#[doc(hidden)]
pub fn __never<T>() -> T {
    unreachable!("the shadow of a plan is only type-checked")
}
/// The type of a name that a plan binds without a written type. `plan!` keeps no such name
/// across a wait, so the name goes out of use at the wait. The type must be `Copy`, so that
/// no drop runs before the end of the name's scope.
#[doc(hidden)]
#[diagnostic::on_unimplemented(
    message = "`{Self}` is bound without a written type, and a wait comes before the end of its scope",
    label = "this value is dropped at the wait, before the end of its scope",
    note = "give it a written type, `let x: T = ..`, so that the plan keeps it until its scope ends"
)]
pub trait __LetGo {}
impl<T: Copy> __LetGo for T {}
#[doc(hidden)]
pub fn __type_of<T>(_: &T) -> core::marker::PhantomData<fn() -> T> {
    core::marker::PhantomData
}
#[doc(hidden)]
pub fn __let_go<T: __LetGo>(_: core::marker::PhantomData<fn() -> T>) {}
/// What a plan's `direct` form calls at each wait.
#[doc(hidden)]
pub mod __direct {
    use super::{Cx, Either, Racer, Slot, Waitable};
    use std::vec::Vec;
    pub type Pump<'p, Req, Got> = &'p mut dyn FnMut(&mut Cx<Req, Got>) -> bool;
    pub fn wait<W: Waitable<Req, Got>, Req: Clone, Got>(
        mut w: W,
        cx: &mut Cx<Req, Got>,
        pump: Pump<'_, Req, Got>,
    ) -> W::Out {
        // allow(loop): a blocking wait, the direct style this form exists to be.
        while !w.ready(cx) {
            assert!(pump(cx), "a wait whose answer never comes");
        }
        w.take(cx)
    }
    pub fn first<A: Racer<Req, Got>, B: Racer<Req, Got>, Req: Clone, Got>(
        mut a: A,
        mut b: B,
        cx: &mut Cx<Req, Got>,
        pump: Pump<'_, Req, Got>,
    ) -> Either<A::Won, B::Won> {
        let slots = |a: &A, b: &B| {
            let mut s: Vec<Slot> = Vec::new();
            a.slots(&mut s);
            b.slots(&mut s);
            s
        };
        // allow(loop): as `wait`.
        let won = loop {
            match cx.first_of(&slots(&a, &b)) {
                Some(w) => break w,
                None => assert!(pump(cx), "a race no answer comes to"),
            }
        };
        let mut sa = Vec::new();
        a.slots(&mut sa);
        let w = if sa.contains(&won) {
            Either::Left(a.win(won, cx))
        } else {
            Either::Right(b.win(won, cx))
        };
        a.forsake(cx);
        b.forsake(cx);
        w
    }
}

/// Run a plan in direct style, through its generated `direct`, against a runner. Each wait
/// drives the runner until its answer is filed. Returns the answer, and every request that
/// started, as a crate list. Each request comes once. The list is in the order that this run
/// started them. That order can change with the runner, so the list claims no order
/// ([`OnceEach`]). To compare two runs on one runner, compare `into_std` of each.
///
/// This function numbers, starts, cancels and drains as [`Effects`] over [`Plans`] does. So
/// on one deterministic runner a plan's state machine and its direct form must agree. They
/// must agree on the answer, and on every request the world sees. A test checks that
/// agreement for each plan. That test is the evidence that the macro is correct.
///
/// The Agda proves a smaller claim ([`Defun.agda`][defun]: `Defun.code-simulates` and
/// `Defun.code-runs`). It proves that the compilation of a model language is sound. That
/// language has `ret`, `ask` and `branch` only. The lowering of `spawn!`, `wait!`,
/// `first!`, `each!` and `call!` is argued and tested, not proved.
///
/// [defun]: https://github.com/Lambda-Logan/machines/blob/main/src/nonblocking/experimental/agda/Defun.agda
pub fn direct<B, Req: Clone, Got, Out>(
    mut bin: B,
    body: impl FnOnce(&mut Cx<Req, Got>, __direct::Pump<'_, Req, Got>) -> Out,
) -> (Out, List<Req, OnceEach>)
where
    B: SinBin<(Seq, Req), (Seq, Got)>,
{
    let mut cx = Cx::default();
    let (mut asked, mut next, mut flying) = (Vec::new(), 0, BTreeMap::<Seq, (Slot, Req)>::new());
    let mut pump = |cx: &mut Cx<Req, Got>| -> bool {
        let gone = cx.cancelled().into_items();
        let ids: Vec<Seq> = flying
            .iter()
            .filter(|(_, (s, _))| gone.contains(s))
            .map(|(id, _)| *id)
            .collect();
        ids.into_iter().for_each(|id| {
            if let Some((_, req)) = flying.remove(&id) {
                bin.cancel(&(id, req));
            }
        });
        cx.requests()
            .into_items()
            .into_iter()
            .for_each(|(slot, req, _)| {
                asked.push(req.clone());
                flying.insert(next, (slot, req.clone()));
                bin.start((next, req));
                next += 1;
            });
        if flying.is_empty() {
            return false;
        }
        let Some((id, got)) = bin.next() else {
            return false;
        };
        if let Some((slot, _)) = flying.remove(&id) {
            cx.file(slot, got);
        }
        true
    };
    let out = body(&mut cx, &mut pump);
    cx.abandon();
    // allow(loop): the drain after the plan finishes, as the loop's.
    while pump(&mut cx) {}
    // Each request once, and the list ends: `OnceEach` (argued).
    (out, List::filled_by(asked))
}

/// One plan instance as the loop runs it (over [`Plans`], recorded): its answer, if it
/// finished, and every request that started, each once. The list is in the order that this
/// run started them, and claims no order ([`OnceEach`]), as for [`direct`]. It is the other
/// half of [`direct`].
pub fn traced<P, B>(plan: P, bin: B) -> (Option<P::Out>, List<P::Req, OnceEach>)
where
    P: Plan<Contract = Any>,
    P::Got: Clone,
    B: SinBin<(Seq, P::Req), (Seq, P::Got)>,
{
    let mut log = Log::new();
    let (plans, asks) = Plans::start([((), plan)]);
    let recorded = Effects::recorded(
        bin,
        asks,
        &mut log,
        "the log is new, only this loop writes it, and traced reads only its requests and never replays it",
    );
    let ended = match recorded.pump_into(plans) {
        Continue(sink) => sink.end(),
        Break(footnote) => footnote,
    };
    let asked = log
        .into_items()
        .into_iter()
        .filter_map(|e| {
            if let Event::Asked(_, r) = e {
                Some(r)
            } else {
                None
            }
        })
        .collect();
    // The loop asks each request once, and the list ends: `OnceEach` (argued).
    let first = ended.into_std().into_values().next();
    (first.and_then(Result::ok), List::filled_by(asked))
}

/// The world the compiler checks a plan's second copy in. It holds the same names, and a
/// [`Handle`] that is neither `Copy` nor `Clone`. So the compiler's move check on the plan
/// as written is the analysis that says when a handle is dead. After `first!` takes a handle
/// by value, no code can wait for it.
#[doc(hidden)]
pub mod __shadow {
    use super::{Asked, Either};
    use core::marker::PhantomData;
    use std::vec::Vec;
    pub struct Handle<R>(PhantomData<fn() -> R>);
    impl<R> Handle<R> {
        pub fn slot(&self) -> super::Slot {
            super::__never()
        }
    }
    impl<R> core::fmt::Debug for Handle<R> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str("Handle")
        }
    }
    pub struct Cx<Req, Got>(PhantomData<fn() -> (Req, Got)>);
    impl<Req, Got> Cx<Req, Got> {
        pub fn spawn<R: Into<Req> + Asked<Got>>(&mut self, _: R) -> Handle<R> {
            Handle(PhantomData)
        }
    }
    pub trait Wait<Got> {
        type Out;
    }
    impl<R: Asked<Got>, Got> Wait<Got> for Handle<R> {
        type Out = R::Answer;
    }
    impl<R: Asked<Got>, Got> Wait<Got> for Vec<Handle<R>> {
        type Out = Vec<R::Answer>;
    }
    impl<R: Asked<Got>, Got, G: crate::execution::Clauses> Wait<Got> for super::List<Handle<R>, G> {
        type Out = super::List<R::Answer, crate::execution::Rekeyed<G>>;
    }
    pub trait Race<Got> {
        type Won;
    }
    impl<R: Asked<Got>, Got> Race<Got> for Handle<R> {
        type Won = R::Answer;
    }
    impl<R: Asked<Got>, Got> Race<Got> for Vec<Handle<R>> {
        type Won = R::Answer;
    }
    impl<R: Asked<Got>, Got, G> Race<Got> for super::List<Handle<R>, G> {
        type Won = R::Answer;
    }
    impl<T: Race<Got>, Got> Race<Got> for &mut T {
        type Won = T::Won;
    }
    /// `each!(.., fold)`: the fold must read the requests' answers, and answer what the `let`
    /// says.
    type Ghost<T> = PhantomData<fn() -> T>;
    pub struct Folding<Req, Got, O>(Ghost<Req>, Ghost<Got>, Ghost<O>);
    impl<Req, Got, O> Folding<Req, Got, O> {
        pub fn new<R: Asked<Got>, M: super::BlackboxMachine<R::Answer, Footnote = O>>(
            _: super::List<Handle<R>>,
            _: M,
        ) -> Self {
            Folding(PhantomData, PhantomData, PhantomData)
        }
    }
    impl<Req, Got, O> Wait<Got> for Folding<Req, Got, O> {
        type Out = O;
    }
    pub fn wait<W: Wait<Got>, Req, Got>(_: W, _: &Cx<Req, Got>) -> W::Out {
        super::__never()
    }
    /// A side by value is consumed; `&mut side` is kept, to race again.
    pub fn first<A: Race<Got>, B: Race<Got>, Req, Got>(
        _: A,
        _: B,
        _: &Cx<Req, Got>,
    ) -> Either<A::Won, B::Won> {
        super::__never()
    }
}

/// A plan that has not finished: its state, and the requests it is still waiting on.
#[derive(Clone, Debug)]
pub struct Stalled<P, Req> {
    /// Where it stopped, in the words of its source.
    pub at: String,
    /// Its state, as it stopped: data, which can be printed or resumed.
    pub state: P,
    /// The requests it asked and was not answered, in the order asked: what it is owed.
    pub waiting_on: List<Req>,
}

type Instance<P> = (P, Cx<<P as Plan>::Req, <P as Plan>::Got>);
/// Many instances of a plan, keyed, as one machine for the loop. When an instance finishes,
/// the loop orphans what it asked and no one can take. The loop drops its queries: it never
/// sends one it has not sent, and it cancels one in flight at the runner. Its `commute` and
/// command requests still run, in program order, and so do those still held behind a
/// command. The loop gives no one their answers.
///
/// A plan that has not finished releases what it can no longer wait for. The losers of a
/// `first!` that took them by value are such requests ([`Racer`]).
///
/// A plan that races with `first!` needs the order the answers came in, and only a recorded
/// run gives that order:
///
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::push_based::Faucet;
/// use ::machines::mtd::nonblocking::experimental::*;
/// #[derive(Clone, Debug, PartialEq)] pub struct A(pub u32);
/// #[derive(Clone, Debug, PartialEq)] pub struct B(pub u32);
/// protocol! {
///     #[derive(Clone, Debug)] pub enum Req;
///     #[derive(Clone, Debug)] pub enum Got;
///     pub trait World { query A(A) -> u32 = a; query B(B) -> u32 = b; }
/// }
/// struct Echo;
/// impl World for Echo { fn a(&self, A(n): A) -> u32 { n } fn b(&self, B(n): B) -> u32 { n } }
/// plan! {
///     pub fn first(n: u32) -> bool in Req, Got {
///         let a: Handle<A> = spawn!(A(n));
///         let b: Handle<B> = spawn!(B(n));
///         match first!(a, b) { Either::Left(_) => true, Either::Right(_) => false }
///     }
/// }
/// fn main() {
///     let (plans, asks) = Plans::start([(0, first::start(1))]);
///     let _ = Effects::new(inline(Echo, Pick::Fifo), asks).pump_into(plans); // run it `Recorded`
/// }
/// ```
///
/// A plan's module reads the items around it with `use super::*`. So `plan!` goes at module
/// level, and not inside a function.
pub struct Plans<K, P: Plan> {
    live: BTreeMap<K, Instance<P>>,
    /// Finished instances with requests still held behind a command.
    draining: BTreeMap<K, Cx<P::Req, P::Got>>,
    done: BTreeMap<K, P::Out>,
    owner: BTreeMap<Seq, (K, Slot)>,
    next: Seq,
}
impl<K: StableOrd + Clone, P: Plan> Plans<K, P> {
    /// Start every instance; what they ask first.
    ///
    /// `instances` must give each instance once, to an end, in any order ([`Batch`]). The
    /// final value is a crate `BTreeMap`, so a key must be [`StableOrd`].
    ///
    /// # Panics
    ///
    /// If two instances have the same key. The key routes each answer to its instance, so
    /// two instances under one key take each other's answers.
    ///
    /// ```should_panic
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::nonblocking::experimental::*;
    /// #[derive(Clone, Debug, PartialEq)] pub struct Probe(pub u32);
    /// protocol! {
    ///     #[derive(Clone, Debug)] pub enum Req;
    ///     #[derive(Clone, Debug)] pub enum Got;
    ///     pub trait World { query Probe(Probe) -> u32 = probe; }
    /// }
    /// plan! {
    ///     pub fn check(n: u32) -> u32 in Req, Got { ask!(Probe(n)) }
    /// }
    /// fn main() {
    ///     let _ = Plans::start([(0, check::start(1)), (0, check::start(2))]);
    /// }
    /// ```
    pub fn start<I>(instances: I) -> (Self, Asks<P::Req, P::Races>)
    where
        I: crate::iter::IntoIterator<Item = (K, P)>,
        I::Contract: Satisfies<Batch<AnyOrder>>,
    {
        let mut it = Plans {
            live: BTreeMap::new(),
            draining: BTreeMap::new(),
            done: BTreeMap::new(),
            owner: BTreeMap::new(),
            next: 0,
        };
        let mut asks = Asks::new(Vec::new(), Vec::new());
        read_all(instances, |(k, p)| {
            let fresh = !it.live.contains_key(&k) && !it.done.contains_key(&k);
            assert!(
                fresh,
                "two plan instances have the same key, so their answers mix"
            );
            it.live.insert(k.clone(), (p, Cx::default()));
            it.advance(k, &mut asks);
        });
        (it, asks)
    }
    fn advance(&mut self, k: K, asks: &mut Asks<P::Req, P::Races>) {
        let Some((plan, cx)) = self.live.get_mut(&k) else {
            return;
        };
        let out = plan.run(cx);
        let Some(out) = out else {
            Self::emit(&mut self.owner, &mut self.next, &k, cx, asks);
            return;
        };
        let Some((_, mut cx)) = self.live.remove(&k) else {
            return;
        };
        cx.abandon();
        Self::emit(&mut self.owner, &mut self.next, &k, &mut cx, asks);
        if cx.held() > 0 {
            self.draining.insert(k.clone(), cx);
        }
        self.done.insert(k, out);
    }
    /// What an instance started since the last step, and the queries it let go in flight.
    fn emit(
        owner: &mut BTreeMap<Seq, (K, Slot)>,
        next: &mut Seq,
        k: &K,
        cx: &mut Cx<P::Req, P::Got>,
        asks: &mut Asks<P::Req, P::Races>,
    ) {
        let gone = cx.cancelled().into_items();
        let seqs: Vec<Seq> = owner
            .iter()
            .filter(|(_, (o, s))| o == k && gone.contains(s))
            .map(|(q, _)| *q)
            .collect();
        seqs.iter().for_each(|q| {
            owner.remove(q);
        });
        asks.orphans.extend(seqs);
        cx.requests()
            .into_items()
            .into_iter()
            .for_each(|(slot, req, kind)| {
                owner.insert(*next, (k.clone(), slot));
                asks.start.push((*next, req, kind));
                *next += 1;
            });
    }
}
impl<K: StableOrd + Clone, P: Plan> BlackboxMachine<(Seq, P::Got)> for Plans<K, P> {
    type Yields = Asks<P::Req, P::Races>;
    type Footnote = Map<K, Result<P::Out, Stalled<P, P::Req>>>;
    type Contract = P::Contract;
    fn step(&mut self, (seq, got): (Seq, P::Got)) -> ControlFlow<(), Self::Yields> {
        let mut asks = Asks::new(Vec::new(), Vec::new());
        let Some((k, slot)) = self.owner.remove(&seq) else {
            return Continue(asks);
        };
        if let Some(cx) = self.draining.get_mut(&k) {
            cx.file(slot, got);
            Self::emit(&mut self.owner, &mut self.next, &k, cx, &mut asks);
            if cx.held() == 0 {
                self.draining.remove(&k);
            }
        } else if let Some((_, cx)) = self.live.get_mut(&k) {
            cx.file(slot, got);
            self.advance(k, &mut asks);
        }
        // Every instance has finished and started all it asked for: stop. The loop cancels the
        // queries still in flight and waits for the rest. Not in a step that starts something:
        // a stop carries no requests.
        if self.live.is_empty() && self.draining.is_empty() && asks.start.is_empty() {
            Break(())
        } else {
            Continue(asks)
        }
    }
    fn end(self) -> Self::Footnote {
        let stalled = self.live.into_iter().map(|(k, (state, cx))| {
            (
                k,
                Err(Stalled {
                    at: state.at(),
                    waiting_on: cx.waiting_on(),
                    state,
                }),
            )
        });
        let all: BTreeMap<_, _> = self
            .done
            .into_iter()
            .map(|(k, o)| (k, Ok(o)))
            .chain(stalled)
            .collect();
        Map::from(all)
    }
    fn end_boxed(self: Box<Self>) -> Self::Footnote {
        (*self).end()
    }
}
