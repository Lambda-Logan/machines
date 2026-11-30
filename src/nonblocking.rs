//! # `nonblocking` — two-part I/O handlers
//!
//! A [`Handler`] answers a request in two parts, as a machine steps. Its behaviour is
//! `&self`, and its state is a separate value. [`Handler::send`] begins the I/O, and it may
//! borrow the handler. [`Handler::receive`] turns what the I/O gave into the response, with
//! the state in hand. The state is [`Wysiwyg`], so nothing outside it, such as a cell it
//! shares, changes it between the two parts. State kept behind `&self` is outside these
//! laws.
//!
//! ## The limit of this module
//! This module holds one trait, [`Handler`], and nothing that runs it. It has no runner, no
//! scheduler and no way to hold two requests in flight. Write the loop that calls `send`
//! and `receive` yourself. The `experimental` module has a loop of its own.
//!
//! Plans are a computation as data that asks the handler questions. The plan types sit in
//! this file as comments, so no plan type compiles and none is public. They are not yet
//! used, and the design is not fully explored. The comment block beside `Handler` states
//! what a reader must restore to bring them back.
//!
//! Behind the `experimental` feature, `experimental` is a different design, built and
//! tested: a protocol per app, worlds that answer it, bins where they run, one loop, and
//! `plan!`, with many requests in flight. Its design notes, proofs and prior work are in
//! `src/nonblocking/experimental/docs/`.
//!
//! ## Laws
//! Why two parts, and not one (`agda/Events.agda`): a single-part handler takes a read when
//! the I/O begins and writes it back when the I/O ends. Two requests that overlap then lose
//! an update (`Events.StaleCounter.lost-update`).

use crate::base::Wysiwyg;
use core::future::Future;

#[cfg(feature = "experimental")]
#[cfg_attr(docsrs, doc(cfg(feature = "experimental")))]
pub mod experimental;

/// Answers requests with I/O, in two parts. `&self` is behaviour only, and the state lives
/// in `State`.
pub trait Handler<Req> {
    /// What the handler changes. Nothing else sees it.
    type State: Wysiwyg;
    /// The I/O. It may borrow the handler, and not the state.
    type Fut<'a>: Future
    where
        Self: 'a;
    /// The response.
    type Resp;
    /// Begins the I/O for `req`.
    fn send<'a>(&'a self, env: &mut Self::State, req: Req) -> Self::Fut<'a>;
    /// Turns what the I/O gave into the response.
    fn receive(
        &self,
        env: &mut Self::State,
        received: <Self::Fut<'_> as Future>::Output,
    ) -> Self::Resp;
}

// Plans: commented out, not yet used or fully explored. To restore them, uncomment the code
// in this block, put `use core::marker::PhantomData as P;` back, and move the following
// paragraphs into the module documentation.
//
// The module documentation that went with them:
//   A `Plan` is a computation as data: it asks questions, and the caller resumes it with
//   each answer. `Product` is two plans as one, run in turn: all of the left, then all of
//   the right. `run_in_turn` runs any plan with one request in flight.
//
//   Deferred: a product that runs both sides, with a request in flight on each. That is a
//   second schedule, `Together`, beside the in-turn one, and an
//   `unsafe fn apart(a, b, why)` is the only way to build it. Its caller claims that every
//   request of one side is independent of every request of the other: for two such
//   requests, each part's answer and its effect on the state are the same in either order
//   (`Outstanding.PerRequest.per-request`). Under that claim, a run of the two together
//   equals a run of the two in turn (`Concurrent.Independent.apart⇒in-turn`,
//   `Events.Overlap.events≡in-turn`). Order independence, safety under overlap and safety
//   under replay are three separate claims, and `apart` makes the second. It waits for a
//   runner with two requests in flight, which nobody has built.

// /// What a plan does next.
// #[derive(Clone, Copy, PartialEq, Eq, Debug)]
// pub enum Pulse<Q, A> {
//     /// Ask a question.
//     Ask(Q),
//     /// The result.
//     Done(A),
// }
//
// /// A computation as data, resumed with the answer to its last question (`None` the first
// /// time).
// pub trait Plan<Q, R> {
//     /// The result.
//     type Out;
//     /// Go on until the next question or the result.
//     fn resume(&mut self, answer: Option<R>) -> Pulse<Q, Self::Out>;
// }
//
// /// Ask one question; the result is its answer.
// pub struct Ask<Q>(Option<Q>);
// /// Ask `q` once.
// pub fn ask<Q>(q: Q) -> Ask<Q> {
//     Ask(Some(q))
// }
// impl<Q, R> Plan<Q, R> for Ask<Q> {
//     type Out = R;
//     fn resume(&mut self, answer: Option<R>) -> Pulse<Q, R> {
//         match (self.0.take(), answer) {
//             (_, Some(r)) => Pulse::Done(r),
//             (Some(q), None) => Pulse::Ask(q),
//             (None, None) => panic!("an `Ask` was resumed without an answer"),
//         }
//     }
// }
//
// /// Two plans as one, run in turn; the result is both results.
// pub struct Product<A: Plan<Q, R>, B, Q, R> {
//     a: A,
//     b: B,
//     left: Option<A::Out>,
//     _questions: P<fn(Q, R)>,
// }
// /// Two plans as one, run in turn.
// pub fn product<Q, R, A: Plan<Q, R>, B: Plan<Q, R>>(a: A, b: B) -> Product<A, B, Q, R> {
//     Product {
//         a,
//         b,
//         left: None,
//         _questions: P,
//     }
// }
// impl<Q, R, A: Plan<Q, R>, B: Plan<Q, R>> Plan<Q, R> for Product<A, B, Q, R> {
//     type Out = (A::Out, B::Out);
//     fn resume(&mut self, mut answer: Option<R>) -> Pulse<Q, Self::Out> {
//         if self.left.is_none() {
//             match self.a.resume(answer.take()) {
//                 Pulse::Ask(q) => return Pulse::Ask(q),
//                 Pulse::Done(x) => self.left = Some(x),
//             }
//         }
//         match self.b.resume(answer) {
//             Pulse::Ask(q) => Pulse::Ask(q),
//             Pulse::Done(y) => Pulse::Done((self.left.take().expect("the left side is done"), y)),
//         }
//     }
// }
//
// /// Run a plan against a handler, one request in flight.
// pub async fn run_in_turn<Q, H: Handler<Q>, Pl: Plan<Q, H::Resp>>(
//     mut plan: Pl,
//     handler: &H,
//     env: &mut H::State,
// ) -> Pl::Out {
//     let mut answer = None;
//     // allow(loop): each turn awaits the handler, which no iterator's step can.
//     loop {
//         match plan.resume(answer.take()) {
//             Pulse::Done(x) => return x,
//             Pulse::Ask(q) => {
//                 let received = handler.send(env, q).await;
//                 answer = Some(handler.receive(env, received));
//             }
//         }
//     }
// }

// // The tests are application code: the lints the library is exempt from apply to them.
// #[cfg(test)]
// #[warn(clippy::disallowed_methods, clippy::disallowed_types)]
// mod tests {
//     use super::*;
//     use core::future::{ready, Ready};
//     use core::pin::pin;
//     use core::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};
//
//     fn block_on<F: Future>(f: F) -> F::Output {
//         fn raw() -> RawWaker {
//             RawWaker::new(core::ptr::null(), &VTABLE)
//         }
//         static VTABLE: RawWakerVTable = RawWakerVTable::new(|_| raw(), |_| {}, |_| {}, |_| {});
//         let waker = unsafe { Waker::from_raw(raw()) };
//         let mut f = pin!(f);
//         match f.as_mut().poll(&mut Context::from_waker(&waker)) {
//             Poll::Ready(x) => x,
//             Poll::Pending => panic!("the test handlers never wait"),
//         }
//     }
//
//     /// Hands out tickets: the answer to `n` is `n` plus the tickets given so far.
//     struct Tickets;
//     impl Handler<u32> for Tickets {
//         type State = u32;
//         type Fut<'a> = Ready<u32>;
//         type Resp = u32;
//         fn send(&self, _: &mut u32, q: u32) -> Ready<u32> {
//             ready(q)
//         }
//         fn receive(&self, given: &mut u32, q: u32) -> u32 {
//             *given += 1;
//             q + *given
//         }
//     }
//
//     #[test]
//     fn in_turn_runs_the_left_then_the_right() {
//         let mut given = 0;
//         let out = block_on(run_in_turn(product(ask(10), ask(20)), &Tickets, &mut given));
//         assert_eq!((out, given), ((11, 22), 2));
//     }
//
//     /// The I/O's output need not be the response.
//     struct Lengths;
//     impl Handler<&'static str> for Lengths {
//         type State = usize;
//         type Fut<'a> = Ready<&'static str>;
//         type Resp = usize;
//         fn send(&self, _: &mut usize, q: &'static str) -> Ready<&'static str> {
//             ready(q)
//         }
//         fn receive(&self, total: &mut usize, got: &'static str) -> usize {
//             *total += got.len();
//             got.len()
//         }
//     }
//
//     #[test]
//     fn a_response_is_made_from_what_the_io_gave() {
//         let mut total = 0;
//         let out = block_on(run_in_turn(
//             product(ask("ab"), ask("cde")),
//             &Lengths,
//             &mut total,
//         ));
//         assert_eq!((out, total), ((2, 3), 5));
//     }
// }
