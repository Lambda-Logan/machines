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
//! Behind the `experimental` feature, `experimental` is a different design, built and
//! tested. It has many requests in flight, and these parts:
//! * a protocol per app, and worlds that answer it;
//! * bins where the worlds run, and one loop;
//! * `plan!`.
//!
//! Its design notes, proofs and prior work are in the repository, in
//! `src/nonblocking/experimental/docs/` and `src/nonblocking/experimental/agda/`.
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
