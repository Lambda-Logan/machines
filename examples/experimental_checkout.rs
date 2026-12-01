//! A checkout, written three times: as a machine on this crate, as an `async fn` on tokio,
//! and as a `plan!`. `main` runs all three on one mock shop and asserts that the three agree.
//!
//! The flow: hold the stock, charge the card, ship, email. After a failure that follows the
//! hold, the checkout undoes each step that ran, in reverse: it refunds, then it releases.
//! Every step can fail, time out, or succeed slowly, where the effect happens and the answer
//! is a timeout. The order is the idempotency key, which makes a retry safe, and the checkout
//! resolves a charge that timed out by asking for its status.
//!
//! `Checkouts` declares `Per<AnyOrder, ConsistentOrder>`: the steps of one order keep their
//! order, and two orders interleave in any way. A keyed machine may claim it exactly when
//! steps of two keys commute (`Square.Keyed.keyed-sound`, `Square.Keyed.keyed-complete`).
//! This machine's step reads one order's state at a time, so the claim is true.
//!
//! This file is written as an application is: against `machines::mtd`, in place of std. The
//! `#![no_implicit_prelude]` and `use` lines below do that, and `docs/mtd.md` explains them.
//! tokio is another crate, and this file names it at `::tokio`.
//!
//! Run it with `cargo run --example experimental_checkout --features experimental`.
//!
//! Prerequisites: `experimental_plans.rs`, and the `nonblocking::experimental` module
//! documentation.

#![no_implicit_prelude]
#![allow(dead_code)] // the test crate reads this file too
use ::machines::mtd::prelude::*;

use ::machines::mtd::collections::BTreeMap;
use ::machines::mtd::execution::{
    AnyEnding, AnyExit, AnyOrder, ByHand, ConsistentOrder, Needs, Per, RepeatsMatter, StableEq,
    StableOrd,
};
use ::machines::mtd::future::Future;
use ::machines::mtd::machines::BlackboxMachine;
use ::machines::mtd::nonblocking::experimental::*;
use ::machines::mtd::ops::ControlFlow::{self, Continue};
use ::machines::mtd::push_based::{ended, Faucet};
use ::machines::mtd::slots::Slots;
use ::machines::mtd::task::{Context, Poll};

// ═══════════════════════════════════════════════════════════════ the protocol

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct OrderId(pub u32);
// A claim: the derived order is the order of the `u32`. It comes from the content, so it is
// the same in every session. Two equal ids cannot be told apart. So an id is a B-tree key.
impl StableEq for OrderId {}
impl StableOrd for OrderId {}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Order {
    pub id: OrderId,
    pub sku: u32,
    pub cents: u64,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct HoldId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ChargeId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ShipId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fail {
    Down,
    Timeout,
    OutOfStock,
    Declined,
}
impl Fail {
    pub fn retryable(self) -> bool {
        matches!(self, Fail::Down | Fail::Timeout)
    }
}

// The requests: each carries its order, the idempotency key.
#[derive(Clone, Debug, PartialEq)]
pub struct Hold(pub Order);
#[derive(Clone, Debug, PartialEq)]
pub struct Charge(pub Order);
#[derive(Clone, Debug, PartialEq)]
pub struct ChargeStatus(pub OrderId);
#[derive(Clone, Debug, PartialEq)]
pub struct Ship(pub OrderId, pub HoldId);
#[derive(Clone, Debug, PartialEq)]
pub struct Email(pub OrderId, pub ShipId);
#[derive(Clone, Debug, PartialEq)]
pub struct Refund(pub OrderId, pub ChargeId);
#[derive(Clone, Debug, PartialEq)]
pub struct Release(pub OrderId); // by the order: a hold whose answer was lost is released too

protocol! {
    #[derive(Clone, Debug, PartialEq)] pub enum Req;
    #[derive(Clone, Debug, PartialEq)] pub enum Got;
    pub trait Shop {
        command Hold(Hold) -> Result<HoldId, Fail> = hold;
        command Charge(Charge) -> Result<ChargeId, Fail> = charge;
        query ChargeStatus(ChargeStatus) -> Result<Option<ChargeId>, Fail> = charge_status;
        command Ship(Ship) -> Result<ShipId, Fail> = ship;
        command Email(Email) -> Result<(), Fail> = email;
        command Refund(Refund) -> Result<(), Fail> = refund;
        command Release(Release) -> Result<(), Fail> = release;
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    OutOfStock,
    Declined,
    PaymentUnavailable,
    HoldFailed,
    ShipFailed,
    ChargeUnknown,
    /// Every try timed out: the parcel may have left. Not refunded.
    ShipUnknown,
    RefundFailed,
    ReleaseFailed,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Shipped {
        ship: ShipId,
        emailed: bool,
    },
    Failed(Why),
    /// Something may be left behind (money, a hold): a person must look.
    Stuck(Why),
}

/// How many times a retryable step is tried.
pub const TRIES: u32 = 3;

// ═══════════════════════════════════════════════════════════════ 1. as a machine

/// Where one checkout is: what it holds, and what it is waiting for. Plain data: it can be
/// cloned, stored, and resumed.
#[derive(Clone, Debug, PartialEq)]
pub enum Step {
    /// `unsure`: a try timed out, so a hold may exist.
    Holding {
        tries: u32,
        unsure: bool,
    },
    Charging {
        hold: HoldId,
    },
    Checking {
        hold: HoldId,
        tries: u32,
    },
    Shipping {
        hold: HoldId,
        charge: ChargeId,
        tries: u32,
        unsure: bool,
    },
    Emailing {
        ship: ShipId,
    },
    Refunding {
        charge: ChargeId,
        why: Why,
        tries: u32,
    },
    Releasing {
        why: Why,
        tries: u32,
    },
    Done(Outcome),
}

/// The whole policy: given where a checkout is and the answer to what it asked, where it goes
/// next and what it asks. Pure; the tests drive it with no world at all.
pub fn next(o: &Order, step: Step, got: Got) -> (Step, Option<Req>) {
    use Step::*;
    let id = o.id;
    let release = |why| (Releasing { why, tries: 1 }, Some(Req::Release(Release(id))));
    match (step, got) {
        (Holding { .. }, Got::Hold(Ok(hold))) => (Charging { hold }, Some(Req::Charge(Charge(*o)))),
        (Holding { tries, unsure }, Got::Hold(Err(e))) if e.retryable() && tries < TRIES => (
            Holding {
                tries: tries + 1,
                unsure: unsure || e == Fail::Timeout,
            },
            Some(Req::Hold(Hold(*o))),
        ),
        // After a try that timed out, a hold may exist whatever the last answer: release it.
        (Holding { unsure, .. }, Got::Hold(Err(e))) if unsure || e == Fail::Timeout => {
            release(hold_why(e))
        }
        (Holding { .. }, Got::Hold(Err(e))) => (Done(Outcome::Failed(hold_why(e))), None),

        (Charging { hold }, Got::Charge(Ok(charge))) => ship(id, hold, charge, 1, false),
        (Charging { .. }, Got::Charge(Err(Fail::Declined))) => release(Why::Declined),
        (Charging { hold }, Got::Charge(Err(_))) => (
            Checking { hold, tries: 1 },
            Some(Req::ChargeStatus(ChargeStatus(id))),
        ),

        (Checking { hold, .. }, Got::ChargeStatus(Ok(Some(charge)))) => {
            ship(id, hold, charge, 1, false)
        }
        (Checking { .. }, Got::ChargeStatus(Ok(None))) => release(Why::PaymentUnavailable),
        (Checking { hold, tries }, Got::ChargeStatus(Err(_))) if tries < TRIES => (
            Checking {
                hold,
                tries: tries + 1,
            },
            Some(Req::ChargeStatus(ChargeStatus(id))),
        ),
        (Checking { .. }, Got::ChargeStatus(Err(_))) => {
            (Done(Outcome::Stuck(Why::ChargeUnknown)), None)
        }

        (Shipping { .. }, Got::Ship(Ok(ship))) => {
            (Emailing { ship }, Some(Req::Email(Email(id, ship))))
        }
        (
            Shipping {
                hold,
                charge,
                tries,
                unsure,
            },
            Got::Ship(Err(e)),
        ) if e.retryable() && tries < TRIES => {
            self::ship(id, hold, charge, tries + 1, unsure || e == Fail::Timeout)
        }
        (Shipping { unsure, .. }, Got::Ship(Err(e))) if unsure || e == Fail::Timeout => {
            (Done(Outcome::Stuck(Why::ShipUnknown)), None)
        }
        (Shipping { charge, .. }, Got::Ship(Err(_))) => (
            Refunding {
                charge,
                why: Why::ShipFailed,
                tries: 1,
            },
            Some(Req::Refund(Refund(id, charge))),
        ),

        (Emailing { ship }, Got::Email(r)) => (
            Done(Outcome::Shipped {
                ship,
                emailed: r.is_ok(),
            }),
            None,
        ),

        (Refunding { why, .. }, Got::Refund(Ok(()))) => release(why),
        (Refunding { charge, why, tries }, Got::Refund(Err(_))) if tries < TRIES => (
            Refunding {
                charge,
                why,
                tries: tries + 1,
            },
            Some(Req::Refund(Refund(id, charge))),
        ),
        (Refunding { .. }, Got::Refund(Err(_))) => (Done(Outcome::Stuck(Why::RefundFailed)), None),

        (Releasing { why, .. }, Got::Release(Ok(()))) => (Done(Outcome::Failed(why)), None),
        (Releasing { why, tries }, Got::Release(Err(_))) if tries < TRIES => (
            Releasing {
                why,
                tries: tries + 1,
            },
            Some(Req::Release(Release(id))),
        ),
        (Releasing { .. }, Got::Release(Err(_))) => {
            (Done(Outcome::Stuck(Why::ReleaseFailed)), None)
        }

        // An answer to something this step did not ask. The types cannot rule it out: the
        // answer enum is the whole protocol's, and a step's type does not name its question.
        (step, got) => unreachable!("{step:?} was answered {got:?}"),
    }
}
fn hold_why(e: Fail) -> Why {
    if e == Fail::OutOfStock {
        Why::OutOfStock
    } else {
        Why::HoldFailed
    }
}
fn ship(
    id: OrderId,
    hold: HoldId,
    charge: ChargeId,
    tries: u32,
    unsure: bool,
) -> (Step, Option<Req>) {
    (
        Step::Shipping {
            hold,
            charge,
            tries,
            unsure,
        },
        Some(Req::Ship(Ship(id, hold))),
    )
}
pub fn begin(o: &Order) -> (Step, Option<Req>) {
    (
        Step::Holding {
            tries: 1,
            unsure: false,
        },
        Some(Req::Hold(Hold(*o))),
    )
}

/// Many checkouts at once. Each is one-at-a-time, so it needs its own answers in its own
/// order, and nothing across orders: `Per<AnyOrder, ConsistentOrder>`.
#[derive(Clone, Default)]
pub struct Checkouts(pub BTreeMap<OrderId, (Order, Step)>);
pub enum Ev {
    Begin(Order),
    Got(Got),
}
impl From<Got> for Ev {
    fn from(g: Got) -> Ev {
        Ev::Got(g)
    }
}
impl BlackboxMachine<(OrderId, Ev)> for Checkouts {
    type Yields = Option<(OrderId, Req)>;
    type Footnote = BTreeMap<OrderId, Outcome>;
    type Contract = Needs<RepeatsMatter, Per<AnyOrder, ConsistentOrder>, AnyEnding, AnyExit>;
    fn step(&mut self, (id, ev): (OrderId, Ev)) -> ControlFlow<(), Self::Yields> {
        let (step, ask) = match ev {
            Ev::Begin(o) => {
                let (step, ask) = begin(&o);
                self.0.insert(id, (o, step.clone()));
                (step, ask)
            }
            Ev::Got(got) => {
                let (o, step) = self
                    .0
                    .remove(&id)
                    .expect("an answer for an order that began");
                let (step, ask) = next(&o, step, got);
                self.0.insert(id, (o, step.clone()));
                (step, ask)
            }
        };
        let _ = step;
        Continue(ask.map(|r| (id, r)))
    }
    fn end(self) -> Self::Footnote {
        // Each order's outcome comes from its own step, so the keys stay as they are.
        let outcome = |(_, step): (Order, Step)| match step {
            Step::Done(o) => o,
            step => Outcome::Stuck(stalled(&step)),
        };
        self.0.into_iter().map_values(outcome).collect()
    }
    fn end_boxed(self: Box<Self>) -> Self::Footnote {
        (*self).end()
    }
}
/// What a checkout still owes, if the run ended under it (an answer never came).
fn stalled(step: &Step) -> Why {
    match step {
        Step::Holding { .. } => Why::HoldFailed,
        Step::Charging { .. } | Step::Checking { .. } => Why::ChargeUnknown,
        Step::Shipping { .. } | Step::Emailing { .. } => Why::ShipUnknown,
        Step::Refunding { .. } => Why::RefundFailed,
        Step::Releasing { .. } | Step::Done(_) => Why::ReleaseFailed,
    }
}

/// Run checkouts for `orders` in `bin`.
pub fn run(
    orders: &Vec<Order>,
    bin: impl SinBin<(Seq, Req), (Seq, Got)>,
) -> BTreeMap<OrderId, Outcome> {
    // A checkout requires nothing across orders, so the order of `orders` does not matter.
    let begins: Vec<_> = orders.into_iter().map(|o| (o.id, Ev::Begin(*o))).collect();
    let started = Keyed::start(Checkouts::default(), begins);
    let (app, asks) = solo::<_, Ev, _>(started);
    ended::<_, (Seq, Got)>(Effects::new(bin, asks).pump_into(app))
}

// ═══════════════════════════════════════════════════════════════ 2. as an async fn

/// The same policy, in direct style. Each `.await` names its answer's type.
pub async fn checkout(s: &impl AsyncShop, o: &Order) -> Outcome {
    let hold = match retry(async || s.hold(Hold(*o)).await).await {
        (Ok(h), _) => h,
        (Err(e), true) => return release(s, o, hold_why(e)).await,
        (Err(e), false) => return Outcome::Failed(hold_why(e)),
    };
    let charge = match s.charge(Charge(*o)).await {
        Ok(c) => c,
        Err(Fail::Declined) => return release(s, o, Why::Declined).await,
        Err(_) => match retry_any(async || s.charge_status(ChargeStatus(o.id)).await).await {
            Ok(Some(c)) => c,
            Ok(None) => return release(s, o, Why::PaymentUnavailable).await,
            Err(_) => return Outcome::Stuck(Why::ChargeUnknown),
        },
    };
    let ship = match retry(async || s.ship(Ship(o.id, hold)).await).await {
        (Ok(sh), _) => sh,
        (Err(_), true) => return Outcome::Stuck(Why::ShipUnknown),
        (Err(_), false) => {
            if retry_any(async || s.refund(Refund(o.id, charge)).await)
                .await
                .is_err()
            {
                return Outcome::Stuck(Why::RefundFailed);
            }
            return release(s, o, Why::ShipFailed).await;
        }
    };
    let emailed = s.email(Email(o.id, ship)).await.is_ok();
    Outcome::Shipped { ship, emailed }
}
async fn release(s: &impl AsyncShop, o: &Order, why: Why) -> Outcome {
    match retry_any(async || s.release(Release(o.id)).await).await {
        Ok(()) => Outcome::Failed(why),
        Err(_) => Outcome::Stuck(Why::ReleaseFailed),
    }
}
/// Up to [`TRIES`], while the failure is retryable; and whether any try timed out (so the
/// effect may have happened).
async fn retry<T>(mut f: impl AsyncFnMut() -> Result<T, Fail>) -> (Result<T, Fail>, bool) {
    let mut last = f().await;
    let mut unsure = false;
    // allow(loop): retries
    for _ in 1..TRIES {
        match last {
            Err(e) if e.retryable() => {
                unsure |= e == Fail::Timeout;
                last = f().await
            }
            _ => break,
        }
    }
    let unsure = unsure || matches!(last, Err(Fail::Timeout));
    (last, unsure)
}
/// Up to [`TRIES`], whatever the failure.
async fn retry_any<T>(mut f: impl AsyncFnMut() -> Result<T, Fail>) -> Result<T, Fail> {
    let mut last = f().await;
    // allow(loop): retries
    for _ in 1..TRIES {
        if last.is_ok() {
            break;
        }
        last = f().await;
    }
    last
}

/// The shop, awaited. The protocol's trait is synchronous; an async one is written again.
#[allow(async_fn_in_trait)] // one thread: no `Send` bound wanted
pub trait AsyncShop {
    async fn hold(&self, r: Hold) -> Result<HoldId, Fail>;
    async fn charge(&self, r: Charge) -> Result<ChargeId, Fail>;
    async fn charge_status(&self, r: ChargeStatus) -> Result<Option<ChargeId>, Fail>;
    async fn ship(&self, r: Ship) -> Result<ShipId, Fail>;
    async fn email(&self, r: Email) -> Result<(), Fail>;
    async fn refund(&self, r: Refund) -> Result<(), Fail>;
    async fn release(&self, r: Release) -> Result<(), Fail>;
}
/// Any shop, with a latency per request, on tokio's clock.
pub struct Slow<'a, S>(pub &'a S, pub fn(&Req) -> u64);
macro_rules! slow {
    ($($m:ident($R:ident) -> $A:ty;)+) => {
        impl<S: Shop> AsyncShop for Slow<'_, S> {
            $(async fn $m(&self, r: $R) -> $A {
                let ms = (self.1)(&Req::$R(r.clone()));
                let answer = self.0.$m(r);
                ::tokio::time::sleep(::machines::mtd::time::Duration::from_millis(ms)).await;
                answer
            })+
        }
    };
}
slow! {
    hold(Hold) -> Result<HoldId, Fail>;
    charge(Charge) -> Result<ChargeId, Fail>;
    charge_status(ChargeStatus) -> Result<Option<ChargeId>, Fail>;
    ship(Ship) -> Result<ShipId, Fail>;
    email(Email) -> Result<(), Fail>;
    refund(Refund) -> Result<(), Fail>;
    release(Release) -> Result<(), Fail>;
}

/// Run checkouts for `orders` side by side on a single-threaded tokio with a paused clock.
pub fn run_async<S: Shop>(
    orders: &[Order],
    shop: &S,
    latency: fn(&Req) -> u64,
) -> BTreeMap<OrderId, Outcome> {
    let rt = ::tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .expect("tokio");
    let slow = Slow(shop, latency);
    // One future per order, in a table: position `i` holds the checkout of `orders[i]`.
    let all = Slots::tabulate(orders.len(), |i| {
        let (o, slow) = (&orders[i], &slow);
        async move { (o.id, checkout(slow, o).await) }
    });
    rt.block_on(join_all(all))
}
/// tokio has no `join_all` for borrowed futures: polled by hand, in turn.
///
/// The futures are in slots: a table whose positions are its keys. A poll writes into one
/// position and keeps every other (`Slots.frame`), and reading the slots gives each position
/// once, in index order (`Slots.read-in-index-order`). So the outcomes come out with the list
/// contract, which is what a map requires of its pairs.
async fn join_all<F: Future<Output = (OrderId, Outcome)>>(
    fs: Slots<F>,
) -> BTreeMap<OrderId, Outcome> {
    let mut slots: Slots<Joining<F>> = fs
        .into_iter()
        .map(|f| Joining::Running(Box::pin(f)))
        .collect();
    ::machines::mtd::future::poll_fn(|cx| {
        // Each turn polls every future that is not done, with the waker of this turn. The
        // count reads every slot, so no future is skipped.
        let waker = cx.waker();
        let running = slots
            .iter_mut()
            .map(|slot| slot.poll(waker))
            .filter(Poll::is_pending)
            .count();
        if running == 0 {
            Poll::Ready(())
        } else {
            Poll::Pending
        }
    })
    .await;
    slots.into_iter().filter_map(Joining::done).collect()
}
/// A future of [`join_all`], or its outcome once the future is done.
enum Joining<F: Future> {
    Running(::machines::mtd::pin::Pin<Box<F>>),
    Done(F::Output),
}
impl<F: Future> Joining<F> {
    /// Poll the future, if it is not done; keep its outcome when it is.
    fn poll(&mut self, waker: &::machines::mtd::task::Waker) -> Poll<()> {
        let Joining::Running(f) = self else {
            return Poll::Ready(());
        };
        match f.as_mut().poll(&mut Context::from_waker(waker)) {
            Poll::Ready(out) => {
                *self = Joining::Done(out);
                Poll::Ready(())
            }
            Poll::Pending => Poll::Pending,
        }
    }
    fn done(self) -> Option<F::Output> {
        match self {
            Joining::Done(out) => Some(out),
            Joining::Running(_) => None,
        }
    }
}

// ═══════════════════════════════════════════════════════════════ 3. as a plan

/// A step that may be tried again: which answers are failures, and which failures are worth
/// another try. The request carries its idempotency key, so asking it again is safe.
pub trait Retry: Asked<Got> + Into<Req> + Clone {
    fn failure(answer: &Self::Answer) -> Option<Fail>;
    fn again(_: Fail) -> bool {
        true
    }
}
macro_rules! retry {
    ($($r:ty => $again:expr),* $(,)?) => {$(
        impl Retry for $r {
            fn failure(answer: &Self::Answer) -> Option<Fail> {
                answer.as_ref().err().copied()
            }
            fn again(e: Fail) -> bool {
                $again(e)
            }
        }
    )*};
}
retry!(Hold => Fail::retryable, Ship => Fail::retryable, ChargeStatus => |_| true, Refund => |_| true, Release => |_| true);

plan! {
    /// The same policy again, written straight through; `plan!` makes it a machine.
    pub fn checkout_plan(o: Order) -> Outcome in Req, Got {
        let hold: HoldId = match call!(tries::<Hold>(Hold(o), 1, false)) {
            (Ok(h), _) => h,
            (Err(e), true) => return call!(release_and_fail(o.id, hold_why(e))),
            (Err(e), false) => return Outcome::Failed(hold_why(e)),
        };
        let charge: ChargeId = match ask!(Charge(o)) {
            Ok(c) => c,
            Err(Fail::Declined) => return call!(release_and_fail(o.id, Why::Declined)),
            Err(_) => match call!(tries::<ChargeStatus>(ChargeStatus(o.id), 1, false)) {
                (Ok(Some(c)), _) => c,
                (Ok(None), _) => return call!(release_and_fail(o.id, Why::PaymentUnavailable)),
                (Err(_), _) => return Outcome::Stuck(Why::ChargeUnknown),
            },
        };
        let ship: ShipId = match call!(tries::<Ship>(Ship(o.id, hold), 1, false)) {
            (Ok(s), _) => s,
            (Err(_), true) => return Outcome::Stuck(Why::ShipUnknown),
            (Err(_), false) => {
                let (refunded, _) = call!(tries::<Refund>(Refund(o.id, charge), 1, false));
                if refunded.is_err() {
                    return Outcome::Stuck(Why::RefundFailed);
                }
                return call!(release_and_fail(o.id, Why::ShipFailed));
            }
        };
        let sent = ask!(Email(o.id, ship));
        Outcome::Shipped { ship, emailed: sent.is_ok() }
    }

    /// Asks `r`, and asks again while it fails in a way worth another try, up to `TRIES` in
    /// all. It also gives whether a try timed out, because then its effect may have happened.
    pub fn tries<R: Retry>(r: R, n: u32, unsure: bool) -> (R::Answer, bool) in Req, Got {
        let h: Handle<R> = spawn!(r.clone());
        let got: R::Answer = wait!(h);
        let timed_out = unsure || R::failure(&got) == Some(Fail::Timeout);
        match R::failure(&got) {
            Some(e) if R::again(e) && n < TRIES => call!(tries::<R>(r, n + 1, timed_out)),
            _ => (got, timed_out),
        }
    }

    /// Release the hold, and fail for `why`; stuck if the release never goes through.
    pub fn release_and_fail(id: OrderId, why: Why) -> Outcome in Req, Got {
        match call!(tries::<Release>(Release(id), 1, false)) {
            (Ok(()), _) => Outcome::Failed(why),
            (Err(_), _) => Outcome::Stuck(Why::ReleaseFailed),
        }
    }
}

/// Run checkout plans for `orders` in `bin`. A plan that never finished says what it was
/// waiting on; that is what it owes.
pub fn run_plans(
    orders: &Vec<Order>,
    bin: impl SinBin<(Seq, Req), (Seq, Got)>,
) -> BTreeMap<OrderId, Outcome> {
    // As in `run`: the order of `orders` does not matter.
    let starts: Vec<_> = orders
        .into_iter()
        .map(|o| (o.id, checkout_plan::start(*o)))
        .collect();
    let (plans, asks) = Plans::start(starts);
    ended::<_, (Seq, Got)>(Effects::new(bin, asks).pump_into(plans))
        .into_iter()
        .map_values(|r| r.unwrap_or_else(|s| Outcome::Stuck(owed(&s.waiting_on))))
        .collect()
}
fn owed(waiting_on: &Vec<Req>) -> Why {
    match waiting_on.first() {
        Some(Req::Hold(_)) => Why::HoldFailed,
        Some(Req::Charge(_) | Req::ChargeStatus(_)) => Why::ChargeUnknown,
        Some(Req::Ship(_) | Req::Email(_)) => Why::ShipUnknown,
        Some(Req::Refund(_)) => Why::RefundFailed,
        Some(Req::Release(_)) | None => Why::ReleaseFailed,
    }
}

// ═══════════════════════════════════════════════════════════════ a mock shop

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    Ok,
    /// No effect; `Err(Down)`.
    Down,
    /// The effect happened; the answer is `Err(Timeout)`.
    Slow,
    /// Out of stock, or declined (as `Down` for other steps).
    Reject,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Hold,
    Charge,
    ChargeStatus,
    Ship,
    Email,
    Refund,
    Release,
}
pub const KINDS: [Kind; 7] = [
    Kind::Hold,
    Kind::Charge,
    Kind::ChargeStatus,
    Kind::Ship,
    Kind::Email,
    Kind::Refund,
    Kind::Release,
];

// A claim, as for `OrderId`: the derived order is the order of the variants in the source.
// It is the same in every session, and two equal kinds cannot be told apart.
impl StableEq for Kind {}
impl StableOrd for Kind {}

/// What the shop holds: the truth the invariants are checked against.
#[derive(Debug, Default)]
pub struct Ledger {
    pub holds: BTreeMap<OrderId, (HoldId, bool)>, // open?
    pub charges: BTreeMap<OrderId, (ChargeId, bool)>, // refunded?
    pub ships: BTreeMap<OrderId, ShipId>,
    /// The emails, in the order the shop sent them: written by hand, so `ByHand`.
    pub emails: Vec<OrderId, ByHand>,
    tries: BTreeMap<(OrderId, Kind), u32>,
}
/// A shop that fails as `plan` says: given the order, the step, and which try (from 1).
///
/// The shop is the world, not the app: its ledger is what the world has in hand. The
/// protocol's trait reads the world through `&self`. So the ledger changes behind a shared
/// reference, as a real shop's database does.
pub struct Mock {
    pub plan: Box<dyn Fn(OrderId, Kind, u32) -> Fault>,
    #[allow(
        clippy::disallowed_types,
        reason = "the world's state, behind the `&self` of the protocol's trait"
    )]
    pub ledger: ::machines::mtd::cell::RefCell<Ledger>,
}
impl Mock {
    #[allow(
        clippy::disallowed_types,
        reason = "the world's state, behind the `&self` of the protocol's trait"
    )]
    pub fn new(plan: impl Fn(OrderId, Kind, u32) -> Fault + 'static) -> Self {
        Mock {
            plan: Box::new(plan),
            ledger: ::machines::mtd::cell::RefCell::new(Ledger::default()),
        }
    }
    fn fault(&self, id: OrderId, k: Kind) -> Fault {
        let mut l = self.ledger.borrow_mut();
        let n = l.tries.entry((id, k)).or_default();
        *n += 1;
        (self.plan)(id, k, *n)
    }
    /// Do `effect` unless the plan says the step fails first.
    fn act<T>(
        &self,
        id: OrderId,
        k: Kind,
        reject: Fail,
        effect: impl FnOnce(&mut Ledger) -> T,
    ) -> Result<T, Fail> {
        match self.fault(id, k) {
            Fault::Ok => Ok(effect(&mut self.ledger.borrow_mut())),
            Fault::Down => Err(Fail::Down),
            Fault::Reject => Err(reject),
            Fault::Slow => {
                effect(&mut self.ledger.borrow_mut());
                Err(Fail::Timeout)
            }
        }
    }
}
impl Shop for Mock {
    fn hold(&self, Hold(o): Hold) -> Result<HoldId, Fail> {
        self.act(o.id, Kind::Hold, Fail::OutOfStock, |l| {
            l.holds.entry(o.id).or_insert((HoldId(o.id.0), true)).0
        })
    }
    fn charge(&self, Charge(o): Charge) -> Result<ChargeId, Fail> {
        self.act(o.id, Kind::Charge, Fail::Declined, |l| {
            l.charges.entry(o.id).or_insert((ChargeId(o.id.0), false)).0
        })
    }
    fn charge_status(&self, ChargeStatus(id): ChargeStatus) -> Result<Option<ChargeId>, Fail> {
        self.act(id, Kind::ChargeStatus, Fail::Down, |l| {
            l.charges.get(&id).map(|c| c.0)
        })
    }
    fn ship(&self, Ship(id, hold): Ship) -> Result<ShipId, Fail> {
        self.act(id, Kind::Ship, Fail::Down, |l| {
            assert_eq!(
                l.holds.get(&id).map(|h| h.0),
                Some(hold),
                "ship against its own hold"
            );
            l.holds.entry(id).and_modify(|h| h.1 = false);
            *l.ships.entry(id).or_insert(ShipId(id.0))
        })
    }
    fn email(&self, Email(id, _): Email) -> Result<(), Fail> {
        self.act(id, Kind::Email, Fail::Down, |l| l.emails.push(id))
    }
    fn refund(&self, Refund(id, _): Refund) -> Result<(), Fail> {
        self.act(id, Kind::Refund, Fail::Down, |l| {
            l.charges.entry(id).and_modify(|c| c.1 = true);
        })
    }
    fn release(&self, Release(id): Release) -> Result<(), Fail> {
        self.act(id, Kind::Release, Fail::Down, |l| {
            l.holds.entry(id).and_modify(|h| h.1 = false);
        })
    }
}

/// A latency per request, from the request alone, so the machine run and the async run see
/// the same world.
pub fn latency(r: &Req) -> u64 {
    let (id, k) = match r {
        Req::Hold(Hold(o)) => (o.id, 1),
        Req::Charge(Charge(o)) => (o.id, 2),
        Req::ChargeStatus(ChargeStatus(id)) => (*id, 3),
        Req::Ship(Ship(id, _)) => (*id, 4),
        Req::Email(Email(id, _)) => (*id, 5),
        Req::Refund(Refund(id, _)) => (*id, 6),
        Req::Release(Release(id)) => (*id, 7),
    };
    10 + (u64::from(id.0) * 7919 + k * 104_729) % 190
}

#[allow(dead_code)]
fn main() {
    let orders: Vec<Order> = (1..=6u32)
        .map(|n| Order {
            id: OrderId(n),
            sku: n,
            cents: 1000 * u64::from(n),
        })
        .collect();
    let plan = |id: OrderId, k: Kind, try_: u32| match (id.0, k) {
        _ if try_ > 1 => Fault::Ok,
        (2, Kind::Hold) => Fault::Reject,
        (3, Kind::Charge) => Fault::Slow, // charged, but the answer timed out
        (4, Kind::Charge) => Fault::Down, // not charged, and said so
        (5, Kind::Ship) => Fault::Down,   // retried
        (6, Kind::Charge) => Fault::Reject, // declined
        _ => Fault::Ok,
    };
    let shop = Mock::new(plan);
    let sim = Sim::new(&shop, 1, |r: &Req, _| latency(r));
    let clock = sim.clock();
    let machines = run(&orders, sim);
    println!("machines, {} ms virtual:", clock.get());
    let report: Vec<String> = machines
        .iter()
        .map(|(id, o)| format!("  order {}: {o:?}", id.0))
        .collect();
    println!("{}", report.join("\n"));
    let async_shop = Mock::new(plan);
    assert_eq!(run_async(orders.as_slice(), &async_shop, latency), machines);
    println!("the async fn gives the same outcomes");
    let plan_shop = Mock::new(plan);
    assert_eq!(
        run_plans(&orders, Sim::new(&plan_shop, 1, |r: &Req, _| latency(r))),
        machines
    );
    println!("the plan gives the same outcomes");
}
