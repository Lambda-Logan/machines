//! This suite tests the checkout of `examples/experimental_checkout.rs`. Every fault plan
//! keeps the shop's books, and the three versions agree on every schedule. A lost answer
//! leaves one order stuck and no other. A checkout stopped or copied at any step resumes from
//! there.
//!
//! This file is written as the example is: against `machines::mtd`, in place of std. Each
//! test that runs many cases folds the cases into [`Checks`], whose step runs one case's
//! assertions.
#![cfg(feature = "experimental")]
#![no_implicit_prelude]
use ::machines::mtd::prelude::*;

#[path = "../examples/experimental_checkout.rs"]
mod checkout;

use ::machines::mtd::collections::BTreeMap;
use ::machines::mtd::convert::Infallible;
use ::machines::mtd::execution::{Any, Counted, Plain};
use ::machines::mtd::machines::MutatedBy;
// Its `Kind` (a query or a command) is renamed: `checkout` has a `Kind` of its own (the step
// of a checkout).
use ::machines::mtd::nonblocking::experimental::{
    Cx, Kind as Asked, Request, Rng, Seq, Sim, SinBin, Slot,
};
use checkout::*;

/// A fold whose step runs one case's assertions. A case that fails panics, so the fold
/// passes when every case passes: in any order, and however often a case runs. So it
/// requires nothing of its cases: `Any`.
struct Checks<F>(F);
impl<T, F: Fn(T)> MutatedBy<T> for Checks<F> {
    type Contract = Any;
    type Error = Infallible;
    fn try_eat(&mut self, case: T) -> Result<(), Infallible> {
        (self.0)(case);
        Ok(())
    }
}

fn order(n: u32) -> Order {
    Order {
        id: OrderId(n),
        sku: n,
        cents: 100 * u64::from(n),
    }
}

/// What must hold of the shop, whatever failed.
fn invariants(ledger: &Ledger, outcomes: &BTreeMap<OrderId, Outcome>) {
    outcomes
        .iter()
        .fold(Checks(|(id, outcome): (&OrderId, &Outcome)| {
            let hold_open = ledger.holds.get(id).is_some_and(|h| h.1);
            let charged = ledger.charges.get(id).is_some_and(|c| !c.1);
            let shipped = ledger.ships.contains_key(id);
            match outcome {
                Outcome::Shipped { .. } => {
                    assert!(
                        charged && shipped && !hold_open,
                        "order {}: shipped but {ledger:?}",
                        id.0
                    )
                }
                Outcome::Failed(_) => {
                    assert!(
                        !charged && !shipped && !hold_open,
                        "order {}: {outcome:?} but {ledger:?}",
                        id.0
                    )
                }
                Outcome::Stuck(_) => {} // a person looks
            }
            assert!(!shipped || charged, "order {}: shipped unpaid", id.0);
        }));
}

/// Plan `n` (base 6, one digit per kind of step): a fault on the step's first try, or
/// `Down` or `Slow` on every try.
fn plan(n: u32) -> impl Fn(OrderId, Kind, u32) -> Fault {
    move |_, k, try_| {
        let digit = n / 6u32.pow(KINDS.into_iter().position(|x| x == k).unwrap() as u32) % 6;
        match (digit, try_) {
            (4, _) => Fault::Down,
            (5, _) => Fault::Slow,
            (_, 2..) => Fault::Ok,
            (d, _) => [Fault::Ok, Fault::Down, Fault::Slow, Fault::Reject][d as usize],
        }
    }
}

/// How each fault plan for one order ended, by name, with how many plans ended so. A plan's
/// step runs the three versions under it and checks them, then counts how it ended. A count
/// counts every plan, in any order: `Counted`.
struct Endings(BTreeMap<String, usize>);
impl MutatedBy<u32> for Endings {
    type Contract = Counted;
    type Error = Infallible;
    fn try_eat(&mut self, n: u32) -> Result<(), Infallible> {
        let shop = Mock::new(plan(n));
        let got = run(&vec![order(1)], Sim::new(&shop, 0, |r: &Req, _| latency(r)));
        invariants(&shop.ledger.borrow(), &got);
        let async_shop = Mock::new(plan(n));
        let got_async = run_async(&[order(1)], &async_shop, latency);
        assert_eq!(got, got_async, "plan {n}");
        assert_eq!(
            format!("{:?}", shop.ledger.borrow()),
            format!("{:?}", async_shop.ledger.borrow()),
            "plan {n}"
        );
        let plan_shop = Mock::new(plan(n));
        let got_plan = run_plans(
            &vec![order(1)],
            Sim::new(&plan_shop, 0, |r: &Req, _| latency(r)),
        );
        assert_eq!(got, got_plan, "plan {n}");
        assert_eq!(
            format!("{:?}", shop.ledger.borrow()),
            format!("{:?}", plan_shop.ledger.borrow()),
            "plan {n}"
        );
        *self.0.entry(format!("{:?}", got[&OrderId(1)])).or_default() += 1;
        Ok(())
    }
}

#[test]
fn every_fault_plan_for_one_order_keeps_the_books_and_both_versions_agree() {
    let Endings(outcomes) = (0..6u32.pow(KINDS.len() as u32)).fold(Endings(BTreeMap::new()));
    // Every way it can end was reached.
    [
        "Declined",
        "HoldFailed",
        "OutOfStock",
        "PaymentUnavailable",
        "ShipFailed",
        "emailed: false",
        "emailed: true",
        "Stuck(ChargeUnknown)",
        "Stuck(ShipUnknown)",
        "Stuck(RefundFailed)",
        "Stuck(ReleaseFailed)",
    ]
    .into_iter()
    .fold(Checks(|want: &str| {
        assert!(
            outcomes.keys().any(|k| k.contains(want)),
            "{want} never reached: {outcomes:#?}"
        );
    }));
    println!("{outcomes:#?}");
}

#[test]
fn many_orders_on_any_schedule_give_the_same_outcomes() {
    let orders: Vec<Order> = (1..=40u32).map(order).collect();
    (0..100u64).fold(Checks(|seed: u64| {
        let faults = move |id: OrderId, k: Kind, try_: u32| {
            let mut r =
                Rng::new(seed * 1000 + u64::from(id.0) * 10 + k as u64 + u64::from(try_) * 7);
            [
                Fault::Ok,
                Fault::Ok,
                Fault::Down,
                Fault::Slow,
                Fault::Reject,
            ][r.below(5) as usize]
        };
        let shop = Mock::new(faults);
        let sim = Sim::new(&shop, seed, |_: &Req, rng: &mut Rng| 1 + rng.below(500));
        let got = run(&orders, sim);
        invariants(&shop.ledger.borrow(), &got);
        let async_shop = Mock::new(faults);
        assert_eq!(
            got,
            run_async(orders.as_slice(), &async_shop, latency),
            "seed {seed}"
        );
        let plan_shop = Mock::new(faults);
        let sim = Sim::new(&plan_shop, seed + 1000, |_: &Req, rng: &mut Rng| {
            1 + rng.below(500)
        });
        let got_plan = run_plans(&orders, sim);
        invariants(&plan_shop.ledger.borrow(), &got_plan);
        assert_eq!(got, got_plan, "seed {seed}");
    }));
}

#[test]
fn a_lost_answer_leaves_its_order_stuck_with_what_it_owes_and_no_other() {
    struct Loses<B>(B, Box<dyn Fn(&Req) -> bool>);
    impl<B: SinBin<(Seq, Req), (Seq, Got)>> SinBin<(Seq, Req), (Seq, Got)> for Loses<B> {
        fn start(&mut self, (s, r): (Seq, Req)) {
            if !(self.1)(&r) {
                self.0.start((s, r))
            }
        }
        fn next(&mut self) -> Option<(Seq, Got)> {
            self.0.next()
        }
    }
    let shop = Mock::new(|_, _, _| Fault::Ok);
    let lose_3s_charge =
        Box::new(|r: &Req| matches!(r, Req::Charge(Charge(o)) if o.id == OrderId(3)));
    let orders: Vec<Order> = (1..=5u32).map(order).collect();
    let got = run(
        &orders,
        Loses(Sim::new(&shop, 0, |r: &Req, _| latency(r)), lose_3s_charge),
    );
    assert_eq!(got[&OrderId(3)], Outcome::Stuck(Why::ChargeUnknown));
    assert!(got
        .iter()
        .filter(|(id, _)| id.0 != 3)
        .all(|(_, o)| matches!(o, Outcome::Shipped { .. })));
    // The plan says what it owes by itself: the request it is still waiting on.
    let plan_shop = Mock::new(|_, _, _| Fault::Ok);
    let lose = Box::new(|r: &Req| matches!(r, Req::Charge(Charge(o)) if o.id == OrderId(3)));
    let starts: Vec<_> = orders
        .iter()
        .map(|o| (o.id, checkout_plan::start(*o)))
        .collect();
    let (plans, asks) = ::machines::mtd::nonblocking::experimental::Plans::start(starts);
    use ::machines::mtd::push_based::{ended, Faucet};
    let footnote = ended::<_, (Seq, Got)>(
        ::machines::mtd::nonblocking::experimental::Effects::new(
            Loses(Sim::new(&plan_shop, 0, |r: &Req, _| latency(r)), lose),
            asks,
        )
        .pump_into(plans),
    );
    let stalled = footnote[&OrderId(3)]
        .as_ref()
        .expect_err("order 3 never finishes");
    assert_eq!(stalled.waiting_on, [Req::Charge(Charge(order(3)))]);
    assert!(
        stalled.at.starts_with("charge = ask!(Charge), line "),
        "{}",
        stalled.at
    );
    // And the graph, before anything runs: after the charge comes the ship, a status check, or a release.
    let steps = ::machines::mtd::collections::Seq::<_, Plain>::declare(
        checkout_plan::STEPS,
        "`plan!` lists each place the plan waits once, in the order of its blocks",
    );
    let charge = steps
        .iter()
        .find(|s| s.label.starts_with("charge = ask!(Charge)"))
        .unwrap();
    let after: Vec<&str> = ::machines::mtd::collections::Seq::<_, Plain>::declare(
        charge.next,
        "`plan!` lists each place that can follow once, from a sorted set",
    )
    .iter()
    .map(|n| steps.iter().find(|s| s.id == *n).unwrap().label)
    .collect();
    assert_eq!(after.len(), 3, "{after:?}");
    assert!(
        after
            .iter()
            .any(|l| l.starts_with("ship = call!(tries::<Ship>)")),
        "{after:?}"
    );
    assert_eq!(footnote.values().filter(|r| r.is_ok()).count(), 4);
}

#[test]
fn the_policy_is_a_table_testable_with_no_world() {
    let o = order(1);
    let h = HoldId(1);
    assert_eq!(
        next(
            &o,
            Step::Charging { hold: h },
            Got::Charge(Err(Fail::Timeout))
        ),
        (
            Step::Checking { hold: h, tries: 1 },
            Some(Req::ChargeStatus(ChargeStatus(o.id)))
        )
    );
    assert_eq!(
        next(
            &o,
            Step::Checking { hold: h, tries: 1 },
            Got::ChargeStatus(Ok(None))
        ),
        (
            Step::Releasing {
                why: Why::PaymentUnavailable,
                tries: 1
            },
            Some(Req::Release(Release(o.id)))
        )
    );
    assert_eq!(
        next(
            &o,
            Step::Shipping {
                hold: h,
                charge: ChargeId(1),
                tries: TRIES,
                unsure: false
            },
            Got::Ship(Err(Fail::Down))
        ),
        (
            Step::Refunding {
                charge: ChargeId(1),
                why: Why::ShipFailed,
                tries: 1
            },
            Some(Req::Refund(Refund(o.id, ChargeId(1))))
        )
    );
    // A timed-out ship may have left: never refunded.
    assert_eq!(
        next(
            &o,
            Step::Shipping {
                hold: h,
                charge: ChargeId(1),
                tries: TRIES,
                unsure: true
            },
            Got::Ship(Err(Fail::Down))
        ),
        (Step::Done(Outcome::Stuck(Why::ShipUnknown)), None)
    );
}

#[test]
fn a_checkout_stopped_at_any_step_resumes_from_its_saved_step() {
    // This drives one checkout by hand, and answers from the shop. At every step it saves
    // the checkout, throws the run away, and resumes from the save against the same shop.
    let world = |n| Mock::new(plan(n));
    [0, 2 * 6, 4 * 216, 6 + 2 * 36 + 4 * 1296]
        .into_iter()
        .fold(Checks(|n: u32| {
            let o = order(1);
            let answer = |shop: &Mock, r: Req| -> Got { Request::answered_by(r, &shop) };
            let full = {
                let shop = world(n);
                let (mut step, mut ask) = begin(&o);
                // allow(loop): a driver by hand, for the test
                while let Some(r) = ask {
                    (step, ask) = next(&o, step, answer(&shop, r));
                }
                step
            };
            let mut stops = 0;
            // allow(loop): a stop after each step in turn
            for stop_at in 0.. {
                let shop = world(n);
                let (mut step, mut ask) = begin(&o);
                let mut saved = None;
                // allow(loop): a driver by hand, for the test
                for i in 0.. {
                    let Some(r) = ask.take() else { break };
                    if i == stop_at {
                        saved = Some((step.clone(), r.clone())); // the whole of the run's state
                        break;
                    }
                    (step, ask) = next(&o, step, answer(&shop, r));
                }
                let Some((step, pending)) = saved else { break };
                let (mut step, mut ask) = (step, Some(pending));
                // allow(loop): resumed
                while let Some(r) = ask {
                    (step, ask) = next(&o, step, answer(&shop, r));
                }
                assert_eq!(step, full, "plan {n}, stopped before step {stop_at}");
                stops += 1;
            }
            assert!(stops >= 4, "plan {n}: {stops}");
        }));
}

/// Answers each request from the shop, and files the answer in the ledger.
struct Answers<'a> {
    cx: &'a mut Cx<Req, Got>,
    shop: &'a Mock,
}
impl MutatedBy<(Slot, Req, Asked)> for Answers<'_> {
    // The ledger counts each answer it files as an arrival, so the order of filing is part of
    // what it holds. The checkout plan has no `first!`, so that order changes no answer. Each
    // answer must be filed once: `Counted`. The ledger gives its requests in no fixed order.
    type Contract = Counted;
    type Error = Infallible;
    fn try_eat(&mut self, (slot, req, _): (Slot, Req, Asked)) -> Result<(), Infallible> {
        self.cx.file(slot, req.answered_by(&self.shop));
        Ok(())
    }
}

#[test]
fn a_plan_copied_between_any_two_steps_resumes_from_the_copy() {
    // This drives one plan by hand: it runs it, answers what it asked, and repeats. Before
    // each answer, it copies the plan and its requests, and finishes the original. Then it
    // finishes the copy against a fresh shop that has seen the same requests. Both end the
    // same.
    type Run = (checkout_plan::State, Cx<Req, Got>);
    /// The plan finished from `run`, and the copies it took on the way: how many, and the
    /// last. It takes a copy at each step the plan waits. With `stop_after`, it stops after
    /// that step's copy, so the last copy is the one taken there.
    fn finish(
        (mut st, mut cx): Run,
        shop: &Mock,
        stop_after: Option<usize>,
    ) -> (Option<Outcome>, usize, Option<Run>) {
        let (mut copies, mut last) = (0, None);
        // allow(loop): a driver by hand, for the test
        for step in 0.. {
            if let Some(out) = checkout_plan::run(&mut st, &mut cx) {
                return (Some(out), copies, last);
            }
            (copies, last) = (copies + 1, Some((st.clone(), cx.clone())));
            if stop_after == Some(step) {
                return (None, copies, last);
            }
            let asked = cx.requests();
            if asked.is_empty() {
                return (None, copies, last);
            }
            asked.into_iter().fold(Answers { cx: &mut cx, shop });
        }
        unreachable!()
    }
    [0, 2 * 6, 4 * 216, 6 + 2 * 36 + 4 * 1296, 5 * 6 + 5 * 216]
        .into_iter()
        .fold(Checks(|n: u32| {
            let o = order(1);
            let (whole, copies, _) = finish(
                (checkout_plan::start(o), Cx::default()),
                &Mock::new(plan(n)),
                None,
            );
            assert!(copies >= 3, "plan {n}: {} steps", copies);
            (0..copies).fold(Checks(|k: usize| {
                // A shop that has seen the first k rounds of requests, then a copy taken there.
                let shop = Mock::new(plan(n));
                let (_, _, at_k) = finish((checkout_plan::start(o), Cx::default()), &shop, Some(k));
                let copy = at_k.unwrap();
                let shown = format!("{:?}", copy.0);
                assert!(shown.contains("__at"), "the state is data: {shown}");
                let (out, _, _) = finish(copy, &shop, None);
                assert_eq!(out, whole, "plan {n}, copied after step {k}");
            }));
        }));
}

#[test]
fn the_checkout_plan_agrees_with_its_direct_form_under_every_fault_plan() {
    // The state machine that `plan!` made, and the body as written in direct style, run on
    // the same world. They give the same outcome, the same requests in order, the same books.
    use ::machines::mtd::nonblocking::experimental::{direct, traced};
    (0..6u32.pow(KINDS.len() as u32)).fold(Checks(|n: u32| {
        let (m, d) = (Mock::new(plan(n)), Mock::new(plan(n)));
        let (out_m, asked_m) = traced(
            checkout_plan::start(order(1)),
            Sim::new(&m, 0, |r: &Req, _| latency(r)),
        );
        let (out_d, asked_d) = direct(Sim::new(&d, 0, |r: &Req, _| latency(r)), |cx, p| {
            checkout_plan::direct(cx, p, order(1))
        });
        assert_eq!(out_m, Some(out_d), "plan {n}");
        assert_eq!(asked_m.into_std(), asked_d.into_std(), "plan {n}");
        assert_eq!(
            format!("{:?}", m.ledger.borrow()),
            format!("{:?}", d.ledger.borrow()),
            "plan {n}"
        );
    }));
}
