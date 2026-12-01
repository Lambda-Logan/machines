//! Logic about a race: ask five suppliers for a price and start a 200 ms timer. Take the best
//! price that has arrived when the timer answers, or when every supplier has answered.
//!
//! Which answers arrive before the timer is the whole answer here, so no run of this logic
//! can be put in asking order. The loop records the run instead, and `replay` gives the same
//! answer from the log.
//!
//! The answer depends on the arrival order, which no contract states. So `BestQuote` declares
//! `Strict`, and the loop requires a log. A recorded run's answer is a function of its log,
//! so the log carries the arrival order that the contract cannot. The same file writes
//! the logic twice, once as a machine and once as a `plan!`, and the tests compare them.
//!
//! This file is written as an application is: against `machines::mtd`, in place of std. The
//! `#![no_implicit_prelude]` and `use` lines below do that, and `docs/mtd.md` explains them.
//!
//! Run it with `cargo run --example experimental_quotes --features experimental`.
//!
//! Prerequisites: `experimental_plans.rs`, and the `nonblocking::experimental` module
//! documentation.

#![no_implicit_prelude]
#![allow(dead_code)] // the test crate reads this file too, and not `main`
use ::machines::mtd::prelude::*;

use ::machines::mtd::convert::Infallible;
use ::machines::mtd::execution::Strict;
use ::machines::mtd::iter::once;
use ::machines::mtd::machines::{BlackboxMachine, MutatedBy};
use ::machines::mtd::nonblocking::experimental::*;
use ::machines::mtd::ops::ControlFlow::{self, Break, Continue};
use ::machines::mtd::push_based::{ended, Faucet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Supplier(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ms(pub u64);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Down;

protocol! {
    #[derive(Clone, Debug, PartialEq)] pub enum Req;
    #[derive(Clone, Debug, PartialEq)] pub enum Got;
    pub trait Market {
        query Quote(Supplier) -> (Supplier, Result<u64, Down>) = quote;
        query Timer(Ms) -> Ms = timer;
    }
}

/// The best price so far; done at the timer, or when every supplier has answered.
pub struct BestQuote {
    suppliers: u32,
    deadline: Ms,
    timer_first: bool,
    answered: u32,
    best: Option<(Supplier, u64)>,
}
impl BestQuote {
    pub fn new(suppliers: u32, deadline: Ms) -> Self {
        BestQuote {
            suppliers,
            deadline,
            timer_first: false,
            answered: 0,
            best: None,
        }
    }
    /// Ask for the timer before the quotes (it changes nothing in a race; see the tests).
    pub fn timer_first(mut self) -> Self {
        self.timer_first = true;
        self
    }
}
pub enum Ev {
    Begin,
    Got(Got),
}
impl From<Got> for Ev {
    fn from(g: Got) -> Ev {
        Ev::Got(g)
    }
}
impl BlackboxMachine<Ev> for BestQuote {
    type Yields = Vec<Req>;
    type Footnote = Option<(Supplier, u64)>;
    type Contract = Strict; // which answer came first is the answer
    fn step(&mut self, ev: Ev) -> ControlFlow<(), Vec<Req>> {
        match ev {
            Ev::Begin => {
                let quotes = (1..=self.suppliers).map(|n| Req::Quote(Supplier(n)));
                let timer = Req::Timer(self.deadline);
                let asked: Vec<Req> = if self.timer_first {
                    once(timer).chain(quotes).collect()
                } else {
                    quotes.chain(once(timer)).collect()
                };
                Continue(asked)
            }
            Ev::Got(Got::Timer(_)) => Break(()),
            Ev::Got(Got::Quote((s, price))) => {
                self.answered += 1;
                if let Ok(p) = price {
                    self.best = Some(
                        self.best
                            .map_or((s, p), |b| if p < b.1 { (s, p) } else { b }),
                    );
                }
                if self.answered == self.suppliers {
                    Break(())
                } else {
                    Continue(Vec::new())
                }
            }
        }
    }
    fn end(self) -> Self::Footnote {
        self.best
    }
    fn end_boxed(self: Box<Self>) -> Self::Footnote {
        self.best
    }
}

/// A column of a [`Table`], drawn from the generator once per slot, in slot order.
struct Drawn<T, F>(Rng, Vec<T>, F);
impl<T, F: Fn(&mut Rng) -> T> MutatedBy<u32> for Drawn<T, F> {
    // Each draw moves the generator, so the column depends on the order of the slots and on
    // how many there are: `Strict`. A range gives each slot once, in order.
    type Contract = Strict;
    type Error = Infallible;
    fn try_eat(&mut self, _slot: u32) -> Result<(), Infallible> {
        let drawn = (self.2)(&mut self.0);
        self.1.eat(drawn);
        Ok(())
    }
}

/// A market of five: supplier `n` answers after `latency[n]` with `price[n]` (or is down).
pub struct Table {
    pub latency: Vec<u64>,
    pub price: Vec<Result<u64, Down>>,
}
impl Table {
    pub fn new(seed: u64) -> Self {
        let odd = |r: &mut Rng| 1 + 2 * r.below(200); // odd: never a tie with 200
        let Drawn(r, latency, _) = (0..=5u32).fold(Drawn(Rng::new(seed), vec![], odd));
        let up = |r: &mut Rng| {
            if r.below(6) == 0 {
                Err(Down)
            } else {
                Ok(100 + r.below(900))
            }
        };
        let Drawn(_, price, _) = (0..=5u32).fold(Drawn(r, vec![], up));
        Table { latency, price }
    }
    /// What the deadline gives: the best price among the suppliers that answered in time.
    /// Of two equal prices, it gives the one that came first.
    pub fn expected(&self, deadline: u64) -> Option<(Supplier, u64)> {
        (1..=5u32)
            .filter(|&n| self.latency[n as usize] < deadline)
            .filter_map(|n| self.price[n as usize].ok().map(|p| (Supplier(n), p)))
            .min_by_key(|&(s, p)| (p, self.latency[s.0 as usize]))
    }
}
impl Market for Table {
    fn quote(&self, s: Supplier) -> (Supplier, Result<u64, Down>) {
        (s, self.price[s.0 as usize])
    }
    fn timer(&self, ms: Ms) -> Ms {
        ms
    }
}
pub fn sim(t: &Table, seed: u64) -> Sim<&Table, Req> {
    let lat = t.latency.clone();
    Sim::new(t, seed, move |r: &Req, _| match r {
        Req::Quote(s) => lat[s.0 as usize],
        Req::Timer(Ms(ms)) => *ms,
    })
}

/// Live, recorded: answers in the order they came. The machine says it races (`Racing`), so
/// only a recorded run takes it.
pub fn recorded(t: &Table, seed: u64, log: &mut Log<Req, Got>) -> (Option<(Supplier, u64)>, u64) {
    let s = sim(t, seed);
    let clock = s.clock();
    let (logic, asks) = solo::<_, Ev, _>(Racing::start(BestQuote::new(5, Ms(200)), [Ev::Begin]));
    let best = ended::<_, (Seq, Got)>(
        Effects::recorded(
            s,
            asks,
            log,
            "the log keeps each answer in its arrival order, so a replay gives the same answer",
        )
        .pump_into(logic),
    );
    (best, clock.get())
}

plan! {
    /// The same logic as a plan. It starts the timer and every quote. Then it takes answers
    /// as they come, until the timer is the one that came.
    pub fn best_quote(n: u32, deadline: Ms) -> Option<(Supplier, u64)> in Req, Got {
        let timer: Handle<Ms> = spawn!(deadline);
        let quotes: Vec<Handle<Supplier>> = spawn!(1..=n, Supplier);
        call!(collect(timer, quotes, None))
    }

    /// Whichever comes first, the timer or a quote: a sum, matched whole. Both sides are
    /// lent (`&mut`), so both race again: a quote that wins leaves `quotes`.
    pub fn collect(
        mut timer: Handle<Ms>,
        mut quotes: Vec<Handle<Supplier>>,
        best: Option<(Supplier, u64)>,
    ) -> Option<(Supplier, u64)> in Req, Got {
        if quotes.is_empty() {
            return best;
        }
        match first!(&mut timer, &mut quotes) {
            Either::Left(_) => best,
            Either::Right((s, price)) => {
                let better = match (price, best) {
                    (Ok(p), Some((_, b))) if p >= b => best,
                    (Ok(p), _) => Some((s, p)),
                    (Err(_), _) => best,
                };
                call!(collect(timer, quotes, better))
            }
        }
    }
}

/// The plan, live and recorded.
pub fn recorded_plan(
    t: &Table,
    seed: u64,
    log: &mut Log<Req, Got>,
) -> (Option<(Supplier, u64)>, u64) {
    let s = sim(t, seed);
    let clock = s.clock();
    let (plans, asks) = Plans::start([((), best_quote::start(5, Ms(200)))]);
    let out = ended::<_, (Seq, Got)>(
        Effects::recorded(
            s,
            asks,
            log,
            "the log keeps each answer in its arrival order, so a replay gives the same answer",
        )
        .pump_into(plans),
    );
    (out[&()].as_ref().ok().copied().flatten(), clock.get())
}

fn main() {
    let t = Table::new(3);
    let mut log = Log::new();
    let (best, at) = recorded(&t, 0, &mut log);
    println!(
        "latencies {:?}\nprices {:?}",
        &t.latency[1..],
        &t.price[1..]
    );
    println!("best before 200 ms: {best:?}, decided at {at} ms");
    let again = replay(
        &log,
        solo::<_, Ev, _>(Racing::start(BestQuote::new(5, Ms(200)), [Ev::Begin])),
    );
    assert_eq!(again, Ok(best));
    println!("replayed from {} logged events: same", log.len());
}
