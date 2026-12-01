//! Where effects run: a sin bin ([`SinBin`]), "start this, give me the next finished". The
//! impure edge, not app state: what a bin holds is what the world has in hand.
//!
//! * [`Threads`]: each request on its own thread; arrivals in the order they finish.
//! * [`Inline`]: effects run at once on this thread, arrivals in an order [`Pick`] chooses on
//!   purpose, so a test can try many arrival orders.
//!
//! The loop that drives a bin is [`super::Effects`].

use std::collections::VecDeque;
use std::sync::mpsc;
use std::sync::Arc;

/// Where effects run. `next` waits for an arrival; `None` when nothing is outstanding.
pub trait SinBin<Req, Arr> {
    /// Start `req`; its arrival comes back from `next`.
    fn start(&mut self, req: Req);
    /// The next arrival, waiting for it; `None` when nothing is outstanding.
    fn next(&mut self) -> Option<Arr>;
    /// Tells the bin, on a best effort, that the loop no longer wants `req`. `true`: `req` does
    /// not run, or `next` does not give its answer. `false` (the default): it may still run,
    /// and its answer may still come.
    fn cancel(&mut self, _req: &Req) -> bool {
        false
    }
}

/// Each request runs on its own thread; arrivals come in the order they finish.
pub struct Threads<Req, Arr> {
    run: Arc<dyn Fn(Req) -> Arr + Send + Sync>,
    tx: mpsc::Sender<Arr>,
    rx: mpsc::Receiver<Arr>,
    outstanding: usize,
}
impl<Req: Send + 'static, Arr: Send + 'static> Threads<Req, Arr> {
    /// A bin that runs each request with `run` on a thread of its own.
    pub fn new(run: impl Fn(Req) -> Arr + Send + Sync + 'static) -> Self {
        let (tx, rx) = mpsc::channel();
        Threads {
            run: Arc::new(run),
            tx,
            rx,
            outstanding: 0,
        }
    }
}
impl<Req: Send + 'static, Arr: Send + 'static> SinBin<Req, Arr> for Threads<Req, Arr> {
    fn start(&mut self, req: Req) {
        let (run, tx) = (self.run.clone(), self.tx.clone());
        self.outstanding += 1;
        std::thread::spawn(move || {
            let _ = tx.send(run(req));
        });
    }
    fn next(&mut self) -> Option<Arr> {
        if self.outstanding == 0 {
            return None;
        }
        self.outstanding -= 1;
        self.rx.recv().ok()
    }
}

/// Which finished effect arrives next, for an [`Inline`] sin bin. The schedule is chosen on
/// purpose, so a test can try many arrival orders on one thread.
#[derive(Clone, Copy)]
pub enum Pick {
    /// In the order started.
    Fifo,
    /// Newest first: the worst case for anything that depends on order.
    Lifo,
    /// In an order a seed picks.
    Seeded(u64),
}
/// Effects run at once, on this thread; the arrival order is `pick`'s.
pub struct Inline<Req, Arr, F> {
    run: F,
    done: VecDeque<Arr>,
    pick: Pick,
    of: core::marker::PhantomData<fn(Req)>,
}
impl<Req, Arr, F: FnMut(Req) -> Arr> Inline<Req, Arr, F> {
    /// A bin that runs each request with `run` at once, and gives arrivals in `pick`'s order.
    pub fn new(run: F, pick: Pick) -> Self {
        Inline {
            run,
            done: VecDeque::new(),
            pick,
            of: core::marker::PhantomData,
        }
    }
}
impl<Req, Arr, F: FnMut(Req) -> Arr> SinBin<Req, Arr> for Inline<Req, Arr, F> {
    #[inline]
    fn start(&mut self, req: Req) {
        let arr = (self.run)(req);
        self.done.push_back(arr);
    }
    #[inline]
    fn next(&mut self) -> Option<Arr> {
        match &mut self.pick {
            Pick::Fifo => self.done.pop_front(),
            Pick::Lifo => self.done.pop_back(),
            Pick::Seeded(s) => {
                if self.done.is_empty() {
                    return None;
                }
                *s = s
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                let at = (*s >> 33) as usize % self.done.len();
                self.done.swap_remove_back(at)
            }
        }
    }
}
