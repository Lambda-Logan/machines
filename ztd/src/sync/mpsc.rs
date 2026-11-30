//! # `mpsc` — std's channels, read as streams with contracts
//!
//! A channel is written to and then drained: senders on any thread put items in, and the
//! receiver reads them out. Each sent item is received once (std delivers exactly once), and
//! each sender's items keep their order, but items from different senders arrive in the order
//! of a race, and a [`Sender`] is `Clone`, so nothing here can see how many senders there
//! are. What is true of every channel, then: every item once, in no promised order, and it
//! ends when every sender is gone, which may not happen. That is what [`Receiver`] provides.
//!
//! std's own `Receiver` gets no contract: no std type that is written to does. These are
//! std's, with the same methods, and `into_std` leaves the contract behind.
//!
//! | method | what it gives |
//! |---|---|
//! | `recv`, `try_recv`, `recv_timeout` | one item by hand, as it arrived |
//! | `iter`, `into_iter`, `&receiver` | every item once, in no promised order, until every sender is gone (may end) |
//! | `try_iter` | the same, until nothing is waiting (may end: a fast sender can keep it going) |
//!
//! A count does not need an order:
//! ```
//! use ztd::{fold::count, machines::Machine, sync::mpsc::channel};
//! let (tx, rx) = channel();
//! let other = tx.clone();
//! std::thread::spawn(move || other.send(1u32).unwrap()).join().unwrap();
//! tx.send(2).unwrap();
//! drop(tx);
//! assert_eq!(count().fold_wrapped(rx), Some(2));
//! ```
//! A list built from a channel has no first item, since which item came first was a race:
//! ```compile_fail
//! use ztd::{sync::mpsc::channel, vec::Vec};
//! let (tx, rx) = channel::<u32>();
//! drop(tx);
//! Vec::from_stream(rx).first();
//! ```

use affine_cat::execution::*;
use affine_cat::iter::IntoIterator;
use std::sync::mpsc as std_mpsc;
use std::time::Duration;

pub use std_mpsc::{RecvError, RecvTimeoutError, SendError, TryRecvError, TrySendError};

/// What a channel gives: every item once, in no promised order; it ends when every sender is
/// gone.
pub type Arrivals = Provides<RepeatsMatter, AnyOrder, EndsOrStalls, CanExitEarly>;

/// Every item, until every sender is gone.
pub type Iter<'a, T> = affine_cat::iter::Iter<std_mpsc::Iter<'a, T>, Arrivals>;
/// Every item waiting now.
pub type TryIter<'a, T> = affine_cat::iter::Iter<std_mpsc::TryIter<'a, T>, Arrivals>;
/// Every item, until every sender is gone, the receiver taken.
pub type IntoIter<T> = affine_cat::iter::Iter<std_mpsc::IntoIter<T>, Arrivals>;

/// The one claim this module makes, made once: std delivers every sent item exactly once,
/// and the senders race, so nothing is said of order; the stream ends when every sender is
/// gone, which may not happen.
fn arrivals<I: core::iter::IntoIterator>(
    items: I,
) -> affine_cat::iter::Iter<I::IntoIter, Arrivals> {
    affine_cat::iter::declare::<Arrivals, _>(
        items,
        "std's channel gives each sent item once (no retries), in an order no reader can rely on \
         (senders race); it ends when every sender is gone, which may not happen",
    )
}

/// A channel without a bound: std's `channel`.
pub fn channel<T>() -> (Sender<T>, Receiver<T>) {
    let (tx, rx) = std_mpsc::channel();
    (Sender(tx), Receiver(rx))
}
/// A channel that holds at most `bound` items: std's `sync_channel`.
pub fn sync_channel<T>(bound: usize) -> (SyncSender<T>, Receiver<T>) {
    let (tx, rx) = std_mpsc::sync_channel(bound);
    (SyncSender(tx), Receiver(rx))
}

/// The sending half of a [`channel`]: std's `Sender`.
pub struct Sender<T>(std_mpsc::Sender<T>);
impl<T> Sender<T> {
    /// Send an item; it fails if the receiver is gone.
    pub fn send(&self, t: T) -> Result<(), SendError<T>> {
        self.0.send(t)
    }
    /// The std value.
    pub fn into_std(self) -> std_mpsc::Sender<T> {
        self.0
    }
}

/// The sending half of a [`sync_channel`]: std's `SyncSender`.
pub struct SyncSender<T>(std_mpsc::SyncSender<T>);
impl<T> SyncSender<T> {
    /// Send an item, waiting for room; it fails if the receiver is gone.
    pub fn send(&self, t: T) -> Result<(), SendError<T>> {
        self.0.send(t)
    }
    /// Send an item if there is room now.
    pub fn try_send(&self, t: T) -> Result<(), TrySendError<T>> {
        self.0.try_send(t)
    }
    /// The std value.
    pub fn into_std(self) -> std_mpsc::SyncSender<T> {
        self.0
    }
}

/// The receiving half of a channel: std's `Receiver`, read as a stream that provides
/// [`Arrivals`]. See the module docs.
pub struct Receiver<T>(std_mpsc::Receiver<T>);

/// Another sender to the same channel, whatever the items are, as std's.
impl<T> Clone for Sender<T> {
    fn clone(&self) -> Self {
        Sender(self.0.clone())
    }
}
/// Another sender to the same channel, as std's.
impl<T> Clone for SyncSender<T> {
    fn clone(&self) -> Self {
        SyncSender(self.0.clone())
    }
}
/// Shows the channel's end, not its items, as std's.
impl<T> std::fmt::Debug for Sender<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}
/// As for `Sender`.
impl<T> std::fmt::Debug for SyncSender<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}
/// As for `Sender`.
impl<T> std::fmt::Debug for Receiver<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}
impl<T> Receiver<T> {
    /// The next item, waiting for one; it fails once every sender is gone.
    pub fn recv(&self) -> Result<T, RecvError> {
        self.0.recv()
    }
    /// The next item if one is waiting.
    pub fn try_recv(&self) -> Result<T, TryRecvError> {
        self.0.try_recv()
    }
    /// The next item, waiting at most `timeout`.
    pub fn recv_timeout(&self, timeout: Duration) -> Result<T, RecvTimeoutError> {
        self.0.recv_timeout(timeout)
    }
    /// Every item, until every sender is gone.
    pub fn iter(&self) -> Iter<'_, T> {
        arrivals(self.0.iter())
    }
    /// Every item waiting now.
    pub fn try_iter(&self) -> TryIter<'_, T> {
        arrivals(self.0.try_iter())
    }
    /// The std value. It carries no contract.
    pub fn into_std(self) -> std_mpsc::Receiver<T> {
        self.0
    }
}
impl<T> IntoIterator for Receiver<T> {
    type Item = T;
    type Contract = Arrivals;
    type IntoIter = IntoIter<T>;
    fn into_iter(self) -> IntoIter<T> {
        arrivals(self.0)
    }
}
impl<'a, T> IntoIterator for &'a Receiver<T> {
    type Item = T;
    type Contract = Arrivals;
    type IntoIter = Iter<'a, T>;
    fn into_iter(self) -> Iter<'a, T> {
        self.iter()
    }
}

// The tests are application code: the lints the library is exempt from apply to them.
#[cfg(test)]
#[warn(clippy::disallowed_methods, clippy::disallowed_types)]
mod tests {
    use super::*;
    use affine_cat::fold::{sum, Sum};
    use affine_cat::machines::Machine;

    #[test]
    fn every_item_once_from_every_sender() {
        let (tx, rx) = channel();
        let senders = [tx.clone(), tx];
        let handles = senders.map(|tx| std::thread::spawn(move || tx.send(5u32).unwrap()));
        let _ = handles.map(|h| h.join().unwrap());
        assert_eq!(sum().fold_wrapped(&rx), Some(Sum(10)));
        let (tx, rx) = sync_channel(1);
        tx.try_send(3u8).unwrap();
        assert!(tx.try_send(4).is_err());
        assert_eq!(
            (rx.try_recv(), sum().fold_wrapped(rx.try_iter())),
            (Ok(3), None)
        );
        drop(tx);
        assert!(rx.recv().is_err());
    }

    /// Like std's, the ends are `Clone` and `Debug` whatever the items are.
    #[test]
    fn ends_clone_and_show_for_any_item() {
        struct Opaque;
        let (tx, rx) = channel::<Opaque>();
        let (sync, _) = sync_channel::<Opaque>(0);
        let shown = std::format!("{:?} {:?} {:?}", tx.clone(), sync.clone(), rx);
        assert!(shown.contains("Sender") && shown.contains("Receiver"));
    }
}
