//! # `slots` — a fixed-length table addressed by index
//!
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::slots::Slots;
//! let mut s: Slots<char> = vec!['a', 'b', 'c'].into_iter().collect(); // position i: the i-th item
//! s[1] = 'B'; // a write by position
//! assert_eq!(s[1], 'B');
//! ```
//!
//! std's `Vec` is two containers under one name. This table separates them, and the rest of
//! this page follows it.
//!
//! | | sequence (`Vec<T, G>`) | slots (`Slots<T>`) |
//! |---|---|---|
//! | what a position is | where an item arrived | a key of the table |
//! | reading gives | `G`: what filled it | each position once, in index order |
//! | `len`, `get`, `[i]` | what `G` counts and orders | always: each states a fact about positions |
//! | `[i] = x`, `get_mut`, `swap`, `split_at_mut` | only if it claims nothing | always: no claim is about a value |
//! | `push`, `pop`, `truncate` | only if it claims nothing | not offered: growth is the limit this module states |
//! | `insert(i, x)`, `remove(i)`, `retain`, `dedup`, `drain(range)` | only if it claims nothing | never: each renumbers every later position |
//!
//! * A **sequence** holds a stream as it arrived: its order is its content. That is
//!   [`crate::collections::Vec`]: it carries the contract of what filled it, and a hand
//!   writes into it only where it claims nothing ([`crate::execution::ByHand`]).
//! * **Slots** are a map from the positions `0..len` to values, and a position is a key of
//!   that map. That is [`Slots`]. Its claims are about its positions, and no write to a
//!   value makes one of them false. So it is open to the writes a
//!   [`crate::collections::BTreeMap`] is open to (`get_mut`, `values_mut`, `insert`).
//!
//! ## What reading provides, and what a write keeps
//! Reading slots gives each position once, in index order: [`Plain`]. That holds whatever
//! was written, and in whatever order, because the order read is the order of the positions.
//! A write keeps the length, and it keeps every other position. It can destroy what was
//! true of the values as a whole. Examples are that they were sorted, all different, a heap,
//! or the keys of an array map. So slots claim nothing of
//! that kind, and `Slots` does not turn into a sorted or a deduplicated `Vec` without
//! sorting or deduplicating.
//!
//! ## Where the positions come from
//! `enumerate` pairs an item with its position, and it requires every item once, in order
//! ([`crate::machines::Enumerate`]). So the crate builds slots only where that holds.
//! [`Slots::from`] of an array is not offered, as for [`crate::collections::Vec`]. Use
//! [`Slots::tabulate`], [`Slots::filled`], `collect`, or a `Vec` that has positions. A `Vec`
//! that claims no order has no positions to pair. A std `Vec` comes in only with a claim
//! ([`Slots::declare`]), as it does into a `Vec`.
//!
//! ## The limit: growth is not settled
//! What this module offers is a slot array of fixed length. That is a limit, and this is
//! what it costs. A push or a pop of the last position renumbers no other position.
//!
//! The structures that grow by position require a law on the positions written. Examples are a
//! slab's free list, a priority queue's index and a regex's thread sets. The law is something like
//! a map whose new key is at most one past the last. Whether that law is a clause of the contract
//! or a type of its own is not decided. Until it is decided, a structure that grows holds its slots
//! at the largest size it needs, or rebuilds them.
//!
//! ## Writing as folding
//! * `(position, value)` pairs overwrite (`pairs.fold(slots.overwrites())`). At one position
//!   the last write wins. Across positions the order does not matter. That is the need std's
//!   maps state.
//! * `(position, item)` pairs are folded into the state held at that position
//!   (`items.fold(slots.slots_mut())`, [`MutatedBy`]). Each position holds a state, as each
//!   value of a map of summaries does.
//! * [`Swap`]s act in turn. Transpositions do not commute, so they need an order, and each
//!   undoes itself, so they need no retries. The transpositions of one involution are
//!   disjoint, and they do commute: [`SlotsMut::apply_involution`] takes the involution
//!   itself.
//!
//! ## Laws
//! Each statement above rests on a proof in `agda/`, in the module `Slots`.
//!
//! * Reading gives each position once, in index order: `Slots.read-in-index-order`.
//! * A write keeps the length and every other position: `Slots.frame`.
//! * Writes at different positions commute, and at one position the last write wins:
//!   `Slots.write-commute`, `Slots.write-last-wins`.
//! * A write can destroy what was true of the values as a whole. Two closed examples show
//!   it: `Slots.write-breaks-sorted`, `Slots.write-breaks-distinct`.
//! * The transpositions of one involution commute, and applying an involution twice gives
//!   back the value: `Slots.act-involution`, `Slots.act-commute`.
//!
//! ## Refusals
//! No position is renumbered, and no hand adds one:
//! ```compile_fail,E0599
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::slots::Slots;
//! let mut s = Slots::filled(0u8, 3);
//! s.insert(0, 1);
//! ```
//! ```compile_fail,E0599
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::slots::Slots;
//! let mut s = Slots::filled(0u8, 3);
//! s.push(1);
//! ```
//! ```compile_fail,E0599
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::slots::Slots;
//! let mut s = Slots::filled(0u8, 3);
//! s.remove(0);
//! ```
//! A `Vec` that claims no order has no positions to pair:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{execution::ByHand, slots::Slots};
//! let mut v: Vec<u8, ByHand> = Vec::new();
//! v.push(1);
//! let s = Slots::from(v);
//! ```
//! nor has a stream in no declared order:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{iter::from_std, slots::Slots};
//! let s: Slots<u8> = from_std([1u8, 2]).collect();
//! ```
//! A std `Vec` comes in only with a claim:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::slots::Slots;
//! let s = Slots::from(::std::vec![1u8, 2]);
//! ```
//! The compiler rejects transpositions in no declared order:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{execution::*, iter::declare, slots::{Slots, Swap}};
//! let mut s = Slots::tabulate(4, |i| i);
//! let swaps = declare::<Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>, _>([Swap(0, 1), Swap(1, 2)], "a literal array, each item once in its written order: `AnyOrder` is weaker");
//! swaps.fold(s.slots_mut());
//! ```
//! and so are overwrites whose order at one position is not declared:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{iter::from_std, slots::Slots};
//! let mut s = Slots::filled(0u8, 2);
//! from_std([(0usize, 1u8), (0, 2)]).fold(s.overwrites());
//! ```

use crate::execution::*;
use crate::iter::{drain, IntoIterator, Iter, Iterator};
use crate::machines::{HasUnit, MutatedBy};
use core::convert::Infallible;
use core::ops::ControlFlow::Continue;
use core::ops::{Index, IndexMut};

/// Slots: a value at each position `0..len`. See the module docs.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct Slots<T>(alloc::vec::Vec<T>);

/// The slots of a slice someone else holds, as a state: positions to read and to write. No
/// stream is read from them, so adopting a slice claims nothing.
pub struct SlotsMut<'a, T>(&'a mut [T]);

/// The transposition of two positions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Swap(pub usize, pub usize);

impl<T> Slots<T> {
    /// No positions.
    pub fn new() -> Self {
        Slots(alloc::vec::Vec::new())
    }
    /// `n` positions, each a copy of `x`. A copy is for another reader, so `x` is
    /// [`crate::base::Wysiwyg`], as for `vec![x; n]`.
    pub fn filled(x: T, n: usize) -> Self
    where
        T: Clone + crate::base::Wysiwyg,
    {
        Slots(alloc::vec![x; n])
    }
    /// `n` positions, position `i` holding `f(i)`.
    ///
    /// # Laws
    /// Slots are functions from positions: `tabulate` and reading by position undo each
    /// other. Proved in `agda/`: `Slots.naperian-1`, `Slots.naperian-2`.
    pub fn tabulate(n: usize, f: impl Fn(usize) -> T) -> Self {
        Slots(Iterator::map(0..n, f).collect())
    }
    /// A std `Vec`, with the claim that its positions are the keys of the slots.
    ///
    /// A claim: `lawful_reasoning` records why the order of `items` is content, and not an
    /// arrival order from something that declared no order. As for
    /// [`crate::iter::declare`].
    pub fn declare(items: alloc::vec::Vec<T>, lawful_reasoning: &'static str) -> Self {
        crate::iter::claimed(lawful_reasoning);
        Slots(items)
    }
    /// The number of positions.
    pub fn len(&self) -> usize {
        self.0.len()
    }
    /// Whether there are no positions.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    /// The value at a position, if there is one.
    pub fn get(&self, i: usize) -> Option<&T> {
        self.0.get(i)
    }
    /// The value at a position, to write.
    ///
    /// # Laws
    /// Position `i` is a lens: a reader and a writer of one part that fit together. Reading
    /// a value after writing it gives that value back. Writing back a value that was read
    /// changes nothing. Of two writes at one position, the last one wins. Proved in `agda/`:
    /// `Slots.get-put`, `Slots.put-get`, `Slots.put-put`.
    pub fn get_mut(&mut self, i: usize) -> Option<&mut T> {
        self.0.get_mut(i)
    }
    /// Exchange the values at two positions. It panics past the end, as std's does.
    pub fn swap(&mut self, i: usize, j: usize) {
        self.0.swap(i, j)
    }
    /// Read the positions in index order.
    pub fn iter(&self) -> Iter<core::slice::Iter<'_, T>, Plain> {
        Iter::new(self.0.iter())
    }
    /// The values, to write, read as `iter` reads them: as a map's `values_mut`.
    pub fn iter_mut(&mut self) -> Iter<core::slice::IterMut<'_, T>, Plain> {
        Iter::new(self.0.iter_mut())
    }
    /// These slots as a state that writes act on.
    pub fn slots_mut(&mut self) -> SlotsMut<'_, T> {
        SlotsMut(&mut self.0)
    }
    /// The positions before `mid` and those from `mid`, apart: a write to one half does not
    /// change the other. The second half's positions are numbered from 0 again.
    ///
    /// # Laws
    /// A write keeps the length and every other position, so the two halves are independent.
    /// Proved in `agda/`: `Slots.frame`.
    pub fn split_at_mut(&mut self, mid: usize) -> (SlotsMut<'_, T>, SlotsMut<'_, T>) {
        let (a, b) = self.0.split_at_mut(mid);
        (SlotsMut(a), SlotsMut(b))
    }
    /// The slots as a `Vec` in index order, with the list contract.
    pub fn into_vec(self) -> crate::collections::Vec<T> {
        self.into_iter().collect()
    }
    /// The std value. It carries no contract.
    pub fn into_std(self) -> alloc::vec::Vec<T> {
        self.0
    }
}

impl<T> Index<usize> for Slots<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        &self.0[i]
    }
}
impl<T> IndexMut<usize> for Slots<T> {
    fn index_mut(&mut self, i: usize) -> &mut T {
        &mut self.0[i]
    }
}
impl<T: core::fmt::Debug> core::fmt::Debug for Slots<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.0.fmt(f)
    }
}
impl<T: crate::base::Wysiwyg> crate::base::Wysiwyg for Slots<T> {}

/// A `Vec` whose positions mean something (each item once, in order): its positions become
/// the keys of the slots.
impl<T, G: Clauses + Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>>
    From<crate::collections::Vec<T, G>> for Slots<T>
{
    fn from(v: crate::collections::Vec<T, G>) -> Self {
        Slots(v.into_std())
    }
}

impl<T> IntoIterator for Slots<T> {
    type Item = T;
    type Contract = Plain;
    type IntoIter = Iter<alloc::vec::IntoIter<T>, Plain>;
    fn into_iter(self) -> Self::IntoIter {
        Iter::new(core::iter::IntoIterator::into_iter(self.0))
    }
}
impl<'a, T> IntoIterator for &'a Slots<T> {
    type Item = &'a T;
    type Contract = Plain;
    type IntoIter = Iter<core::slice::Iter<'a, T>, Plain>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<'a, T> IntoIterator for &'a mut Slots<T> {
    type Item = &'a mut T;
    type Contract = Plain;
    type IntoIter = Iter<core::slice::IterMut<'a, T>, Plain>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

/// The builder of slots: position `i` is the `i`th arrival, so it needs every item once, in
/// order, as `enumerate` does. `collect` fills it from one stream, and checks that.
///
/// It is public because [`FromIterator::Builder`](crate::iter::FromIterator::Builder) names
/// it. A hand can fill it with `eat`. To seal it, `FromIterator::seal` takes a
/// [`Sealed`](crate::sealing::Sealed), which the crate gives to an impl. Outside an impl, a
/// `Sealed` is a claim with its reason (boundary 1 in `HAZARDS.md`). To claim an order for
/// slots filled outside the contracts, use [`Slots::declare`].
pub struct SlotsBuilder<T>(alloc::vec::Vec<T>);
impl<T> HasUnit for SlotsBuilder<T> {
    fn unit() -> Self {
        SlotsBuilder(alloc::vec::Vec::new())
    }
}
impl<T> MutatedBy<T> for SlotsBuilder<T> {
    type Contract = Strict;
    type Error = Infallible;
    fn try_eat(&mut self, t: T) -> Result<(), Infallible> {
        self.0.push(t);
        Ok(())
    }
}
impl<T> crate::iter::FromIterator<T> for Slots<T> {
    type Builder = SlotsBuilder<T>;
    fn seal(built: Result<SlotsBuilder<T>, Infallible>, _: crate::sealing::Sealed<'_>) -> Self {
        match built {
            Ok(named) => Slots(named.0),
            Err(never) => match never {},
        }
    }
}
/// Slots as a state that `(position, value)` pairs overwrite ([`Slots::overwrites`]): the
/// last write at a position wins, as in a map built from pairs. It panics past the end, as
/// `[i] = x` does. It requires a [`Last`](crate::fold::Last) per position. Each position's
/// writes come in a consistent order, and a retried write in place changes nothing. The
/// positions may come in any order.
pub struct Overwrites<'a, T>(&'a mut [T]);
impl<T> MutatedBy<(usize, T)> for Overwrites<'_, T> {
    type Contract = Keyed<<crate::fold::Last<()> as MutatedBy<()>>::Contract>;
    type Error = Infallible;
    fn try_eat(&mut self, (i, t): (usize, T)) -> Result<(), Infallible> {
        self.0[i] = t;
        Ok(())
    }
}
impl<T> Slots<T> {
    /// These slots as a state that `(position, value)` pairs overwrite: std's `extend` of
    /// pairs is `pairs.fold(slots.overwrites())`.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::slots::Slots;
    /// let mut s = Slots::filled(0u8, 2);
    /// let _ = vec![(1usize, 7u8), (0, 1), (1, 9)].into_iter().fold(s.overwrites());
    /// assert_eq!((s[0], s[1]), (1, 9));
    /// ```
    pub fn overwrites(&mut self) -> Overwrites<'_, T> {
        Overwrites(&mut self.0)
    }
}

impl<'a, T> SlotsMut<'a, T> {
    /// The slots of a slice. No stream is read from them, so this claims nothing.
    pub fn new(slice: &'a mut [T]) -> Self {
        SlotsMut(slice)
    }
    /// The number of positions.
    pub fn len(&self) -> usize {
        self.0.len()
    }
    /// Whether there are no positions.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    /// The value at a position, if there is one.
    pub fn get(&self, i: usize) -> Option<&T> {
        self.0.get(i)
    }
    /// The value at a position, to write.
    pub fn get_mut(&mut self, i: usize) -> Option<&mut T> {
        self.0.get_mut(i)
    }
    /// Exchange the values at two positions.
    pub fn swap(&mut self, i: usize, j: usize) {
        self.0.swap(i, j)
    }
    /// The same slots, for a shorter time.
    pub fn reborrow(&mut self) -> SlotsMut<'_, T> {
        SlotsMut(self.0)
    }
    /// The positions before `mid` and those from `mid`, apart.
    pub fn split_at_mut(self, mid: usize) -> (SlotsMut<'a, T>, SlotsMut<'a, T>) {
        let (a, b) = self.0.split_at_mut(mid);
        (SlotsMut(a), SlotsMut(b))
    }
    /// Apply an involution of the positions (`sigma(sigma(i)) == i`): position `i` and
    /// position `sigma(i)` exchange values. Its transpositions are disjoint, so their order
    /// does not matter, and applying it twice changes nothing. In debug builds it checks
    /// that `sigma` is an involution.
    ///
    /// # Laws
    /// The transpositions of one involution commute, and applying the involution twice gives
    /// back the value. Proved in `agda/`: `Slots.act-involution`, `Slots.act-commute`.
    pub fn apply_involution(&mut self, sigma: impl Fn(usize) -> usize) {
        let slots = &mut *self.0;
        let _ = drain(&mut IntoIterator::into_iter(0..slots.len()), |i| {
            let j = sigma(i);
            debug_assert_eq!(sigma(j), i, "not an involution at {i}");
            if i < j {
                slots.swap(i, j)
            }
            Continue(())
        });
    }
}
impl<T> Index<usize> for SlotsMut<'_, T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        &self.0[i]
    }
}
impl<T> IndexMut<usize> for SlotsMut<'_, T> {
    fn index_mut(&mut self, i: usize) -> &mut T {
        &mut self.0[i]
    }
}

/// Transpositions act in turn: they do not commute, and each undoes itself, so a stream of
/// them needs every item once, in order.
impl<T> MutatedBy<Swap> for SlotsMut<'_, T> {
    type Contract = Strict;
    type Error = Infallible;
    fn try_eat(&mut self, Swap(i, j): Swap) -> Result<(), Infallible> {
        self.0.swap(i, j);
        Ok(())
    }
}
/// Each position holds a state: the state at position `i` takes the items paired with `i`.
/// Within a position it needs what one state needs. Across positions it needs nothing. A map
/// of summaries works the same way. It panics past the end, as `[i]` does.
///
/// The positions' items may interleave in any order, so each state must be a state of its
/// own: [`Wysiwyg`](crate::base::Wysiwyg), with nothing shared between two positions.
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, slots::SlotsMut};
/// use ::machines::mtd::{cell::Cell, convert::Infallible, rc::Rc};
/// struct Digits(Rc<Cell<u32>>);
/// impl MutatedBy<u32> for Digits {
///     type Contract = Strict;
///     type Error = Infallible;
///     fn try_eat(&mut self, d: u32) -> Result<(), Infallible> { self.0.set(self.0.get() * 10 + d); Ok(()) }
/// }
/// let shared = Rc::new(Cell::new(0));
/// let mut slots = [Digits(Rc::clone(&shared)), Digits(shared)];
/// // error: `Digits` must show only what it holds: nothing seen through `&` may change
/// vec![(0usize, 1u32), (1, 2)].into_iter().fold(SlotsMut::new(&mut slots));
/// ```
///
/// The items must be [`Wysiwyg`](crate::base::Wysiwyg) too. A state that holds no cell can still write through a cell
/// in its item, and two items can share that cell:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, slots::SlotsMut};
/// use ::machines::mtd::{cell::Cell, convert::Infallible, rc::Rc};
/// struct Last(u32);
/// impl Wysiwyg for Last {}
/// impl HasUnit for Last {
///     fn unit() -> Self { Last(0) }
/// }
/// impl MutatedBy<(Rc<Cell<u32>>, u32)> for Last {
///     type Contract = Strict;
///     type Error = Infallible;
///     fn try_eat(&mut self, (cell, d): (Rc<Cell<u32>>, u32)) -> Result<(), Infallible> {
///         cell.set(cell.get() * 10 + d);
///         self.0 = cell.get();
///         Ok(())
///     }
/// }
/// let shared = Rc::new(Cell::new(0));
/// let mut slots = [Last(0), Last(0)];
/// let items = vec![(0usize, (Rc::clone(&shared), 1u32)), (1, (shared, 2))];
/// // error: `Rc<Cell<u32>>` must show only what it holds: nothing seen through `&` may change
/// items.into_iter().fold(SlotsMut::new(&mut slots));
/// ```
impl<X: crate::base::Wysiwyg, S: MutatedBy<X> + crate::base::Wysiwyg> MutatedBy<(usize, X)>
    for SlotsMut<'_, S>
{
    type Contract = Keyed<S::Contract>;
    type Error = S::Error;
    fn try_eat(&mut self, (i, x): (usize, X)) -> Result<(), S::Error> {
        self.0[i].try_eat(x)
    }
}

// The tests are application code: the lints the library is exempt from apply to them.
#[cfg(test)]
#[warn(clippy::disallowed_methods, clippy::disallowed_types)]
mod tests {
    use super::*;
    use crate::fold::{count, sum, Sum};
    use crate::iter::{declare, unfold, Iterator};
    use crate::machines::Machine;
    // A crossing to std: std's map is the model the slots are checked against.
    #[allow(clippy::disallowed_types)]
    type Model<K, V> = alloc::collections::BTreeMap<K, V>;

    // ---- the laws of `Slots.agda`, on the real type ----

    #[test]
    fn a_position_is_a_lens_and_writes_apart_commute() {
        let s = Slots::tabulate(4, |i| i * 10);
        // `Slots.get-put`, `Slots.put-get`, `Slots.put-put`
        let mut a = s.clone();
        a[2] = s[2];
        assert_eq!(a, s);
        a[2] = 7;
        assert_eq!(a[2], 7);
        let mut b = s.clone();
        b[2] = 99;
        b[2] = 7;
        assert_eq!(a, b);
        // frame, and writes at different positions commute
        assert_eq!((a[0], a[1], a[3]), (s[0], s[1], s[3]));
        let (mut x, mut y) = (s.clone(), s.clone());
        x[0] = 1;
        x[3] = 2;
        y[3] = 2;
        y[0] = 1;
        assert_eq!(x, y);
    }

    #[test]
    fn reading_is_positions_in_index_order_whatever_was_written() {
        let mut s = Slots::filled(0u32, 4);
        // written back to front
        let _ = crate::vec![(3usize, 4u32), (2, 3), (1, 2), (0, 1)]
            .into_iter()
            .fold(s.overwrites());
        // positions are names, so `enumerate` (which needs every item once, in order) is fine
        let seen: crate::collections::Vec<(usize, u32)> = s.iter().copied().enumerate().collect();
        assert_eq!(seen, crate::vec![(0, 1), (1, 2), (2, 3), (3, 4)]);
        assert_eq!(count().fold(&s), 4);
        assert_eq!(s.iter().first(), Some(&1));
    }

    #[test]
    fn overwrites_in_any_order_across_positions_last_wins_within_one() {
        // A map's pairs: keys in no declared order, one value per key.
        let by_key: crate::collections::BTreeMap<usize, char> =
            crate::vec![(2usize, 'c'), (0, 'a'), (1, 'b')]
                .into_iter()
                .collect();
        let mut s = Slots::filled('?', 3);
        let _ = by_key.into_iter().fold(s.overwrites());
        assert_eq!(s.into_std(), ['a', 'b', 'c']);
        let mut s = Slots::filled(0u8, 1);
        let _ = crate::vec![(0usize, 1u8), (0, 2)]
            .into_iter()
            .fold(s.overwrites());
        assert_eq!(s[0], 2);
    }

    #[test]
    fn a_slot_is_a_small_state() {
        // column sums: position `i` eats the items paired with `i`
        let mut columns = Slots::filled(Sum(0u32), 2);
        let cells = crate::vec![(0usize, 1u32), (1, 2), (0, 3), (1, 4)];
        cells.into_iter().fold(columns.slots_mut());
        assert_eq!(columns.into_std(), [Sum(4), Sum(6)]);
    }

    /// `Slots<T>` is a `BTreeMap<usize, T>` whose keys are `0..len`: every write is a map's.
    /// So it claims nothing that a map of positions cannot claim.
    struct Both {
        slots: Slots<u32>,
        model: Model<usize, u32>,
    }
    impl MutatedBy<(u8, u32)> for Both {
        type Contract = Strict;
        type Error = Infallible;
        fn try_eat(&mut self, (op, x): (u8, u32)) -> Result<(), Infallible> {
            let (s, m) = (&mut self.slots, &mut self.model);
            let n = m.len();
            match op {
                0 => {
                    let i = x as usize % n;
                    s[i] = x;
                    m.insert(i, x);
                }
                _ => {
                    s.swap(0, n - 1);
                    let (a, b) = (m[&0], m[&(n - 1)]);
                    m.insert(0, b);
                    m.insert(n - 1, a);
                }
            }
            // read in index order, with the names: the map's entries in key order
            let read: crate::collections::BTreeMap<usize, u32> =
                s.iter().copied().enumerate().collect();
            assert_eq!(&read.into_std(), &*m);
            assert_eq!(s.len(), m.len());
            Ok(())
        }
    }
    #[test]
    fn slots_are_a_map_from_an_initial_segment() {
        let ops = crate::vec![(0u8, 5u32), (0, 6), (1, 0), (0, 9), (1, 0), (0, 8)];
        let model = Model::from([(0, 0), (1, 0), (2, 0)]);
        let both = ops.into_iter().fold(Both {
            slots: Slots::filled(0, 3),
            model,
        });
        assert_eq!(both.slots.into_std(), [6, 0, 8]);
    }

    // ---- the port cases ----

    /// slab: a partial map `usize ⇀ T` in slots, with the free list threaded through the
    /// vacant ones. The original is `ports/remake3/c/slab`: `entries: StdVec<Entry<T>>` and a
    /// `declare` of "a slab's slots, in key order". Its capacity is fixed here, since growth is the
    /// limit this module states.
    enum Entry<T> {
        Vacant(usize),
        Occupied(T),
    }
    struct Slab<T> {
        entries: Slots<Entry<T>>,
        next: usize,
    }
    impl<T> Slab<T> {
        fn with_capacity(n: usize) -> Self {
            Slab {
                entries: Slots::tabulate(n, |i| Entry::Vacant(i + 1)),
                next: 0,
            }
        }
        fn insert(&mut self, x: T) -> usize {
            let key = self.next;
            if let Entry::Vacant(below) =
                core::mem::replace(&mut self.entries[key], Entry::Occupied(x))
            {
                self.next = below;
            }
            key
        }
        fn remove(&mut self, key: usize) -> Option<T> {
            match core::mem::replace(&mut self.entries[key], Entry::Vacant(self.next)) {
                Entry::Occupied(x) => {
                    self.next = key;
                    Some(x)
                }
                vacant => {
                    self.entries[key] = vacant;
                    None
                }
            }
        }
        /// The occupied slots with their keys, in key order: no claim needed.
        fn keys(&self) -> crate::collections::Vec<usize> {
            self.entries
                .iter()
                .enumerate()
                .filter_map(|(key, e)| matches!(e, Entry::Occupied(_)).then_some(key))
                .collect()
        }
    }
    #[test]
    fn slab() {
        let mut slab = Slab::with_capacity(4);
        let (a, b, c) = (slab.insert('a'), slab.insert('b'), slab.insert('c'));
        assert_eq!((a, b, c), (0, 1, 2));
        assert_eq!(slab.remove(b), Some('b'));
        assert_eq!(slab.remove(b), None);
        assert_eq!(slab.keys(), crate::vec![0, 2]);
        assert_eq!(slab.insert('d'), 1); // the vacant key is reused: no key was renamed
        assert_eq!(slab.keys(), crate::vec![0, 1, 2]);
    }

    /// priority-queue: a permutation kept with its inverse (`store.rs`: `Perm`), two slot
    /// arrays with `qp[heap[p]] == p`.
    struct Perm {
        heap: Slots<usize>,
        qp: Slots<usize>,
    }
    impl Perm {
        fn identity(n: usize) -> Self {
            Perm {
                heap: Slots::tabulate(n, |i| i),
                qp: Slots::tabulate(n, |i| i),
            }
        }
        fn swap(&mut self, a: usize, b: usize) {
            self.qp.swap(self.heap[a], self.heap[b]);
            self.heap.swap(a, b);
        }
        fn is_inverse(&self) -> bool {
            // every position once, in index order, with its name: `enumerate` is checked
            let wrong = self
                .heap
                .iter()
                .enumerate()
                .filter(|(p, i)| self.qp[**i] != *p);
            count().fold(wrong) == 0
        }
    }
    #[test]
    fn permutation_with_its_inverse() {
        let mut perm = Perm::identity(4);
        perm.swap(0, 3);
        perm.swap(1, 3);
        perm.swap(2, 0);
        assert!(perm.is_inverse());
        assert_eq!(perm.heap.into_std(), [2, 0, 3, 1]);
    }

    /// fastrand: Fisher–Yates, a stream of transpositions acting on a slice the caller holds
    /// (`lib.rs:547`: `feed::<Strict, _>(transpositions, |(i, j)| slice.swap(i, j))`, the need
    /// pinned by hand at the call). Here the state declares what it needs.
    /// The generator's state is part of the seed, since a step is `Fn`.
    fn shuffle<T, R>(slice: &mut [T], rng: R, draw: impl Fn(R, usize) -> (usize, R)) {
        let n = slice.len();
        let transpositions = {
            unfold((1usize, rng), |(i, rng)| {
                (i < n).then(|| {
                    let (j, rng) = draw(rng, i + 1);
                    (Swap(i, j), (i + 1, rng))
                })
            }, "The seed is a counter and the generator's state. The step reads both, the captured length `n`, and `draw`, which the crate assumes answers from its arguments alone. Every call returns, and the counter reaches `n`.")
        };
        transpositions.fold(SlotsMut::new(slice));
    }
    #[test]
    fn shuffle_is_a_stream_of_transpositions() {
        let mut xs = [0u32, 1, 2, 3, 4, 5];
        shuffle(&mut xs, 7usize, |state, bound| {
            let state = state.wrapping_mul(31).wrapping_add(11);
            (state % bound, state)
        });
        // a permutation: the same values, each once
        assert_eq!(sum().fold(Slots::tabulate(6, |i| xs[i])), Sum(15));
        let mut sorted = xs;
        sorted.sort();
        assert_eq!(sorted, [0, 1, 2, 3, 4, 5]);
        assert_ne!(xs, [0, 1, 2, 3, 4, 5]);
    }

    /// strsim: a row of the edit-distance table, rewritten in place for each character of
    /// `a` (`lib.rs:688`: `::std::vec![..; size]` rows). The row is slots; it takes the
    /// characters of `a` in order, and for each, a cell cursor takes the characters of `b`.
    struct Row<'b> {
        row: Slots<usize>,
        b: &'b str,
    }
    struct Cells<'r> {
        row: &'r mut Slots<usize>,
        diagonal: usize,
        ca: char,
    }
    impl MutatedBy<(usize, char)> for Cells<'_> {
        /// Cell `j + 1` reads cell `j`, written in the step before: once each, in order.
        type Contract = Strict;
        type Error = Infallible;
        fn try_eat(&mut self, (j, cb): (usize, char)) -> Result<(), Infallible> {
            let substitute = self.diagonal + usize::from(self.ca != cb);
            self.diagonal = self.row[j + 1];
            self.row[j + 1] = substitute.min(self.row[j] + 1).min(self.diagonal + 1);
            Ok(())
        }
    }
    impl MutatedBy<(usize, char)> for Row<'_> {
        /// Row `i + 1` is computed from row `i`: once each, in order.
        type Contract = Strict;
        type Error = Infallible;
        fn try_eat(&mut self, (i, ca): (usize, char)) -> Result<(), Infallible> {
            let diagonal = core::mem::replace(&mut self.row[0], i + 1);
            Iterator::enumerate(self.b.chars()).fold(Cells {
                row: &mut self.row,
                diagonal,
                ca,
            });
            Ok(())
        }
    }
    fn levenshtein(a: &str, b: &str) -> usize {
        let width = count().fold(b.chars());
        let table = Iterator::enumerate(a.chars()).fold(Row {
            row: Slots::tabulate(width + 1, |j| j),
            b,
        });
        table.row[width]
    }
    #[test]
    fn a_dp_row() {
        assert_eq!(levenshtein("kitten", "sitting"), 3);
        assert_eq!(levenshtein("", "abc"), 3);
        assert_eq!(levenshtein("flaw", "lawn"), 2);
    }

    /// microfft: bit reversal, an involution of the positions (`permute.rs`: `Slots:
    /// MutatedBy<Swap>` claiming "any order" on the strength of a comment that the swaps are
    /// disjoint). Here the involution is the argument, and the method is where that is true.
    #[test]
    fn bit_reversal_is_an_involution() {
        let bits = 3u32;
        let reverse = |i: usize| i.reverse_bits() >> (usize::BITS - bits);
        let mut signal = [0u8, 1, 2, 3, 4, 5, 6, 7];
        SlotsMut::new(&mut signal).apply_involution(reverse);
        assert_eq!(signal, [0, 4, 2, 6, 1, 5, 3, 7]);
        SlotsMut::new(&mut signal).apply_involution(reverse);
        assert_eq!(signal, [0, 1, 2, 3, 4, 5, 6, 7]);
    }

    #[test]
    fn halves_are_apart() {
        let mut s = Slots::tabulate(4, |i| i as u32);
        let (mut lo, mut hi) = s.split_at_mut(2);
        lo[0] += hi[1];
        hi[0] += lo[1];
        assert_eq!(s.into_std(), [3, 1, 3, 3]);
    }

    #[test]
    fn a_claimed_std_vec_and_a_list_with_positions_come_in() {
        let v = crate::vec![3u8, 1, 4];
        let s = Slots::from(v);
        assert_eq!(s[1], 1);
        let s = Slots::declare(alloc::vec![1u8, 2], "written in this order");
        assert_eq!(s.len(), 2);
        let ordered = declare::<crate::execution::Plain, _>([5u8, 6], "a literal");
        let s: Slots<u8> = ordered.collect();
        assert_eq!(s.into_vec(), crate::vec![5, 6]);
    }
}
