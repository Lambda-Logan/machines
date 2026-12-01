//! # `collections` — std's collections, read as streams with contracts
//!
//! Each collection here is std's, read as a stream with a contract ([`crate::execution`]).
//! What it can claim depends on where its order comes from.
//!
//! * [`Vec`], [`VecDeque`] and [`LinkedList`] hold a stream as it arrived. Their order is
//!   the arrival, so they carry the stream's contract as a type parameter `G`, and reading
//!   one provides `G` again. The crate gives each method only where its answer is true under
//!   `G`, and the method table on this page states which. The default, [`Plain`], is what a
//!   literal provides, so `Vec<T>` reads as std's.
//! * [`BinaryHeap`] forgets the arrival and keeps the count: a bag. It takes a stream in no
//!   declared order. It keeps two clauses of that stream: whether the stream may retry a
//!   step, and whether a part is an answer. Reading it in place gives every item in no
//!   declared order. `pop` and `into_sorted_vec` give its items by size, which needs
//!   [`StableOrd`] items, so that nothing tells two equal items apart.
//! * [`BTreeMap`] and [`BTreeSet`] forget the arrival. Their order comes from their keys,
//!   which are [`StableOrd`], so equal maps give their entries in the same order. That is
//!   every entry once, in the same order on every run.
//! * `HashMap` and `HashSet` (feature `std`) forget it too. They give their entries in an
//!   order that varies from map to map: every entry once, in no declared order. Their docs
//!   show a `Vec` built from one.
//!
//! A set takes items in no declared order, and it allows a retry. It holds each item once,
//! so a retried item changes nothing in it. A total of a set is therefore sound even where
//! the stream that filled it retried a step:
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{collections::BTreeSet, fold::{sum, Sum}, iter::from_std};
//! let seen: BTreeSet<u32> = from_std([3u32, 1, 3, 2]).collect();
//! assert_eq!(sum().fold_wrapped(&seen), Some(Sum(6)));
//! ```
//! The algebra: a set counts neither the order nor the retries. Two arrivals are the same
//! exactly when they have the same members (`Square.set-exact`). The free
//! monoid is the list, the free commutative monoid is the bag, and the free semilattice is
//! the set. That the set is free is argued, not proved.
//!
//! ## Ways in
//! * `vec![a, b, c]`: the order written. `vec![x; n]`: `n` copies, so `x` is `Clone` and
//!   [`Wysiwyg`], as for any copy made for several readers.
//! * `stream.collect::<Vec<T>>()` ([`crate::iter::Iterator::collect`]): the
//!   collection named, built as std builds it, which needs what that collection claims. A
//!   `Vec<T>` claims [`Plain`], so the compiler rejects a stream in no declared order. A map
//!   keeps the last value for a key, as std's does.
//! * Into one you hold: `c.eat(x)`, where `x` is an item or a run (a `Vec`, a [`Seq`], an
//!   array). Or a fold into it, `stream.fold(&mut c)`, which requires what `collect`
//!   requires. For a map where the last value per key wins, write
//!   `stream.fold(map.overwrites())`. There is no `extend`: these two are it, and each
//!   declares what it requires.
//! * [`Vec::from_stream`]: keeps whatever the stream provides. A `Vec` built from a stream
//!   in no declared order is therefore a `Vec` in no declared order. It has only the methods
//!   that are true of one.
//! * By hand: some containers claim nothing about the arrival. Examples are
//!   `Vec<T, ByHand>`, or a container under any `G` that claims no order and allows retries.
//!   Such a container has std's writing methods (`push`, `insert`, `remove`, `retain`,
//!   `sort`, ...), and is a state that takes items by hand. A container that claims more is written only by the routes in this list, so a
//!   write by hand never reaches a stronger contract. `sorted` gives any container an order
//!   from its items ([`StableOrd`]).
//! * A std map or set, with `From`: its order is a function of its value, so the contract is
//!   true of every one. A std `Vec` holds whatever order it was given. So it comes in as a
//!   container that claims nothing (`From` into `Vec<T, ByHand>`). With a claim, it comes in
//!   only through [`crate::iter::declare`] with its `lawful_reasoning`, and then
//!   [`Vec::from_stream`]. A std heap
//!   comes in as a heap filled by hand (`BinaryHeap<T, Idempotent>`).
//! * [`fold::FoldFrom`](crate::fold::FoldFrom) folds pairs into a map of summaries: each
//!   key's value takes that key's items ([`BTreeMap`]'s `MutatedBy` impl). That merge is the
//!   crate's own meaning, so it is not `collect`.
//!
//! Every way out to std (`into_std`) leaves the contract behind.
//!
//! ## Which methods a `Vec<T, G>` has
//! The table below has one row for each method. The row states what four events do to the
//! method's answer: a retry in place, a change of order, the end, and an early stop.
//!
//! Its four middle columns are the four clauses of a contract, which [`crate::execution`]
//! defines. Each clause gets one line here.
//!
//! * **Idempotence** covers whether every item arrives once. [`RepeatsMatter`] counts every
//!   arrival; [`Idempotent`] reads a retried step as one item.
//! * **Consistency** covers whether the order is the same on every run. [`ConsistentOrder`]
//!   gives one order; [`AnyOrder`] gives no declared order.
//! * **Finiteness** covers whether the stream ends, stalls, or goes on for ever. A container
//!   has ended, so no method here needs anything of this clause.
//! * **Exit policy** covers whether a part is an answer. [`CanExitEarly`] makes every part
//!   an answer; [`MustFinish`] makes only the whole one.
//!
//! | method | idempotence | consistency | finiteness | exit policy |
//! |---|---|---|---|---|
//! | `is_empty`, `contains` | any: a retry copies an item that is already there | any: a change of order keeps every item | — | any: each reads the whole |
//! | `len` | no retries: a retry adds one to the count | any: a change of order keeps the count | — | any: it counts the whole |
//! | `first`, `last` | any: a retry in place keeps the first item and the last | consistent: a change of order changes which item is first | — | early exit: each reads one item as an answer |
//! | `get`, `[i]`, `position`, `drain(range)`; `pop`, `remove`, `truncate`, `pop_front`, `pop_back` | no retries: a retry shifts every later position | consistent: a change of order moves the item at a position | — | early exit: each reads a part as an answer |
//! | `==`, `<`, `Hash` | no retries: a retry adds a position | consistent: a change of order changes the comparison | — | any: each compares the whole |
//! | `iter`, `iter_mut`, `into_iter` | provides `G` | provides `G` | ends | provides `G` |
//! | `push`, `push_front`, `push_back`, `retain`, `sort`, `clear`, `reserve`, `with_capacity`; `iter_mut`, `&mut`; `eat` of a bare slice | retries allowed: a write by hand is not a stream's step | no declared order: a write by hand is not an arrival | — | any: a write by hand is not a part of a stream |
//! | `sorted` | keeps `G`'s | gives consistent: the order comes from the items | ends | keeps `G`'s |
//! | `eat` of an item, an array, a `Vec<T, H>` or a `Seq<T, H>` (`H` gives `G`) | keeps `G`'s: one stream, then another (`chain`) | keeps `G`'s | ends | keeps `G`'s |
//! | `split_off` | no retries: a retry shifts the cut | consistent: a change of order moves items across the cut | ends | early exit: each side is an answer |
//! | `join` | no retries: a retry repeats a piece | consistent: the reader reads the text in order | — | any: it reads the whole |
//!
//! ## The ways into a claiming container
//! A container that claims an order or no retries is written only where the crate sees one
//! stream. There are four such ways in: `vec!`, `collect`, `from_stream`, and, for a `Vec`,
//! `eat` at its end. `eat` takes an item, an array (list-like), or a `Vec` or [`Seq`] whose
//! contract gives what the `Vec` claims. What the `Vec` then holds is one stream after
//! another (`chain`), and a chain keeps the contract. A fold into a `Vec` is checked as
//! `collect` is.
//!
//! Its type closes every other way to change such a container, and no argument reopens one.
//! The writing methods need [`Writable`]. So does `eat` of a bare slice, which does not
//! declare what filled it. So do `iter_mut` and `&mut`, because a value written into a
//! position is a write by hand. Only a contract that claims nothing about the arrival is
//! [`Writable`]. A [`VecDeque`] and a [`LinkedList`] take items only under such a contract.
//!
//! `new` and `default` make an empty container, which is true of any contract and stays
//! empty. `drain(range)` takes items out and leaves the rest in their order, each once, so
//! what stays is still true. `pop`, `remove`, `truncate` and `split_off` do the same, and
//! need positions as `drain(range)` does. A container filled by hand has none of them. It
//! may hold a bag in its arrival order, and the item at an end then shows that order. A heap that claims each item once has no `push`; `pop` takes an
//! item out. A map's claims and a set's claims are about its keys. No `insert`, `remove`,
//! `entry` or `values_mut` makes one of them false, so all four stay open.
//!
//! The algebra: one `G` stream after another is a `G` stream again, so `eat` of a run keeps
//! `G` (`Meet.chained-idem`).
//!
//! `first` and `last` are named `front` and `back` on a [`VecDeque`] and a [`LinkedList`],
//! as in std. A [`LinkedList`] has no positions, so it has no `get`, `[i]`, `position` or
//! `drain`. `drain(range)` gives the items it takes with what `G` provides; to take every
//! item whatever `G` is, read the container with `into_iter`.
//!
//! A method call the compiler rejects gives the crate's usual message. A fold over the items
//! is `v.iter()` or `v.into_iter()` read by the fold, which needs what its state requires.
//!
//! The maps and sets forgot the arrival when they were built, and their own order is not
//! the arrival. So their methods (`len`, `get`, `contains`, `insert`, `remove`) need
//! nothing. A retry in place repeats a pair whose key is already there, so it adds no key.
//! Every way to read one gives each entry once: sorted for the B-tree ones, in no declared
//! order for the hashed ones. These ways are `iter`, `iter_mut`, `keys`, `values`,
//! `values_mut`, `into_keys`, `into_values`, `drain`, `range`, `union`, `intersection`,
//! `difference` and `symmetric_difference`. `entry` gives std's `Entry`.
//!
//! A [`BinaryHeap<T, U, E>`](BinaryHeap) records two clauses of what filled it: the
//! idempotence `U` and the exit policy `E`. The crate gates its methods as it gates a
//! container's. `len` needs no retries. `peek`, `pop` and the first item of
//! `into_sorted_vec` each read one item as an answer, so each needs `E` to make a part an
//! answer. Only a heap whose contract allows retries (`U = Idempotent`) takes a `push` by
//! hand.
//!
//! A stored container keeps its exit policy when read from either end ([`crate::execution`]'s
//! exit-policy clause), so `rev` on its iterators keeps its contract.
//!
//! No type here can stop three things. They are a container laundered into a value, a
//! closure that reads a container, and a loop the crate does not see. [`crate::std_iters`] lists all
//! three in one place, in its section on the boundary of the safety case, with what to test
//! at each.
//!
//! ## Paths
//! The modules [`vec`], [`vec_deque`], [`linked_list`], [`binary_heap`], [`btree_map`],
//! [`btree_set`], `hash_map` and `hash_set` mirror std's. Each holds its collection and the
//! iterators that read it (`btree_map::Keys`, `hash_map::Drain`, ...). Each such iterator is
//! an [`Iter`] with its contract. Neither arrays nor boxed or shared slices have a replacement type here.
//! Each has several positions, filled by whatever wrote them, and a [`Vec`] already records
//! what a container must record (`vec![..]` for a literal).
//!
//! ## Examples
//! Row sums, a fold per row ([`crate::machines::each`]):
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{fold::{sum, Sum}, machines::each};
//! let rows = vec![vec![1u32, 2], vec![3, 4]];
//! let sums: Vec<Sum<u32>> = rows.into_iter().through(each(sum())).collect();
//! assert_eq!(sums, vec![Sum(3), Sum(7)]);
//! ```
//! A group-by, a map of containers: [`fold::FoldFrom`](crate::fold::FoldFrom) gives each key's
//! items to that key's container. A `Vec<T>` keeps each key's items in order, so it requires
//! each key's values in order. A `Vec<T, ByHand>` claims nothing, and takes any pairs:
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{collections::BTreeMap, execution::ByHand, fold::FoldFrom};
//! let food = || vec![("fruit", "fig"), ("veg", "kale"), ("fruit", "pear")];
//! let by_kind = FoldFrom(BTreeMap::<&str, Vec<&str>>::new()).fold(food());
//! assert_eq!(by_kind[&"fruit"], vec!["fig", "pear"]);
//! let as_sets = FoldFrom(BTreeMap::<&str, Vec<&str, ByHand>>::new()).fold(food());
//! assert!(as_sets[&"fruit"].contains(&"pear") && !as_sets[&"veg"].contains(&"fig"));
//! ```
//! `collect` builds a map as std's does: the last value for a key wins.
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::collections::BTreeMap;
//! let latest: BTreeMap<&str, u32> = vec![("a", 1u32), ("a", 2)].into_iter().collect();
//! assert_eq!(latest[&"a"], 2);
//! ```
//! Column sums, keyed by column:
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{collections::BTreeMap, fold::{FoldFrom, Sum}};
//! let rows = vec![vec![1u32, 2], vec![3, 4]];
//! let cells = rows.into_iter().flat_map(|row| row.into_iter().enumerate());
//! let columns = FoldFrom(BTreeMap::<usize, Sum<u32>>::new()).fold(cells);
//! let sums: Vec<Sum<u32>> = columns.into_iter().map(|(_, sum)| sum).collect();
//! assert_eq!(sums, vec![Sum(4), Sum(6)]);
//! ```
//! Flatten:
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let rows = vec![vec![1u32, 2], vec![3]];
//! let flat: Vec<u32> = rows.into_iter().flat_map(|row| row).collect();
//! assert_eq!(flat, vec![1, 2, 3]);
//! ```
//!
//! ## Refusals
//! A `Vec` whose items may repeat has no length:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::iter::from_std;
//! Vec::from_stream(from_std([3u32, 1, 4])).len();
//! ```
//! A `Vec` of a fold's yields is right only as a whole, so no part of it is read:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::fold::sum;
//! let yields = Vec::from_stream(vec![3u32, 1, 4].into_iter().through(sum()));
//! yields.first();
//! ```
//! A std `Vec` comes in claiming nothing, since its order may come from anywhere:
//! ```compile_fail,E0308
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let v: Vec<u32> = Vec::from(::std::vec![3u32, 1, 4]);
//! ```
//! A container that claims an order is not written by hand:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let mut v = vec![1u32];
//! v.push(2);
//! ```
//! A `Vec` takes items at its end, as one stream after another. It does not take a bare
//! slice, which claims nothing:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let mut v = vec![1u32];
//! v.eat(2);
//! v.eat(&[3u32][..]);
//! ```
//! A sorted map is built only from keys that order the same in every session
//! ([`StableOrd`]), so its order is true of every run:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::collections::BTreeMap;
//! #[derive(PartialEq, Eq, PartialOrd, Ord)]
//! struct Address(usize);
//! let m = BTreeMap::from([(Address(0), 'a')]);
//! ```
//! Copies for several readers must not share what they show:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let cells = vec![::machines::mtd::cell::Cell::new(0u32); 2];
//! ```

use crate::base::Wysiwyg;
use crate::execution::*;
use crate::iter::{drain, IntoIterator, Iter};
use crate::machines::{HasUnit, MutatedBy, StartsFrom};
use core::borrow::Borrow;
use core::convert::Infallible;
use core::fmt;
use core::hash::Hash;
use core::marker::PhantomData as P;
use core::ops::ControlFlow::Continue;
use core::ops::{Index, RangeBounds};

/// A contract that claims nothing a write by hand breaks: a retry is allowed, in no declared
/// order. Only a container under such a contract takes writes by hand.
#[diagnostic::on_unimplemented(
    message = "this container claims an order or that repeats matter, more than a container written by hand can show",
    label = "written by hand here",
    note = "its contract is `{Self}`",
    note = "a container that claims an order or no repeats is built from one stream (`collect`, \
            `from_stream`, `vec!`); a `Vec` also eats at its end (`eat`) an item, an array, or a \
            `Vec` or `Seq` that claims as much",
    note = "to write by hand, use `Vec<T, ByHand>` (`execution::ByHand`); `sorted` gives it an \
            order back"
)]
pub trait Writable: Clauses + crate::execution::sealed::Sealed {}
impl<F: Ending, E: Exits> Writable for Execution<Idempotent, AnyOrder, F, E> {}

/// A contract under which items are not counted twice: no retries.
#[diagnostic::on_unimplemented(
    message = "a container whose items may repeat has no length",
    label = "counted here",
    // ste-exception(5): the counterfactual is the claim. The reader has not counted twice
    // yet, so the present tense ("is counted twice") states something false.
    note = "this container claims `{Self}`: an item retried, or written twice by hand, would be \
            counted twice",
    note = "for the number of distinct items, collect a set (`BTreeSet`; `HashSet` of `StableEq` items): it also merges equal items that were not retries"
)]
pub trait Counts: Clauses + crate::execution::sealed::Sealed {}
/// Stated with [`Satisfies`], so generic code that pins `Idempotence = RepeatsMatter` counts.
impl<G: Clauses + Satisfies<Counted>> Counts for G {}

/// A contract under which a cut at a position is true of both parts. It has positions
/// (each item once, in order, a part an answer). [`Vec::split_off`] requires it. A container
/// filled by hand is not cut, since it may hold a bag in its arrival order.
#[diagnostic::on_unimplemented(
    message = "a cut at a position needs positions, and this container has none",
    label = "cut here",
    note = "its contract is `{Self}`: a cut needs each item once (a retry shifts every later \
            position), an order that is the same on every run (else which items fall on each \
            side changes), and that a part is an answer",
    note = "a container filled by hand (`Vec<T, ByHand>`) may hold a bag in its arrival \
            order, so it has no positions; read it whole (`into_iter`), or collect a list \
            contract from a stream that has one"
)]
pub trait Splits: Clauses + crate::execution::sealed::Sealed {}
/// Positions: what `get` needs. Stated with [`Satisfies`], so generic code that pins those
/// clauses splits too.
impl<G: Clauses + Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>> Splits for G {}

/// The builder of a container that claims `G`. It takes what meets `G`. It is sealed into
/// the container once ([`crate::iter::FromIterator`]). It is public because
/// `FromIterator::Builder` names it. A hand can fill it with `eat`. To seal it,
/// `FromIterator::seal` takes a [`Sealed`](crate::sealing::Sealed), which the crate gives to
/// an impl. Outside an impl, a `Sealed` is a claim with its reason (boundary 1 in
/// `HAZARDS.md`). To claim `G` for items from outside the contracts, use `iter::declare`.
pub struct ListBuilder<C, G>(C, P<fn() -> G>);

/// A container that holds a stream as it arrived: `$name<T, G>` over std's `$std`, with the
/// methods every container has. `$first` and `$last` are std's names for the ends.
macro_rules! sequence {
    ($name:ident, $std:ty, $into:ty, $iter:ty, $iter_mut:ty, $push:ident, $first:ident, $last:ident, $what:literal) => {
        #[doc = concat!("std's `", $what, "`, holding a stream that provides `G`. See the module docs.")]
        pub struct $name<T, G = Plain>($std, P<fn() -> G>);

        impl<T, G> $name<T, G> {
            /// Empty. An empty container is true to any contract; what fills it decides the rest,
            /// so `G` is usually named by the variable's type (`Vec<T>`, `Vec<T, ByHand>`).
            pub const fn new() -> Self {
                $name(<$std>::new(), P)
            }
        }

        impl<T> $name<T> {
            /// The items of a stream, with its contract: what it provides, and that it ended.
            pub fn from_stream<I: IntoIterator<Item = T>>(items: I) -> $name<T, WithEnd<I::Contract, AlwaysEnds>>
            where
                I::Contract: Satisfies<Ends>,
            {
                let mut v = <$std>::new();
                let _ = drain(&mut items.into_iter(), |t| {
                    v.$push(t);
                    Continue(())
                });
                $name(v, P)
            }
        }

        impl<T, G: Clauses> $name<T, G> {
            /// Whether there are no items. A retry copies an item that is there, and a change
            /// of order moves them, so it needs nothing.
            pub fn is_empty(&self) -> bool {
                self.0.is_empty()
            }
            /// Whether `x` is among the items. It needs nothing, as for `is_empty`.
            pub fn contains(&self, x: &T) -> bool
            where
                T: PartialEq,
            {
                self.0.contains(x)
            }
            /// The number of items. A retry adds one, so it needs no retries.
            pub fn len(&self) -> usize
            where
                G: Counts,
            {
                self.0.len()
            }
            /// The first item. A retry in place keeps it and a change of order may not, so
            /// it requires a consistent order. It reads one item as an answer, so a part must
            /// be one.
            pub fn $first(&self) -> Option<&T>
            where
                G: Satisfies<MayStop<Idempotent, ConsistentOrder>>,
            {
                self.0.$first()
            }
            #[doc = concat!("The last item. As for `", stringify!($first), "`.")]
            pub fn $last(&self) -> Option<&T>
            where
                G: Satisfies<MayStop<Idempotent, ConsistentOrder>>,
            {
                self.0.$last()
            }
            /// Read the items in place: what `G` provides.
            pub fn iter<'a>(&'a self) -> Iter<$iter, WithEnd<G, AlwaysEnds>> {
                Iter::new(self.0.iter())
            }
            /// Change the items in place, read as `iter` reads them. A value written into a
            /// position is a write by hand, so only a container that claims nothing has this
            /// method.
            pub fn iter_mut<'a>(&'a mut self) -> Iter<$iter_mut, WithEnd<G, AlwaysEnds>>
            where
                G: Writable,
            {
                Iter::new(self.0.iter_mut())
            }
            /// The std value. It carries no contract.
            pub fn into_std(self) -> $std {
                self.0
            }
        }

        /// The items, with what `G` provides; a collection ends.
        impl<T, G: Clauses> IntoIterator for $name<T, G> {
            type Item = T;
            type Contract = WithEnd<G, AlwaysEnds>;
            type IntoIter = Iter<$into, Self::Contract>;
            fn into_iter(self) -> Self::IntoIter {
                Iter::new(core::iter::IntoIterator::into_iter(self.0))
            }
        }
        impl<'a, T, G: Clauses> IntoIterator for &'a $name<T, G> {
            type Item = &'a T;
            type Contract = WithEnd<G, AlwaysEnds>;
            type IntoIter = Iter<$iter, Self::Contract>;
            fn into_iter(self) -> Self::IntoIter {
                self.iter()
            }
        }
        impl<'a, T, G: Writable> IntoIterator for &'a mut $name<T, G> {
            type Item = &'a mut T;
            type Contract = WithEnd<G, AlwaysEnds>;
            type IntoIter = Iter<$iter_mut, Self::Contract>;
            fn into_iter(self) -> Self::IntoIter {
                self.iter_mut()
            }
        }

        // A container records the arrival, so it is built from one stream that meets what it
        // claims: `G`, by its builder. Only the crate seals the builder (`Sealed`).
        impl<T, G> HasUnit for ListBuilder<$std, G> {
            fn unit() -> Self {
                ListBuilder(<$std>::new(), P)
            }
        }
        impl<T, G: Clauses> MutatedBy<T> for ListBuilder<$std, G> {
            type Contract = WithEnd<G, AnyEnding>;
            type Error = Infallible;
            fn try_eat(&mut self, t: T) -> Result<(), Infallible> {
                self.0.$push(t);
                Ok(())
            }
        }
        impl<T, G: Clauses> crate::iter::FromIterator<T> for $name<T, G> {
            type Builder = ListBuilder<$std, G>;
            fn seal(built: Result<Self::Builder, Infallible>, _: crate::sealing::Sealed<'_>) -> Self {
                match built {
                    Ok(filled) => $name(filled.0, P),
                    Err(never) => match never {},
                }
            }
        }
        /// Equality compares items by position, so it needs no retries and a consistent
        /// order.
        impl<T: PartialEq, G: Clauses> PartialEq for $name<T, G>
        where
            G: Satisfies<Strict>,
        {
            fn eq(&self, other: &Self) -> bool {
                self.0 == other.0
            }
        }
        impl<T: Eq, G: Clauses> Eq for $name<T, G> where G: Satisfies<Strict> {}
        /// Equality with an array compares items by position: as for `==`.
        impl<T: PartialEq<U>, U, G: Clauses, const N: usize> PartialEq<[U; N]> for $name<T, G>
        where
            G: Satisfies<Strict>,
        {
            fn eq(&self, other: &[U; N]) -> bool {
                self.0.iter().eq(other.iter())
            }
        }
        /// Items by position, compared in turn: as for `==`.
        impl<T: PartialOrd, G: Clauses> PartialOrd for $name<T, G>
        where
            G: Satisfies<Strict>,
        {
            fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
                self.0.partial_cmp(&other.0)
            }
        }
        impl<T: Ord, G: Clauses> Ord for $name<T, G>
        where
            G: Satisfies<Strict>,
        {
            fn cmp(&self, other: &Self) -> core::cmp::Ordering {
                self.0.cmp(&other.0)
            }
        }
        impl<T: Hash, G: Clauses> Hash for $name<T, G>
        where
            G: Satisfies<Strict>,
        {
            fn hash<H: core::hash::Hasher>(&self, h: &mut H) {
                self.0.hash(h)
            }
        }
        /// Ordered by its items in turn, which order the same in every session.
        impl<T: StableEq, G: Clauses> StableEq for $name<T, G> where G: Satisfies<Strict> {}
        impl<T: StableOrd, G: Clauses> StableOrd for $name<T, G> where G: Satisfies<Strict> {}
        impl<T: Clone, G> Clone for $name<T, G> {
            fn clone(&self) -> Self {
                $name(self.0.clone(), P)
            }
        }
        impl<T, G> Default for $name<T, G> {
            fn default() -> Self {
                $name(<$std>::new(), P)
            }
        }
        /// Shows the items as they are held.
        impl<T: fmt::Debug, G> fmt::Debug for $name<T, G> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                self.0.fmt(f)
            }
        }
        impl<T: Wysiwyg, G> Wysiwyg for $name<T, G> {}
    };
}

/// A container that takes items: what it takes, it holds at its end. What it takes is a
/// stream that provides `$g`. An item read alone is one such stream, since a one-item stream
/// is list-like. A
/// [`VecDeque`] and a [`LinkedList`] take items only by hand (`$g` is `Writable`). A [`Vec`]
/// takes items under any contract, and it takes runs ([`Vec`]'s `MutatedBy` impls). A
/// container that takes items has a unit, the empty one, so it can be a summary in a map
/// ([`fold::FoldFrom`](crate::fold::FoldFrom)).
macro_rules! eats_at_end {
    ($name:ident, $push:ident, $g:ident: $bound:path) => {
        impl<T, $g: $bound> HasUnit for $name<T, $g> {
            fn unit() -> Self {
                $name::new()
            }
        }
        /// An item, at the end. Folded, it needs `G` of the stream, as `collect` does.
        impl<T, $g: $bound> MutatedBy<T> for $name<T, $g> {
            type Contract = WithEnd<$g, AnyEnding>;
            type Error = Infallible;
            fn try_eat(&mut self, t: T) -> Result<(), Infallible> {
                self.0.$push(t);
                Ok(())
            }
        }
        /// A copy of what it is lent, at the end: as for an item.
        impl<'a, T: Copy + 'a, $g: $bound> MutatedBy<&'a T> for $name<T, $g> {
            type Contract = WithEnd<$g, AnyEnding>;
            type Error = Infallible;
            fn try_eat(&mut self, t: &'a T) -> Result<(), Infallible> {
                self.0.$push(*t);
                Ok(())
            }
        }
    };
}
eats_at_end!(Vec, push, G: Clauses);
eats_at_end!(VecDeque, push_back, G: Writable);
eats_at_end!(LinkedList, push_back, G: Writable);

/// What a stream of runs requires, so that read run after run into a `Vec<T, G>` it gives
/// `G`. It is what `G` requires of a stream of items, and no retries where `G` claims an
/// order. A retried run repeats a block of items, which moves them ([`Flattened`]).
pub type RunsInto<G> = Execution<
    <<G as Clauses>::Consistency as RetriedRuns<<G as Clauses>::Idempotence>>::Idempotence,
    <G as Clauses>::Consistency,
    AnyEnding,
    <G as Clauses>::ExitPolicy,
>;
/// The idempotence a stream of runs requires for an order `Self` to hold of their items.
/// Its items require `U`. With no order to keep, the runs require `U`; otherwise they require
/// no retries ([`RunsInto`]).
pub trait RetriedRuns<U>: crate::execution::sealed::Sealed {
    /// The idempotence needed of the runs.
    type Idempotence: IdempotenceClause;
}
impl<U: IdempotenceClause> RetriedRuns<U> for AnyOrder {
    type Idempotence = U;
}
impl<U> RetriedRuns<U> for ConsistentOrder {
    type Idempotence = RepeatsMatter;
}
impl<U, K, V> RetriedRuns<U> for Per<K, V> {
    type Idempotence = RepeatsMatter;
}

/// A `Vec` takes a run at its end: another `Vec`, a [`Seq`], an array. The run's contract
/// `H` must give what `G` claims (`H: Satisfies<G>`). Then the run is a `G` stream. One `G`
/// stream after another is `G` again[^p1], so the `Vec` still claims `G`. An array is
/// list-like, and list-like gives every contract, so any `Vec` takes one. A bare `&[T]`
/// declares nothing of what filled it, so only a `Vec` that claims nothing takes one.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::Seq, execution::ByHand};
/// let mut line: Vec<u8> = Vec::from(b"GET");
/// line.eat(b' ');                 // an item
/// line.eat(b"/a");                // a copied array
/// line.eat(Seq::from(&[b'/']));   // a borrowed run
/// line.eat(vec![b'b']);           // a moved `Vec`
/// assert_eq!(line, Vec::from(b"GET /a/b"));
///
/// let mut scratch: Vec<u8, ByHand> = Vec::new();
/// scratch.eat(&b"xy"[..]);        // a bare slice, by hand
/// assert!(scratch.contains(&b'y'));
/// ```
/// Laws: `a.eat(b)` makes `a` what `a.into_iter().chain(b).collect()` gives (Haskell: `++`),
/// so `Vec<T, G>` is a monoid, `Vec::new()` its unit. Taking a run is taking its items in
/// order (`feed (xs ++ ys) = feed ys . feed xs`, `Action.feed-++`). Folded, a
/// stream of runs needs what [`RunsInto`] states.
///
/// The compiler rejects a run that claims less than the `Vec`: a bag does not give the order
/// a list-contract `Vec` claims.
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::collections::HashSet;
/// let mut ordered = vec![1u8];
/// ordered.eat(Vec::from_stream(HashSet::from([2u8]))); // this stream has no order that is the same on every run, ...
/// ```
/// So is a bare slice, unless the `Vec` claims nothing:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// let mut ordered = vec![1u8];
/// ordered.eat(&[2u8][..]); // this container claims an order or that repeats matter, ...
/// ```
/// A stored run has ended, whatever its source's ending, so the crate compares only its
/// other clauses. A `Vec` with the list contract therefore takes a `Vec` read from a source
/// that may stall.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::*, iter::unfold};
/// type Lines = Provides<RepeatsMatter, ConsistentOrder, EndsOrStalls, CanExitEarly>;
/// let read: Vec<u8, Lines> = unfold(3u8, |n| (n > 0).then(|| (n, n - 1)), "a countdown: each step reads only its seed, so every run gives 3, 2, 1").collect();
/// let mut all: Vec<u8> = vec![9u8];
/// all.eat(read);
/// assert_eq!(all, vec![9, 3, 2, 1]);
/// ```
/// And a stream is folded into a `Vec` only if it gives what the `Vec` claims, as `collect`:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::collections::HashSet;
/// let ordered: Vec<u8> = HashSet::from([1u8, 2]).into_iter().fold(Vec::new()); // this stream has no order that is the same on every run, ...
/// ```
///
/// [^p1]: Proved in `agda/`: `Meet.chained-idem`.
impl<T, G: Clauses, H: Clauses> MutatedBy<Vec<T, H>> for Vec<T, G>
where
    WithEnd<H, AlwaysEnds>: Satisfies<WithEnd<G, AnyEnding>>,
    G::Consistency: RetriedRuns<G::Idempotence>,
{
    type Contract = RunsInto<G>;
    type Error = Infallible;
    fn try_eat(&mut self, mut run: Vec<T, H>) -> Result<(), Infallible> {
        self.0.append(&mut run.0);
        Ok(())
    }
}
/// A borrowed run, copied: as for a `Vec`.
impl<'a, T: Clone, G: Clauses, H: Clauses> MutatedBy<Seq<'a, T, H>> for Vec<T, G>
where
    WithEnd<H, AlwaysEnds>: Satisfies<WithEnd<G, AnyEnding>>,
    G::Consistency: RetriedRuns<G::Idempotence>,
{
    type Contract = RunsInto<G>;
    type Error = Infallible;
    fn try_eat(&mut self, run: Seq<'a, T, H>) -> Result<(), Infallible> {
        self.0.extend_from_slice(run.0);
        Ok(())
    }
}
/// An array, moved: list-like, as for a `Vec<T, Plain>`.
impl<T, G: Clauses, const N: usize> MutatedBy<[T; N]> for Vec<T, G>
where
    Plain: Satisfies<G>,
    G::Consistency: RetriedRuns<G::Idempotence>,
{
    type Contract = RunsInto<G>;
    type Error = Infallible;
    fn try_eat(&mut self, run: [T; N]) -> Result<(), Infallible> {
        self.0.extend(run);
        Ok(())
    }
}
/// An array, copied: list-like, as for a `Vec<T, Plain>`.
impl<'a, T: Clone, G: Clauses, const N: usize> MutatedBy<&'a [T; N]> for Vec<T, G>
where
    Plain: Satisfies<G>,
    G::Consistency: RetriedRuns<G::Idempotence>,
{
    type Contract = RunsInto<G>;
    type Error = Infallible;
    fn try_eat(&mut self, run: &'a [T; N]) -> Result<(), Infallible> {
        self.0.extend_from_slice(run);
        Ok(())
    }
}
/// A bare slice, copied: it claims nothing, so only a `Vec` that claims nothing takes it.
impl<'a, T: Clone, G: Writable> MutatedBy<&'a [T]> for Vec<T, G>
where
    G::Consistency: RetriedRuns<G::Idempotence>,
{
    type Contract = RunsInto<G>;
    type Error = Infallible;
    fn try_eat(&mut self, run: &'a [T]) -> Result<(), Infallible> {
        self.0.extend_from_slice(run);
        Ok(())
    }
}

/// The methods of a container whose items have positions: `get`, `[i]`, `position` and `drain`.
macro_rules! indexed {
    ($name:ident, $drain:ty) => {
        impl<T, G: Clauses> $name<T, G> {
            /// The item at position `i`. A retry shifts every later index, so it needs no
            /// retries as well as what the first item needs.
            pub fn get(&self, i: usize) -> Option<&T>
            where
                G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
            {
                self.0.get(i)
            }
            /// The position of the first item equal to `x`. As for `get`.
            pub fn position(&self, x: &T) -> Option<usize>
            where
                T: PartialEq,
                G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
            {
                self.0.iter().position(|y| y == x)
            }
            /// Take out the items at the positions in `range`, and read them. A range names
            /// positions, so it requires what `get` requires. The items taken provide `G`. To
            /// take every item whatever `G` is, read the container with `into_iter`.
            pub fn drain<R: RangeBounds<usize>>(
                &mut self,
                range: R,
            ) -> Iter<$drain, WithEnd<G, AlwaysEnds>>
            where
                G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
            {
                Iter::new(self.0.drain(range))
            }
        }
    };
}

sequence!(
    Vec,
    alloc::vec::Vec<T>,
    alloc::vec::IntoIter<T>,
    core::slice::Iter<'a, T>,
    core::slice::IterMut<'a, T>,
    push,
    first,
    last,
    "Vec"
);
indexed!(Vec, alloc::vec::Drain<'_, T>);
sequence!(
    VecDeque,
    alloc::collections::VecDeque<T>,
    alloc::collections::vec_deque::IntoIter<T>,
    alloc::collections::vec_deque::Iter<'a, T>,
    alloc::collections::vec_deque::IterMut<'a, T>,
    push_back,
    front,
    back,
    "VecDeque"
);
indexed!(VecDeque, alloc::collections::vec_deque::Drain<'_, T>);
sequence!(
    LinkedList,
    alloc::collections::LinkedList<T>,
    alloc::collections::linked_list::IntoIter<T>,
    alloc::collections::linked_list::Iter<'a, T>,
    alloc::collections::linked_list::IterMut<'a, T>,
    push_back,
    front,
    back,
    "LinkedList"
);

/// A container's contract, with a consistent order from sorting: what `sorted` gives. Whether items
/// repeat and whether a part is an answer are the container's.
pub type SortedBy<G> =
    Provides<<G as Clauses>::Idempotence, ConsistentOrder, AlwaysEnds, <G as Clauses>::ExitPolicy>;

/// The methods that write a container by hand. A container filled by hand claims what its
/// writes can show, which is nothing about the arrival. So these methods require
/// [`Writable`]. A container is `Writable` in these cases:
///
/// * `Vec<T, ByHand>`;
/// * a container built from [`crate::iter::from_unseen`], or from a std container's
///   iterator ([`crate::iter::from_std`]);
/// * a container from a std `Vec`.
///
/// A `Vec<T, ByHand>` starts from `new`, `default` or `with_capacity`. To read it in an
/// order again, sort it (`sorted`). No method here names a position or an end. A container
/// filled by hand may hold a bag in its arrival order, so "the item at the end" names that
/// order ([`cuts`](Vec::pop)).
macro_rules! writable {
    ($name:ident { $($(#[$d:meta])* fn $m:ident(&mut self $(, $a:ident: $t:ty)*) $(-> $r:ty)? $(where [$($w:tt)*])?;)* }) => {
        impl<T, G: Clauses> $name<T, G> {
            $(
                $(#[$d])*
                pub fn $m(&mut self $(, $a: $t)*) $(-> $r)?
                where
                    G: Writable,
                    $($($w)*)?
                {
                    self.0.$m($($a),*)
                }
            )*
        }
    };
}
writable!(Vec {
    /// Add an item at the end.
    fn push(&mut self, t: T);
    /// Keep the items for which `f` is true.
    fn retain(&mut self, f: impl Fn(&T) -> bool);
    /// Sort in place; the container still claims nothing (see `sorted`).
    fn sort(&mut self) where [T: Ord];
    /// Take out every item.
    fn clear(&mut self);
    /// Room for `n` more items.
    fn reserve(&mut self, n: usize);
});
writable!(VecDeque {
    /// Add an item at the back.
    fn push_back(&mut self, t: T);
    /// Add an item at the front.
    fn push_front(&mut self, t: T);
    /// Keep the items for which `f` is true.
    fn retain(&mut self, f: impl Fn(&T) -> bool);
    /// Take out every item.
    fn clear(&mut self);
});
writable!(LinkedList {
    /// Add an item at the back.
    fn push_back(&mut self, t: T);
    /// Add an item at the front.
    fn push_front(&mut self, t: T);
    /// Take out every item.
    fn clear(&mut self);
});

/// The methods that take items out at a position or an end, and keep the rest. They require
/// what `get` and `drain(range)` require:
///
/// * each item once, since a retry shifts every later position, and changes what is left
///   after a cut;
/// * an order that is the same on every run, since otherwise the item at an end changes;
/// * that a part is an answer, since what is left is read as one.
///
/// So a container filled by hand has none of them: it may hold a bag in its arrival order.
/// A `Vec` from a list contract (`vec!`, an array, a text) has them, and what is left keeps
/// its contract.
macro_rules! cuts {
    ($name:ident { $($(#[$d:meta])* fn $m:ident(&mut self $(, $a:ident: $t:ty)*) $(-> $r:ty)?;)* }) => {
        impl<T, G: Clauses> $name<T, G> {
            $(
                $(#[$d])*
                pub fn $m(&mut self $(, $a: $t)*) $(-> $r)?
                where
                    G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
                {
                    self.0.$m($($a),*)
                }
            )*
        }
    };
}
cuts!(Vec {
    /// Take out the item at the end. A container that may hold a bag in its arrival order
    /// has no end:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{collections::HashSet, execution::ByHand};
    /// let mut v: Vec<u32, ByHand> = HashSet::from([1u32, 2, 3]).into_iter().collect();
    /// // error: items of this stream may arrive more than once, and this consumer sees each arrival
    /// let _ = v.pop();
    /// ```
    /// Nor has a `Vec` of a fold's provisional answers, which is an answer only as a whole:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, iter::declare};
    /// type Estimates = Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds, MustFinish>;
    /// let mut v: Vec<u32, Estimates> = declare::<Estimates, _>([5u32, 9, 1],
    ///     "a literal array that stands for provisional estimates; `MustFinish` is weaker than what it gives").collect();
    /// // error: only the whole of this stream is an answer, and this consumer reads part of it
    /// let _ = v.pop();
    /// ```
    fn pop(&mut self) -> Option<T>;
    /// Take out the item at a position. A container filled by hand has no positions:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{collections::HashSet, execution::ByHand};
    /// let mut v: Vec<u32, ByHand> = HashSet::from([1u32, 2, 3]).into_iter().collect();
    /// // error: items of this stream may arrive more than once, and this consumer sees each arrival
    /// let _ = v.remove(0);
    /// ```
    fn remove(&mut self, i: usize) -> T;
    /// Keep the first `n` items.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// let mut v = vec![3u8, 1, 4];
    /// assert_eq!(v.pop(), Some(4));
    /// v.truncate(1);
    /// assert_eq!(v, vec![3]);
    /// ```
    /// A container filled by hand has no first `n` items:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{collections::HashSet, execution::ByHand};
    /// let mut v: Vec<u32, ByHand> = HashSet::from([1u32, 2, 3]).into_iter().collect();
    /// // error: items of this stream may arrive more than once, and this consumer sees each arrival
    /// v.truncate(1);
    /// ```
    fn truncate(&mut self, n: usize);
});
cuts!(VecDeque {
    /// Take out the item at the back.
    fn pop_back(&mut self) -> Option<T>;
    /// Take out the item at the front. A container filled by hand has no front:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{collections::{HashSet, VecDeque}, execution::ByHand};
    /// let mut q: VecDeque<u32, ByHand> = HashSet::from([1u32, 2, 3]).into_iter().collect();
    /// // error: items of this stream may arrive more than once, and this consumer sees each arrival
    /// let _ = q.pop_front();
    /// ```
    fn pop_front(&mut self) -> Option<T>;
    /// Take out the item at a position.
    fn remove(&mut self, i: usize) -> Option<T>;
    /// Keep the first `n` items.
    fn truncate(&mut self, n: usize);
});
cuts!(LinkedList {
    /// Take out the item at the back.
    fn pop_back(&mut self) -> Option<T>;
    /// Take out the item at the front.
    fn pop_front(&mut self) -> Option<T>;
});
impl<T, G> Vec<T, G> {
    /// A std `Vec` filled by a crate source whose contract `G` the crate argues where it
    /// calls this (`std_iters::read_to_end`).
    #[cfg(feature = "std")]
    pub(crate) fn filled_by(v: alloc::vec::Vec<T>) -> Self {
        Vec(v, P)
    }
    /// Adds an item at the end. It is for a record that the crate writes, and the crate
    /// argues `G` where it calls this (`nonblocking::experimental::Log`).
    #[cfg(feature = "experimental")]
    pub(crate) fn appended(&mut self, t: T) {
        self.0.push(t)
    }
    /// The same positions, each item mapped. A map keeps every clause of the contract but an
    /// order per key (`machines::Keeps`). So the result claims `G` where `G` is in order
    /// across keys. For `cata`'s holes: each takes only a `G` in order with no retries.
    pub(crate) fn remapped<U>(v: alloc::vec::Vec<U>) -> Vec<U, G> {
        Vec(v, P)
    }
    /// The same positions, each item mapped by a closure that may change a pair's key. The
    /// result claims `G` with the keys forgotten, as the crate's `map` does (`data::MapFn`).
    pub(crate) fn rekeyed<U>(v: alloc::vec::Vec<U>) -> Vec<U, Rekeyed<G>>
    where
        G: Clauses,
    {
        Vec(v, P)
    }
    /// The items, for a map over every position in order (`cata`'s holes).
    pub(crate) fn items(&self) -> &[T] {
        &self.0
    }
    /// The items, moved, for the same map.
    pub(crate) fn into_items(self) -> alloc::vec::Vec<T> {
        self.0
    }
}
impl<T, G: Writable> Vec<T, G> {
    /// The std `Vec` inside, for a scope stack (`cata::ScopedEnv`): written by hand, as the
    /// contract declares.
    pub(crate) fn by_hand(&mut self) -> &mut alloc::vec::Vec<T> {
        &mut self.0
    }
}
impl<T, G: Writable> VecDeque<T, G> {
    /// The std `VecDeque` inside, for a scope stack (`cata::ScopedEnv`).
    pub(crate) fn by_hand(&mut self) -> &mut alloc::collections::VecDeque<T> {
        &mut self.0
    }
}
impl<T, G: Writable> Vec<T, G> {
    /// Empty, with room for `n` items, for writes by hand.
    pub fn with_capacity(n: usize) -> Self {
        Vec(alloc::vec::Vec::with_capacity(n), P)
    }
}
/// A std `Vec` claims nothing, so it comes in as a `Vec` filled by hand.
impl<T> From<alloc::vec::Vec<T>> for Vec<T, ByHand> {
    fn from(v: alloc::vec::Vec<T>) -> Self {
        Vec(v, P)
    }
}
/// An array, moved in: the list contract. Its order is written in the source.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// let v = Vec::from([3u8, 1, 4]);
/// assert_eq!((v.first(), v.len()), (Some(&3), 3));
/// assert_eq!(v, vec![3, 1, 4]);
/// ```
/// Law: `Vec::from(a)` is `vec![a[0], a[1], ..]` (Haskell: `fromList`).
impl<T, const N: usize> From<[T; N]> for Vec<T, Plain> {
    fn from(items: [T; N]) -> Self {
        Vec(alloc::vec::Vec::from(items), P)
    }
}
/// An array, copied: the list contract. What std's `b"..".to_vec()` was.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// let v = Vec::from(b"ab");
/// assert_eq!(v, vec![b'a', b'b']);
/// assert_eq!(v.last(), Some(&b'b'));
/// ```
/// Law: `Vec::from(&a) == Vec::from(a.clone())`.
impl<T: Clone, const N: usize> From<&[T; N]> for Vec<T, Plain> {
    fn from(items: &[T; N]) -> Self {
        Vec(alloc::vec::Vec::from(items.as_slice()), P)
    }
}
/// A text's bytes, in its order: [`Text`]. No copy: the bytes are the text. What std's
/// `s.into_bytes()` was.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::execution::Text;
/// let bytes: Vec<u8, Text> = Vec::from(String::from("hé"));
/// assert_eq!((bytes.len(), bytes.first()), (3, Some(&b'h')));
/// assert_eq!(bytes, Vec::from(b"h\xc3\xa9"));
/// ```
/// Law: `Vec::from(s)` is `s.bytes().collect()`, without the copy.
impl From<alloc::string::String> for Vec<u8, Text> {
    fn from(s: alloc::string::String) -> Self {
        Vec(s.into_bytes(), P)
    }
}
/// A bare slice, copied: it claims nothing, so it comes in as a `Vec` filled by hand. To
/// keep a contract, copy a [`Seq`] (`seq.to_vec()`), or an array (`Vec::from(&a)`).
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::execution::ByHand;
/// let bytes: &[u8] = b"ab";
/// let v: Vec<u8, ByHand> = Vec::from(bytes);
/// assert!(v.contains(&b'b'));
/// assert_eq!(v.sorted().first(), Some(&b'a'));
/// ```
/// It does not come in as the list contract: a slice does not declare what filled it.
/// ```compile_fail,E0308
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// let bytes: &[u8] = b"ab";
/// let v: Vec<u8> = Vec::from(bytes); // expected `Vec<u8>` (`Plain`), found a `Vec` by hand
/// ```
impl<T: Clone> From<&[T]> for Vec<T, ByHand> {
    fn from(items: &[T]) -> Self {
        Vec(alloc::vec::Vec::from(items), P)
    }
}
/// The item at a position, or a part by a range of positions, as for `get`. It panics past
/// the end, as std's does. One impl for every index, so that a container with no positions gets
/// the contract's own error message rather than rustc's "cannot index".
impl<T, G: Clauses, I: core::slice::SliceIndex<[T]>> Index<I> for Vec<T, G>
where
    G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
{
    type Output = I::Output;
    fn index(&self, i: I) -> &I::Output {
        &self.0[i]
    }
}
/// The item at a position, as for `get`. It panics past the end, as std's does.
impl<T, G: Clauses> Index<usize> for VecDeque<T, G>
where
    G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
{
    type Output = T;
    fn index(&self, i: usize) -> &T {
        &self.0[i]
    }
}

/// A borrowed slice that keeps the contract of what filled it: `&[T]` plus `G`. Take one in
/// place of a `&[T]` parameter, so that the caller's contract reaches you.
///
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::Seq, execution::Plain, fold::Last};
/// fn last_word<'a>(words: Seq<'_, &'a str>) -> Option<&'a str> {
///     words.iter().last().copied()
/// }
/// let v: Vec<&str> = vec!["a", "b", "c"];
/// assert_eq!(last_word(v.as_seq()), Some("c"));
/// assert_eq!(last_word(Seq::from(&["x", "y"])), Some("y")); // an array: the list contract
/// ```
///
/// A slice of no known origin claims nothing; [`Seq::declare`] claims more, with its
/// reasoning. A `Seq` of a bag keeps the bag contract: it has a length, and no positions.
pub struct Seq<'a, T, G = Plain>(&'a [T], P<G>);

/// What `chunks` reads: runs of a slice, each a [`Seq`] with the slice's contract.
pub type Runs<'a, T, G> = core::iter::Map<core::slice::Chunks<'a, T>, fn(&'a [T]) -> Seq<'a, T, G>>;

/// What `split_inclusive` reads: runs of a slice, each ending at an item in a class, each a
/// [`Seq`] with the slice's contract.
pub type RunsTo<'a, T, G, F> =
    core::iter::Map<core::slice::SplitInclusive<'a, T, F>, fn(&'a [T]) -> Seq<'a, T, G>>;

impl<T, G> Clone for Seq<'_, T, G> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T, G> Copy for Seq<'_, T, G> {}
impl<T: fmt::Debug, G> fmt::Debug for Seq<'_, T, G> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.0).finish()
    }
}

impl<'a, T, const N: usize> From<&'a [T; N]> for Seq<'a, T, Plain> {
    fn from(a: &'a [T; N]) -> Self {
        Seq(a, P)
    }
}

impl<'a, T, G: Clauses> Seq<'a, T, G> {
    /// A slice, with a claim about what filled it. `lawful_reasoning` records why: for a
    /// message's bytes, "its order is its content".
    pub fn declare(items: &'a [T], lawful_reasoning: &'static str) -> Self
    where
        G::Finiteness: GivenEnding,
    {
        crate::iter::claimed(lawful_reasoning);
        Seq(items, P)
    }
    /// The number of items. A retry adds one, so it needs no retries, as `Vec::len`.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::HashSet;
    /// assert_eq!(vec![7u8, 7, 9].as_seq().len(), 3);
    /// assert_eq!(Vec::from_stream(HashSet::from([7u8, 9])).as_seq().len(), 2); // a bag counts
    /// ```
    /// Under `Idempotent`, `[7, 7, 9]` is `[7, 9]`: two lengths, 3 and 2, are true of one
    /// value, so the value has no length.
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, iter::declare};
    /// let a = Vec::from_stream(declare::<Stutters, _>([7u8, 7, 9], "a literal array in its written order; the second 7 is a retried step, which `Stutters` allows"));
    /// // error: items of this stream may arrive more than once, and this consumer sees each arrival
    /// let _ = a.as_seq().len();
    /// ```
    pub fn len(&self) -> usize
    where
        G: Counts,
    {
        self.0.len()
    }
    /// Whether there are none.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    /// The items, under the contract `G`, ended: a slice ends, whatever `G` said of the
    /// stream that filled it.
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::execution::*;
    /// fn endless<I: IntoIterator>(s: I) -> I where I::Contract: Satisfies<Needs<Idempotent, AnyOrder, NeverEnds, AnyExit>> { s }
    /// let xs: Vec<u32, Provides<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>> = vec![10u32, 20].into_iter().collect();
    /// // error: this stream may end, and this consumer needs one that never ends
    /// let _ = endless(xs.as_seq());
    /// ```
    pub fn iter(&self) -> Iter<core::slice::Iter<'a, T>, WithEnd<G, AlwaysEnds>> {
        Iter::new(self.0.iter())
    }
    /// The item at a position: positions mean something only in an order.
    pub fn get(&self, i: usize) -> Option<&'a T>
    where
        G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        self.0.get(i)
    }
    /// The slice itself. It claims nothing once out: read it here, or keep the `Seq`.
    pub fn as_slice(&self) -> &'a [T]
    where
        G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        self.0
    }
    /// The part at `range` of positions, with the same contract.
    pub fn slice(&self, range: impl core::slice::SliceIndex<[T], Output = [T]>) -> Seq<'a, T, G>
    where
        G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        Seq(&self.0[range], P)
    }
    /// Split at a position.
    pub fn split_at(&self, mid: usize) -> (Seq<'a, T, G>, Seq<'a, T, G>)
    where
        G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        let (a, b) = self.0.split_at(mid);
        (Seq(a, P), Seq(b, P))
    }
    /// Every run of `n` neighbours, in order.
    pub fn windows(&self, n: usize) -> Iter<core::slice::Windows<'a, T>, WithEnd<G, AlwaysEnds>>
    where
        G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        Iter::new(self.0.windows(n))
    }
    /// The items in runs of `n`, in order, the last maybe shorter, each run a `Seq` with this
    /// contract. A run is an item. A state may take one run at a time where taking the run
    /// equals taking its items in order (`Action.feed-++`). That is the lawful
    /// fast path: a step that takes a run may use a whole-slice routine (`memchr`,
    /// `copy_from_slice`).
    pub fn chunks(&self, n: usize) -> Iter<Runs<'a, T, G>, WithEnd<G, AlwaysEnds>>
    where
        G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        Iter::new(core::iter::Iterator::map(
            self.0.chunks(n),
            Seq::part as fn(&'a [T]) -> Seq<'a, T, G>,
        ))
    }
    /// The items in runs, in order, each run a `Seq` with this contract (std's
    /// `split_inclusive`). Each run ends at the first item in the class `stop` (`stop` holds
    /// for it). The last run ends where the items do. The items choose the cut points. So a
    /// state can take "everything up to the next delimiter, and the delimiter" in one step.
    /// The run is an item, and taking it equals taking its items in order (`Action.feed-++`).
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::Seq;
    /// let text = *b"ab,c,,d";
    /// let runs: Vec<Vec<u8>> = Seq::from(&text)
    ///     .split_inclusive(|b| *b == b',')
    ///     .map(|run| run.to_vec())
    ///     .collect();
    /// assert_eq!(runs, vec![Vec::from(b"ab,"), Vec::from(b"c,"), Vec::from(b","), Vec::from(b"d")]);
    /// // The runs, end to end, are the items: no item is lost, repeated or moved.
    /// let flat: Vec<u8> = Seq::from(&text).split_inclusive(|b| *b == b',').collect::<Vec<_>>().concat();
    /// assert_eq!(flat, Vec::from(&text));
    /// ```
    ///
    /// # Laws
    /// For `runs = s.split_inclusive(stop)`:
    /// * **Concatenation:** the runs, end to end, are `s` (`concat runs == s`). A fold of the
    ///   runs into a state that takes a run as its items in order is a fold of `s`
    ///   (`Action.feed-++`).
    /// * **Cuts:** in each run, `stop` holds for the last item if for any, and for no other.
    ///   Every run but the last ends with an item for which `stop` holds.
    /// * **No empty runs:** an empty `s` gives no runs, and no run is empty.
    ///
    /// In Haskell, with `break`: `runs [] = []`, `runs xs = case break stop xs of (a, [])
    /// -> [a]; (a, c : rest) -> (a ++ [c]) : runs rest`. `stop` is an `Fn`: each cut depends
    /// on its item alone, not on the items seen before it.
    pub fn split_inclusive<F>(&self, stop: F) -> Iter<RunsTo<'a, T, G, F>, WithEnd<G, AlwaysEnds>>
    where
        F: Fn(&T) -> bool,
        G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        Iter::new(core::iter::Iterator::map(
            self.0.split_inclusive(stop),
            Seq::part as fn(&'a [T]) -> Seq<'a, T, G>,
        ))
    }
    /// The items, for a step in this crate that takes the run whole under a bound on `G`.
    pub(crate) fn items(&self) -> &'a [T] {
        self.0
    }
    /// A run of a sequence with this contract: a part of something list-like is list-like.
    fn part(run: &'a [T]) -> Seq<'a, T, G> {
        Seq(run, P)
    }
    /// An owned container with the same contract.
    pub fn to_vec(&self) -> Vec<T, G>
    where
        T: Clone,
    {
        Vec(self.0.to_vec(), P)
    }
}
impl<T, G: Clauses> Index<usize> for Seq<'_, T, G>
where
    G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
{
    type Output = T;
    fn index(&self, i: usize) -> &T {
        &self.0[i]
    }
}
/// What `concat` gives: the pieces read in turn, as `flat_map` reads them ([`Flattened`]),
/// to the end. Two list contracts give the list contract.
pub type Concatenated<G, H> = WithEnd<<G as Flattened<H>>::Contract, AlwaysEnds>;

/// The runs copied end to end, into one std `Vec` sized once.
fn concat_runs<'r, T: Clone + 'r, I>(runs: I) -> alloc::vec::Vec<T>
where
    I: core::iter::Iterator<Item = &'r [T]> + Clone,
{
    let n = runs.clone().map(<[T]>::len).sum();
    runs.fold(alloc::vec::Vec::with_capacity(n), |mut out, run| {
        out.extend_from_slice(run);
        out
    })
}

impl<T: Clone, G: Clauses, H: Clauses> Vec<Vec<T, H>, G> {
    /// The pieces copied end to end into one `Vec`: std's `concat`, keeping contracts. The
    /// order is the outer order times the inner order, as [`Flattened`] gives. So pieces under
    /// the list contract, in a `Vec` under it, give the list contract. A bag of pieces gives no
    /// order.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// let rows = vec![vec![1u8, 2], vec![], vec![3]];
    /// let flat: Vec<u8> = rows.concat();
    /// assert_eq!(flat, vec![1, 2, 3]);
    /// assert_eq!(flat, rows.into_iter().flatten().collect::<Vec<u8>>());
    /// ```
    /// Laws: `xss.concat()` is `xss.into_iter().flatten().collect()`. The concat of one piece
    /// is that piece, and the concat of none is empty. The concat of concats is one concat
    /// (Haskell: `concat`, the list monad's `join`).
    ///
    /// The contract flows through: pieces kept in a set have no first piece, so neither has
    /// their concat a first item.
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::HashSet;
    /// let pieces = Vec::from_stream(HashSet::from([vec![1u8], vec![2]]));
    /// let first = pieces.concat().first(); // this stream has no order that is the same on every run, ...
    /// ```
    pub fn concat(&self) -> Vec<T, Concatenated<G, H>>
    where
        G: Flattened<H>,
    {
        Vec(concat_runs(self.0.iter().map(|v| v.0.as_slice())), P)
    }
}
impl<T: Clone, G: Clauses, H: Clauses> Vec<Seq<'_, T, H>, G> {
    /// The borrowed pieces copied end to end, as [`Vec::concat`] for a `Vec` of `Vec`s.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::Seq;
    /// let (a, b) = ([1u8, 2], [3u8]);
    /// let flat: Vec<u8> = vec![Seq::from(&a), Seq::from(&b)].concat();
    /// assert_eq!(flat, vec![1, 2, 3]);
    /// ```
    pub fn concat(&self) -> Vec<T, Concatenated<G, H>>
    where
        G: Flattened<H>,
    {
        Vec(concat_runs(self.0.iter().map(|s| s.0)), P)
    }
}
impl<T: Clone, G: Clauses, H: Clauses> Seq<'_, Vec<T, H>, G> {
    /// The pieces copied end to end, as [`Vec::concat`] for a `Vec` of `Vec`s.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::Seq;
    /// let rows = [vec![1u8], vec![2, 3]];
    /// let flat: Vec<u8> = Seq::from(&rows).concat();
    /// assert_eq!(flat, vec![1, 2, 3]);
    /// ```
    pub fn concat(&self) -> Vec<T, Concatenated<G, H>>
    where
        G: Flattened<H>,
    {
        Vec(concat_runs(self.0.iter().map(|v| v.0.as_slice())), P)
    }
}
impl<T: Clone, G: Clauses, H: Clauses> Seq<'_, Seq<'_, T, H>, G> {
    /// The borrowed pieces copied end to end, as [`Vec::concat`] for a `Vec` of `Vec`s.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::Seq;
    /// let (a, b) = (*b"ab", *b"c");
    /// let pieces = [Seq::from(&a), Seq::from(&b)];
    /// let flat: Vec<u8> = Seq::from(&pieces).concat();
    /// assert_eq!(flat, Vec::from(b"abc"));
    /// ```
    pub fn concat(&self) -> Vec<T, Concatenated<G, H>>
    where
        G: Flattened<H>,
    {
        Vec(concat_runs(self.0.iter().map(|s| s.0)), P)
    }
}

/// The items, as [`Seq::iter`]: ended.
impl<'a, T, G: Clauses> IntoIterator for Seq<'a, T, G> {
    type Item = &'a T;
    type Contract = WithEnd<G, AlwaysEnds>;
    type IntoIter = Iter<core::slice::Iter<'a, T>, WithEnd<G, AlwaysEnds>>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<T, G: Clauses> Vec<T, G> {
    /// Cut at position `at`: `self` keeps the first `at` items, the rest are returned. Both
    /// keep `G`, as a part of something list-like is list-like (`drain(range)`, [`Seq::split_at`]). It panics
    /// if `at` is past the end, as std's does.
    ///
    /// What it requires, clause by clause ([`Splits`]):
    ///
    /// * each item once, since a retry shifts every later position;
    /// * an order that is the same on every run, since otherwise the items on each side
    ///   change;
    /// * that a part is an answer, since each side is read as one.
    ///
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// let mut a = vec![1u8, 2, 3];
    /// let b = a.split_off(1);
    /// assert_eq!((a.clone(), b.first()), (vec![1], Some(&2)));
    /// ```
    /// A container filled by hand is not cut. It may hold a bag in its arrival order, so the
    /// items on each side show that order:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{collections::HashSet, execution::ByHand};
    /// let mut by_hand: Vec<u8, ByHand> = HashSet::from([1u8, 2, 3]).into_iter().collect();
    /// // error: items of this stream may arrive more than once, and this consumer sees each arrival
    /// let tail = by_hand.split_off(2);
    /// ```
    /// A list contract splits, from `vec!`, an array or a text, and so does generic code that
    /// pins the clauses a cut needs:
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::execution::*;
    /// fn halves<G>(mut v: Vec<u8, G>) -> (Vec<u8, G>, Vec<u8, G>)
    /// where
    ///     G: Clauses<Idempotence = RepeatsMatter, Consistency = ConsistentOrder, ExitPolicy = CanExitEarly>,
    /// {
    ///     let back = v.split_off(v.len() / 2);
    ///     (v, back)
    /// }
    /// let (a, b) = halves(Vec::from([1u8, 2, 3, 4]));
    /// assert_eq!((a, b), (vec![1, 2], vec![3, 4]));
    /// let (head, tail) = halves(Vec::<u8, Text>::from(String::from("abcd")));
    /// assert_eq!((head.first(), tail.first()), (Some(&b'a'), Some(&b'c')));
    /// ```
    /// Laws: `let b = a.split_off(n); a.eat(b)` gives back the old `a`; with
    /// positions, `a.len() == n`.
    ///
    /// A bag has no positions: which items fall on each side changes from run to run.
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::HashSet;
    /// let mut bag = Vec::from_stream(HashSet::from([1u8, 2, 3]));
    /// let rest = bag.split_off(1); // this stream has no order that is the same on every run, ...
    /// ```
    /// Nor has a stream whose retries are noise (`Idempotent`, in order): a retry shifts the
    /// cut.
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{execution::*, iter::declare};
    /// let mut ids = Vec::from_stream(declare::<Stutters, _>([7u8, 7, 9], "a literal array in its written order; the second 7 is a retried step, which `Stutters` allows"));
    /// let rest = ids.split_off(1); // items of this stream may arrive more than once, ...
    /// ```
    /// Nor a `Vec` of a fold's yields, which is right only as a whole:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::fold::sum;
    /// let mut yields = Vec::from_stream(vec![3u32, 1].into_iter().through(sum()));
    /// let rest = yields.split_off(1); // only the whole of this stream is an answer, ...
    /// ```
    pub fn split_off(&mut self, at: usize) -> Self
    where
        G: Splits,
    {
        Vec(self.0.split_off(at), P)
    }
    /// The items, borrowed, keeping the contract: what to pass in place of a `&[T]`
    /// argument.
    pub fn as_seq(&self) -> Seq<'_, T, G> {
        Seq(&self.0, P)
    }
    /// The items as a slice: every position at once, so it needs what `get` needs. The slice is
    /// std's, and its own iterators carry no contract; read the container with `iter` for one.
    pub fn as_slice(&self) -> &[T]
    where
        G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        &self.0
    }
    /// Every run of `n` neighbours, in order: positions, as for `get`. Each window is a step.
    pub fn windows(&self, n: usize) -> Iter<core::slice::Windows<'_, T>, WithEnd<G, AlwaysEnds>>
    where
        G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        Iter::new(self.0.windows(n))
    }
    /// The items in runs of `n`, in order, the last maybe shorter, each a `Seq` with this
    /// contract: see [`Seq::chunks`].
    pub fn chunks(&self, n: usize) -> Iter<Runs<'_, T, G>, WithEnd<G, AlwaysEnds>>
    where
        G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        self.as_seq().chunks(n)
    }
    /// The items in runs, each ending at the first item in the class `stop`, each a `Seq`
    /// with this contract: see [`Seq::split_inclusive`].
    pub fn split_inclusive<F>(&self, stop: F) -> Iter<RunsTo<'_, T, G, F>, WithEnd<G, AlwaysEnds>>
    where
        F: Fn(&T) -> bool,
        G: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>,
    {
        self.as_seq().split_inclusive(stop)
    }
    /// The pieces joined into one text with `sep` between them, as std's `join`. The text is
    /// read in order afterwards, so the pieces need an order and no retries.
    pub fn join(&self, sep: &str) -> alloc::string::String
    where
        T: Borrow<str>,
        G: Satisfies<Strict>,
    {
        self.0.join(sep)
    }
    /// The items sorted: an order that comes from the items, which order the same in every
    /// session, so it is consistent whatever the arrival was[^p1].
    /// Whether items repeat is kept[^p2]; a repeat stays next to
    /// itself. The proofs cover arrivals of each item once (`RepeatsMatter`). For
    /// `Idempotent` arrivals, both claims are argued, not proved.
    ///
    /// [^p1]: Proved in `agda/`, for arrivals of each item once: `Sorted.sorted-is-bag-invariant`.
    /// [^p2]: Proved in `agda/`, for arrivals of each item once: `Sorted.sort-keeps-the-bag`.
    pub fn sorted(mut self) -> Vec<T, SortedBy<G>>
    where
        T: StableOrd,
    {
        self.0.sort();
        Vec(self.0, P)
    }
}
impl<T, G: Clauses> VecDeque<T, G> {
    /// The items sorted, as for [`Vec::sorted`].
    pub fn sorted(mut self) -> VecDeque<T, SortedBy<G>>
    where
        T: StableOrd,
    {
        self.0.make_contiguous().sort();
        VecDeque(self.0, P)
    }
}

impl<T> Vec<T> {
    /// What `vec![a, b, c]` expands to: the order written.
    #[doc(hidden)]
    pub fn __literal<const N: usize>(items: [T; N]) -> Self {
        Vec(alloc::vec::Vec::from(items), P)
    }
    /// What `vec![x; n]` expands to: `n` copies of `x`.
    #[doc(hidden)]
    pub fn __repeat(x: T, n: usize) -> Self
    where
        T: Clone + Wysiwyg,
    {
        Vec(alloc::vec![x; n], P)
    }
}

/// A `Vec` in the order written (the list contract), as std's `vec!`: `vec![a, b, c]`, `vec![x; n]` or
/// `vec![]`. It is a [`collections::Vec`](crate::collections::Vec) that provides
/// [`Plain`](crate::execution::Plain). `vec![x; n]` copies `x` for `n` readers, so `x` is
/// `Clone` and [`Wysiwyg`](crate::base::Wysiwyg).
#[macro_export]
macro_rules! vec {
    () => {
        $crate::collections::Vec::new()
    };
    ($x:expr; $n:expr) => {
        $crate::collections::Vec::__repeat($x, $n)
    };
    ($($x:expr),+ $(,)?) => {
        $crate::collections::Vec::__literal([$($x),+])
    };
}

/// std's `BinaryHeap`, with [`StableOrd`] items: a bag that gives its largest first. It
/// records two clauses of the stream it was built from. `U` is the idempotence: whether one
/// arrival may put an item there twice. `E` is the exit policy: whether a part is an answer.
/// See the module docs.
///
/// It forgets the order its items came in, and keeps how many there are. Built from a
/// stream, it needs that stream to meet `U` and `E`. A heap filled by hand
/// (`BinaryHeap<T, Idempotent>`) does not claim each item once. Its own layout depends on the
/// order of arrival, so reading it in place gives every item in no declared order. `peek`,
/// `pop` and `into_sorted_vec` give the items by size, which does not depend on the order,
/// because nothing tells two equal items apart. The largest is one item read as an answer,
/// so, as `first` on a container, it needs `E` to make a part an answer. A count needs `U` to
/// make each item arrive once, and so does `pop`, since a loop of `pop` counts.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::collections::{BTreeSet, BinaryHeap};
/// let heap: BinaryHeap<u32> = BTreeSet::from([3u32, 9, 4]).into_iter().collect();
/// assert_eq!(heap.peek(), Some(&9));
/// assert_eq!(heap.into_sorted_vec(), vec![3, 4, 9]);
/// ```
/// A stream that may retry a step changes its count:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::BinaryHeap, iter::from_std};
/// let heap: BinaryHeap<u32> = from_std([3u32, 9]).collect();
/// ```
/// a heap that claims each item once is not filled by hand:
/// ```compile_fail,E0599
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::collections::BinaryHeap;
/// let mut heap: BinaryHeap<u32> = BinaryHeap::default();
/// heap.push(3);
/// ```
/// and the largest of a heap built from provisional estimates, of which only the whole is an
/// answer, is not one:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::BinaryHeap, execution::*, faucet_by_pull};
/// struct Estimates(u32);
/// faucet_by_pull! { [] Estimates => u32, Provides<RepeatsMatter, ConsistentOrder, AlwaysEnds, MustFinish>; }
/// impl Iterator for Estimates {
///     fn next(&mut self, _: Sealed) -> Option<u32> {
///         self.0 = self.0.checked_sub(1)?;
///         Some(self.0)
///     }
/// }
/// let heap: BinaryHeap<u32, RepeatsMatter, MustFinish> = Estimates(3).collect();
/// heap.peek();
/// ```
pub struct BinaryHeap<T, U = RepeatsMatter, E = CanExitEarly>(
    alloc::collections::BinaryHeap<T>,
    P<fn() -> (U, E)>,
);
/// What a heap gives when read in place: its two clauses, in no declared order.
type Heaped<U, E> = Provides<U, AnyOrder, AlwaysEnds, E>;

impl<T: StableOrd, U, E> BinaryHeap<T, U, E>
where
    Heaped<U, E>: Clauses,
{
    /// The number of items. As for a container, it needs no retries.
    pub fn len(&self) -> usize
    where
        Heaped<U, E>: Counts,
    {
        self.0.len()
    }
    /// Whether there are no items.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    /// The largest item: one item read as an answer, so a part must be one.
    pub fn peek(&self) -> Option<&T>
    where
        Heaped<U, E>: Satisfies<MayStop<Idempotent, AnyOrder>>,
    {
        self.0.peek()
    }
    /// Take out the largest item, as for `peek`. What is left is one fewer, so a loop of `pop`
    /// counts the items, and as for `len` it needs no retries. A heap filled by hand may hold
    /// a retry:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{collections::BinaryHeap, execution::Idempotent};
    /// let mut heap: BinaryHeap<u32, Idempotent> = vec![1u32, 2].into_iter().collect();
    /// // error: items of this stream may arrive more than once, and this consumer sees each arrival
    /// let _ = heap.pop();
    /// ```
    pub fn pop(&mut self) -> Option<T>
    where
        Heaped<U, E>: Satisfies<MayStop<RepeatsMatter, AnyOrder>>,
    {
        self.0.pop()
    }
    /// Read the items in place, in no declared order.
    pub fn iter(&self) -> Iter<alloc::collections::binary_heap::Iter<'_, T>, Heaped<U, E>> {
        Iter::new(self.0.iter())
    }
    /// Take every item out, in no declared order.
    pub fn drain(&mut self) -> Iter<alloc::collections::binary_heap::Drain<'_, T>, Heaped<U, E>> {
        Iter::new(self.0.drain())
    }
    /// The items, smallest first. The order comes from the items, and the other clauses are
    /// the heap's. So its first item is an answer exactly when the heap's largest is.
    pub fn into_sorted_vec(self) -> Vec<T, Provides<U, ConsistentOrder, AlwaysEnds, E>> {
        Vec(self.0.into_sorted_vec(), P)
    }
    /// The items as they are laid out: in no declared order.
    pub fn into_vec(self) -> Vec<T, Heaped<U, E>> {
        Vec(self.0.into_vec(), P)
    }
    /// The std value. It carries no contract.
    pub fn into_std(self) -> alloc::collections::BinaryHeap<T> {
        self.0
    }
}
impl<T: StableOrd, U, E> BinaryHeap<T, U, E> {
    /// Empty. An empty heap is true of any contract; what fills it decides the rest.
    pub const fn new() -> Self {
        BinaryHeap(alloc::collections::BinaryHeap::new(), P)
    }
}
impl<T: StableOrd, E: Exits> BinaryHeap<T, Idempotent, E> {
    /// Add an item: one more. A heap filled by hand does not claim that each item arrived
    /// once.
    pub fn push(&mut self, x: T) {
        self.0.push(x)
    }
}
/// A std heap claims nothing about how its items arrived.
impl<T: StableOrd> From<alloc::collections::BinaryHeap<T>> for BinaryHeap<T, Idempotent> {
    fn from(h: alloc::collections::BinaryHeap<T>) -> Self {
        BinaryHeap(h, P)
    }
}
/// A container's items as a bag, with the container's clauses.
impl<T: StableOrd, G: Clauses> From<Vec<T, G>> for BinaryHeap<T, G::Idempotence, G::ExitPolicy> {
    fn from(v: Vec<T, G>) -> Self {
        BinaryHeap(v.0.into(), P)
    }
}
impl<T: StableOrd, G> HasUnit for ListBuilder<alloc::collections::BinaryHeap<T>, G> {
    fn unit() -> Self {
        ListBuilder(alloc::collections::BinaryHeap::new(), P)
    }
}
/// A heap's builder: it counts the items, so it needs the heap's idempotence, and no order.
impl<T: StableOrd, U, E: Exits> MutatedBy<T>
    for ListBuilder<alloc::collections::BinaryHeap<T>, Needs<U, AnyOrder, AnyEnding, E>>
where
    Needs<U, AnyOrder, AnyEnding, E>: Clauses,
{
    type Contract = Needs<U, AnyOrder, AnyEnding, E>;
    type Error = Infallible;
    fn try_eat(&mut self, t: T) -> Result<(), Infallible> {
        self.0.push(t);
        Ok(())
    }
}
impl<T: StableOrd, U, E: Exits> crate::iter::FromIterator<T> for BinaryHeap<T, U, E>
where
    Needs<U, AnyOrder, AnyEnding, E>: Clauses,
{
    type Builder = ListBuilder<alloc::collections::BinaryHeap<T>, Needs<U, AnyOrder, AnyEnding, E>>;
    fn seal(built: Result<Self::Builder, Infallible>, _: crate::sealing::Sealed<'_>) -> Self {
        match built {
            Ok(filled) => BinaryHeap(filled.0, P),
            Err(never) => match never {},
        }
    }
}
impl<T: StableOrd, U, E> IntoIterator for BinaryHeap<T, U, E>
where
    Heaped<U, E>: Clauses,
{
    type Item = T;
    type Contract = Heaped<U, E>;
    type IntoIter = Iter<alloc::collections::binary_heap::IntoIter<T>, Heaped<U, E>>;
    fn into_iter(self) -> Self::IntoIter {
        Iter::new(core::iter::IntoIterator::into_iter(self.0))
    }
}
impl<'a, T: StableOrd, U, E> IntoIterator for &'a BinaryHeap<T, U, E>
where
    Heaped<U, E>: Clauses,
{
    type Item = &'a T;
    type Contract = Heaped<U, E>;
    type IntoIter = Iter<alloc::collections::binary_heap::Iter<'a, T>, Heaped<U, E>>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<T: StableOrd, E> HasUnit for BinaryHeap<T, Idempotent, E> {
    fn unit() -> Self {
        BinaryHeap::new()
    }
}
/// A heap filled by hand takes items in no declared order: it claims nothing about the
/// arrival.
impl<T: StableOrd, E: Exits> MutatedBy<T> for BinaryHeap<T, Idempotent, E> {
    type Contract = Needs<Idempotent, AnyOrder, AnyEnding, E>;
    type Error = Infallible;
    fn try_eat(&mut self, t: T) -> Result<(), Infallible> {
        self.0.push(t);
        Ok(())
    }
}
impl<T: Clone, U, E> Clone for BinaryHeap<T, U, E> {
    fn clone(&self) -> Self {
        BinaryHeap(self.0.clone(), P)
    }
}
impl<T: StableOrd, U, E> Default for BinaryHeap<T, U, E> {
    fn default() -> Self {
        BinaryHeap::new()
    }
}
/// Shows the items as they are laid out.
impl<T: fmt::Debug, U, E> fmt::Debug for BinaryHeap<T, U, E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}
impl<T: Wysiwyg, U, E> Wysiwyg for BinaryHeap<T, U, E> {}

/// What a map or set gives when its order comes from its keys.
type Sorted = Plain;
/// What a hashed map or set gives.
#[cfg(feature = "std")]
type Hashed = Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>;
/// What a hashed map's entries give: the keys in no declared order, and within each key one
/// value, which is trivially in order. So `map_values` keeps it and a map can be rebuilt
/// with `collect`; changing the keys (`rekey`) forgets it.
#[cfg(feature = "std")]
type HashedPairs =
    Provides<RepeatsMatter, Per<AnyOrder, ConsistentOrder>, AlwaysEnds, CanExitEarly>;

/// std's `BTreeMap`, with [`StableOrd`] keys: every entry once, sorted by key. See the
/// module docs.
///
/// As a state it is a map of summaries: the value of key `k` starts from its unit and takes
/// the items paired with `k`. It needs, within each key, what one value needs, and nothing
/// across keys[^p1].
///
/// [^p1]: Proved in `agda/`: `Keyed.MapOfStates.key-order-irrelevant`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BTreeMap<K, V>(alloc::collections::BTreeMap<K, V>);
/// std's `BTreeSet`, with [`StableOrd`] items: every item once, sorted. See the module docs.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BTreeSet<T>(alloc::collections::BTreeSet<T>);

// Written by hand: a derived `Default` asks `K: Default` and `V: Default`, which an empty
// map does not use.
impl<K: StableOrd, V> Default for BTreeMap<K, V> {
    fn default() -> Self {
        Self::new()
    }
}
impl<T: StableOrd> Default for BTreeSet<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: StableOrd, V> BTreeMap<K, V> {
    /// Empty.
    pub const fn new() -> Self {
        BTreeMap(alloc::collections::BTreeMap::new())
    }
    /// The number of keys.
    pub fn len(&self) -> usize {
        self.0.len()
    }
    /// Whether there are no keys.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    /// The value of a key.
    pub fn get<Q: ?Sized + Ord>(&self, k: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        self.0.get(k)
    }
    /// Whether a key is there.
    pub fn contains_key<Q: ?Sized + Ord>(&self, k: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.0.contains_key(k)
    }
    /// Give a key a value; the old value, if there was one.
    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
        self.0.insert(k, v)
    }
    /// A key's place, to read or change its value: std's `Entry`.
    pub fn entry(&mut self, k: K) -> alloc::collections::btree_map::Entry<'_, K, V> {
        self.0.entry(k)
    }
    /// Take a key out; its value, if it was there.
    pub fn remove<Q: ?Sized + Ord>(&mut self, k: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        self.0.remove(k)
    }
    /// The entry with the smallest key.
    pub fn first_key_value(&self) -> Option<(&K, &V)> {
        self.0.first_key_value()
    }
    /// The entry with the largest key.
    pub fn last_key_value(&self) -> Option<(&K, &V)> {
        self.0.last_key_value()
    }
    /// Read the entries in place, sorted by key.
    pub fn iter(&self) -> btree_map::Iter<'_, K, V> {
        Iter::new(self.0.iter())
    }
    /// Change the values in place, sorted by key.
    pub fn iter_mut(&mut self) -> btree_map::IterMut<'_, K, V> {
        Iter::new(self.0.iter_mut())
    }
    /// The keys, sorted.
    pub fn keys(&self) -> btree_map::Keys<'_, K, V> {
        Iter::new(self.0.keys())
    }
    /// The values, sorted by key.
    pub fn values(&self) -> btree_map::Values<'_, K, V> {
        Iter::new(self.0.values())
    }
    /// Change the values in place, sorted by key.
    pub fn values_mut(&mut self) -> btree_map::ValuesMut<'_, K, V> {
        Iter::new(self.0.values_mut())
    }
    /// The keys, sorted, taken out.
    pub fn into_keys(self) -> btree_map::IntoKeys<K, V> {
        Iter::new(self.0.into_keys())
    }
    /// The values, sorted by key, taken out.
    pub fn into_values(self) -> btree_map::IntoValues<K, V> {
        Iter::new(self.0.into_values())
    }
    /// The entries whose keys are in `range`, sorted by key.
    pub fn range<Q: ?Sized + Ord, R: RangeBounds<Q>>(&self, range: R) -> btree_map::Range<'_, K, V>
    where
        K: Borrow<Q>,
    {
        Iter::new(self.0.range(range))
    }
    /// Change the values whose keys are in `range`, sorted by key.
    pub fn range_mut<Q: ?Sized + Ord, R: RangeBounds<Q>>(
        &mut self,
        range: R,
    ) -> btree_map::RangeMut<'_, K, V>
    where
        K: Borrow<Q>,
    {
        Iter::new(self.0.range_mut(range))
    }
    /// The std value. It carries no contract.
    pub fn into_std(self) -> alloc::collections::BTreeMap<K, V> {
        self.0
    }
}
impl<'a, K: StableOrd, V> IntoIterator for &'a mut BTreeMap<K, V> {
    type Item = (&'a K, &'a mut V);
    type Contract = Sorted;
    type IntoIter = btree_map::IterMut<'a, K, V>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}
impl<T: StableOrd> BTreeSet<T> {
    /// Empty.
    pub const fn new() -> Self {
        BTreeSet(alloc::collections::BTreeSet::new())
    }
    /// The number of items.
    pub fn len(&self) -> usize {
        self.0.len()
    }
    /// Whether there are no items.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    /// Whether an item is there.
    pub fn contains<Q: ?Sized + Ord>(&self, x: &Q) -> bool
    where
        T: Borrow<Q>,
    {
        self.0.contains(x)
    }
    /// Add an item; whether it was new.
    pub fn insert(&mut self, x: T) -> bool {
        self.0.insert(x)
    }
    /// Take an item out; whether it was there.
    pub fn remove<Q: ?Sized + Ord>(&mut self, x: &Q) -> bool
    where
        T: Borrow<Q>,
    {
        self.0.remove(x)
    }
    /// The smallest item.
    pub fn first(&self) -> Option<&T> {
        self.0.first()
    }
    /// The largest item.
    pub fn last(&self) -> Option<&T> {
        self.0.last()
    }
    /// Read the items in place, sorted.
    pub fn iter(&self) -> btree_set::Iter<'_, T> {
        Iter::new(self.0.iter())
    }
    /// The items in `range`, sorted.
    pub fn range<Q: ?Sized + Ord, R: RangeBounds<Q>>(&self, range: R) -> btree_set::Range<'_, T>
    where
        T: Borrow<Q>,
    {
        Iter::new(self.0.range(range))
    }
    /// The items in either set, each once, sorted.
    pub fn union<'a>(&'a self, other: &'a Self) -> btree_set::Union<'a, T> {
        Iter::new(self.0.union(&other.0))
    }
    /// The items in both sets, sorted.
    pub fn intersection<'a>(&'a self, other: &'a Self) -> btree_set::Intersection<'a, T> {
        Iter::new(self.0.intersection(&other.0))
    }
    /// The items in this set and not in `other`, sorted.
    pub fn difference<'a>(&'a self, other: &'a Self) -> btree_set::Difference<'a, T> {
        Iter::new(self.0.difference(&other.0))
    }
    /// The items in exactly one of the sets, sorted.
    pub fn symmetric_difference<'a>(
        &'a self,
        other: &'a Self,
    ) -> btree_set::SymmetricDifference<'a, T> {
        Iter::new(self.0.symmetric_difference(&other.0))
    }
    /// The std value. It carries no contract.
    pub fn into_std(self) -> alloc::collections::BTreeSet<T> {
        self.0
    }
}

/// The value of a key; it panics if the key is not there, as std's does.
impl<K: StableOrd + Borrow<Q>, Q: ?Sized + Ord, V> Index<&Q> for BTreeMap<K, V> {
    type Output = V;
    fn index(&self, k: &Q) -> &V {
        &self.0[k]
    }
}

/// Wraps a set or map, or an array of items; the order comes from the content, so the
/// contract is true of every one.
macro_rules! from_std {
    ($([$($g:tt)*] $name:ty, $std:ty, $arr:ty;)*) => { $(
        impl<$($g)*> From<$std> for $name {
            fn from(m: $std) -> Self {
                Self(m)
            }
        }
        impl<$($g)*, const N: usize> From<[$arr; N]> for $name {
            fn from(items: [$arr; N]) -> Self {
                Self(<$std>::from(items))
            }
        }
    )* };
}
from_std! {
    [K: StableOrd, V] BTreeMap<K, V>, alloc::collections::BTreeMap<K, V>, (K, V);
    [T: StableOrd] BTreeSet<T>, alloc::collections::BTreeSet<T>, T;
}
#[cfg(feature = "std")]
from_std! {
    [K: Eq + Hash, V] HashMap<K, V>, std::collections::HashMap<K, V>, (K, V);
    [T: Eq + Hash] HashSet<T>, std::collections::HashSet<T>, T;
}

/// Reads a map or set whole: `$contract`, true of every value of it.
macro_rules! read_whole {
    ($([$($g:tt)*] $name:ty => $item:ty, $ref_item:ty, $into:ty, $iter:ty, $contract:ty;)*) => { $(
        impl<$($g)*> IntoIterator for $name {
            type Item = $item;
            type Contract = $contract;
            type IntoIter = Iter<$into, $contract>;
            fn into_iter(self) -> Self::IntoIter {
                Iter::new(core::iter::IntoIterator::into_iter(self.0))
            }
        }
        impl<'a, $($g)*> IntoIterator for &'a $name {
            type Item = $ref_item;
            type Contract = $contract;
            type IntoIter = Iter<$iter, $contract>;
            fn into_iter(self) -> Self::IntoIter {
                Iter::new(self.0.iter())
            }
        }
    )* };
}
impl<K: Wysiwyg, V: Wysiwyg> Wysiwyg for BTreeMap<K, V> {}
impl<T: Wysiwyg> Wysiwyg for BTreeSet<T> {}
/// The hasher holds no interior mutability, so a hashed map shows only what it holds.
#[cfg(feature = "std")]
impl<K: Wysiwyg, V: Wysiwyg> Wysiwyg for HashMap<K, V> {}
#[cfg(feature = "std")]
impl<T: Wysiwyg> Wysiwyg for HashSet<T> {}

read_whole! {
    [K: StableOrd, V] BTreeMap<K, V> => (K, V), (&'a K, &'a V),
        alloc::collections::btree_map::IntoIter<K, V>, alloc::collections::btree_map::Iter<'a, K, V>, Sorted;
    [T: StableOrd] BTreeSet<T> => T, &'a T,
        alloc::collections::btree_set::IntoIter<T>, alloc::collections::btree_set::Iter<'a, T>, Sorted;
}
#[cfg(feature = "std")]
read_whole! {
    [K: Eq + Hash, V] HashMap<K, V> => (K, V), (&'a K, &'a V),
        std::collections::hash_map::IntoIter<K, V>, std::collections::hash_map::Iter<'a, K, V>, HashedPairs;
    [T: Eq + Hash] HashSet<T> => T, &'a T,
        std::collections::hash_set::IntoIter<T>, std::collections::hash_set::Iter<'a, T>, Hashed;
}

/// A map under std's names: the last value for a key wins. It is the map of summaries whose
/// summary is [`Last`](crate::fold::Last). So each key's values must come in a consistent
/// order. A retry in place repeats a value that is already the last. The keys may come in
/// any order. The crate computes its requirement from `Last`'s, and does not write it here. `M` is the map, or a borrow
/// of one (what [`BTreeMap::overwrites`] gives).
pub struct MapBuilder<M>(M);
macro_rules! overwriting {
    ($([$($g:tt)*] $map:ident;)*) => { $(
        impl<$($g)*, V> HasUnit for MapBuilder<$map<K, V>> {
            fn unit() -> Self {
                MapBuilder($map::new())
            }
        }
        impl<$($g)*, V> MutatedBy<(K, V)> for MapBuilder<$map<K, V>> {
            type Contract = Keyed<<crate::fold::Last<V> as MutatedBy<V>>::Contract>;
            type Error = Infallible;
            fn try_eat(&mut self, (k, v): (K, V)) -> Result<(), Infallible> {
                self.0 .0.insert(k, v);
                Ok(())
            }
        }
        impl<'m, $($g)*, V> MutatedBy<(K, V)> for MapBuilder<&'m mut $map<K, V>> {
            type Contract = Keyed<<crate::fold::Last<V> as MutatedBy<V>>::Contract>;
            type Error = Infallible;
            fn try_eat(&mut self, (k, v): (K, V)) -> Result<(), Infallible> {
                self.0 .0.insert(k, v);
                Ok(())
            }
        }
        impl<$($g)*, V> crate::iter::FromIterator<(K, V)> for $map<K, V> {
            type Builder = MapBuilder<$map<K, V>>;
            fn seal(built: Result<Self::Builder, Infallible>, _: crate::sealing::Sealed<'_>) -> Self {
                match built {
                    Ok(m) => m.0,
                    Err(never) => match never {},
                }
            }
        }
        impl<$($g)*, V> $map<K, V> {
            /// This map as a state that the last value for a key wins, as in `collect`. To
            /// write pairs into a map you hold, use `pairs.fold(map.overwrites())` (std's
            /// `extend`). It requires what `collect` requires: each key's values in order.
            /// ```
            /// #![no_implicit_prelude]
            /// use ::machines::mtd::prelude::*;
            /// use ::machines::mtd::collections::BTreeMap;
            /// let mut map: BTreeMap<char, u32> = vec![('a', 1), ('b', 2)].into_iter().collect();
            /// let _ = vec![('a', 3)].into_iter().fold(map.overwrites());
            /// assert_eq!((map[&'a'], map[&'b']), (3, 2));
            /// ```
            pub fn overwrites(&mut self) -> MapBuilder<&mut Self> {
                MapBuilder(self)
            }
        }
    )* };
}
overwriting! {
    [K: StableOrd] BTreeMap;
}
#[cfg(feature = "std")]
overwriting! {
    [K: Eq + Hash] HashMap;
}
crate::iter::own_builder! {
    [T: StableOrd] BTreeSet<T> => T;
}
/// A set takes copies of what it is lent.
impl<'a, T: StableOrd + Copy + 'a> MutatedBy<&'a T> for BTreeSet<T> {
    type Contract = Any;
    type Error = Infallible;
    fn try_eat(&mut self, t: &'a T) -> Result<(), Infallible> {
        self.0.insert(*t);
        Ok(())
    }
}
#[cfg(feature = "std")]
crate::iter::own_builder! {
    [T: StableEq + Hash] HashSet<T> => T;
}
/// A set takes copies of what it is lent. It keeps the first of equal items, so they must
/// be [`StableEq`].
#[cfg(feature = "std")]
impl<'a, T: StableEq + Hash + Copy + 'a> MutatedBy<&'a T> for HashSet<T> {
    type Contract = Any;
    type Error = Infallible;
    fn try_eat(&mut self, t: &'a T) -> Result<(), Infallible> {
        self.0.insert(*t);
        Ok(())
    }
}

impl<K: StableOrd, S> HasUnit for BTreeMap<K, S> {
    fn unit() -> Self {
        BTreeMap::new()
    }
}
/// A map of summaries: key `k`'s value takes the items paired with `k`. The first item makes
/// that value ([`StartsFrom`]: the unit takes it, or it is a summary of one item). This
/// is [`fold::FoldFrom`](crate::fold::FoldFrom)'s meaning; `collect` keeps the last value, as
/// std's does. An item the state rejects leaves the map as it was.
///
/// The keys' items may interleave in any order, so each value must be a state of its own:
/// [`Wysiwyg`], with nothing shared between two keys.
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::BTreeMap, execution::*};
/// use ::machines::mtd::{cell::Cell, convert::Infallible, rc::Rc};
/// struct Digits(Rc<Cell<u32>>);
/// impl HasUnit for Digits {
///     fn unit() -> Self { Digits(Rc::new(Cell::new(0))) }
/// }
/// impl MutatedBy<u32> for Digits {
///     type Contract = Strict;
///     type Error = Infallible;
///     fn try_eat(&mut self, d: u32) -> Result<(), Infallible> { self.0.set(self.0.get() * 10 + d); Ok(()) }
/// }
/// // error: `Digits` must show only what it holds: nothing seen through `&` may change
/// let map = vec![(0u8, 1u32), (1, 2)].into_iter().fold(BTreeMap::<u8, Digits>::new());
/// ```
///
/// The items must be [`Wysiwyg`] too. A state that holds no cell can still write through a cell
/// in its item, and two items can share that cell:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{collections::BTreeMap, execution::*};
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
/// let items = vec![(0u8, (Rc::clone(&shared), 1u32)), (1, (shared, 2))];
/// // error: `Rc<Cell<u32>>` must show only what it holds: nothing seen through `&` may change
/// let map = items.into_iter().fold(BTreeMap::<u8, Last>::new());
/// ```
impl<K: StableOrd, T: Wysiwyg, S: StartsFrom<T> + Wysiwyg> MutatedBy<(K, T)> for BTreeMap<K, S> {
    type Contract = Keyed<S::Contract>;
    type Error = S::Error;
    fn try_eat(&mut self, (k, t): (K, T)) -> Result<(), S::Error> {
        match self.0.entry(k) {
            alloc::collections::btree_map::Entry::Occupied(e) => e.into_mut().try_eat(t),
            alloc::collections::btree_map::Entry::Vacant(e) => {
                e.insert(S::starts_from(t)?);
                Ok(())
            }
        }
    }
}
impl<T: StableOrd> HasUnit for BTreeSet<T> {
    fn unit() -> Self {
        BTreeSet::new()
    }
}
/// A set ignores order and repeats.
impl<T: StableOrd> MutatedBy<T> for BTreeSet<T> {
    type Contract = Any;
    type Error = Infallible;
    fn try_eat(&mut self, t: T) -> Result<(), Infallible> {
        self.0.insert(t);
        Ok(())
    }
}

#[cfg(feature = "std")]
pub use hashed::{HashMap, HashSet};
#[cfg(feature = "std")]
mod hashed {
    use super::*;

    /// std's `HashMap`: every entry once, in no declared order. See the module docs.
    ///
    /// As a state it is a map of summaries, as [`BTreeMap`] is.
    #[derive(Clone, Debug)]
    pub struct HashMap<K, V>(pub(super) std::collections::HashMap<K, V>);
    /// std's `HashSet`: every item once, in no declared order. See the module docs.
    ///
    /// A `Vec` built from one keeps its contract, and has only the methods that are true of
    /// it:
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::HashSet;
    /// let seen = Vec::from_stream(HashSet::from([3u32, 1, 4]));
    /// assert_eq!((seen.len(), seen.contains(&4)), (3, true));
    /// ```
    /// It does not fold into a `Vec<T>`, which claims an order:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::HashSet;
    /// let v: Vec<u32> = HashSet::from([3u32, 1, 4]).into_iter().collect();
    /// ```
    /// nor into a `Vec<(K, V)>` from a [`HashMap`]:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::HashMap;
    /// let v: Vec<(char, u32)> = HashMap::from([('a', 1u32)]).into_iter().collect();
    /// ```
    /// and a `Vec` built from one has no first item:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::collections::HashSet;
    /// Vec::from_stream(HashSet::from([3u32, 1, 4])).first();
    /// ```
    /// A running total sees the order, so it does not read one:
    /// ```compile_fail,E0277
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::{collections::HashSet, fold::sum, scan::Running};
    /// HashSet::from([1u32, 2]).into_iter().through(Running(sum()));
    /// ```
    #[derive(Clone, Debug)]
    pub struct HashSet<T>(pub(super) std::collections::HashSet<T>);

    // Written by hand: a derived `Default` asks `K: Default` and `V: Default`, which an empty
    // map does not use.
    impl<K, V> Default for HashMap<K, V> {
        fn default() -> Self {
            HashMap(std::collections::HashMap::default())
        }
    }
    impl<T> Default for HashSet<T> {
        fn default() -> Self {
            HashSet(std::collections::HashSet::default())
        }
    }

    impl<K: Eq + Hash, V: PartialEq> PartialEq for HashMap<K, V> {
        fn eq(&self, other: &Self) -> bool {
            self.0 == other.0
        }
    }
    impl<K: Eq + Hash, V: Eq> Eq for HashMap<K, V> {}
    impl<T: Eq + Hash> PartialEq for HashSet<T> {
        fn eq(&self, other: &Self) -> bool {
            self.0 == other.0
        }
    }
    impl<T: Eq + Hash> Eq for HashSet<T> {}

    impl<K: Eq + Hash, V> HashMap<K, V> {
        /// Empty.
        pub fn new() -> Self {
            HashMap(std::collections::HashMap::new())
        }
        /// Empty, with room for `n` keys: for a fold into it (`FoldFrom`). Room is not
        /// content.
        pub fn with_capacity(n: usize) -> Self {
            HashMap(std::collections::HashMap::with_capacity(n))
        }
        /// The number of keys.
        pub fn len(&self) -> usize {
            self.0.len()
        }
        /// Whether there are no keys.
        pub fn is_empty(&self) -> bool {
            self.0.is_empty()
        }
        /// The value of a key.
        pub fn get<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> Option<&V>
        where
            K: Borrow<Q>,
        {
            self.0.get(k)
        }
        /// Whether a key is there.
        pub fn contains_key<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> bool
        where
            K: Borrow<Q>,
        {
            self.0.contains_key(k)
        }
        /// Give a key a value; the old value, if there was one.
        pub fn insert(&mut self, k: K, v: V) -> Option<V> {
            self.0.insert(k, v)
        }
        /// A key's place, to read or change its value: std's `Entry`.
        pub fn entry(&mut self, k: K) -> std::collections::hash_map::Entry<'_, K, V> {
            self.0.entry(k)
        }
        /// Take a key out; its value, if it was there.
        pub fn remove<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<V>
        where
            K: Borrow<Q>,
        {
            self.0.remove(k)
        }
        /// Read the entries in place, in no declared order.
        pub fn iter(&self) -> hash_map::Iter<'_, K, V> {
            Iter::new(self.0.iter())
        }
        /// Change the values in place, in no declared order.
        pub fn iter_mut(&mut self) -> hash_map::IterMut<'_, K, V> {
            Iter::new(self.0.iter_mut())
        }
        /// The keys, in no declared order.
        pub fn keys(&self) -> hash_map::Keys<'_, K, V> {
            Iter::new(self.0.keys())
        }
        /// The values, in no declared order.
        pub fn values(&self) -> hash_map::Values<'_, K, V> {
            Iter::new(self.0.values())
        }
        /// Change the values in place, in no declared order.
        pub fn values_mut(&mut self) -> hash_map::ValuesMut<'_, K, V> {
            Iter::new(self.0.values_mut())
        }
        /// The keys, taken out, in no declared order.
        pub fn into_keys(self) -> hash_map::IntoKeys<K, V> {
            Iter::new(self.0.into_keys())
        }
        /// The values, taken out, in no declared order.
        pub fn into_values(self) -> hash_map::IntoValues<K, V> {
            Iter::new(self.0.into_values())
        }
        /// Take every entry out, in no declared order.
        pub fn drain(&mut self) -> hash_map::Drain<'_, K, V> {
            Iter::new(self.0.drain())
        }
        /// The std value. It carries no contract.
        pub fn into_std(self) -> std::collections::HashMap<K, V> {
            self.0
        }
    }
    impl<T: Eq + Hash> HashSet<T> {
        /// Empty.
        pub fn new() -> Self {
            HashSet(std::collections::HashSet::new())
        }
        /// Empty, with room for `n` items. Room is not content.
        pub fn with_capacity(n: usize) -> Self {
            HashSet(std::collections::HashSet::with_capacity(n))
        }
        /// The number of items.
        pub fn len(&self) -> usize {
            self.0.len()
        }
        /// Whether there are no items.
        pub fn is_empty(&self) -> bool {
            self.0.is_empty()
        }
        /// Whether an item is there.
        pub fn contains<Q: ?Sized + Eq + Hash>(&self, x: &Q) -> bool
        where
            T: Borrow<Q>,
        {
            self.0.contains(x)
        }
        /// Add an item; whether it was new.
        pub fn insert(&mut self, x: T) -> bool {
            self.0.insert(x)
        }
        /// Take an item out; whether it was there.
        pub fn remove<Q: ?Sized + Eq + Hash>(&mut self, x: &Q) -> bool
        where
            T: Borrow<Q>,
        {
            self.0.remove(x)
        }
        /// Read the items in place, in no declared order.
        pub fn iter(&self) -> hash_set::Iter<'_, T> {
            Iter::new(self.0.iter())
        }
        /// Take every item out, in no declared order.
        pub fn drain(&mut self) -> hash_set::Drain<'_, T> {
            Iter::new(self.0.drain())
        }
        /// The items in either set, each once, in no declared order.
        pub fn union<'a>(&'a self, other: &'a Self) -> hash_set::Union<'a, T> {
            Iter::new(self.0.union(&other.0))
        }
        /// The items in both sets, in no declared order.
        pub fn intersection<'a>(&'a self, other: &'a Self) -> hash_set::Intersection<'a, T> {
            Iter::new(self.0.intersection(&other.0))
        }
        /// The items in this set and not in `other`, in no declared order.
        pub fn difference<'a>(&'a self, other: &'a Self) -> hash_set::Difference<'a, T> {
            Iter::new(self.0.difference(&other.0))
        }
        /// The items in exactly one of the sets, in no declared order.
        pub fn symmetric_difference<'a>(
            &'a self,
            other: &'a Self,
        ) -> hash_set::SymmetricDifference<'a, T> {
            Iter::new(self.0.symmetric_difference(&other.0))
        }
        /// The std value. It carries no contract.
        pub fn into_std(self) -> std::collections::HashSet<T> {
            self.0
        }
    }

    impl<'a, K: Eq + Hash, V> IntoIterator for &'a mut HashMap<K, V> {
        type Item = (&'a K, &'a mut V);
        type Contract = HashedPairs;
        type IntoIter = hash_map::IterMut<'a, K, V>;
        fn into_iter(self) -> Self::IntoIter {
            self.iter_mut()
        }
    }

    /// The value of a key; it panics if the key is not there, as std's does.
    impl<K: Eq + Hash + Borrow<Q>, Q: ?Sized + Eq + Hash, V> Index<&Q> for HashMap<K, V> {
        type Output = V;
        fn index(&self, k: &Q) -> &V {
            &self.0[k]
        }
    }

    impl<K: Eq + Hash, S> HasUnit for HashMap<K, S> {
        fn unit() -> Self {
            HashMap::new()
        }
    }
    /// A map of summaries, as for [`BTreeMap`]: [`FoldFrom`](crate::fold::FoldFrom)'s meaning.
    /// It keeps the first of equal keys, so keys are [`StableEq`], as a B-tree's are
    /// [`StableOrd`].
    impl<K: StableEq + Hash, T: Wysiwyg, S: StartsFrom<T> + Wysiwyg> MutatedBy<(K, T)>
        for HashMap<K, S>
    {
        type Contract = Keyed<S::Contract>;
        type Error = S::Error;
        fn try_eat(&mut self, (k, t): (K, T)) -> Result<(), S::Error> {
            match self.0.entry(k) {
                std::collections::hash_map::Entry::Occupied(e) => e.into_mut().try_eat(t),
                std::collections::hash_map::Entry::Vacant(e) => {
                    e.insert(S::starts_from(t)?);
                    Ok(())
                }
            }
        }
    }
    impl<T: Eq + Hash> HasUnit for HashSet<T> {
        fn unit() -> Self {
            HashSet::new()
        }
    }
    /// A set ignores order and repeats. It keeps the first of equal items, so they must be
    /// [`StableEq`].
    impl<T: StableEq + Hash> MutatedBy<T> for HashSet<T> {
        type Contract = Any;
        type Error = Infallible;
        fn try_eat(&mut self, t: T) -> Result<(), Infallible> {
            self.0.insert(t);
            Ok(())
        }
    }
}

/// The modules of std's collections, each with its collection and the iterators that read
/// it. So a path written for std (`collections::hash_map::Keys`) names the one here.
macro_rules! views {
    ($($(#[$m:meta])* $module:ident: $main:ident { $($(#[$d:meta])* $name:ident[$($g:tt)*] = $std:ty, $c:ty;)* })*) => { $(
        $(#[$m])*
        pub mod $module {
            use super::*;
            pub use super::$main;
            $(
                $(#[$d])*
                pub type $name<$($g)*> = crate::iter::Iter<$std, $c>;
            )*
        }
    )* };
}
views! {
    /// std's `vec`: [`Vec`] and what reads it.
    vec: Vec {
        /// The items of a [`Vec`], taken out.
        IntoIter[T, G = Plain] = alloc::vec::IntoIter<T>, WithEnd<G, AlwaysEnds>;
        /// Items taken out of a [`Vec`] by position.
        Drain['a, T, G = Plain] = alloc::vec::Drain<'a, T>, WithEnd<G, AlwaysEnds>;
    }
    /// std's `vec_deque`: [`VecDeque`] and what reads it.
    vec_deque: VecDeque {
        /// The items of a [`VecDeque`], taken out.
        IntoIter[T, G = Plain] = alloc::collections::vec_deque::IntoIter<T>, WithEnd<G, AlwaysEnds>;
        /// The items of a [`VecDeque`], in place.
        Iter['a, T, G = Plain] = alloc::collections::vec_deque::Iter<'a, T>, WithEnd<G, AlwaysEnds>;
        /// The items of a [`VecDeque`], changed in place.
        IterMut['a, T, G = Plain] = alloc::collections::vec_deque::IterMut<'a, T>, WithEnd<G, AlwaysEnds>;
        /// Items taken out of a [`VecDeque`] by position.
        Drain['a, T, G = Plain] = alloc::collections::vec_deque::Drain<'a, T>, WithEnd<G, AlwaysEnds>;
    }
    /// std's `linked_list`: [`LinkedList`] and what reads it.
    linked_list: LinkedList {
        /// The items of a [`LinkedList`], taken out.
        IntoIter[T, G = Plain] = alloc::collections::linked_list::IntoIter<T>, WithEnd<G, AlwaysEnds>;
        /// The items of a [`LinkedList`], in place.
        Iter['a, T, G = Plain] = alloc::collections::linked_list::Iter<'a, T>, WithEnd<G, AlwaysEnds>;
        /// The items of a [`LinkedList`], changed in place.
        IterMut['a, T, G = Plain] = alloc::collections::linked_list::IterMut<'a, T>, WithEnd<G, AlwaysEnds>;
    }
    /// std's `binary_heap`: [`BinaryHeap`] and what reads it.
    binary_heap: BinaryHeap {
        /// The items of a [`BinaryHeap`], taken out, in no declared order.
        IntoIter[T, U = RepeatsMatter, E = CanExitEarly] = alloc::collections::binary_heap::IntoIter<T>, Heaped<U, E>;
        /// The items of a [`BinaryHeap`], in place, in no declared order.
        Iter['a, T, U = RepeatsMatter, E = CanExitEarly] = alloc::collections::binary_heap::Iter<'a, T>, Heaped<U, E>;
        /// Every item of a [`BinaryHeap`], taken out, in no declared order.
        Drain['a, T, U = RepeatsMatter, E = CanExitEarly] = alloc::collections::binary_heap::Drain<'a, T>, Heaped<U, E>;
    }
    /// std's `btree_map`: [`BTreeMap`] and what reads it, sorted by key.
    btree_map: BTreeMap {
        /// The entries, taken out.
        IntoIter[K, V] = alloc::collections::btree_map::IntoIter<K, V>, Sorted;
        /// The entries, in place.
        Iter['a, K, V] = alloc::collections::btree_map::Iter<'a, K, V>, Sorted;
        /// The entries, values changed in place.
        IterMut['a, K, V] = alloc::collections::btree_map::IterMut<'a, K, V>, Sorted;
        /// The keys.
        Keys['a, K, V] = alloc::collections::btree_map::Keys<'a, K, V>, Sorted;
        /// The values.
        Values['a, K, V] = alloc::collections::btree_map::Values<'a, K, V>, Sorted;
        /// The values, changed in place.
        ValuesMut['a, K, V] = alloc::collections::btree_map::ValuesMut<'a, K, V>, Sorted;
        /// The keys, taken out.
        IntoKeys[K, V] = alloc::collections::btree_map::IntoKeys<K, V>, Sorted;
        /// The values, taken out.
        IntoValues[K, V] = alloc::collections::btree_map::IntoValues<K, V>, Sorted;
        /// The entries with keys in a range.
        Range['a, K, V] = alloc::collections::btree_map::Range<'a, K, V>, Sorted;
        /// The entries with keys in a range, values changed in place.
        RangeMut['a, K, V] = alloc::collections::btree_map::RangeMut<'a, K, V>, Sorted;
    }
    /// std's `btree_set`: [`BTreeSet`] and what reads it, sorted.
    btree_set: BTreeSet {
        /// The items, taken out.
        IntoIter[T] = alloc::collections::btree_set::IntoIter<T>, Sorted;
        /// The items, in place.
        Iter['a, T] = alloc::collections::btree_set::Iter<'a, T>, Sorted;
        /// The items in a range.
        Range['a, T] = alloc::collections::btree_set::Range<'a, T>, Sorted;
        /// The items of either of two sets.
        Union['a, T] = alloc::collections::btree_set::Union<'a, T>, Sorted;
        /// The items of both of two sets.
        Intersection['a, T] = alloc::collections::btree_set::Intersection<'a, T>, Sorted;
        /// The items of one set and not another.
        Difference['a, T] = alloc::collections::btree_set::Difference<'a, T>, Sorted;
        /// The items of exactly one of two sets.
        SymmetricDifference['a, T] = alloc::collections::btree_set::SymmetricDifference<'a, T>, Sorted;
    }
    /// std's `hash_map`: [`HashMap`] and what reads it, in no declared order.
    #[cfg(feature = "std")]
    hash_map: HashMap {
        /// The entries, taken out.
        IntoIter[K, V] = std::collections::hash_map::IntoIter<K, V>, HashedPairs;
        /// The entries, in place.
        Iter['a, K, V] = std::collections::hash_map::Iter<'a, K, V>, HashedPairs;
        /// The entries, values changed in place.
        IterMut['a, K, V] = std::collections::hash_map::IterMut<'a, K, V>, HashedPairs;
        /// The keys.
        Keys['a, K, V] = std::collections::hash_map::Keys<'a, K, V>, Hashed;
        /// The values.
        Values['a, K, V] = std::collections::hash_map::Values<'a, K, V>, Hashed;
        /// The values, changed in place.
        ValuesMut['a, K, V] = std::collections::hash_map::ValuesMut<'a, K, V>, Hashed;
        /// The keys, taken out.
        IntoKeys[K, V] = std::collections::hash_map::IntoKeys<K, V>, Hashed;
        /// The values, taken out.
        IntoValues[K, V] = std::collections::hash_map::IntoValues<K, V>, Hashed;
        /// Every entry, taken out.
        Drain['a, K, V] = std::collections::hash_map::Drain<'a, K, V>, HashedPairs;
    }
    /// std's `hash_set`: [`HashSet`] and what reads it, in no declared order.
    #[cfg(feature = "std")]
    hash_set: HashSet {
        /// The items, taken out.
        IntoIter[T] = std::collections::hash_set::IntoIter<T>, Hashed;
        /// The items, in place.
        Iter['a, T] = std::collections::hash_set::Iter<'a, T>, Hashed;
        /// Every item, taken out.
        Drain['a, T] = std::collections::hash_set::Drain<'a, T>, Hashed;
        /// The items of either of two sets.
        Union['a, T] = std::collections::hash_set::Union<'a, T, std::hash::RandomState>, Hashed;
        /// The items of both of two sets.
        Intersection['a, T] = std::collections::hash_set::Intersection<'a, T, std::hash::RandomState>, Hashed;
        /// The items of one set and not another.
        Difference['a, T] = std::collections::hash_set::Difference<'a, T, std::hash::RandomState>, Hashed;
        /// The items of exactly one of two sets.
        SymmetricDifference['a, T] = std::collections::hash_set::SymmetricDifference<'a, T, std::hash::RandomState>, Hashed;
    }
}

// The tests are application code: the lints the library is exempt from apply to them.
#[cfg(test)]
#[warn(clippy::disallowed_methods, clippy::disallowed_types)]
mod tests {
    use super::*;
    #[cfg(feature = "std")]
    use crate::fold::Reduce;
    use crate::fold::{reduce, sum, FoldFrom, Last, Max, Sum};
    use crate::iter::{declare, from_std, Iterator};
    use crate::machines::{each, Machine};

    /// The contract a value provides when read.
    fn contract<I: IntoIterator>(_: &I) -> P<I::Contract> {
        P
    }
    fn is<G>(_: P<G>, _: P<G>) {}
    type Unordered = Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>;
    #[cfg(not(feature = "std"))]
    type Hashed = Unordered;

    #[test]
    fn each_collection_provides_what_is_true_of_it() {
        is(contract(&vec![1u8]), P::<Plain>);
        is(contract(&&vec![1u8]), P::<Plain>);
        is(contract(&VecDeque::<u8>::new()), P::<Plain>);
        is(contract(&BTreeMap::from([(1u8, 'a')])), P::<Plain>);
        is(contract(&BTreeSet::from([1u8])), P::<Plain>);
        #[cfg(feature = "std")]
        {
            is(contract(&HashMap::from([(1u8, 'a')])), P::<HashedPairs>);
            is(contract(&&HashSet::from([1u8])), P::<Unordered>);
        }
    }

    #[test]
    fn from_stream_keeps_the_contract_and_the_end() {
        let once = declare::<
            crate::execution::Provides<
                RepeatsMatter,
                AnyOrder,
                crate::execution::AlwaysEnds,
                crate::execution::CanExitEarly,
            >,
            _,
        >([3u32, 1], "distinct readings");
        let v = Vec::from_stream(once);
        is(contract(&v), P::<Unordered>);
        assert_eq!((v.len(), v.contains(&1), v.is_empty()), (2, true, false));
        let repeating = Vec::from_stream(from_std([1u8, 1]));
        is(
            contract(&repeating),
            P::<Provides<Idempotent, AnyOrder, AlwaysEnds, CanExitEarly>>,
        );
        assert!(repeating.contains(&1));
    }

    #[test]
    fn a_retried_list_keeps_its_first_and_last() {
        let v = Vec::from_stream(declare::<
            crate::execution::Provides<
                Idempotent,
                ConsistentOrder,
                crate::execution::AlwaysEnds,
                crate::execution::CanExitEarly,
            >,
            _,
        >([1u8, 1, 2, 2], "each step in place"));
        assert_eq!((v.first(), v.last()), (Some(&1), Some(&2)));
    }

    #[test]
    fn a_plain_list_reads_as_std() {
        let v = vec![5u8, 6, 7];
        assert_eq!((v.len(), v.first(), v.last()), (3, Some(&5), Some(&7)));
        assert_eq!((v.get(1), v[2], v.position(&6)), (Some(&6), 7, Some(1)));
        assert_eq!(v.clone().into_std(), [5, 6, 7]);
        assert!(v < vec![5, 7]);
        assert_eq!(vec![0u8; 3], vec![0, 0, 0]);
        assert!(Vec::<u8>::new().is_empty());
        let d = VecDeque::from_stream(v);
        assert_eq!((d.front(), d.back(), d[0]), (Some(&5), Some(&7), 5));
    }

    #[test]
    fn a_list_collects_and_reads_back_in_order() {
        let v: Vec<u32> = vec![1u32, 2, 3].into_iter().map(|x| x * 10).collect();
        assert_eq!(v, vec![10, 20, 30]);
        let again: Vec<u32> = v.iter().map(|x| *x + 1).collect();
        assert_eq!(again, vec![11, 21, 31]);
    }

    #[test]
    fn a_fold_reads_a_list_with_its_own_need() {
        let rows = vec![vec![1u32, 2], vec![3]];
        let sums: Vec<Sum<u32>> = rows
            .into_iter()
            .through(each(FoldFrom(Sum(0u32))))
            .collect();
        assert_eq!(sums, vec![Sum(3), Sum(3)]);
        let readings = declare::<
            crate::execution::Provides<
                RepeatsMatter,
                AnyOrder,
                crate::execution::AlwaysEnds,
                crate::execution::CanExitEarly,
            >,
            _,
        >([4u32, 9, 2], "one per sensor");
        let largest = reduce::<Max<u32>>().fold_wrapped(Vec::from_stream(readings));
        assert_eq!(largest, Some(Max(9)));
    }

    #[test]
    fn a_sorted_map_lists_by_key() {
        let m = BTreeMap::from([(3u8, 'c'), (1, 'a'), (2, 'b')]);
        let keys: Vec<u8> = m.iter().map(|(k, _)| *k).collect();
        assert_eq!(keys, vec![1, 2, 3]);
        let set: BTreeSet<u8> = vec![3u8, 1, 3].into_iter().collect();
        assert_eq!(set.iter().map(|x| *x).collect::<Vec<u8>>(), vec![1, 3]);
    }

    #[test]
    fn a_map_eats_into_each_keys_summary() {
        let pairs = || vec![('a', 3u32), ('b', 1), ('a', 4)];
        let totals = FoldFrom(BTreeMap::<char, Sum<u32>>::new()).fold(pairs());
        assert_eq!(
            (totals[&'a'], totals.get(&'b'), totals.len()),
            (Sum(7), Some(&Sum(1)), 2)
        );
        let lists = FoldFrom(BTreeMap::<char, Vec<u32, ByHand>>::new()).fold(pairs());
        assert!(lists[&'a'].contains(&3) && lists[&'a'].contains(&4));
        let largest = FoldFrom(BTreeMap::<char, Option<Max<u32>>>::new())
            .fold(pairs().into_iter().map_values(|v| Some(Max(v))));
        assert_eq!(largest[&'a'], Some(Max(4)));
    }

    /// Across keys in no order, within each key in order. That is enough for the last value
    /// of each key, kept (`collect`, as std's) or summarised (`FoldFrom`).
    #[test]
    fn a_map_needs_order_only_within_a_key() {
        let pairs = || {
            declare::<
                crate::execution::Provides<
                    RepeatsMatter,
                    Per<AnyOrder, ConsistentOrder>,
                    crate::execution::AlwaysEnds,
                    crate::execution::CanExitEarly,
                >,
                _,
            >(
                [('a', 1u32), ('b', 5), ('a', 2)],
                "each key's values in order",
            )
        };
        let latest: BTreeMap<char, u32> = pairs().collect();
        let lasts = FoldFrom(BTreeMap::<char, Option<Last<u32>>>::new())
            .fold(pairs().map_values(|v| Some(Last(v))));
        assert_eq!((latest[&'a'], lasts[&'a']), (2, Some(Last(2))));
    }

    #[test]
    fn maps_and_sets_change_in_place() {
        let mut m = BTreeMap::<u8, char>::new();
        assert_eq!(
            (m.insert(1, 'a'), m.insert(1, 'b'), m.contains_key(&1)),
            (None, Some('a'), true)
        );
        assert_eq!((m.remove(&1), m.is_empty()), (Some('b'), true));
        let mut s = BTreeSet::new();
        assert_eq!(
            (s.insert(2u8), s.insert(2), s.contains(&2), s.len()),
            (true, false, true, 1)
        );
        assert!(s.remove(&2) && s.is_empty());
    }

    #[cfg(feature = "std")]
    #[test]
    fn hashed_collections_read_as_sets() {
        let m = FoldFrom(HashMap::<char, Sum<u32>>::new()).fold(vec![('a', 3u32), ('a', 4)]);
        assert_eq!((m[&'a'], m.len()), (Sum(7), 1));
        let total = sum().fold(m.values().map(|s| s.0));
        assert_eq!(total, Sum(7));
        let mut s = HashSet::from([1u8, 2]);
        assert_eq!(
            (s.insert(3), s.remove(&1), s.contains(&2), s.len()),
            (true, true, true, 2)
        );
        let largest = Reduce::<Max<u8>>::new().fold_wrapped(s.clone());
        assert_eq!(largest, Some(Max(3)));
        assert_eq!(s.clone(), s);
        let mut m = HashMap::new();
        assert_eq!((m.insert('x', 1u8), m.get(&'x').copied()), (None, Some(1)));
        assert_eq!(m.remove(&'x'), Some(1));
        assert!(m.is_empty() && !m.contains_key(&'x'));
    }

    #[test]
    fn a_linked_list_reads_as_a_list_without_positions() {
        let l = LinkedList::from_stream(vec![1u8, 2, 3]);
        is(contract(&l), P::<Plain>);
        assert_eq!((l.front(), l.back(), l.len()), (Some(&1), Some(&3), 3));
        let back: Vec<u8> = l.into_iter().collect();
        assert_eq!(back, vec![1, 2, 3]);
        let mut by_hand = LinkedList::<u8, ByHand>::new();
        by_hand.push_back(2);
        by_hand.push_front(1);
        let _ = drain(&mut by_hand.iter_mut(), |x| {
            *x *= 2;
            Continue(())
        });
        assert!(by_hand.contains(&2) && by_hand.contains(&4));
    }

    #[test]
    fn a_drain_takes_positions() {
        let mut v = vec![1u8, 2, 3, 4];
        let middle: Vec<u8> = v.drain(1..3).collect();
        assert_eq!((middle, v), (vec![2, 3], vec![1, 4]));
        let mut d = VecDeque::from_stream(vec!['a', 'b']);
        let all: Vec<char> = d.drain(..).collect();
        assert_eq!((all, d.is_empty()), (vec!['a', 'b'], true));
    }

    #[test]
    fn a_heap_is_a_bag_with_a_largest() {
        let once = declare::<
            crate::execution::Provides<
                RepeatsMatter,
                AnyOrder,
                crate::execution::AlwaysEnds,
                crate::execution::CanExitEarly,
            >,
            _,
        >([4u32, 9, 2], "one per sensor");
        let mut heap: BinaryHeap<u32> = once.collect();
        is(contract(&heap), P::<Hashed>);
        assert_eq!((heap.peek(), heap.len()), (Some(&9), 3));
        assert_eq!(heap.pop(), Some(9));
        assert_eq!(heap.clone().into_sorted_vec(), vec![2, 4]);
        assert_eq!(heap.into_vec().len(), 2);
        let from_list = BinaryHeap::from(vec![1u8, 1]);
        assert_eq!(sum().fold(from_list.iter()), Sum(2u8));
        let mut by_hand = BinaryHeap::<u8, Idempotent>::new();
        by_hand.push(3);
        is(
            contract(&by_hand),
            P::<Provides<Idempotent, AnyOrder, AlwaysEnds, CanExitEarly>>,
        );
    }

    #[test]
    fn maps_and_sets_have_their_views() {
        let mut m = BTreeMap::from([(2u8, 'b'), (1, 'a'), (3, 'c')]);
        let keys: Vec<&u8> = m.keys().collect();
        assert_eq!(keys, vec![&1, &2, &3]);
        let inner: Vec<char> = m.range(2..).map(|(_, v)| *v).collect();
        assert_eq!(inner, vec!['b', 'c']);
        let _ = drain(&mut m.values_mut(), |v| {
            *v = v.to_ascii_uppercase();
            Continue(())
        });
        assert_eq!(
            (m.first_key_value(), m.last_key_value()),
            (Some((&1, &'A')), Some((&3, &'C')))
        );
        let values: Vec<char> = m.into_values().collect();
        assert_eq!(values, vec!['A', 'B', 'C']);
        let (a, b) = (BTreeSet::from([1u8, 2, 3]), BTreeSet::from([2u8, 4]));
        let union: Vec<&u8> = a.union(&b).collect();
        let both: Vec<&u8> = a.intersection(&b).collect();
        assert_eq!(
            (union, both, a.first()),
            (vec![&1, &2, &3, &4], vec![&2], Some(&1))
        );
        #[cfg(feature = "std")]
        {
            let mut h = HashSet::from([1u8, 2]);
            let only: Sum<u8> = sum().fold(h.difference(&HashSet::from([2u8])).map(|x| *x));
            assert_eq!(only, Sum(1));
            assert_eq!(Vec::from_stream(h.drain()).len(), 2);
            let mut hm = HashMap::from([('a', 1u8), ('b', 2)]);
            is(contract(&hm.keys()), P::<Unordered>);
            let total: Sum<u8> = sum().fold(hm.drain().rekey(|(_, v)| v));
            assert_eq!((total, hm.is_empty()), (Sum(3), true));
        }
    }

    #[test]
    fn split_inclusive_keeps_its_laws_and_the_contract() {
        let stop = |b: &u8| *b == b',' || *b == b'\n';
        let cases: [&[u8]; 7] = [b"", b",", b"abc", b"a,b", b",,a,\n", b"ab,cd\nef", b"\n\n"];
        // `cases` is a literal: the list contract.
        let cases = declare::<Plain, _>(cases, "a literal array, read in order");
        let check = |s: &&[u8]| {
            let seq = Seq::<u8, Plain>::declare(s, "a test input, read in order");
            is(
                contract(&seq.split_inclusive(stop)),
                P::<WithEnd<Plain, AlwaysEnds>>,
            );
            let runs: Vec<Seq<'_, u8>> = seq.split_inclusive(stop).collect();
            // Concatenation: the runs end to end are the items.
            assert_eq!(runs.concat().as_slice(), *s);
            // No empty runs; `stop` only at a run's last item; every run but the last ends
            // with one.
            let n = runs.len();
            let ok = runs.iter().enumerate().all(|(i, run)| {
                let (body, last) = run.split_at(run.len().saturating_sub(1));
                !run.is_empty() && !body.iter().any(stop) && (i + 1 == n || last.iter().all(stop))
            });
            assert!(ok, "{s:?}");
            ok
        };
        assert!(cases.all(|s| check(&s)));
        // Folding the runs into a state that eats a run as its items is folding the items
        // (`Action.feed-++`): a sum of the bytes, a run at a time.
        let v: Vec<u8> = vec![1, 2, 44, 3, 44, 44, 5];
        let by_runs: Sum<u32> = sum().fold(
            v.split_inclusive(|b| *b == 44)
                .map(|run| run.iter().map(|b| u32::from(*b)).sum::<u32>()),
        );
        let by_items: Sum<u32> = sum().fold(v.iter().map(|b| u32::from(*b)));
        assert_eq!(by_runs, by_items);
    }

    #[test]
    fn the_wrappers_are_wysiwyg_when_their_items_are() {
        fn wysiwyg<T: Wysiwyg>(_: &T) {}
        wysiwyg(&vec![1u8]);
        wysiwyg(&VecDeque::<u8>::new());
        wysiwyg(&BTreeMap::from([(1u8, 'a')]));
        wysiwyg(&BTreeSet::from([1u8]));
        #[cfg(feature = "std")]
        wysiwyg(&HashSet::from([1u8]));
    }
}
