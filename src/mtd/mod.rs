#![doc = include_str!("../../docs/mtd.md")]
//!
//! ## Refusals
//! Each is refused at compile time, for the reason given.
//!
//! Numbering needs an order, and an environment has none:
//! ```compile_fail
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let numbered = ::machines::mtd::env::vars().enumerate();
//! ```
//! nor has std's `Enumerate` over it a contract:
//! ```compile_fail
//! fn contract<I: machines::mtd::iter::IntoIterator>() {}
//! contract::<std::iter::Enumerate<std::env::Vars>>();
//! ```
//! A std `Vec` holds whatever order it was given, so it is refused where a contract is needed:
//! ```compile_fail
//! use machines::mtd::{fold::count, machines::Machine};
//! count().fold_wrapped(std::vec![1u8, 2]);
//! ```
//! A list built from a channel has no first item, since which item came first was a race:
//! ```compile_fail
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let (tx, rx) = ::machines::mtd::sync::mpsc::channel::<u32>();
//! drop(tx);
//! Vec::from_stream(rx).first();
//! ```
//! A list that claims an order is not written by hand, neither with `push`:
//! ```compile_fail
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let mut v: Vec<u32> = vec![1];
//! v.push(2);
//! ```
//! nor by eating a bare slice, which does not say what filled it (an item, an array, or a
//! `Vec` or `Seq` that claims as much, is eaten: one stream after another):
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let mut v: Vec<u32> = vec![1];
//! v.eat(&[2u32][..]);
//! ```
//! There is no `extend`: an item or a run is eaten (`v.eat(x)`), and a stream is folded into
//! the list (`xs.fold(&mut v)`), which needs what `collect` needs. Implementing std's
//! `Extend` is refused, with that message:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! struct Bag(Vec<u32>);
//! // error: there is no `Extend`: add to a collection with `eat`, or fold a stream into it
//! impl Extend<u32> for Bag {}
//! ```
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let mut v: Vec<u32> = vec![1];
//! v.eat(2);                               // std: v.push(2)
//! let _ = vec![3u32, 4].into_iter().fold(&mut v); // std: v.extend(vec![3, 4])
//! assert_eq!(v, vec![1, 2, 3, 4]);
//! ```
//! A list whose items may repeat has no length:
//! ```compile_fail
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let mut v: Vec<u32, ::machines::mtd::execution::ByHand> = Vec::new();
//! v.push(1);
//! let n = v.len();
//! ```
//! A reader behind `dyn` may hide a container, so its lines have no contract:
//! ```compile_fail
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let r: Box<dyn ::machines::mtd::io::BufRead> = Box::new(::machines::mtd::io::BufReader::new(::machines::mtd::io::stdin()));
//! let n = ::machines::mtd::io::BufRead::lines(r).first();
//! ```
//!
//! Merging is not `collect`. `collect` keeps the last value for a key, as std's; a map of
//! totals is `FoldFrom`:
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{collections::HashMap, fold::{FoldFrom, Sum}};
//! let sums = || vec![("a", Sum(1u32)), ("a", Sum(2))];
//! let kept: HashMap<&str, Sum<u32>> = sums().into_iter().collect();
//! let merged = FoldFrom(HashMap::<&str, Sum<u32>>::new()).fold(sums());
//! assert_eq!((kept[&"a"], merged[&"a"]), (Sum(2), Sum(3)));
//! ```
//!
//! std's `Iterator` methods are here, each asking of the stream what its answer needs:
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let words = || "to be or not to be".split(' ');
//! ::std::assert_eq!(words().count(), 6);
//! ::std::assert_eq!(words().max(), ::std::option::Option::Some("to"));
//! ::std::assert_eq!(words().last(), ::std::option::Option::Some("be"));
//! ::std::assert_eq!((1u32..4).sum::<u32>(), 6);
//! ```
//! std's methods that hide a loop are refused: `for_each`, `try_for_each`, `reduce`,
//! `scan`, and the comparator forms `max_by`, `min_by`, `is_sorted_by` and `rposition`.
//! Fold into a state, run a machine, or give a key (`max_by_key`). Nor is `next` here: it
//! is sealed. The methods read the items instead, and each one declares what it requires.
//! A stream that cannot give what the answer needs is refused. `fold` is std's with a state
//! for its start, so std's closure form does not fit it. Each example here fails on its own:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let last = ::machines::mtd::env::vars().last(); // this stream has no order that is the same on every run ...
//! ```
//! ```compile_fail,E0061
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let six = (1u32..4).fold(0, |a, b| a + b); // `fold` takes a state: `.fold(fold::Sum(0))`
//! ```
//! So do std's items that the crate makes redundant: the sources driven by a closure,
//! ```compile_fail,E0277
//! let mut n = 0u32;
//! let counter = machines::mtd::iter::from_fn(|| { n += 1; Some(n) }); // `iter::from_fn` has no contract: use `iter::unfold(seed, step, lawful_reasoning)`, ...
//! ```
//! std's arithmetic traits,
//! ```compile_fail,E0277
//! struct Cents(u64);
//! impl machines::mtd::iter::Sum for Cents {} // std's `Sum` is std's arithmetic: a total is `fold::Sum`; ...
//! ```
//! and std's reads from the far end, in the prelude:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! struct Countdown(u8);
//! impl DoubleEndedIterator for Countdown {} // std's `DoubleEndedIterator` is not in mtd's prelude: ...
//! ```
//! The lines of a container read as a reader have no order to claim:
//! ```compile_fail
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let first = ::machines::mtd::io::BufRead::lines(&b"a\nb"[..]).first();
//! ```
//! nor are its bytes read to a text:
//! ```compile_fail,E0277
//! let bytes = machines::mtd::io::read_to_end(machines::mtd::io::Cursor::new(std::vec![1u8, 2])); // `Cursor<..>` is not a reader of the operating system: ...
//! ```
//! A running total sees the order, so it does not read a set:
//! ```compile_fail
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{collections::HashSet, fold::sum, scan::Running};
//! HashSet::from([1u32, 2]).into_iter().through(Running(sum()));
//! ```

#[cfg(feature = "std")]
pub use std::*;

// Without std: core's paths, with alloc's modules where std has them, as std lays them out.
#[cfg(not(feature = "std"))]
pub use ::alloc::{alloc, borrow, boxed, fmt, format, rc, slice, str, string};
#[cfg(not(feature = "std"))]
pub use core::*;

/// core's `ffi`, with alloc's `CString` and its errors.
#[cfg(not(feature = "std"))]
pub mod ffi {
    pub use ::alloc::ffi::{CString, FromVecWithNulError, IntoStringError, NulError};
    pub use core::ffi::*;
}
/// core's `task`, with alloc's `Wake`.
#[cfg(not(feature = "std"))]
pub mod task {
    pub use ::alloc::task::*;
    pub use core::task::*;
}

// Each path starts at `::machines`, the crate. A bare `machines::` resolves to the
// `machines` module imported on the next line, and then the module paths do not exist.
pub use crate::faucet_by_pull;
pub use crate::vec;
pub use crate::{
    base, cata, data, execution, fold, machines, push_based, scan, sealing, slots, std_iters,
};
// The derive macros are not re-exported here. `machines-derive` depends on this
// crate for `cata::{run, Recursor}`, so this crate cannot depend on it in turn.
// Add `machines-derive` to your own Cargo.toml for `#[derive(Recursive)]`,
// `#[derive(Wysiwyg)]`, `#[derive(Finite)]` and `#[recursive_family]`.

#[doc = include_str!("../../docs/rewriting.md")]
pub mod rewriting {}

/// std's `vec`, with the crate's [`Vec`](vec::Vec) and what reads it in place of std's.
pub mod vec {
    pub use crate::collections::vec::{Drain, IntoIter, Vec};
    #[cfg(not(feature = "std"))]
    pub use ::alloc::vec::*;
    #[cfg(feature = "std")]
    pub use std::vec::*;
}

/// std's `collections`, with the crate's collections, each with its module, in place of
/// std's. Without std: alloc's, with no `HashMap` or `HashSet`.
pub mod collections {
    pub use crate::collections::{
        BTreeMap, BTreeSet, BinaryHeap, Counts, LinkedList, Seq, Splits, VecDeque, Writable,
    };
    #[cfg(feature = "std")]
    pub use crate::collections::{HashMap, HashSet};
    #[cfg(not(feature = "std"))]
    pub use ::alloc::collections::*;
    #[cfg(feature = "std")]
    pub use std::collections::*;

    /// std's `hash_map`, with [`HashMap`] and what reads it in place of std's.
    #[cfg(feature = "std")]
    pub mod hash_map {
        pub use crate::collections::hash_map::{
            Drain, HashMap, IntoIter, IntoKeys, IntoValues, Iter, IterMut, Keys, Values, ValuesMut,
        };
        pub use std::collections::hash_map::*;
    }
    /// std's `hash_set`, with [`HashSet`] and what reads it in place of std's.
    #[cfg(feature = "std")]
    pub mod hash_set {
        pub use crate::collections::hash_set::{
            Difference, Drain, HashSet, Intersection, IntoIter, Iter, SymmetricDifference, Union,
        };
        pub use std::collections::hash_set::*;
    }
    /// std's `btree_map`, with [`BTreeMap`] and what reads it in place of std's.
    pub mod btree_map {
        pub use crate::collections::btree_map::{
            BTreeMap, IntoIter, IntoKeys, IntoValues, Iter, IterMut, Keys, Range, RangeMut, Values,
            ValuesMut,
        };
        #[cfg(not(feature = "std"))]
        pub use ::alloc::collections::btree_map::*;
        #[cfg(feature = "std")]
        pub use std::collections::btree_map::*;
    }
    /// std's `btree_set`, with [`BTreeSet`] and what reads it in place of std's.
    pub mod btree_set {
        pub use crate::collections::btree_set::{
            BTreeSet, Difference, Intersection, IntoIter, Iter, Range, SymmetricDifference, Union,
        };
        #[cfg(not(feature = "std"))]
        pub use ::alloc::collections::btree_set::*;
        #[cfg(feature = "std")]
        pub use std::collections::btree_set::*;
    }
    /// std's `vec_deque`, with [`VecDeque`] and what reads it in place of std's.
    pub mod vec_deque {
        pub use crate::collections::vec_deque::{Drain, IntoIter, Iter, IterMut, VecDeque};
        // std's other items, if a toolchain has any: at 1.80 the crate replaces them all.
        #[cfg(not(feature = "std"))]
        #[allow(unused_imports)]
        pub use ::alloc::collections::vec_deque::*;
        #[cfg(feature = "std")]
        #[allow(unused_imports)]
        pub use std::collections::vec_deque::*;
    }
    /// std's `linked_list`, with [`LinkedList`] and what reads it in place of std's.
    pub mod linked_list {
        pub use crate::collections::linked_list::{IntoIter, Iter, IterMut, LinkedList};
        #[cfg(not(feature = "std"))]
        pub use ::alloc::collections::linked_list::*;
        #[cfg(feature = "std")]
        pub use std::collections::linked_list::*;
    }
    /// std's `binary_heap`, with [`BinaryHeap`] and what reads it in place of std's.
    pub mod binary_heap {
        pub use crate::collections::binary_heap::{BinaryHeap, Drain, IntoIter, Iter};
        #[cfg(not(feature = "std"))]
        pub use ::alloc::collections::binary_heap::*;
        #[cfg(feature = "std")]
        pub use std::collections::binary_heap::*;
    }
}

/// std's `array`, with a [`from_fn`](array::from_fn) that takes `Fn`. Without std: core's.
pub mod array {
    #[cfg(not(feature = "std"))]
    pub use core::array::*;
    #[cfg(feature = "std")]
    pub use std::array::*;

    /// The array whose item at position `i` is `f(i)`.
    /// ```
    /// let squares: [usize; 4] = machines::mtd::array::from_fn(|i| i * i);
    /// assert_eq!(squares, [0, 1, 4, 9]);
    /// ```
    /// std's `from_fn` takes `FnMut`, so its closure can carry state from one position to the
    /// next: a loop by another name. This one takes `Fn`, so each item depends on its position
    /// alone, and a closure with state is refused:
    /// ```compile_fail,E0594
    /// let mut n = 0u32;
    /// let counted: [u32; 3] = machines::mtd::array::from_fn(|_| {
    ///     n += 1;
    ///     n
    /// });
    /// ```
    ///
    /// # Laws
    /// An array of length `N` is a function from its positions (a representable, or Naperian,
    /// functor), and `from_fn` is `tabulate`: `from_fn(f)[i] == f(i)`, and
    /// `from_fn(|i| xs[i]) == xs`.
    /// ```
    /// let xs = [3u8, 1, 4, 1, 5];
    /// let f = |i: usize| (i as u8) * 2;
    /// let table: [u8; 5] = machines::mtd::array::from_fn(f);
    /// assert_eq!((table[3], f(3)), (6, 6));
    /// assert_eq!(machines::mtd::array::from_fn(|i| xs[i]), xs);
    /// ```
    // std's `from_fn` is refused for its `FnMut`; an `Fn` has no state for its order of calls
    // to show.
    #[allow(clippy::disallowed_methods)]
    pub fn from_fn<T, const N: usize>(f: impl Fn(usize) -> T) -> [T; N] {
        core::array::from_fn(f)
    }
}

/// std's `io`, with a [`read_to_end`](io::read_to_end) that gives the crate's `Vec`. Needs
/// std.
#[cfg(feature = "std")]
pub mod io {
    pub use crate::std_iters::read_to_end;
    pub use std::io::*;
}

/// std's `fs`, with a [`read`](fs::read) that gives the crate's `Vec`. Needs std.
#[cfg(feature = "std")]
pub mod fs {
    pub use std::fs::*;

    /// A file's bytes: `Vec<u8, Text>`, in the file's order, to its end. std's `fs::read`
    /// gives a std `Vec`, which claims nothing.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// use ::machines::mtd::execution::Text;
    /// let path = ::machines::mtd::env::temp_dir().join(format!("mtd-fs-read-{}", ::machines::mtd::process::id()));
    /// ::machines::mtd::fs::write(&path, "ab\n").unwrap();
    /// let bytes: Vec<u8, Text> = ::machines::mtd::fs::read(&path).unwrap();
    /// ::machines::mtd::fs::remove_file(&path).unwrap();
    /// assert_eq!(bytes, Vec::from(b"ab\n"));
    /// assert_eq!(bytes.last(), Some(&b'\n'));
    /// ```
    /// Law: `fs::read(p)` is `io::read_to_end(File::open(p)?)`. A file another process
    /// writes meanwhile is another text, as for `fs::read_to_string`.
    pub fn read<P: AsRef<crate::mtd::path::Path>>(
        path: P,
    ) -> crate::mtd::io::Result<crate::mtd::vec::Vec<u8, crate::mtd::execution::Text>> {
        crate::mtd::io::read_to_end(File::open(path)?)
    }
}

/// std's `sync`, with the crate's channels in `mpsc`. Without std: core's atomics and
/// alloc's `Arc` and `Weak`, with no channels.
pub mod sync {
    #[cfg(not(feature = "std"))]
    pub use ::alloc::sync::*;
    #[cfg(not(feature = "std"))]
    pub use core::sync::*;
    #[cfg(feature = "std")]
    pub use std::sync::*;
    #[cfg(feature = "std")]
    pub mod mpsc;
}

/// std's `iter`, with the crate's iterator traits and combinators in place of std's: the
/// names both have (`Iterator`, `IntoIterator`, `FromIterator`, `Peekable`, `Take`,
/// `Chain`, `Zip`, `zip`, `FlatMap`, `Skip`, `StepBy`, `Cycle`) are the crate's. std's items
/// the crate makes redundant are here as refusals, each a compile error naming what to use:
/// the sources driven by a closure with state (`from_fn`, `successors`, `repeat_with`), which
/// [`unfold`](iter::unfold) and [`forever`](iter::forever) replace, the traits of std's
/// arithmetic (`Sum`, `Product`), which [`fold::Plus`] and [`fold::Times`] replace, and
/// `Extend`, which `eat` and a fold into `&mut c` replace. The rest
/// is std's: its sources (`once`, `repeat`, `empty`, ...), whose types carry contracts where
/// [`std_iters`] says, and its adapter types (`Map`, `Rev`, `Enumerate`, ...). `Join` needs
/// std.
pub mod iter {
    #[cfg(feature = "std")]
    pub use crate::iter::Join;
    pub use crate::iter::{
        declare, forever, from_std, from_unseen, unfold, unfold_ending, zip, Chain, Cycle, FlatMap,
        FromIterator, IntoIterator, Iter, Iterator, Merge, Needed, OnlySome, Peekable, Reversible,
        Skip, Sorted, StepBy, Take, Through, ThroughTee, UntilErr, UntilNone, Unzip, Zip,
    };
    #[cfg(not(feature = "std"))]
    pub use core::iter::*;
    #[cfg(feature = "std")]
    pub use std::iter::*;

    use crate::mtd::refused;
    use core::marker::PhantomData as P;

    /// Refused: std's `from_fn` is a source driven by a closure with state, and has no
    /// contract. [`unfold`] makes the claim, with its `lawful_reasoning`.
    pub fn from_fn<T, F>(f: F) -> FromFn<F>
    where
        F: FnMut() -> Option<T> + refused::FromFn,
    {
        let _ = f;
        FromFn(P)
    }
    /// Refused: what std's [`from_fn`] gives.
    pub struct FromFn<F: refused::FromFn>(P<F>);

    /// Refused: std's `successors` is a source driven by a closure, and has no contract.
    /// [`unfold`] makes the claim, with its `lawful_reasoning`.
    pub fn successors<T, F>(first: Option<T>, succ: F) -> Successors<T, F>
    where
        F: FnMut(&T) -> Option<T> + refused::Successors,
    {
        let _ = (first, succ);
        Successors(P)
    }
    /// Refused: what std's [`successors`] gives.
    pub struct Successors<T, F: refused::Successors>(P<(T, F)>);

    /// Refused: std's `repeat_with` is a source driven by a closure with state, and has no
    /// contract. [`forever`] makes the claim, with its `lawful_reasoning`.
    pub fn repeat_with<T, F>(repeater: F) -> RepeatWith<F>
    where
        F: FnMut() -> T + refused::RepeatWith,
    {
        let _ = repeater;
        RepeatWith(P)
    }
    /// Refused: what std's [`repeat_with`] gives.
    pub struct RepeatWith<F: refused::RepeatWith>(P<F>);

    /// Refused: std's `Sum` says how std's `sum` adds, with std's arithmetic. A total is the
    /// summary [`fold::Sum`](crate::mtd::fold::Sum), and a number says how it adds by
    /// [`fold::Plus`](crate::mtd::fold::Plus).
    pub trait Sum<A = Self>: refused::Sum {}
    /// Refused: std's `Product` says how std's `product` multiplies. A product is the summary
    /// [`fold::Product`](crate::mtd::fold::Product), and a number says how it multiplies by
    /// [`fold::Times`](crate::mtd::fold::Times).
    pub trait Product<A = Self>: refused::Product {}
    /// Refused: there is no `Extend`. An item or a run is eaten (`c.eat(x)`), a stream is
    /// folded into the collection (`xs.fold(&mut c)`); a state of your own implements
    /// [`MutatedBy`](crate::mtd::machines::MutatedBy).
    pub trait Extend<A>: refused::Extend {}
}

/// std's prelude, with the crate's `Iterator`, `IntoIterator`, `FromIterator` and `Vec` in
/// place of std's, std's `Extend` refused, the crate's traits for machines and copying, and std's macros
/// with the crate's `vec!`. std's `DoubleEndedIterator` and `ExactSizeIterator` are refused
/// here: their methods (`rfold`, `rfind`, `nth_back`, `len`, ...) read a std source with no
/// contract, which `rev()` and the crate's reads and folds do with one. It replaces std's
/// prelude, so it is for a crate or module that writes `#![no_implicit_prelude]`:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// let v = vec![1u8, 2];
/// assert_eq!(format!("{v:?}"), "[1, 2]");
/// ```
/// Beside std's prelude it does not fit: its `vec!` and std's are two macros of one name, so
/// `vec!` is ambiguous (E0659), and a method on a std source is found in both `Iterator`s
/// (E0034). There, import what you need by name (`use machines::mtd::collections::HashMap;`).
///
/// Without std it is core's prelude with alloc's `Box`, `String`, `ToString` and `ToOwned`,
/// and the same swaps. Of std's macros it has those core and alloc have: `format!` and
/// `assert_eq!`, not `println!` or `dbg!`.
pub mod prelude {
    pub use crate::mtd::iter::Extend;
    pub use crate::base::{Comonoid, Wysiwyg};
    pub use crate::collections::Vec;
    pub use crate::iter::{FromIterator, IntoIterator, Iterator};
    pub use crate::machines::{Compose, HasUnit, InfalliblyMutatedBy, Machine, MutatedBy};
    pub use crate::sealing::Sealed;
    pub use crate::vec;
    #[cfg(not(feature = "std"))]
    pub use ::alloc::{
        borrow::ToOwned,
        boxed::Box,
        format,
        string::{String, ToString},
    };
    #[cfg(not(feature = "std"))]
    pub use core::prelude::rust_2021::*;
    #[cfg(not(feature = "std"))]
    pub use core::{
        assert_eq, assert_ne, debug_assert, debug_assert_eq, debug_assert_ne, matches, panic, todo,
        unimplemented, unreachable, write, writeln,
    };
    #[cfg(feature = "std")]
    pub use std::prelude::rust_2021::*;
    #[cfg(feature = "std")]
    pub use std::{
        assert_eq, assert_ne, dbg, debug_assert, debug_assert_eq, debug_assert_ne, eprint,
        eprintln, format, matches, panic, print, println, todo, unimplemented, unreachable, write,
        writeln,
    };

    /// Refused in the prelude: std's `DoubleEndedIterator` reads a std source from its far
    /// end with no contract. Read from the far end with `rev()`; to implement it for a source
    /// of your own, name std's, at `machines::mtd::iter::DoubleEndedIterator`.
    pub trait DoubleEndedIterator: crate::mtd::refused::DoubleEndedIterator {}
    /// Refused in the prelude: std's `ExactSizeIterator` gives a std source's length with no
    /// contract. A count is `fold::count().fold(items)`, and a container has its own `len`;
    /// to implement it for a source of your own, name std's, at
    /// `machines::mtd::iter::ExactSizeIterator`.
    pub trait ExactSizeIterator: crate::mtd::refused::ExactSizeIterator {}
}

/// std's items the crate makes redundant. Nothing implements these traits, so an item that
/// requires one fails to compile, with a message naming what to use.
mod refused {
    /// One trait per refused item, with the message its use fails with.
    macro_rules! refused {
        ($($name:ident: $message:literal, $label:literal;)*) => { $(
            #[diagnostic::on_unimplemented(message = $message, label = $label)]
            pub trait $name {}
        )* };
    }
    refused! {
        FromFn: "`iter::from_fn` has no contract: use `iter::unfold(seed, step, lawful_reasoning)`, a claim with its reasoning", "a source driven by a closure with state";
        Successors: "`iter::successors` has no contract: use `iter::unfold(seed, step, lawful_reasoning)`, a claim with its reasoning", "a source driven by a closure";
        RepeatWith: "`iter::repeat_with` has no contract: use `iter::forever(seed, step, lawful_reasoning)`, a claim with its reasoning", "a source driven by a closure with state";
        Sum: "std's `Sum` is std's arithmetic: a total is `fold::Sum`; implement `fold::Plus` for the number", "std's `iter::Sum`";
        Product: "std's `Product` is std's arithmetic: a product is `fold::Product`; implement `fold::Times` for the number", "std's `iter::Product`";
        Extend: "there is no `Extend`: add to a collection with `eat` (an item, or a run: a `Vec`, `Seq` or array), or fold a stream into it (`stream.fold(&mut c)`); a state of your own implements `MutatedBy`", "std's `iter::Extend`";
        DoubleEndedIterator: "std's `DoubleEndedIterator` is not in mtd's prelude: read from the far end with `rev()`; to implement it, name `crate::mtd::iter::DoubleEndedIterator`", "std's `DoubleEndedIterator`";
        ExactSizeIterator: "std's `ExactSizeIterator` is not in mtd's prelude: a count is `fold::count().fold(items)`; to implement it, name `crate::mtd::iter::ExactSizeIterator`", "std's `ExactSizeIterator`";
    }
}
