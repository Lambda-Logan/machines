#![doc = include_str!("../../docs/mtd.md")]
//!
//! ## Refusals
//! The compiler rejects each example in this section, for the reason given.
//!
//! `enumerate` requires an order, and an environment has none:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let numbered = ::machines::mtd::env::vars().enumerate();
//! ```
//! Nor does std's `Enumerate` over it have a contract:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! fn contract<I: IntoIterator>() {}
//! contract::<::machines::mtd::iter::Enumerate<::machines::mtd::env::Vars>>();
//! ```
//! A std `Vec` holds whatever order it was given, so the compiler rejects it where a
//! contract is required:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::fold::count;
//! count().fold_wrapped(::std::vec![1u8, 2]);
//! ```
//! A list built from a channel has no first item, because which item came first was a race:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let (tx, rx) = ::machines::mtd::sync::mpsc::channel::<u32>();
//! drop(tx);
//! Vec::from_stream(rx).first();
//! ```
//! A list that claims an order has no `push`, because an item added by hand claims nothing:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let mut v: Vec<u32> = vec![1];
//! v.push(2);
//! ```
//! `eat` takes an item, an array, or a `Vec` or `Seq` that claims at least the list's
//! contract. The list then holds one stream after another. `eat` does not take a bare slice,
//! because a slice does not record what filled it:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let mut v: Vec<u32> = vec![1];
//! v.eat(&[2u32][..]);
//! ```
//! There is no `extend`. `v.eat(x)` adds an item or a run, and `xs.fold(&mut v)` folds a
//! stream into the list. That fold requires what `collect` requires. The compiler rejects an
//! impl of std's `Extend`, with that message:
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
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let mut v: Vec<u32, ::machines::mtd::execution::ByHand> = Vec::new();
//! v.push(1);
//! let n = v.len();
//! ```
//! A reader behind `dyn` may hide a container, so its lines have no contract:
//! ```compile_fail,E0599
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let r: Box<dyn ::machines::mtd::io::BufRead> = Box::new(::machines::mtd::io::BufReader::new(::machines::mtd::io::stdin()));
//! let n = ::machines::mtd::io::BufRead::lines(r).first();
//! ```
//!
//! A merge is not `collect`. `collect` keeps the last value for a key, as std's does. A map
//! of totals is `FoldFrom`:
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
//! std's `Iterator` methods are here. Each one requires of the stream only what its answer
//! depends on:
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let words = || "to be or not to be".split(' ');
//! assert_eq!(words().count(), 6);
//! assert_eq!(words().max(), Some("to"));
//! assert_eq!(words().last(), Some("be"));
//! assert_eq!((1u32..4).sum::<u32>(), 6);
//! ```
//! The compiler rejects std's methods that hide a loop: `for_each`, `try_for_each`, `reduce`,
//! `scan`, and the comparator forms `max_by`, `min_by`, `is_sorted_by` and `rposition`.
//! Fold into a state, run a machine, or give a key (`max_by_key`). Nor is `next` here: it
//! is sealed. The methods read the items instead, and each one declares what it requires.
//! The compiler rejects a stream that cannot give what the answer requires. `fold` is std's
//! with a state for its start, so std's closure form does not fit it. Each example here fails
//! on its own:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let last = ::machines::mtd::env::vars().last(); // this stream has no order that is the same on every run ...
//! ```
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let six = (1u32..4).fold(0, |a, b| a + b); // `fold` takes a state: `.fold(fold::Sum(0))`
//! ```
//! The compiler also rejects std's items that the crate makes redundant: the sources driven
//! by a closure,
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let mut n = 0u32;
//! let counter = ::machines::mtd::iter::from_fn(|| { n += 1; Some(n) }); // `iter::from_fn` has no contract: use `iter::unfold(seed, step, lawful_reasoning)`, ...
//! ```
//! std's arithmetic traits,
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! struct Cents(u64);
//! impl ::machines::mtd::iter::Sum for Cents {} // std's `Sum` is std's arithmetic: a total is `fold::Sum`; ...
//! ```
//! and std's reads from the far end, in the prelude:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! struct Countdown(u8);
//! impl DoubleEndedIterator for Countdown {} // std's `DoubleEndedIterator` is not in mtd's prelude: ...
//! ```
//! The lines of a container read as a reader have no order to claim:
//! ```compile_fail,E0599
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let first = ::machines::mtd::io::BufRead::lines(&b"a\nb"[..]).first();
//! ```
//! nor are its bytes read to a text:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! let bytes = ::machines::mtd::io::read_to_end(::machines::mtd::io::Cursor::new(vec![1u8, 2])); // `Cursor<..>` is not a reader of the operating system: ...
//! ```
//! A running total sees the order, so it does not read a set:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::{collections::HashSet, fold::sum, scan::Running};
//! HashSet::from([1u32, 2]).into_iter().through(Running(sum()));
//! ```

// Every std, core and alloc re-export in this module is `doc(no_inline)`. Rustdoc then links
// std's own pages, rather than copy them with links that break.
#[cfg(feature = "std")]
#[doc(no_inline)]
pub use std::*;

// Without std: core's paths, with alloc's modules where std has them, as std lays them out.
#[cfg(not(feature = "std"))]
#[doc(no_inline)]
pub use ::alloc::{alloc, borrow, boxed, fmt, format, rc, slice, str, string};
#[cfg(not(feature = "std"))]
#[doc(no_inline)]
pub use core::*;

/// core's `ffi`, with alloc's `CString` and its errors.
#[cfg(not(feature = "std"))]
pub mod ffi {
    #[doc(no_inline)]
    pub use ::alloc::ffi::{CString, FromVecWithNulError, IntoStringError, NulError};
    #[doc(no_inline)]
    pub use core::ffi::*;
}
/// core's `task`, with alloc's `Wake`.
#[cfg(not(feature = "std"))]
pub mod task {
    #[doc(no_inline)]
    pub use ::alloc::task::*;
    #[doc(no_inline)]
    pub use core::task::*;
}

// Each path starts at `::machines`, the crate. A bare `machines::` resolves to the
// `machines` module imported on the next line, and then the module paths do not exist.
pub use crate::faucet_by_pull;
pub use crate::vec;
pub use crate::{
    base, cata, data, execution, fold, machines, nonblocking, push_based, scan, sealing, slots,
    std_iters,
};
// The derive macros are not std's, so they are not here. With the `derive`
// feature they are at the crate root: `#[derive(::machines::Recursive)]`, and
// `Wysiwyg`, `Finite` and `#[recursive_family]` beside it. Their output names
// every path in full, so it compiles under `#![no_implicit_prelude]` with no
// prelude import; `tests/no_prelude_macros.rs` checks that.

#[doc = include_str!("../../docs/rewriting.md")]
pub mod rewriting {}

/// std's `vec`, with the crate's [`Vec`](vec::Vec) and what reads it in place of std's.
pub mod vec {
    pub use crate::collections::vec::{Drain, IntoIter, Vec};
    #[cfg(not(feature = "std"))]
    #[doc(no_inline)]
    pub use ::alloc::vec::*;
    #[cfg(feature = "std")]
    #[doc(no_inline)]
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
    #[doc(no_inline)]
    pub use ::alloc::collections::*;
    #[cfg(feature = "std")]
    #[doc(no_inline)]
    pub use std::collections::*;

    /// std's `hash_map`, with [`HashMap`] and what reads it in place of std's.
    #[cfg(feature = "std")]
    pub mod hash_map {
        pub use crate::collections::hash_map::{
            Drain, HashMap, IntoIter, IntoKeys, IntoValues, Iter, IterMut, Keys, Values, ValuesMut,
        };
        #[doc(no_inline)]
        pub use std::collections::hash_map::*;
    }
    /// std's `hash_set`, with [`HashSet`] and what reads it in place of std's.
    #[cfg(feature = "std")]
    pub mod hash_set {
        pub use crate::collections::hash_set::{
            Difference, Drain, HashSet, Intersection, IntoIter, Iter, SymmetricDifference, Union,
        };
        #[doc(no_inline)]
        pub use std::collections::hash_set::*;
    }
    /// std's `btree_map`, with [`BTreeMap`] and what reads it in place of std's.
    pub mod btree_map {
        pub use crate::collections::btree_map::{
            BTreeMap, IntoIter, IntoKeys, IntoValues, Iter, IterMut, Keys, Range, RangeMut, Values,
            ValuesMut,
        };
        #[cfg(not(feature = "std"))]
        #[doc(no_inline)]
        pub use ::alloc::collections::btree_map::*;
        #[cfg(feature = "std")]
        #[doc(no_inline)]
        pub use std::collections::btree_map::*;
    }
    /// std's `btree_set`, with [`BTreeSet`] and what reads it in place of std's.
    pub mod btree_set {
        pub use crate::collections::btree_set::{
            BTreeSet, Difference, Intersection, IntoIter, Iter, Range, SymmetricDifference, Union,
        };
        #[cfg(not(feature = "std"))]
        #[doc(no_inline)]
        pub use ::alloc::collections::btree_set::*;
        #[cfg(feature = "std")]
        #[doc(no_inline)]
        pub use std::collections::btree_set::*;
    }
    /// std's `vec_deque`, with [`VecDeque`] and what reads it in place of std's.
    pub mod vec_deque {
        pub use crate::collections::vec_deque::{Drain, IntoIter, Iter, IterMut, VecDeque};
        // std's other items, if a toolchain has any: at 1.80 the crate replaces them all.
        #[cfg(not(feature = "std"))]
        #[allow(unused_imports)]
        #[doc(no_inline)]
        pub use ::alloc::collections::vec_deque::*;
        #[cfg(feature = "std")]
        #[allow(unused_imports)]
        #[doc(no_inline)]
        pub use std::collections::vec_deque::*;
    }
    /// std's `linked_list`, with [`LinkedList`] and what reads it in place of std's.
    pub mod linked_list {
        pub use crate::collections::linked_list::{IntoIter, Iter, IterMut, LinkedList};
        #[cfg(not(feature = "std"))]
        #[doc(no_inline)]
        pub use ::alloc::collections::linked_list::*;
        #[cfg(feature = "std")]
        #[doc(no_inline)]
        pub use std::collections::linked_list::*;
    }
    /// std's `binary_heap`, with [`BinaryHeap`] and what reads it in place of std's.
    pub mod binary_heap {
        pub use crate::collections::binary_heap::{BinaryHeap, Drain, IntoIter, Iter};
        #[cfg(not(feature = "std"))]
        #[doc(no_inline)]
        pub use ::alloc::collections::binary_heap::*;
        #[cfg(feature = "std")]
        #[doc(no_inline)]
        pub use std::collections::binary_heap::*;
    }
}

/// std's `array`, with a [`from_fn`](array::from_fn) that takes `Fn`. Without std: core's.
pub mod array {
    #[cfg(not(feature = "std"))]
    #[doc(no_inline)]
    pub use core::array::*;
    #[cfg(feature = "std")]
    #[doc(no_inline)]
    pub use std::array::*;

    /// The array whose item at position `i` is `f(i)`.
    /// ```
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// let squares: [usize; 4] = ::machines::mtd::array::from_fn(|i| i * i);
    /// assert_eq!(squares, [0, 1, 4, 9]);
    /// ```
    /// std's `from_fn` takes `FnMut`, so its closure can carry state from one position to the
    /// next: a loop by another name. This one takes `Fn`, so each item depends on its position
    /// alone, and a closure with state is refused:
    /// ```compile_fail,E0594
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// let mut n = 0u32;
    /// let counted: [u32; 3] = ::machines::mtd::array::from_fn(|_| {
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
    /// #![no_implicit_prelude]
    /// use ::machines::mtd::prelude::*;
    /// let xs = [3u8, 1, 4, 1, 5];
    /// let f = |i: usize| (i as u8) * 2;
    /// let table: [u8; 5] = ::machines::mtd::array::from_fn(f);
    /// assert_eq!((table[3], f(3)), (6, 6));
    /// assert_eq!(::machines::mtd::array::from_fn(|i| xs[i]), xs);
    /// ```
    // std's `from_fn` is refused for its `FnMut`; an `Fn` has no state for its order of calls
    // to show.
    #[allow(clippy::disallowed_methods)]
    pub fn from_fn<T, const N: usize>(f: impl Fn(usize) -> T) -> [T; N] {
        core::array::from_fn(f)
    }
}

/// std's `io`, with a [`read_to_end`](io::read_to_end) that gives the crate's `Vec`, and
/// [`OsReader`](io::OsReader), the bound for a generic reader (`R: BufRead + OsReader`).
/// Needs std.
#[cfg(feature = "std")]
pub mod io {
    pub use crate::std_iters::{read_to_end, OsReader};
    #[doc(no_inline)]
    pub use std::io::*;
}

/// std's `fs`, with a [`read`](fs::read) that gives the crate's `Vec`. Needs std.
#[cfg(feature = "std")]
pub mod fs {
    #[doc(no_inline)]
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
    #[doc(no_inline)]
    pub use ::alloc::sync::*;
    #[cfg(not(feature = "std"))]
    #[doc(no_inline)]
    pub use core::sync::*;
    #[cfg(feature = "std")]
    #[doc(no_inline)]
    pub use std::sync::*;
    #[cfg(feature = "std")]
    pub mod mpsc;
}

/// std's `iter`, with the crate's iterator traits and combinators in place of std's.
///
/// - The names that both have are the crate's: `Iterator`, `IntoIterator`, `FromIterator`,
///   `Peekable`, `Take`, `Chain`, `Zip`, `zip`, `FlatMap`, `Skip`, `StepBy` and `Cycle`.
/// - std's items that the crate makes redundant are here as refusals. Each one is a compile
///   error that names its replacement.
///   - The sources driven by a closure with state: `from_fn`, `successors` and
///     `repeat_with`. [`unfold`](iter::unfold) and [`forever`](iter::forever) replace them.
///   - The traits of std's arithmetic: `Sum` and `Product`. [`fold::Plus`] and
///     [`fold::Times`] replace them.
///   - `Extend`. `eat` and a fold into `&mut c` replace it.
/// - The rest is std's. Its sources (`once`, `repeat`, `empty`, and so on) carry contracts
///   where [`std_iters`] declares them. Its adapter types (`Map`, `Rev`, `Enumerate`, and so
///   on) are std's too.
/// - `Join` requires std.
pub mod iter {
    #[cfg(feature = "std")]
    pub use crate::iter::Join;
    pub use crate::iter::{
        declare, forever, from_std, from_unseen, unfold, unfold_ending, zip, Chain, Cycle, FlatMap,
        FromIterator, IntoIterator, Iter, Iterator, Merge, Needed, OnlySome, Peekable, Reversible,
        Skip, Sorted, StepBy, Take, Through, ThroughTee, UntilErr, UntilNone, Unzip, Zip,
    };
    #[cfg(not(feature = "std"))]
    #[doc(no_inline)]
    pub use core::iter::*;
    #[cfg(feature = "std")]
    #[doc(no_inline)]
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
    /// Refused: there is no `Extend`. `c.eat(x)` adds an item or a run, and
    /// `xs.fold(&mut c)` folds a stream into the collection. A state of your own implements
    /// [`MutatedBy`](crate::mtd::machines::MutatedBy).
    pub trait Extend<A>: refused::Extend {}
}

/// std's prelude, with the crate's items in place of some of std's.
///
/// - The crate's `Iterator`, `IntoIterator`, `FromIterator` and `Vec` replace std's.
/// - A refused `Extend` replaces std's.
/// - The crate's traits for machines and for copying are here.
/// - std's macros are here, with the crate's `vec!` in place of std's.
/// - A refused `DoubleEndedIterator` and a refused `ExactSizeIterator` replace std's. Their
///   methods (`rfold`, `rfind`, `nth_back`, `len`, and so on) read a std source with no
///   contract. `rev()` and the crate's reads and folds do that work with a contract.
///
/// It replaces std's prelude, so it is for a crate or module that writes
/// `#![no_implicit_prelude]`. Write the import in each module, and in each nested module
/// too. A glob import in a parent module does not reach its child modules:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// mod inner {
///     use ::machines::mtd::prelude::*; // the parent's glob import does not reach here
///     pub fn pair() -> Vec<u8> {
///         vec![1, 2]
///     }
/// }
/// let v = inner::pair();
/// assert_eq!(format!("{v:?}"), "[1, 2]");
/// ```
/// It does not work beside std's prelude. Its `vec!` and std's are two macros with one name,
/// so `vec!` is ambiguous (E0659). rustc finds a method on a std source in both `Iterator`
/// traits (E0034). In a module that keeps std's prelude, import each item by name
/// (`use machines::mtd::collections::HashMap;`).
///
/// Without std it is core's prelude with alloc's `Box`, `String`, `ToString` and `ToOwned`,
/// and the same swaps. Of std's macros it has those core and alloc have: `format!` and
/// `assert_eq!`, not `println!` or `dbg!`.
pub mod prelude {
    pub use crate::base::{Comonoid, Wysiwyg};
    pub use crate::collections::Vec;
    pub use crate::iter::{FromIterator, IntoIterator, Iterator};
    pub use crate::machines::{Compose, HasUnit, InfalliblyMutatedBy, Machine, MutatedBy};
    pub use crate::mtd::iter::Extend;
    pub use crate::sealing::Sealed;
    pub use crate::vec;
    #[cfg(not(feature = "std"))]
    #[doc(no_inline)]
    pub use ::alloc::{
        borrow::ToOwned,
        boxed::Box,
        format,
        string::{String, ToString},
    };
    #[cfg(not(feature = "std"))]
    #[doc(no_inline)]
    pub use core::prelude::rust_2021::*;
    #[cfg(not(feature = "std"))]
    #[doc(no_inline)]
    pub use core::{
        assert_eq, assert_ne, debug_assert, debug_assert_eq, debug_assert_ne, matches, panic, todo,
        unimplemented, unreachable, write, writeln,
    };
    #[cfg(feature = "std")]
    #[doc(no_inline)]
    pub use std::prelude::rust_2021::*;
    #[cfg(feature = "std")]
    #[doc(no_inline)]
    pub use std::{
        assert_eq, assert_ne, dbg, debug_assert, debug_assert_eq, debug_assert_ne, eprint,
        eprintln, format, matches, panic, print, println, todo, unimplemented, unreachable, write,
        writeln,
    };

    /// Refused in the prelude: std's `DoubleEndedIterator` reads a std source from its far
    /// end with no contract. Read from the far end with `rev()`. To implement it for a source
    /// of your own, name std's trait at `machines::mtd::iter::DoubleEndedIterator`.
    pub trait DoubleEndedIterator: crate::mtd::refused::DoubleEndedIterator {}
    /// Refused in the prelude: std's `ExactSizeIterator` gives a std source's length with no
    /// contract. A count is `fold::count().fold(items)`, and a container has its own `len`.
    /// To implement it for a source of your own, name std's trait at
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
