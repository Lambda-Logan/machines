//! # `std_iters` — std's iterators over values, with contracts
//!
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::fold::Last;
//! // A text's pieces come in order, so its last word is an answer. (With std's prelude in
//! // scope too, name the trait; with mtd's prelude alone, `.fold` is enough.)
//! assert_eq!(Iterator::fold("to be or not".split(' '), Last("")), Last("not"));
//! ```
//!
//! This crate's [`Iterator`] has impls for std's iterators over a value, such as a text, a
//! path, a range or an `Option`. It also has impls for std's I/O sources, and for std's
//! adapters over any of them. Each declares
//! the strongest contract that is true of every one of its values, with the argument for it
//! in the tables of this page. Implementing [`Iterator`] declares a contract as a law, so
//! these impls are claims made here, once, for every user.
//!
//! ## Values and containers: a policy line
//! A contract declares what reading something gives, relative to what is read. Which std
//! types get one here follows a line between two kinds of thing. That line is a policy,
//! chosen for what these types are used for. It is not a proof, and it can be crossed.
//!
//! The crate's checking stops at this line. The crate reads a std type as a value or as a
//! container. Nothing checks which of the two a given use makes of it. Past the line, a
//! consumer gets an order that is not true of every run. Its answer then changes between
//! runs, and the compiler reports nothing.
//!
//! Build every claiming collection from one stream that carries the order. Write by hand
//! only into a container that claims nothing (`execution::ByHand`). Test each crossing over
//! two runs of the process, and compare the two answers. Give it an input whose order is a
//! `HashSet`'s or the environment's.
//!
//! The two kinds of thing:
//! * **A value whose sequence is its content.** Examples are a text (`str`, `String`), a
//!   path, and a `char`'s case mapping. The arguments of a process or a command are one too,
//!   and so are the bytes the operating system gives a reader. The same items in another order are another value: `"cat"` is not
//!   `"act"`, `a/b` is not `b/a`. Reading one gives its items in its order, so the order is
//!   the same whenever the same value is read. A text built from a `HashSet` differs from
//!   run to run, and then it is a different text, not the same text in another order. The
//!   crate's own ways to build a `String` (`collect`, `extend`) require an order and no
//!   retries. A text built inside the crate is therefore true to the contract its readers
//!   claim.
//! * **A container filled by arrivals.** A `Vec`, a `VecDeque`, a map, a heap, a channel, an
//!   array or a slice holds items in the order something put them there. The same items in
//!   another order are often the same answer (a bag, a set). Its order may come from a
//!   `HashSet`, so std's containers get no contract. [`crate::collections`] and mtd's
//!   `sync::mpsc` hold the replacement types, which record the contract of what filled them.
//!   A container with several positions (`[T; N]`, `[T]`, `Box<[T]>`, `Rc<[T]>`, `Arc<[T]>`,
//!   `Cow<[T]>`) has no replacement type of its own. The crate's own `Vec`
//!   ([`crate::collections::Vec`]) is the replacement for each, and `vec![..]` is its
//!   literal. `Option` and `Result`
//!   hold at most one item, so they have one possible arrival and get the strongest
//!   contract. A reader over a container (`&[u8]`, `Cursor`, `VecDeque<u8>`) is a container,
//!   so its lines and bytes get none.
//!
//! ## The boundary of the safety case
//! The crate checks a contract wherever it sees the arrival: a source, an adapter, a
//! machine, one stream into a collection. Three ways out of that sight cross every check,
//! and no type can close them. They are where the crate's claims end, and where its checking
//! stops.
//!
//! Past one of these three, a container's order becomes a value's content. A consumer then
//! reads an order that changes from run to run, and the compiler reports nothing.
//!
//! Build each claiming collection from one stream that carries the order. Write by hand only
//! into a container that claims nothing (`execution::ByHand`). State a contract that only you
//! know with [`crate::iter::declare`], and record why it holds in its `lawful_reasoning`.
//! Test each crossing over two runs of the process, and compare the two answers. Give it an
//! input whose order is a `HashSet`'s.
//!
//! The three crossings:
//! * **Laundering a container into a value.** `String::from_utf8(v)` turns a std `Vec`
//!   whose order came from a `HashSet` into a text, and that text's pieces then claim an
//!   order. Writing it to a file or a socket and reading it back does the same.
//! * **A closure that reads a container.** `(0..v.len()).map(|i| v[i])` reads a std `Vec`
//!   through a range; the range's order is claimed, and the closure carries the `Vec`'s.
//!   The crate assumes that a closure's result does not depend on the arrival
//!   ([`crate::iter`]'s docs). A closure that indexes a container whose order is an arrival
//!   breaks that assumption.
//! * **A loop the crate does not see.** Each step of a `while let` over a `HashSet` may
//!   build a `Vec` from one stream: `v = v.into_iter().chain(Some(x)).collect()`. The
//!   compiler checks each build, and it does not check the loop that repeats it. The `Vec`
//!   therefore ends up in the set's order, with a claim of its own. The same holds of a `Vec` held as a map's value and
//!   rebuilt through `entry` and `mem::take`.
//!
//! At each crossing, code the crate cannot see declares a container's order to be content.
//! `HAZARDS.md` lists every unchecked boundary of the crate in one place, with what to test
//! at each.
//!
//! ## The sources
//! | std type | idempotence | consistency | finiteness | exit | why |
//! |---|---|---|---|---|---|
//! | `str`: `Chars`, `CharIndices`, `Bytes`, `Lines`, `SplitWhitespace`, `SplitAsciiWhitespace`, `EncodeUtf16`, `Escape*`, and per pattern `Split`, `RSplit`, `SplitN`, `RSplitN`, `SplitTerminator`, `RSplitTerminator`, `SplitInclusive`, `Matches`, `RMatches`, `MatchIndices`, `RMatchIndices`; `string::Drain` | no retries | consistent | ends | early exit | [`Text`]: a text's pieces in its order; two equal pieces are two steps; the first word is an answer |
//! | `char`: `ToUppercase`, `ToLowercase`, `EscapeDefault`, `EscapeDebug`, `EscapeUnicode`; `ascii::EscapeDefault` | no retries | consistent | ends | early exit | [`Text`]: a char's rendering is a short text (`'ß'` is `"SS"`) |
//! | `path`: `Components`, `Iter`, `Ancestors`; `env::SplitPaths` | no retries | consistent | ends | early exit | [`Text`]: a path is a text with separators |
//! | `Option`, `Result` and their `IntoIter`, `Iter`, `IterMut`; `iter::Once`, `OnceWith`, `Empty` | no retries | consistent | ends | early exit | [`Plain`]: at most one item, one possible arrival |
//! | `Range`, `RangeInclusive` of integers and `char` | no retries | consistent | ends | early exit | [`Plain`]: ascending, the same range on every run |
//! | `RangeFrom` of integers and `char`; `iter::Repeat` | no retries | consistent | never ends | early exit | each step is a step, equal values or not; at the type's limit `RangeFrom` panics or wraps, and a panic is not an end |
//! | `env::Args`, `ArgsOs`; `process::CommandArgs` | no retries | consistent | ends | early exit | [`Plain`]: arguments are positional, the order the caller wrote |
//! | `env::Vars`, `VarsOs`; `process::CommandEnvs` | no retries | no declared order | ends | early exit | an environment is a map, and its order means nothing |
//! | `fs::ReadDir` | may retry | no declared order | may end | early exit | the order is the file system's. Another process may change the directory while a reader reads it, so an entry may arrive twice or never, and the reading may not end. Idempotence fixes what an equal item means: two equal entries here may be one entry read again. So nothing counts a directory read this way (a count needs `RepeatsMatter`). That is intended |
//! | `io::Lines`, `io::Split`, `io::Bytes` over a reader of the operating system (`OsReader`, feature `std`) | no retries | consistent | may end | early exit | the bytes in the order the system gives them. The readers' note states what this contract leaves out |
//! | `io::Bytes` over `io::repeat` (feature `std`) | no retries | consistent | never ends | early exit | the same byte at every read, and a read of it never ends the stream |
//! | `net::Incoming`, `os::unix::net::Incoming` | no retries | no declared order | never ends | early exit | connections in the order they won the race to `accept`. std's documentation states that this iterator never returns `None` |
//!
//! [`Text`] is the one contract for what a text provides, and this module is where the crate
//! decides it. A reader that stops a `string::Drain` early still removes the whole range
//! from the `String`, as std documents. That is what becomes of the `String` afterwards, and
//! the pieces read are still a prefix of the range.
//!
//! **Readers.** Each call of `next` on `io::Lines` is one read. A reader never gives a line
//! twice: a read that fails returns an `Err`, and the bytes it had taken do not arrive
//! again. A reader that keeps failing (a directory opened as a file, a broken pipe) returns
//! an `Err` at every later call. Each such `Err` is the answer of a new read, so it is a new
//! step. The stream therefore makes no retries in the sense of [`Idempotent`]. Such a stream may
//! then never end, which [`EndsOrStalls`] counts as a stall. A count counts every failed
//! read. A file that another process writes while a reader reads it is a different text, as
//! a `String` is.
//!
//! The readers' contract leaves three things out, because each happens outside the crate's
//! sight. Any of them gives a wrong answer that the compiler cannot report. Drop or stop at
//! the errors before you rely on a line's position. Name the reader's type rather than read
//! through `dyn`. Test a reader that fails part way, and a reader of a file your own process
//! wrote.
//!
//! * **Timing.** On a socket set non-blocking, or with a read timeout, a read fails
//!   (`WouldBlock`, `TimedOut`) at a point that depends on timing. The lines keep their
//!   order, but where the `Err`s fall among them does not.
//! * **Laundering through the system.** A process may write a container's order to a file or
//!   a socket it reads back (`UnixStream::pair`, a pipe to itself). That turns the order into
//!   content, as `String::from_utf8` does.
//! * **A reader behind `dyn`.** `Box<dyn Read>` and `BufReader<Box<dyn Read>>` may hide a
//!   container, so they have no contract.
//!
//! ## The adapters
//! A std adapter over an iterator with a contract has the contract the crate's own
//! combinator of the same name has. Where its output means something only under some
//! contract, the impl requires that contract, so a bad combination has none at all.
//!
//! | std adapter | needs of its input | provides |
//! |---|---|---|
//! | `Map`, `Inspect` | a consistent order, no retries (a `FnMut` closure; the decision on closures gives the reason) | the input's (keys forgotten) |
//! | `Filter`, `FilterMap` | as for `Map` | the input's; one that never ends may stall |
//! | `SkipWhile`, `TakeWhile`, `MapWhile`, `Scan` | as for `Map`, and that a part is an answer (a reader may stop it) | as for `Filter` |
//! | `FlatMap`, `Flatten` | `FlatMap` as for `Map`; each inner iterator has a contract | as the crate's `flat_map` |
//! | `Enumerate` | a consistent order, no retries: positions | the input's |
//! | `Skip`, `StepBy` | that, and that a part is an answer, as `Take` | the input's |
//! | `Peekable` | as for `Enumerate`: std's `peek` shows the next arrival, as the crate's does | the input's |
//! | `Take` | that, and that a reader may stop it | the input's; it ends |
//! | `Zip` | both sides as for `Take` | no retries, consistent; it ends as [`lattice::Zipped`] gives |
//! | `Chain` | nothing | what both provide |
//! | `Fuse` | nothing | the input's |
//! | `Rev` | a double-ended input | the input's |
//! | `Cycle` | items that are [`Wysiwyg`] (each is copied for every pass) | the input's; ends only if empty |
//! | `Copied`, `Cloned` | items that are [`Wysiwyg`] | the input's |
//! | `char::DecodeUtf16` | a consistent order, no retries (it pairs surrogates) | the input's |
//!
//! `Rev` keeps every clause of its input, by a law of implementing [`Iterator`] beside std's
//! `DoubleEndedIterator` ([`crate::iter`]'s docs). That law makes a reading from the far end
//! another reading of the same value. The double-ended std types here keep that law. Each is a value
//! read from its far end: a text, a path, a range, `env::Args`, an `Option`. The
//! reversal gives the same items, each once, and in an order that is the same whenever the
//! same value is read. It ends when the forward reading ends. A part of it (the last word,
//! the last argument) answers as much about the value as a part from the front does. No std
//! iterator whose prefixes alone are answers (a fold's yields) is double-ended. A type of
//! your own that implements both traits declares the same contract.
//!
//! `&mut I` and `Box<I>` are the crate's own impls ([`crate::iter`]). A borrow gives the
//! items left, and it requires a stream that may be stopped early. The reason is that a
//! reader through the borrow may stop and leave the rest to another reader.
//!
//! ## Decisions
//! * **Method names.** A type that implements std's `Iterator` and this crate's has two
//!   `map`s, two `next`s, and so on. std's prelude keeps std's trait in scope, so rustc
//!   reports an ambiguous method call (E0034) wherever this crate's trait is in scope too.
//!   `machines::mtd` is an alternative to std, not a companion. A crate or module that
//!   writes `#![no_implicit_prelude]` and `use ::machines::mtd::prelude::*;` sees only this
//!   crate's traits. There `text.split(' ').map(f)` is this crate's `map`, and the compiler
//!   checks its contract. Passing a std source where a method takes an [`IntoIterator`]
//!   (`fold_wrapped`, `fold`, `chain`, `zip`) works under either prelude.
//!
//!   The other choice is to implement only `IntoIterator` for std sources. That keeps
//!   method calls std's under std's prelude. But then nothing checks std's own chains until
//!   they reach a consumer, and the crate's combinators need a conversion at every source.
//! * **Closures in std's adapters.** std's adapters take `FnMut`. rustc infers `FnMut` for a
//!   closure passed to a std method, even when that closure keeps no state. A closure
//!   with state is a step with memory. The crate allows one only over an input with a
//!   consistent order and no retries (as `scan::Running` does). So std's closure adapters
//!   require that of their input. Over a stream in no declared order, use the crate's own
//!   `map`, which takes `Fn`. std calls a pattern closure (`text.split(|c| ...)`) along the
//!   text, so it reads a fixed order.
//! * **`Cycle`, `Repeat`.** A repeat is a step, not a value: `repeat(x)` gives `x` at every
//!   step, and each is a new step. So neither makes a retry in the sense of [`Idempotent`].
//!   Each item is a copy for another reader, so the items must be [`Wysiwyg`], as for
//!   `vec![x; n]`.
//! * **I/O.** A directory, an environment and a listener are shared with the world. What is
//!   true of every reading is what the table of sources states, which is little.
//! * **Sources driven by a closure with state** (`iter::from_fn`, `repeat_with`,
//!   `successors`) get no contract. Their closures are `FnMut` and are where the items come
//!   from, so a contract is the caller's claim. [`crate::iter::unfold`] and
//!   [`crate::iter::forever`] make that claim, with its `lawful_reasoning`. `once_with` calls its closure
//!   once, so it has one possible arrival.
//! * **`str::Utf8Chunks`** reads a byte slice, a container, so it has no contract.
//!
//! ## `from_std`
//! [`crate::iter::from_std`] reads any std iterator with the contract of its type
//! ([`StdContract`]). A source of the table of sources keeps its contract there. A
//! container's iterator gives only that it ends. A std adapter gives its input's finiteness through the
//! adapter. Another crate's iterator has no contract: [`crate::iter::from_unseen`] reads it
//! as a source the crate cannot see ([`Unseen`]).
//!
//! ## Examples
//! A text's words, counted, and its first word. Passing the split to `fold_wrapped` works
//! under std's prelude too:
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! use ::machines::mtd::fold::{count, sum, Sum};
//! let text = "to be or not to be";
//! assert_eq!(count().fold_wrapped(text.split_whitespace()), Some(6));
//! assert_eq!(Iterator::first(text.split(' ')), Some("to"));
//! assert_eq!(sum().fold_wrapped(1u32..=4), Some(Sum(10)));
//! ```
//! An `Option` is at most one item:
//! ```
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! assert_eq!(Vec::from_stream(Some(3u8)), vec![3]);
//! ```
//!
//! ## Refusals
//! std's containers have no contract, and neither do std's adapters over them:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! fn contract<I: IntoIterator>() {}
//! contract::<::machines::mtd::iter::Enumerate<::machines::mtd::slice::Iter<'static, u8>>>();
//! ```
//! An adapter whose output needs an order has no contract over a stream without one.
//! `machines::mtd`'s docs show `Enumerate` over `env::Vars`. The crate does not run a closure
//! with state over such a stream either:
//! ```compile_fail,E0277
//! #![no_implicit_prelude]
//! use ::machines::mtd::prelude::*;
//! fn contract<I: IntoIterator>() {}
//! contract::<::machines::mtd::iter::Map<::machines::mtd::env::Vars, fn((String, String)) -> String>>();
//! ```

use crate::base::Wysiwyg;
use crate::execution::*;
use crate::iter::{IntoIterator, Iterator};
use crate::machines::{ContractMorphism, Filters, Stops, Takes};
use crate::push_based::Faucet;
use crate::sealing::Sealed;

/// A std iterator that is also this crate's, with the same items: what std's adapters read.
/// Every std type with an impl in this module is one, and so is every adapter over one that
/// has a contract.
pub trait StdIterator: Iterator + core::iter::Iterator<Item = <Self as Faucet>::Item> {}
impl<I: ?Sized + Iterator + core::iter::Iterator<Item = <I as Faucet>::Item>> StdIterator for I {}

/// What reading to the end with a step that keeps state needs: no retries and an order.
type Stepped = Strict;
/// Endless and in order: a step at every call.
type Endless = Provides<RepeatsMatter, ConsistentOrder, NeverEnds, CanExitEarly>;
/// Every entry once, in no declared order: a map's entries.
#[cfg(feature = "std")]
type Entries = Provides<RepeatsMatter, AnyOrder, AlwaysEnds, CanExitEarly>;

/// `Iterator` for std sources: the contract, and std's `next`; and the same contract for
/// [`crate::iter::from_std`] ([`StdContract`]).
macro_rules! source {
    ($($c:ty: $([$($g:tt)*] $t:ty $(where [$($w:tt)*])?),+ ;)*) => { $($(
        $crate::faucet_by_pull! { [$($g)*] $t => <$t as core::iter::Iterator>::Item, $c $(, where [$($w)*])?; }
        impl<$($g)*> Iterator for $t $(where $($w)*)? {
            fn next(&mut self, _: Sealed) -> Option<Self::Item> {
                core::iter::Iterator::next(self)
            }
        }
        impl<$($g)*> known::Sealed for $t $(where $($w)*)? {}
        impl<$($g)*> StdContract for $t $(where $($w)*)? {
            type Contract = $c;
        }
    )+)* };
}

/// The str iterators generic over a pattern, for each of std's stable patterns. A pattern's
/// calls follow the text, so a closure pattern with state still reads a fixed order.
macro_rules! patterned {
    ($($t:ident)*) => { $(
        source! { Text:
            ['a] core::str::$t<'a, char>,
            ['a, 'b] core::str::$t<'a, &'b str>,
            ['a, 'b] core::str::$t<'a, &'b alloc::string::String>,
            ['a, 'b, 'c] core::str::$t<'a, &'b &'c str>,
            ['a, const N: usize] core::str::$t<'a, [char; N]>,
            ['a, 'b, const N: usize] core::str::$t<'a, &'b [char; N]>,
            ['a, 'b] core::str::$t<'a, &'b [char]>,
            ['a, F: FnMut(char) -> bool] core::str::$t<'a, F>;
        }
    )* };
}
patterned!(
    Split RSplit SplitN RSplitN SplitTerminator RSplitTerminator SplitInclusive
    Matches RMatches MatchIndices RMatchIndices
);

source! {
    Text:
        ['a] core::str::Chars<'a>,
        ['a] core::str::CharIndices<'a>,
        ['a] core::str::Bytes<'a>,
        ['a] core::str::Lines<'a>,
        ['a] core::str::SplitWhitespace<'a>,
        ['a] core::str::SplitAsciiWhitespace<'a>,
        ['a] core::str::EncodeUtf16<'a>,
        ['a] core::str::EscapeDebug<'a>,
        ['a] core::str::EscapeDefault<'a>,
        ['a] core::str::EscapeUnicode<'a>,
        [] core::char::ToUppercase,
        [] core::char::ToLowercase,
        [] core::char::EscapeDefault,
        [] core::char::EscapeDebug,
        [] core::char::EscapeUnicode,
        [] core::ascii::EscapeDefault,
        ['a] alloc::string::Drain<'a>;
    Plain:
        [T] core::option::IntoIter<T>,
        ['a, T] core::option::Iter<'a, T>,
        ['a, T] core::option::IterMut<'a, T>,
        [T] core::result::IntoIter<T>,
        ['a, T] core::result::Iter<'a, T>,
        ['a, T] core::result::IterMut<'a, T>,
        [T] core::iter::Once<T>,
        [T, F] core::iter::OnceWith<F> where [F: FnOnce() -> T],
        [T] core::iter::Empty<T>,
        [] core::ops::Range<char>,
        [] core::ops::RangeInclusive<char>;
    Endless:
        [T] core::iter::Repeat<T> where [T: Clone + Wysiwyg],
        [] core::ops::RangeFrom<char>;
}

/// A range gives each number once, ascending; it is the same range on every run.
macro_rules! ranges { ($($n:ty)*) => { $(
    source! {
        Plain: [] core::ops::Range<$n>, [] core::ops::RangeInclusive<$n>;
        Endless: [] core::ops::RangeFrom<$n>;
    }
)* } }
ranges!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);

#[cfg(feature = "std")]
source! {
    Text:
        ['a] std::path::Components<'a>,
        ['a] std::path::Iter<'a>,
        ['a] std::path::Ancestors<'a>,
        ['a] std::env::SplitPaths<'a>;
    Plain:
        [] std::env::Args,
        [] std::env::ArgsOs,
        ['a] std::process::CommandArgs<'a>;
    Entries:
        [] std::env::Vars,
        [] std::env::VarsOs,
        ['a] std::process::CommandEnvs<'a>;
    Provides<Idempotent, AnyOrder, EndsOrStalls, CanExitEarly>:
        [] std::fs::ReadDir;
    Provides<RepeatsMatter, ConsistentOrder, EndsOrStalls, CanExitEarly>:
        [B] std::io::Lines<B> where [B: std::io::BufRead + OsReader],
        [B] std::io::Split<B> where [B: std::io::BufRead + OsReader],
        [R] std::io::Bytes<R> where [R: std::io::Read + OsReader];
    Endless:
        [] std::io::Bytes<std::io::Repeat>;
    Provides<RepeatsMatter, AnyOrder, NeverEnds, CanExitEarly>:
        ['a] std::net::Incoming<'a>;
}
#[cfg(all(feature = "std", unix))]
source! {
    Provides<RepeatsMatter, AnyOrder, NeverEnds, CanExitEarly>:
        ['a] std::os::unix::net::Incoming<'a>;
}

/// A reader whose bytes come from the operating system.
///
/// * the standard input, a file, a socket, a child's pipe;
/// * `io::empty`, and `io::repeat` cut by `take`;
/// * the readers std builds on them: `BufReader`, `Take`, `Chain`, a borrow, a box.
///
/// A reader over a container (`&[u8]`,
/// `Cursor`, `VecDeque<u8>`) is not one: its bytes are the container's, in whatever order
/// filled the container. The trait is sealed, so only the readers listed here are readers of
/// the operating system.
///
/// `io::repeat` alone is not one, since its bytes never end. Its `bytes()` has a contract of
/// its own, which says so:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::execution::{Ends, Satisfies};
/// use ::machines::mtd::io::Read;
/// fn ends<I: IntoIterator>(_: &I) where I::Contract: Satisfies<Ends> {}
/// // error: this stream may give items for ever, and this consumer reads to the end: ...
/// ends(&::machines::mtd::io::repeat(7).bytes());
/// ```
///
/// Generic code that reads lines bounds its reader with `R: BufRead + OsReader`. The trait
/// is also at `machines::mtd::io::OsReader`. A test of such code can open a temporary file,
/// or take the text itself as a `&str`:
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::io::{BufRead, OsReader};
/// fn lines_in<R: BufRead + OsReader>(reader: R) -> usize {
///     reader.lines().count()
/// }
/// fn lines_of(text: &str) -> usize {
///     text.lines().count()
/// }
/// assert_eq!(lines_in(::machines::mtd::io::empty()), 0);
/// assert_eq!(lines_of("a\nb\n"), 2);
/// ```
#[cfg(feature = "std")]
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a reader of the operating system: its bytes may be a container's, in whatever order the container was filled",
    label = "needs a file, the standard input, a socket or a child's pipe",
    note = "read the container itself: a mtd `Vec` or `Seq` keeps its contract; a bare slice claims nothing (`Vec::<u8, ByHand>::from(s)`)",
    note = "a reader behind `dyn` may hide a container: name the reader's type",
    note = "in generic code, bound the reader: `R: BufRead + OsReader` (`OsReader` is at `::machines::mtd::io::OsReader`)",
    note = "a test can pass a temporary file, or take the `&str` itself: `text.lines()` is a stream"
)]
pub trait OsReader: os::Sealed {}

/// What [`read_to_end`] gives: what `io::Bytes` over the same reader gives, ended (`Text`).
#[cfg(feature = "std")]
pub type ReadToEnd<R> = WithEnd<In<std::io::Bytes<R>>, AlwaysEnds>;
/// A reader's bytes, to its end, as the crate's `Vec`: [`Text`], the bytes in the order
/// the system gave them. std's `Read::read_to_end` fills a std `Vec`, which claims nothing.
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{execution::Text, io::Read, std_iters::read_to_end};
/// let bytes: Vec<u8, Text> = read_to_end(::machines::mtd::io::repeat(7).take(3)).unwrap();
/// assert_eq!((bytes.len(), bytes.last()), (3, Some(&7)));
/// assert_eq!(bytes, Vec::from([7u8; 3]));
/// let each: Result<Vec<u8>, _> = Iterator::collect(::machines::mtd::io::repeat(7).take(3).bytes());
/// assert_eq!(each.unwrap(), bytes);
/// ```
/// # Laws
/// The answer is what `io::Bytes` over the same reader gives, collected, when no read fails.
/// It returns once the reader ends. A socket the other side keeps open never ends. It does
/// not take `io::repeat`, which never ends, except cut by `take`.
///
/// # Hazard
/// It takes only a reader of the system ([`OsReader`]). A reader over a container turns the
/// container's order, which may claim nothing, into a text.
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::std_iters::read_to_end;
/// let bytes = read_to_end(&b"ab"[..]); // `&[u8]` is not a reader of the operating system: ...
/// ```
#[cfg(feature = "std")]
pub fn read_to_end<R: std::io::Read + OsReader>(
    mut reader: R,
) -> std::io::Result<crate::collections::Vec<u8, ReadToEnd<R>>> {
    let mut bytes = alloc::vec::Vec::new();
    reader.read_to_end(&mut bytes)?;
    // Text: the bytes, each once, in the order the system gave them (the readers' section
    // of these docs), and the read ended.
    Ok(crate::collections::Vec::filled_by(bytes))
}
#[cfg(feature = "std")]
mod os {
    pub trait Sealed {}
}
#[cfg(feature = "std")]
macro_rules! os_readers {
    ($([$($g:tt)*] $t:ty;)*) => { $(
        impl<$($g)*> os::Sealed for $t {}
        impl<$($g)*> OsReader for $t {}
    )* };
}
#[cfg(feature = "std")]
os_readers! {
    [] std::io::Stdin;
    ['a] std::io::StdinLock<'a>;
    [] std::fs::File;
    ['a] &'a std::fs::File;
    [] std::net::TcpStream;
    ['a] &'a std::net::TcpStream;
    [] std::process::ChildStdout;
    [] std::process::ChildStderr;
    [] std::io::Empty;
    [] std::io::Take<std::io::Repeat>;
    [R: OsReader] std::io::BufReader<R>;
    [R: OsReader] std::io::Take<R>;
    [A: OsReader, B: OsReader] std::io::Chain<A, B>;
    ['a, R: OsReader + ?Sized] &'a mut R;
    [R: OsReader + ?Sized] alloc::boxed::Box<R>;
}
#[cfg(all(feature = "std", unix))]
os_readers! {
    [] std::os::unix::net::UnixStream;
    ['a] &'a std::os::unix::net::UnixStream;
}

/// At most one item: one possible arrival.
macro_rules! one_slot {
    ($([$($g:tt)*] $t:ty => $item:ty, $iter:ty, $how:expr;)*) => { $(
        impl<$($g)*> IntoIterator for $t {
            type Item = $item;
            type Contract = Plain;
            type IntoIter = $iter;
            fn into_iter(self) -> $iter {
                $how(self)
            }
        }
    )* };
}
one_slot! {
    [T] Option<T> => T, core::option::IntoIter<T>, core::iter::IntoIterator::into_iter;
    ['a, T] &'a Option<T> => &'a T, core::option::Iter<'a, T>, Option::iter;
    ['a, T] &'a mut Option<T> => &'a mut T, core::option::IterMut<'a, T>, Option::iter_mut;
    [T, E] Result<T, E> => T, core::result::IntoIter<T>, core::iter::IntoIterator::into_iter;
    ['a, T, E] &'a Result<T, E> => &'a T, core::result::Iter<'a, T>, Result::iter;
    ['a, T, E] &'a mut Result<T, E> => &'a mut T, core::result::IterMut<'a, T>, Result::iter_mut;
}

/// The contract of a std adapter's input.
type In<I> = <I as Faucet>::Contract;
/// The items of a std adapter's input.
type Of<I> = <I as Faucet>::Item;
/// What remains after items are dropped.
type Filtered<G> = <Filters as ContractMorphism>::Provides<G>;
/// What is left before a stop.
type Stopped<G> = <Stops as ContractMorphism>::Provides<G>;

/// `Iterator` for a std adapter: `$g` its parameters, `$t` the type, `$item` its items,
/// `$c` its contract, and the bounds after `where`.
macro_rules! adapter {
    ($([$($g:tt)*] $t:ty => $item:ty, $c:ty, where [$($w:tt)*];)*) => { $(
        $crate::faucet_by_pull! { [$($g)*] $t => $item, $c, where [$($w)*]; }
        impl<$($g)*> Iterator for $t where $($w)* {
            fn next(&mut self, _: Sealed) -> Option<$item> {
                core::iter::Iterator::next(self)
            }
        }
    )* };
}
adapter! {
    [B, I: StdIterator, F: FnMut(Of<I>) -> B] core::iter::Map<I, F> => B, Rekeyed<In<I>>,
        where [In<I>: Satisfies<Stepped>];
    [I: StdIterator, F: FnMut(&Of<I>)] core::iter::Inspect<I, F> => Of<I>, In<I>,
        where [In<I>: Satisfies<Stepped>];
    [I: StdIterator, P: FnMut(&Of<I>) -> bool] core::iter::Filter<I, P> => Of<I>, Filtered<In<I>>,
        where [In<I>: Satisfies<Stepped>];
    [B, I: StdIterator, F: FnMut(Of<I>) -> Option<B>] core::iter::FilterMap<I, F> => B,
        Filtered<Rekeyed<In<I>>>, where [In<I>: Satisfies<Stepped>];
    [I: StdIterator, P: FnMut(&Of<I>) -> bool] core::iter::SkipWhile<I, P> => Of<I>,
        Filtered<In<I>>, where [In<I>: Satisfies<Stepped> + Satisfies<MayStop<Idempotent, ConsistentOrder>>];
    [I: StdIterator, P: FnMut(&Of<I>) -> bool] core::iter::TakeWhile<I, P> => Of<I>,
        Stopped<In<I>>, where [In<I>: Satisfies<Stepped> + Satisfies<MayStop<Idempotent, ConsistentOrder>>];
    [B, I: StdIterator, P: FnMut(Of<I>) -> Option<B>] core::iter::MapWhile<I, P> => B,
        Stopped<Rekeyed<In<I>>>, where [In<I>: Satisfies<Stepped> + Satisfies<MayStop<Idempotent, ConsistentOrder>>];
    [B, I: StdIterator, St, F: FnMut(&mut St, Of<I>) -> Option<B>] core::iter::Scan<I, St, F> => B,
        Stopped<Rekeyed<In<I>>>, where [In<I>: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>];
    [I: StdIterator, U: core::iter::IntoIterator, F: FnMut(Of<I>) -> U] core::iter::FlatMap<I, U, F>
        => U::Item, <In<I> as Flattened<In<U::IntoIter>>>::Contract,
        where [In<I>: Satisfies<Stepped> + Flattened<In<U::IntoIter>>, U::IntoIter: StdIterator + Iterator<Item = U::Item>];
    [I: StdIterator] core::iter::Flatten<I>
        => <Of<I> as core::iter::IntoIterator>::Item,
        <In<I> as Flattened<In<<Of<I> as core::iter::IntoIterator>::IntoIter>>>::Contract,
        where [Of<I>: core::iter::IntoIterator,
            <Of<I> as core::iter::IntoIterator>::IntoIter:
                StdIterator + Iterator<Item = <Of<I> as core::iter::IntoIterator>::Item>,
            In<I>: Flattened<In<<Of<I> as core::iter::IntoIterator>::IntoIter>>];
    [I: StdIterator] core::iter::Enumerate<I> => (usize, Of<I>), In<I>,
        where [In<I>: Satisfies<Stepped>];
    [I: StdIterator] core::iter::Skip<I> => Of<I>, In<I>,
        where [In<I>: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>];
    [I: StdIterator] core::iter::StepBy<I> => Of<I>, In<I>,
        where [In<I>: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>];
    [I: StdIterator] core::iter::Take<I> => Of<I>, <Takes as ContractMorphism>::Provides<In<I>>,
        where [In<I>: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>];
    [A: StdIterator, B: StdIterator] core::iter::Zip<A, B> => (Of<A>, Of<B>),
        <In<A> as Zipped<In<B>>>::Contract,
        where [In<A>: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>> + Zipped<In<B>>, In<B>: Satisfies<MayStop<RepeatsMatter, ConsistentOrder>>];
    [A: StdIterator, B: StdIterator + Iterator<Item = Of<A>>] core::iter::Chain<A, B> => Of<A>,
        <In<A> as Chained<In<B>>>::Contract, where [In<A>: Chained<In<B>>];
    [I: StdIterator] core::iter::Peekable<I> => Of<I>, In<I>, where [In<I>: Satisfies<Stepped>];
    [I: StdIterator] core::iter::Fuse<I> => Of<I>, In<I>, where [I: Sized];
    [I: StdIterator + DoubleEndedIterator] core::iter::Rev<I> => Of<I>, In<I>, where [I: Sized];
    [I: StdIterator + Clone] core::iter::Cycle<I> => Of<I>,
        Execution<
            <In<I> as Clauses>::Idempotence,
            <In<I> as Clauses>::Consistency,
            lattice::Image<lattice::Cycling, <In<I> as Clauses>::Finiteness>,
            <In<I> as Clauses>::ExitPolicy,
        >,
        where [Of<I>: Wysiwyg];
    ['a, T: 'a + Copy + Wysiwyg, I: StdIterator + Iterator<Item = &'a T>] core::iter::Copied<I> => T, In<I>,
        where [I: Sized];
    ['a, T: 'a + Clone + Wysiwyg, I: StdIterator + Iterator<Item = &'a T>] core::iter::Cloned<I> => T, In<I>,
        where [I: Sized];
    [I: StdIterator + Iterator<Item = u16>] core::char::DecodeUtf16<I>
        => Result<char, core::char::DecodeUtf16Error>, In<I>, where [In<I>: Satisfies<Stepped>];
}

/// What [`crate::iter::from_std`] gives of a std iterator: the contract true of its type.
/// A source of the module's tables keeps the contract stated there. A container's iterator
/// claims nothing, so it gives only that it ends ([`ByHand`]). A std adapter gives its
/// input's finiteness through the adapter's relation ([`lattice::Rel`], as the crate's own
/// adapter of that name), and claims nothing else. A std source driven by a closure with
/// state (`iter::from_fn`, `successors`) is one the crate cannot see: [`Unseen`]. Only std's
/// types have a contract here; read an iterator of another crate with
/// [`crate::iter::from_unseen`].
///
/// | std type | finiteness |
/// |---|---|
/// | `Range`, `RangeInclusive`; `slice`, `vec`, `array`, `str`, `char` iterators; `Option`, `Result`, `Once`, `Empty`; the collections' iterators | {ends} |
/// | `RangeFrom`, `iter::Repeat`, `iter::RepeatWith`, `net::Incoming` | {never} |
/// | `iter::FromFn`, `iter::Successors`, `fs::ReadDir`, a reader's `Lines`, `Split`, `Bytes` | {ends, stalls} |
/// | `Cycle<I>` | `I`'s through `lattice::Cycling`: of {ends}, {ends, never} (it ends only if empty) |
/// | `Map`, `Inspect`, `Enumerate`, `Peekable`, `Fuse`, `Rev`, `Copied`, `Cloned`, `Skip`, `StepBy`, `DecodeUtf16` of `I` | `I`'s |
/// | `Filter`, `FilterMap`, `SkipWhile` of `I` | `I`'s through `lattice::Filtering` |
/// | `TakeWhile`, `MapWhile`, `Scan` of `I` | `I`'s through `lattice::Stopping` |
/// | `Take` of `I` | `I`'s through `lattice::Taking` |
/// | `Zip`, `Chain`, `FlatMap`, `Flatten` | `lattice::Zipped`, `Chained`, `Flattened` |
/// ```
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{fold::Sum, iter::from_std};
/// assert_eq!(Iterator::fold(from_std(0u32..4), Sum(0)), Sum(6)); // {ends}
/// ```
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// use ::machines::mtd::{fold::Sum, iter::from_std};
/// // error: this stream may give items for ever, and this consumer reads to the end
/// let _ = Iterator::fold(from_std(0u32..), Sum(0)); // {never}
/// ```
/// An iterator of another crate has none:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// struct Mine;
/// impl ::core::iter::Iterator for Mine {
///     type Item = u8;
///     fn next(&mut self) -> Option<u8> { None }
/// }
/// // error: the crate does not know what `Mine` gives
/// let _ = ::machines::mtd::iter::from_std(Mine);
/// ```
/// The trait is sealed, so only the crate implements it. Another crate cannot state a
/// contract here, because nothing checks it and it has no reason string. That is a claim,
/// and [`crate::iter::declare`] is where a claim goes:
/// ```compile_fail,E0277
/// #![no_implicit_prelude]
/// use ::machines::mtd::prelude::*;
/// struct Drain(::std::collections::hash_set::IntoIter<u32>);
/// impl ::core::iter::Iterator for Drain {
///     type Item = u32;
///     fn next(&mut self) -> Option<u32> { ::core::iter::Iterator::next(&mut self.0) }
/// }
/// // error: `Drain` is not one of std's iterators
/// impl ::machines::mtd::std_iters::StdContract for Drain {
///     type Contract = ::machines::mtd::execution::Plain;
/// }
/// ```
#[diagnostic::on_unimplemented(
    message = "the crate does not know what `{Self}` gives",
    label = "`from_std` reads std's iterators, each with the contract true of its type",
    note = "an iterator of another crate: `iter::from_unseen(it)` reads it as a source the crate cannot see (it ends or stalls: `std_iters::Unseen`); if you know more, `iter::declare` claims it",
    note = "a std adapter over such an iterator has none either: wrap the inner iterator, or the whole, in `from_unseen`"
)]
pub trait StdContract: known::Sealed {
    /// What reading it gives.
    type Contract: Clauses;
}
/// Seals [`StdContract`]: the crate implements it for std's types, and for nothing else.
mod known {
    #[diagnostic::on_unimplemented(
        message = "`{Self}` is not one of std's iterators: only the crate implements `StdContract`",
        label = "an impl here would claim a contract with no reason",
        note = "read it with `iter::from_unseen(it)`; if you know more, `iter::declare` claims a contract, with its reason"
    )]
    pub trait Sealed {}
}
/// What a source the crate cannot see gives ([`crate::iter::from_unseen`], `iter::from_fn`,
/// `successors`). It may retry a step, in no declared order. It ends or stalls, and a reader
/// may drop it early.
// An unseen source may also go on for ever. The crate counts what it does after its last
// item as a stall, so `EndsOrStalls` holds by that convention (`iter::from_unseen`).
// `docs/roadmap.md` records the open alternative.
pub type Unseen = Provides<Idempotent, AnyOrder, EndsOrStalls, CanExitEarly>;
/// What `from_std` gives of a std adapter: finiteness `F`, nothing else.
type Seen<F> = Provides<Idempotent, AnyOrder, F, CanExitEarly>;
/// The finiteness `from_std` gives of `I`.
type Fs<I> = <<I as StdContract>::Contract as Clauses>::Finiteness;

/// Finiteness only.
macro_rules! seen {
    ($($f:ty: $([$($g:tt)*] $t:ty $(where [$($w:tt)*])?),+ ;)*) => { $($(
        impl<$($g)*> known::Sealed for $t $(where $($w)*)? {}
        impl<$($g)*> StdContract for $t $(where $($w)*)? {
            type Contract = Seen<$f>;
        }
    )+)* };
}
seen! {
    AlwaysEnds:
        ['a, T] core::slice::Iter<'a, T>,
        ['a, T] core::slice::IterMut<'a, T>,
        ['a, T] core::slice::Chunks<'a, T>,
        ['a, T] core::slice::ChunksMut<'a, T>,
        ['a, T] core::slice::ChunksExact<'a, T>,
        ['a, T] core::slice::ChunksExactMut<'a, T>,
        ['a, T] core::slice::RChunks<'a, T>,
        ['a, T] core::slice::RChunksExact<'a, T>,
        ['a, T] core::slice::Windows<'a, T>,
        ['a, T, P: FnMut(&T) -> bool] core::slice::Split<'a, T, P>,
        ['a, T, P: FnMut(&T) -> bool] core::slice::SplitInclusive<'a, T, P>,
        ['a, T, P: FnMut(&T) -> bool] core::slice::RSplit<'a, T, P>,
        ['a, T, P: FnMut(&T) -> bool] core::slice::SplitN<'a, T, P>,
        ['a] core::slice::EscapeAscii<'a>,
        ['a] core::str::Utf8Chunks<'a>,
        [T, const N: usize] core::array::IntoIter<T, N>,
        [T] alloc::vec::IntoIter<T>,
        ['a, T] alloc::vec::Drain<'a, T>,
        ['a, T] alloc::collections::vec_deque::Iter<'a, T>,
        ['a, T] alloc::collections::vec_deque::IterMut<'a, T>,
        [T] alloc::collections::vec_deque::IntoIter<T>,
        ['a, T] alloc::collections::vec_deque::Drain<'a, T>,
        ['a, T] alloc::collections::linked_list::Iter<'a, T>,
        ['a, T] alloc::collections::linked_list::IterMut<'a, T>,
        [T] alloc::collections::linked_list::IntoIter<T>,
        ['a, T] alloc::collections::binary_heap::Iter<'a, T>,
        [T] alloc::collections::binary_heap::IntoIter<T>,
        ['a, T] alloc::collections::binary_heap::Drain<'a, T>,
        ['a, K, V] alloc::collections::btree_map::Iter<'a, K, V>,
        ['a, K, V] alloc::collections::btree_map::IterMut<'a, K, V>,
        [K, V] alloc::collections::btree_map::IntoIter<K, V>,
        ['a, K, V] alloc::collections::btree_map::Keys<'a, K, V>,
        ['a, K, V] alloc::collections::btree_map::Values<'a, K, V>,
        ['a, K, V] alloc::collections::btree_map::ValuesMut<'a, K, V>,
        [K, V] alloc::collections::btree_map::IntoKeys<K, V>,
        [K, V] alloc::collections::btree_map::IntoValues<K, V>,
        ['a, K, V] alloc::collections::btree_map::Range<'a, K, V>,
        ['a, T] alloc::collections::btree_set::Iter<'a, T>,
        [T] alloc::collections::btree_set::IntoIter<T>,
        ['a, T] alloc::collections::btree_set::Range<'a, T>,
        ['a, T: Ord] alloc::collections::btree_set::Difference<'a, T>,
        ['a, T: Ord] alloc::collections::btree_set::Intersection<'a, T>,
        ['a, T: Ord] alloc::collections::btree_set::SymmetricDifference<'a, T>,
        ['a, T: Ord] alloc::collections::btree_set::Union<'a, T>;
    NeverEnds:
        [T, F: FnMut() -> T] core::iter::RepeatWith<F>;
    EndsOrStalls:
        [T, F: FnMut() -> Option<T>] core::iter::FromFn<F>,
        [T, F: FnMut(&T) -> Option<T>] core::iter::Successors<T, F>;
}
#[cfg(feature = "std")]
seen! {
    AlwaysEnds:
        ['a, K, V] std::collections::hash_map::Iter<'a, K, V>,
        ['a, K, V] std::collections::hash_map::IterMut<'a, K, V>,
        [K, V] std::collections::hash_map::IntoIter<K, V>,
        ['a, K, V] std::collections::hash_map::Keys<'a, K, V>,
        ['a, K, V] std::collections::hash_map::Values<'a, K, V>,
        ['a, K, V] std::collections::hash_map::ValuesMut<'a, K, V>,
        [K, V] std::collections::hash_map::IntoKeys<K, V>,
        [K, V] std::collections::hash_map::IntoValues<K, V>,
        ['a, K, V] std::collections::hash_map::Drain<'a, K, V>,
        ['a, T] std::collections::hash_set::Iter<'a, T>,
        [T] std::collections::hash_set::IntoIter<T>,
        ['a, T] std::collections::hash_set::Drain<'a, T>,
        ['a, T, S: core::hash::BuildHasher] std::collections::hash_set::Difference<'a, T, S> where [T: Eq + core::hash::Hash],
        ['a, T, S: core::hash::BuildHasher] std::collections::hash_set::Intersection<'a, T, S> where [T: Eq + core::hash::Hash],
        ['a, T, S: core::hash::BuildHasher] std::collections::hash_set::SymmetricDifference<'a, T, S> where [T: Eq + core::hash::Hash],
        ['a, T, S: core::hash::BuildHasher] std::collections::hash_set::Union<'a, T, S> where [T: Eq + core::hash::Hash];
}
/// A std adapter: its input's finiteness through its relation.
macro_rules! seen_adapter {
    ($([$($g:tt)*] $t:ty => $f:ty $(, where [$($w:tt)*])?;)*) => { $(
        impl<$($g)*> known::Sealed for $t $(where $($w)*)? {}
        impl<$($g)*> StdContract for $t $(where $($w)*)? {
            type Contract = Seen<$f>;
        }
    )* };
}
/// `I`'s finiteness through the relation `R`.
type Imaged<R, I> = lattice::Image<R, Fs<I>>;
seen_adapter! {
    [I: StdContract, F] core::iter::Map<I, F> => Fs<I>;
    [I: StdContract, F] core::iter::Inspect<I, F> => Fs<I>;
    [I: StdContract] core::iter::Enumerate<I> => Fs<I>;
    [I: StdContract + core::iter::Iterator] core::iter::Peekable<I> => Fs<I>;
    [I: StdContract] core::iter::Fuse<I> => Fs<I>;
    [I: StdContract] core::iter::Rev<I> => Fs<I>;
    [I: StdContract] core::iter::Copied<I> => Fs<I>;
    [I: StdContract] core::iter::Cloned<I> => Fs<I>;
    [I: StdContract] core::iter::Skip<I> => Fs<I>;
    [I: StdContract] core::iter::StepBy<I> => Fs<I>;
    [I: StdContract + core::iter::Iterator<Item = u16>] core::char::DecodeUtf16<I> => Fs<I>;
    [I: StdContract, P] core::iter::Filter<I, P> => Imaged<lattice::Filtering, I>;
    [I: StdContract, F] core::iter::FilterMap<I, F> => Imaged<lattice::Filtering, I>;
    [I: StdContract, P] core::iter::SkipWhile<I, P> => Imaged<lattice::Filtering, I>;
    [I: StdContract, P] core::iter::TakeWhile<I, P> => Imaged<lattice::Stopping, I>;
    [I: StdContract, P] core::iter::MapWhile<I, P> => Imaged<lattice::Stopping, I>;
    [I: StdContract, St, F] core::iter::Scan<I, St, F> => Imaged<lattice::Stopping, I>;
    [I: StdContract] core::iter::Take<I> => Imaged<lattice::Taking, I>;
    [I: StdContract] core::iter::Cycle<I> => Imaged<lattice::Cycling, I>;
    [A: StdContract, B: StdContract] core::iter::Zip<A, B> => lattice::Zipped<Fs<A>, Fs<B>>;
    [A: StdContract, B: StdContract] core::iter::Chain<A, B> => lattice::Chained<Fs<A>, Fs<B>>;
    [I: StdContract, U: core::iter::IntoIterator, F] core::iter::FlatMap<I, U, F>
        => lattice::Flattened<Fs<I>, Fs<U::IntoIter>>, where [U::IntoIter: StdContract];
    [I: StdContract + core::iter::Iterator] core::iter::Flatten<I>
        => lattice::Flattened<Fs<I>, Fs<<I::Item as core::iter::IntoIterator>::IntoIter>>,
        where [I::Item: core::iter::IntoIterator, <I::Item as core::iter::IntoIterator>::IntoIter: StdContract];
    ['a, I: StdContract + ?Sized] &'a mut I => Fs<I>;
    [I: StdContract + ?Sized] alloc::boxed::Box<I> => Fs<I>;
}

// The tests are application code: the lints the library is exempt from apply to them.
#[cfg(test)]
#[warn(clippy::disallowed_methods, clippy::disallowed_types)]
mod tests {
    use super::*;
    use crate::fold::{count, sum, Sum};
    use crate::machines::Machine;
    use core::marker::PhantomData as P;

    /// The contract a type provides when read.
    fn contract<I: IntoIterator>() -> P<I::Contract> {
        P
    }
    fn is<G>(_: P<G>, _: P<G>) {}

    type Split = core::str::Split<'static, char>;
    type Chars = core::str::Chars<'static>;
    type Pred = fn(&&'static str) -> bool;

    #[test]
    fn texts_are_read_in_order() {
        is(contract::<Split>(), P::<Text>);
        is(contract::<core::str::SplitN<'static, &str>>(), P::<Text>);
        is(
            contract::<core::str::RSplit<'static, fn(char) -> bool>>(),
            P::<Text>,
        );
        is(
            contract::<core::str::Matches<'static, [char; 2]>>(),
            P::<Text>,
        );
        is(contract::<core::char::ToUppercase>(), P::<Text>);
        is(contract::<alloc::string::Drain<'static>>(), P::<Text>);
    }

    #[test]
    fn values_with_one_slot_are_plain() {
        is(contract::<Option<u8>>(), P::<Plain>);
        is(contract::<&mut Result<u8, ()>>(), P::<Plain>);
        is(contract::<core::iter::Once<u8>>(), P::<Plain>);
        is(contract::<core::ops::RangeInclusive<char>>(), P::<Plain>);
        is(contract::<core::ops::RangeFrom<u8>>(), P::<Endless>);
    }

    #[test]
    fn adapters_derive_their_contract() {
        is(
            contract::<core::iter::Map<Split, fn(&str) -> usize>>(),
            P::<Text>,
        );
        is(contract::<core::iter::Filter<Split, Pred>>(), P::<Text>);
        is(contract::<core::iter::Enumerate<Chars>>(), P::<Text>);
        is(
            contract::<core::iter::Take<core::ops::RangeFrom<u32>>>(),
            P::<Plain>,
        );
        is(
            contract::<core::iter::Zip<core::ops::Range<u8>, core::iter::Repeat<char>>>(),
            P::<Plain>,
        );
        is(
            contract::<core::iter::Cycle<core::option::IntoIter<u8>>>(),
            P::<Provides<RepeatsMatter, ConsistentOrder, NeverStalls, CanExitEarly>>,
        );
        is(
            contract::<
                core::iter::Flatten<core::iter::Map<core::str::Lines<'static>, fn(&str) -> Split>>,
            >(),
            P::<Text>,
        );
        is(
            contract::<core::iter::Chain<Chars, core::iter::Once<char>>>(),
            P::<Plain>,
        );
    }

    /// Zip with a side that ends ends as `take` does on the other side
    /// (`execution::lattice::Zipped`, `Taking`).
    #[test]
    fn zip_ends_as_take_does() {
        fn zip<A: Ending, B: Ending>() -> P<lattice::Zipped<A, B>> {
            P
        }
        fn take<B: Ending>() -> P<lattice::Image<lattice::Taking, B>> {
            P
        }
        macro_rules! each { ($($f:ty),*) => { $(
            is(zip::<AlwaysEnds, $f>(), take::<$f>());
            is(zip::<$f, AlwaysEnds>(), take::<$f>());
        )* } }
        each!(
            AlwaysEnds,
            AlwaysStalls,
            NeverEnds,
            EndsOrStalls,
            NeverStalls,
            StallsOrEndless,
            AnyEnding
        );
        // A side that may stall stalls the pair, whatever the other side does.
        is(
            contract::<
                core::iter::Zip<
                    core::ops::Range<u8>,
                    core::iter::Filter<core::iter::Repeat<u8>, fn(&u8) -> bool>,
                >,
            >(),
            P::<Provides<RepeatsMatter, ConsistentOrder, EndsOrStalls, CanExitEarly>>,
        );
    }

    #[cfg(feature = "std")]
    #[test]
    fn the_world_promises_little() {
        is(contract::<std::env::Vars>(), P::<Entries>);
        is(
            contract::<std::fs::ReadDir>(),
            P::<Provides<Idempotent, AnyOrder, EndsOrStalls, CanExitEarly>>,
        );
        is(
            contract::<std::io::Lines<std::io::BufReader<std::fs::File>>>(),
            P::<Provides<RepeatsMatter, ConsistentOrder, EndsOrStalls, CanExitEarly>>,
        );
        is(
            contract::<std::io::Bytes<&mut std::io::StdinLock<'static>>>(),
            P::<Provides<RepeatsMatter, ConsistentOrder, EndsOrStalls, CanExitEarly>>,
        );
        is(
            contract::<std::net::Incoming<'static>>(),
            P::<Provides<RepeatsMatter, AnyOrder, NeverEnds, CanExitEarly>>,
        );
    }

    /// What `from_std` gives: each std type its contract; a container's and an adapter's, only
    /// their finiteness.
    // std's sources and adapters are built here only to name their types.
    #[allow(clippy::disallowed_methods)]
    #[test]
    fn from_std_knows_how_each_ends() {
        fn given<I: core::iter::IntoIterator>(_: I) -> P<<I::IntoIter as StdContract>::Contract>
        where
            I::IntoIter: StdContract,
        {
            P
        }
        type Seen<F> = Provides<Idempotent, AnyOrder, F, CanExitEarly>;
        is(given(0u32..3), P::<Plain>);
        is(given(0u32..), P::<Endless>);
        is(given(core::iter::repeat(1u8)), P::<Endless>);
        is(given(core::iter::repeat_with(|| 1u8)), P::<Seen<NeverEnds>>);
        is(given([1u8, 2]), P::<ByHand>);
        is(given(&[1u8, 2][..]), P::<ByHand>);
        use core::iter::Iterator as Std;
        is(
            given(Std::cycle(core::iter::IntoIterator::into_iter([1u8, 2]))),
            P::<Seen<NeverStalls>>,
        );
        is(given(Std::cycle(0u8..)), P::<Seen<NeverEnds>>);
        is(given(Std::map(0u8.., |n| n + 1)), P::<Seen<NeverEnds>>);
        is(
            given(Std::filter(0u8.., |n| n % 2 == 0)),
            P::<Seen<StallsOrEndless>>,
        );
        is(given(Std::take(0u8.., 3)), P::<Seen<AlwaysEnds>>);
        is(
            given(core::iter::successors(Some(1u8), |n| n.checked_mul(2))),
            P::<Unseen>,
        );
        is(given(core::iter::from_fn(|| Some(1u8))), P::<Unseen>);
        is(
            given(Std::chain(core::iter::once(1u8), 0u8..)),
            P::<Seen<NeverEnds>>,
        );
    }

    #[test]
    fn sources_run_through_machines() {
        assert_eq!(count().fold_wrapped("a b  c".split(' ')), Some(4));
        assert_eq!(sum().fold_wrapped(1u32..4), Some(Sum(6)));
        assert_eq!(count().fold_wrapped(Some('x')), Some(1));
        assert_eq!(count().fold_wrapped(&None::<u8>), None);
    }
}
