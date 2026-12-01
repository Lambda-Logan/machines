<!-- Moved out of src/lib.rs: this is a record of design decisions, not a
reference for using the library. -->

# Deferred — named, scoped, and additive
Each item is a pure addition when taken up; none constrains today's API.
* **Plans, and two requests in flight**: `Plan`s, and a `Together` schedule for two of
  them built only by an `unsafe fn apart` that claims their requests independent. The old
  prototype of both, with its docs and tests, is in the git history of
  `src/nonblocking.rs`. A different design of both, with many requests in flight, is
  `nonblocking::experimental` (feature `experimental`).
* **A contract for tree folds**: the folds of [`cata`][cata] read children in declaration
  order and check nothing. This covers `run`, `run1`, `run2`, and the folds by `FoldAlg`,
  `IntoFoldAlg` and `Pair`. A tree is not read as a stream, so no algebra states what it
  requires of that order, or of each child arriving once. A child kept in a keyed container
  has no order to give. A tree fold must declare its need, and a tree type what it
  provides, as `MutatedBy::Contract` and a stream's contract do.
* **The finiteness of an unseen source**: `std_iters::Unseen` declares `EndsOrStalls`. An
  unseen source may also go on for ever, and the crate counts that as a stall. A may/must
  reading of finiteness (`agda/MayMust.agda`), pending its proof review, gives `AnyEnding`
  instead.
* **Lending machines**: yields that borrow the state (`type Yields<'s>`). Behaviour is
  `&self` and the state is apart, so the borrow is of the state, not the machine;
  viable today at an HRTB-ceremony tax (rust-lang/rust#87479).
* **Async-machine tier** (`Pin<&mut State>` stepping): a future is a machine whose
  step requires pinning. [`nonblocking::Handler`][Handler] covers I/O without it.
* **Plan/builder surface**: a macro compiling await/yield-style code to plans (see the
  first item). `plan!`, in `nonblocking::experimental`, is one.
* **`traverse`**: a concrete `try_map` family and/or brand-generic `traverse`.
* **`fold_with(alg: impl Fn(Layer<B>) -> B)`** as the fold signature: it cannot carry an
  environment to the algebra (the banana-as-signature argument in [`cata`][cata]'s docs).
* **Generic `lift_a2`/`zip_with`**: blocked only on map-bound plumbing over `Zipped`.
* **`brands` module**: functor composition on stable via defunctionalised
  constructors; opt-in, annotation-taxed.
* **`Protocol`** (typestate fragment): inherits the protocol-completion limit.
* **Creusot/Pearlite annotations**: the docs keep laws in one greppable format, so a
  mechanisation stays mechanical.
* **std's iterators that are not stable at the MSRV (1.80)**. When the MSRV reaches each
  one, it takes a contract from [`std_iters`][std_iters] or a replacement type. These are the
  versions:
  * 1.82: `iter::repeat_n` and `RepeatN`.
  * 1.87: `Vec::extract_if` and `LinkedList::extract_if`.
  * 1.88: `HashMap::extract_if` and `HashSet::extract_if`.
  * 1.91: `BTreeMap::extract_if`, `BTreeSet::extract_if` and the free function `iter::chain`.
  * 1.95 and later: the iterators of the `core::range` types.

  These are still unstable: `sync::mpmc`, `iter::{FromCoroutine, Intersperse, IntersperseWith, ArrayChunks,
  MapWindows, ByRefSized}`, `binary_heap::{IntoIterSorted, DrainSorted}`, B-tree cursors,
  `String::into_chars`, `net::IntoIncoming`, `CStr::bytes`, `os::unix::net::{Messages,
  ScmRights, ScmCredentials}`, `ascii::Char`, `ByteStr`, `error::Source` and
  `async_iter`. `os::windows::ffi::EncodeWide` is Windows-only and untested here;
  `str::LinesAny` is deprecated (use `Lines`).

Out of scope: running machines on several threads. If it comes, it belongs behind a
handler, where the state is already apart from the behaviour.

[cata]: https://docs.rs/machines/latest/machines/cata/index.html
[Handler]: https://docs.rs/machines/latest/machines/nonblocking/trait.Handler.html
[std_iters]: https://docs.rs/machines/latest/machines/std_iters/index.html
