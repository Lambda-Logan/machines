<!-- Moved out of src/lib.rs: this is a record of design decisions, not a
reference for using the library. -->

# Deferred — named, scoped, and additive
Each item is a pure addition when taken up; none constrains today's API.
* **Plans, and two requests in flight**: `Plan`s, and a `Together` schedule for two of
  them built only by an `unsafe fn apart` that claims their requests independent. Both
  are commented out at the end of `nonblocking`'s source, with their docs. A different
  design of both, with many requests in flight, is `nonblocking::experimental` (feature
  `experimental`).
* **A contract for tree folds**: the folds of [`cata`] read children in declaration
  order and check nothing (a TODO in the source of `cata::run`).
* **Lending machines**: yields that borrow the state (`type Yields<'s>`). Behaviour is
  `&self` and the state is apart, so the borrow is of the state, not the machine;
  viable today at an HRTB-ceremony tax (rust-lang/rust#87479).
* **Async-machine tier** (`Pin<&mut State>` stepping): a future is a machine whose
  step needs pinning. [`nonblocking::Handler`] covers I/O without it.
* **Plan/builder surface**: a macro compiling await/yield-style code to plans (see the
  first item). `plan!`, in `nonblocking::experimental`, is one.
* **`traverse`**: a concrete `try_map` family and/or brand-generic `traverse`.
* **`fold_with(alg: impl Fn(Layer<B>) -> B)`** as the fold signature: it cannot carry an
  environment to the algebra (the banana-as-signature argument in [`cata`]'s docs).
* **Generic `lift_a2`/`zip_with`**: blocked only on map-bound plumbing over `Zipped`.
* **`brands` module**: functor composition on stable via defunctionalized
  constructors; opt-in, annotation-taxed.
* **`Protocol`** (typestate fragment): inherits the protocol-completion wall.
* **Creusot/Pearlite annotations**: laws are kept in one greppable doc format so
  mechanization stays mechanical.
* **std's iterators that are not stable at the MSRV (1.80)**, each to take a contract
  from [`std_iters`] or a doppelgänger when the MSRV reaches it: `iter::repeat_n` and
  `RepeatN` (1.82); `Vec::extract_if` and `LinkedList::extract_if` (1.87);
  `HashMap::extract_if` and `HashSet::extract_if` (1.88); `BTreeMap::extract_if`,
  `BTreeSet::extract_if` and the free function `iter::chain` (1.91); the iterators of
  the `core::range` types (1.95 and later). Unstable
  still: `sync::mpmc`, `iter::{FromCoroutine, Intersperse, IntersperseWith, ArrayChunks,
  MapWindows, ByRefSized}`, `binary_heap::{IntoIterSorted, DrainSorted}`, B-tree cursors,
  `String::into_chars`, `net::IntoIncoming`, `CStr::bytes`, `os::unix::net::{Messages,
  ScmRights, ScmCredentials}`, `ascii::Char`, `ByteStr`, `error::Source` and
  `async_iter`. `os::windows::ffi::EncodeWide` is Windows-only and untested here;
  `str::LinesAny` is deprecated (use `Lines`).

Out of scope: running machines on several threads. If it comes, it belongs behind a
handler, where the state is already apart from the behaviour.

