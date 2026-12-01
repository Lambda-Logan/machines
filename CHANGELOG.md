# Changelog

## 0.4.0

Renamed the crate from `affine-cat` to `machines`.

This is the first release under the name `machines`, and it is numbered 0.4.0.
There is no 0.1.0, 0.2.0 or 0.3.0 of `machines`. Those three versions were
published as `affine-cat`, and the numbering continues that sequence rather than
restarting it. A reader comparing the two crates can then see which came first.
`affine-cat` 0.3.0 stays on crates.io as a record of the earlier name.

- `affine-cat-derive` is now `machines-derive`, and `affine-cat-plan` is now
  `machines-plan`.
- The `ztd` crate is now the `mtd` module of this crate: `ztd::collections` is
  `machines::mtd::collections`. `ztd` was separate, to let an application
  depend on std's paths alone. A module serves the same purpose. A reader can
  alias it with `use machines::mtd as mtd;`.
- The `ztd-lint` crate is now the `machines-lint` binary of this crate, behind
  the `lint` feature. Run it with
  `cargo run --features lint --bin machines-lint -- <path>`.
- The traits of the `machines` module are re-exported at the crate root, so
  application code writes `machines::Machine` rather than
  `machines::machines::Machine`. The structs stay in the module.
- The derive macros are re-exported behind a new `derive` feature, so a reader
  names one crate: `machines = { version = "0.4", features = ["derive"] }`.
  Naming `machines-derive` directly still works.
- `machines-derive` no longer depends on this crate. It classified a field's
  type with `cata::Recursor`, so the dependency ran both ways, and the re-export
  above was impossible. It now walks `syn::Type` by plain recursion. The crate
  loses a demonstration that its own abstraction carries real work, and a
  reader gains one dependency line.
- `clippy.toml` moved from `ztd/clippy.toml` to the repository root, so
  `CLIPPY_CONF_DIR` is now `.`.
- The published package no longer carries the proof corpus or the design and
  research notes, the style checker or the repository's build settings. They
  stay in the repository. `cargo package --list` gives 68 files.
- The name `machines` on crates.io is held by a 0.0.0 placeholder. Publish
  `machines-plan` and `machines-derive` first: `machines` 0.4.0 names them.
- The minimum Rust version is 1.80, and 1.88 with the `experimental` feature.
- `collections::HashMap` and `HashSet` are `Default` for every key, value
  and item type, as std's are. Before, the derived impl asked `K: Default` and
  `V: Default`, which an empty map does not use.
- A collection with positions compares with an array of another item type
  where the items compare: `Vec<String> == ["a", "b"]`, as in std.
- The six crate conversions that tested the library are no longer in this
  repository. `README.md` records their test counts.

### Soundness

Each change below closes a way to read what a contract leaves open, in code
that compiled before. A `compile_fail` doctest now shows each one.

- `machines::Algebra::fold_all` has the bounds of `fold_from`. Before, a call
  by its full path folded a `HashSet` into a `Vec` with the list contract.
- `push_based::pull` has the bounds of `Faucet::pump_into`: the iterator meets
  the sink's contract and `SinkEnds`. `faucet_by_pull!` states them too.
- A container filled by hand has no positions and no ends. `pop`, `remove`,
  `truncate`, `pop_front`, `pop_back` and `split_off` require what `get`
  requires: each item once, one order, and that a part is an answer. A
  `Vec<T, ByHand>` collected from a bag showed its arrival order through them.
  A `Vec` with positions, such as one from `vec!`, now has them.
- `Vec::insert` and `VecDeque::insert` are removed. On a container filled by
  hand, whether `insert` panics depends on the length, which a retry changes.
- `Splits` no longer holds for a container filled by hand.
- `std_iters::StdContract` is sealed. Another crate's impl stated a contract
  for its own iterator with no reason string. `iter::declare` takes that claim.
- `fmap` on a keyed `Vec` gives `Rekeyed<G>`. Before, a map that changed the
  keys collected into a map as if the keys were still distinct.
- `BinaryHeap::pop` needs a stream with no retries, since a loop of `pop`
  counts them.
- `Seq::iter` and `Seq`'s `IntoIterator` give `WithEnd<G, AlwaysEnds>`: a
  slice always ends. Before, a `Vec` that never ends gave a slice that never
  ends.
- The keyed state lifts need a `Wysiwyg` state: `BTreeMap`, `HashMap`,
  `SlotsMut`, `EachSide` and `each_key`. Before, two keys' states were free to
  share an `Rc`, and the order across keys showed.
- The same lifts need `Wysiwyg` items too. Before, a state that held no cell
  wrote through a cell in its items. Two keys' items shared that cell, and the
  order across keys showed.
- `errors_into` needs `Wysiwyg` `Ok` items, and `each` needs a `Wysiwyg`
  answer. Before, an `Ok` item and an `Err` item shared an `Rc`, and the order
  of arrival showed. A row's answer kept a cell from its row, and a fold after
  `each` showed the order of the rows.
- `FromIterator::seal` takes a `Sealed` token. Before, a hand filled a builder
  in std's arrival order and sealed it under the list contract, with no reason
  given.
- `io::repeat(..).bytes()` never ends. Only `io::repeat` cut by `take` is an
  `OsReader`.
- `mpsc::Receiver::try_iter` gives the new contract `Waiting`, which ends at
  `SoFar`. A search reads it, and a count does not.
- `OrderMetBy` and `OrderAsNeeded` are sealed on both sides. Before, another
  crate's order type was able to claim that it met `ConsistentOrder`. A nested `Per`
  must be built from order clauses.
- The `Vec` holes in `cata` need each child once, in order, with a stop
  allowed. `unzip_with` can no longer rekey them.
- `is_sorted` and `is_sorted_by_key` over a stream that may repeat in place
  need `Ord` items or keys. `NaN` is not at most itself, so a retry of it
  changed the answer.

### Diagnostics

- An order that `EachSide` or `each_key` gave up now gets its own message:
  "no stream meets this consumer's order clause (`Refused`)". It names
  `sorted()` and the consumers that read in no order. Before, rustc reported a
  mismatch with the wrong clause. Two public sealed traits carry the message:
  `execution::OrderMetAtAll` and `execution::OrderAsNeeded`. `OrderMetBy` is
  the same relation as before, and generic code still bounds it alone.
- A generic reader that is not `OsReader` gets a note that names the bound
  `R: BufRead + OsReader`. `OsReader` is now also at `machines::mtd::io`.
- A fold over `Result` items that rejects a step gets a note that names
  `until_err` and `end`.
- A keyed stream mapped with `map` gets a note that names `rekey(f)`.

### Derive

- The derives write every path in full, so they compile under
  `#![no_implicit_prelude]`. A test checks this.
- A field marked `#[recursive(payload)]` no longer gets the positivity
  warning. The mark is your word that the field is data.
- The names that the derives make cannot clash with yours. An enum may have
  type parameters named `T`, `A`, `B`, `Env` or `Alg`, and fields named `alg`,
  `env` or `k`. Rustdoc shows the new names, such as `__MachinesT`, on the
  generated layer types.
- Every generated item has a doc, so the derives compile under
  `#![deny(missing_docs)]`.
- A `where` clause that ends in a comma, as rustfmt writes it, no longer breaks
  `#[derive(Recursive)]`.
- `#[derive(Wysiwyg)]` accepts `Self` in a field type and an unsized last
  field. It puts every bound in the `where` clause, so clippy does not warn on
  the generated code.
- `Recursive` rejects a lifetime parameter with a message that says why, and
  `recursive_family!` rejects generic enums with a clear message.
- The summaries `Max`, `Min`, `First`, `Last`, `Sum` and `Product` are `Ord`,
  and `StableOrd` when what they hold is. So `.sorted()` accepts
  `(&str, Sum<u32>)`.
- `derive(Recursive)` accepts a type parameter with a default, such as
  `enum Tree<T = u32>`.
- `derive(Recursive)` reads trait objects by the structure of the type. Before,
  a path that contained `dyn`, such as `dynamic::BTreeMap<u32, Expr>`, hid a
  child from the check, and the fold skipped it.
- `#[recursive_family]` refuses a field that names a sort where it sees no
  hole, as `derive(Recursive)` does. Before, a fold skipped those children with
  no word.
- `#[recursive_family]` copies a variant's `#[cfg]` to the generated layer and
  drivers. It rejects a `#[cfg]` that it cannot copy: on a sort, on a field, or
  inside `cfg_attr`.
- Raw sort names such as `r#type` work in `#[recursive_family]`. A clash of
  generated names is a diagnostic, not a panic.
- Both macros read `#[recursive(..)]` with one grammar. They reject an unknown,
  malformed, repeated or misplaced mark, so a misspelt `scope` is an error. A
  bad `scope_prev` is a diagnostic, not a panic.
- The refusal of a hidden child recommends a holder that works: a `Vec<K>` and
  a `Vec<Tree>`, a `Holes` impl, or `#[recursive(payload)]`.
- The docs of the scoped drivers say that `AbsorbEnv.agda` models the normal
  exit and `Break` only. A test checks the panic path, for both macros.

### `nonblocking::experimental`

This module is behind the `experimental` feature, and its API can change in
any release. It now takes and gives the crate's collections, so code written
against `machines::mtd` uses it with no crossing to std.

- `machines::mtd::nonblocking` is a new path to `nonblocking`.
- `Ordered::start`, `Raced::start`, `Keyed::start` and `Racing::start` take the
  crate's `IntoIterator`. The first events must meet the logic's contract, and
  end (`AndEnds`).
- A machine's `Yields` must be `Yielded`: each request once, in order, to an
  end (`Batch`). A crate `Vec`, an array or an `Option` meets it.
- `OrderOf<M, T>` is new. It names the order that machine `M` requires.
- `Cx::requests`, `Cx::waiting_on`, `Cx::cancelled`, `Stalled::waiting_on`,
  `wire`, `direct` and `traced` give the crate's `Vec`.
- `Log` is now the crate's `Vec`, with the contract `WithEnd<Arrivals,
  AlwaysEnds>`. `Effects::recorded` and `replay` take it.
- The keys of `Plans` must be `StableOrd`. `Plans::start` takes the crate's
  `IntoIterator`, and its final value is the crate's `BTreeMap`.
- `map_async` takes the crate's `IntoIterator`.
- `Waitable` and `Racer` have implementations for the crate's `Vec` of handles.
- `each!` gives the crate's `Vec` of handles. Its collection must give each
  item once, in one order, to an end.
- `spawn!(xs, f)` is new. It starts one request for each item of `xs`, and
  gives the crate's `Vec` of handles.
- `Folding::new` takes the crate's `Vec` of handles.
- The code that `plan!` writes no longer allows `clippy::all`. Clippy now
  checks the plan body, so a disallowed std method in a plan warns.
- `plan!` rejects `#[cfg]` on a statement, an expression or a parameter.
  Before, the macro dropped it from some copies of the body, so the state
  machine and `direct` disagreed.
- `plan!` keeps each local until the end of its scope, as the body as written
  does. Before, a local dropped at the first wait after its last read.
- `plan!` rejects a binding with no written type whose scope crosses a wait,
  unless the binding is `Copy`. It also rejects `let x;` with no value across a
  wait. The error asks for a written type.
- `plan!` rejects a call to a macro outside a closure, unless the macro is on a
  fixed list of std macros. It rejects `return` and `?` inside a macro on that
  list. The plan cannot see a `return` that a macro hides.
- `plan!` accepts a parameter whose name starts with `__`. Before, it panicked
  with "`__n` was not kept".
- `plan!` accepts a user type named `Out`. Before, the generated `Out` named
  itself in a cycle.
- `protocol!` accepts a user type named `W`, and `deref_holes!` accepts type
  parameters named `A`, `B`, `P`, `S` or `U`.
- `Cx::requests`, `direct`, `traced` and the numbered asks claim `OnceEach`,
  not `Plain`. Their order can depend on when answers arrive.
- `Plans::start` panics on two instances with the same key. Before, their
  answers mixed.
- `OrderBlind` holds for a crate `Vec` of asks only when that `Vec` meets
  `Batch<AnyOrder>`.
- `Folding::new` requires a fold that reads a list that ends.
- `each!` over a list of handles with a keyed contract gives answers that
  claim `Rekeyed<G>`. Before, the answers kept an order per key through the
  map.
- `Sent<Req>` is new. It names the list of asks that an outbox sends. `wire`
  and `Wired` use it.
- The `plan!` docs say what `Defun.agda` proves. `Defun.code-simulates` and
  `Defun.code-runs` cover a model with `ret`, `ask` and `branch` only. The
  Rust transform is argued and tested, not proved.
- The `plan!` docs have a "Limits" section: `cfg`, the macro list, bindings
  with no type, moves that only the syntax shows, and scrutinee temporaries.

### Documentation

- `docs/known-limits.md` is new. It lists what the crate does not do yet, and
  what to write instead. It is also the module `known_limits` on docs.rs.
- `docs/mtd.md`, `docs/rewriting.md` and `docs/known-limits.md` run as
  doctests.
- The pages of `machines::mtd` link to std's pages for what they take from
  std, and no longer copy them. The copies held std's unstable modules and
  links that broke.
- Every example is written against `machines::mtd`. The examples that derive
  need the `derive` feature: `cargo run --example calc2 --features derive`.
- Three examples are new: `contracts.rs`, `sum_a_column.rs` and
  `filter_a_log.rs`. `README.md` lists all the examples in the order to read
  them.
- Where a proof covers less than the text said, the text now says so.
  `Square.Laws.exact` covers the idempotence and order clauses, and
  `Square.Keyed` covers keyed order. That a class is free (the free monoid,
  the free commutative monoid, the free semilattice) is argued, not proved.

Every document now follows `docs/style.md`, a writing standard based on
ASD-STE100. Each concept has a plain statement of what a reader does, and then
the algebra with its proof. No proof citation was removed.

`README.md`'s Rust blocks now run as doctests, through an item of `src/lib.rs`
that only `cargo test --doc` compiles. The README now also shows the rejected
call as a `compile_fail` block.

Corrections to false statements in the documents:

- Three lint messages named an `unsafe` block that does not exist.
  `iter::unfold` and `iter::forever` are safe functions.
- `examples/calc.rs` called `#[derive(Recursive)]` a future addition. It ships.
- `examples/walls.rs` named four limits and ran three and a repeat.
- `examples/arena.rs` called a 46-line driver ten lines.
- `src/cata.rs` published benchmark figures that, by its own text, were never
  re-run after the signature changed.
- The documented command for the loop finder named a crate that no longer
  exists.
- The README's claims gave reasons that were not true of the value passed. A
  literal array was described as sensors in no fixed order and as a clock. Each
  reason now describes the literal array.
- The front pages cited `Hylo.banana` for "a tree fold is a catamorphism".
  `Hylo.banana` is the banana-split law. `Hylo.foldT` defines the fold, and no
  proof shows that the fold is the only one. The pages now cite `Hylo.foldT`, and
  mark the uniqueness as argued.
- The front pages gave six algebraic statements with no proof cited. They were
  the Galois connection, the order of `Satisfies`, the ending and exit clauses,
  the Moore comonad and the graded functors. Each now cites its proof
  (`Lattice.galois`, `Lattice.meet-exact`, `MooreComonad.coassoc` and others),
  or is marked as argued, not proved.
- `docs/rewriting.md` said that the list contract (`Plain`) satisfies every
  need. It does not meet `NeverEnds` (`Meet.plain-is-not-top`), and a file's
  `lines()` gives `EndsOrStalls`. Only a finite range has the list contract.
- The consumer table in `docs/rewriting.md` was wrong in four rows. It now has
  a column for each clause, checked against the bounds. `max` needs an end,
  `any` needs early exit, `position` and `take` see repeats, and `Last`
  ignores a retry in place.
- `Last` was said to see every repeat. It ignores a retry in place, and a late
  repeat, after another item, can change it (`Summaries.last-sees-repeat`).
- A scan was said to let every reader stop early. It keeps its input's exit
  clause.
- `Fn` was said to stop a closure from keeping state. It does not stop
  interior mutability, so the closure's order-independence is a separate need.
- A std `Vec` was said to read in a fold. It has no contract. The guides show
  the `from_std` path.
- `HAZARDS.md` said that tests belong at the boundaries alone, that a refused
  item leaves the state unchanged, and that a `Comonoid` copy shares nothing.
  It now says where else tests belong, that a state documents what a refusal
  leaves, and that copies may share state (boundary 7a).
- `HAZARDS.md` has a boundary 14: text from `Debug` or `format!` is for people.
  A hashed set prints in storage order, so a program must not read meaning
  back from that text.
- Algebraic claims are narrowed to what the Agda types prove.
  `Square.bag-corner` proves that two blocks commute. `Square.stutter-exact`
  holds over lists of naturals. A seeded fold is a unique list action
  (`Action.feed-unique`), not a homomorphism (`Unit.seeded-no-merge`).
  `Requires` and `Provides` are a Galois connection only where `Requires` is
  exact. `TwoAbsorb.Fold.Laws` needs its laws for every bubble. `FoldEnv.blind`
  is one driver's equation. `PushFeed`'s model never stops.
- Unkeyed order is a chain, but keyed orders can be incomparable:
  `Per<AnyOrder, ConsistentOrder>` and `Per<ConsistentOrder, AnyOrder>`.
  `Meet` models one level of `Per`, and a nested `Per` is argued.
- `Summaries.max-ignores-order-and-repeats` is about `Max` over ℕ. The
  semilattice laws, and `Min`, are argued.
- Law statements gained their conditions. `RoundTripExact` is a
  section–retraction pair. The lens laws hold for a projection that picks one
  fixed place. The tropical semiring needs addition that does not wrap. The
  `fold_from` law holds for state seeds. `try_fold`'s prefix law holds where a
  refusal leaves the state unchanged. `map_in_place` needs an `f` that reads no
  other state. The DFA's classing factors the right way, and its resume law
  states that no `Break` came first.
- More claims are scoped to their proofs. A kept state can see the order
  (`Kleisli.kept-sees-order` is a counterexample). `Provides` and `Needs` are
  adjoint only for an exact relation (`Lattice.galois`). The panic path of
  `ScopeGuard` is tested, not proved. The absorption laws hold for every
  bubble. The grading in `data` is argued.
- Every proof citation gives the theorem's full name, through each named inner
  module: `Square.Laws.exact`, not `exact` or `Square.exact`. The proof index in
  `agda/README.md` uses the same names.
- `examples/hylo.rs` said that a second fold of a `Thunk` panics. It is E0382.
- The commented-out plans prototype is gone from `nonblocking`. It stays in the
  git history.
