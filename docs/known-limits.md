# Known limits

This page lists what the `machines` crate cannot do yet, or does awkwardly, in version 0.4.0.
Each item gives what you see, the reason, and what to do instead.

Three other documents state limits, and this page does not repeat them:

* [`HAZARDS.md`](https://github.com/Lambda-Logan/machines/blob/main/HAZARDS.md) lists the unchecked boundaries. At each one, the compiler
  accepts a claim as written.
* [`docs/rewriting.md`](https://github.com/Lambda-Logan/machines/blob/main/docs/rewriting.md), "When the compiler rejects your code", gives the
  common compiler errors and their fixes.
* [`docs/mtd.md`](https://github.com/Lambda-Logan/machines/blob/main/docs/mtd.md) gives the cost of converted code ("Cost") and what the lints do not
  catch ("What neither tool catches"). It also explains E0034 beside std's prelude, and why
  each nested module needs its own import.

Each section covers one module. The last section, on the `experimental` feature, describes
the code at the time of writing. That code changes often.

## Contracts and claims

### A generic bound does not carry through `map`

**You see.** A generic function bounds its input with `Satisfies<Counted> + Satisfies<Ends>`.
It then calls `map` and `sum`:

```text
error[E0277]: the consistency of this stream is stated per key, and `map` may change the key
```

**Why.** A `Satisfies` bound says what the input meets, not what its clauses are. The bound
lets the input be keyed: in order within each key, and in any order across keys. A `map` may
change an item's key. So after `map`, the compiler cannot tell which order the stream keeps.
Algebraically, a keyed contract is a set of equations on each key's items. A map that
changes keys does not preserve those equations (argued).

**Instead.** Pin the clauses that the body reads, as the note in the error suggests. This
bound accepts a `Vec` and a `HashSet`:

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::execution::{lattice::Yes, Clauses, Ending, Exits, No, NotKeyed, RepeatsMatter};
# use ::machines::mtd::collections::HashSet;

fn total<I: IntoIterator<Item = u32>>(xs: I) -> u32
where
    I::Contract: Clauses<
        Idempotence = RepeatsMatter,
        Finiteness: Ending<Endless = No>,
        ExitPolicy: Exits<Whole = Yes>,
        Consistency: NotKeyed,
    >,
{
    xs.into_iter().map(|x| x + 1).sum()
}
# assert_eq!(total(vec![1, 2, 3]), 9);
# assert_eq!(total(HashSet::from([1, 2, 3])), 9);
```

### A returned `impl Iterator` claims nothing

**You see.** A function returns `impl Iterator<Item = u32>`, and its caller calls `sum`:

```text
error[E0277]: items of this stream may arrive more than once, and this consumer sees each arrival
```

The error names `<<_ as Faucet>::Contract as Clauses>::Idempotence`. It does not suggest
naming the contract.

**Why.** An opaque type hides its contract, so the caller sees a stream that may repeat
items. A count or a total changes when an item repeats.

**Instead.** Name the contract in the return type:

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::execution::Plain;

fn evens(n: u32) -> impl Iterator<Item = u32, Contract = Plain> {
    (0..n).filter(|x| x % 2 == 0)
}
# assert_eq!(evens(5).sum::<u32>(), 6);
```

### A generic `Satisfies` bound does not give a keyed need

**You see.** A generic function has the bound `C: Satisfies<InOrder>`. It passes `C` on to
code that needs a keyed order, such as `Per<ConsistentOrder, ConsistentOrder>`:

```text
error[E0277]: the trait bound `C: Satisfies<Execution<Idempotent, Per<ConsistentOrder, _>, _, _>>` is not satisfied
```

**Why.** A stream in order meets every keyed order need. But the compiler knows `C` only
through its bound, and it does not derive one `Satisfies` from another. Algebraically,
`Satisfies` is the refinement order, and the solver does not apply its transitivity to a
type parameter (argued).

**Instead.** State the needed bound directly:

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::execution::*;

type KeyedInOrder = Needs<Idempotent, Per<ConsistentOrder, ConsistentOrder>, AnyEnding, AnyExit>;
fn needs<C: Satisfies<N>, N>() {}
fn generic<C: Satisfies<InOrder> + Satisfies<KeyedInOrder>>() {
    needs::<C, KeyedInOrder>()
}
generic::<Plain>();
```

### `take` or `take_while`, then `any`, on a stream in no order

**You see.** `set.into_iter().take(2).any(|x| x == 1)` compiles on a `HashSet`, or on the
output of `each_key`. Its answer can differ from run to run.

**Why.** Which items are in the part depends on the arrival order. The exit clause allows the
read: the stream is `SoFar`, and the answer is right for the part that was read. But the part
is not the same on every run.

**Instead.** Give the stream an order first (`.sorted()`), or read the whole stream.

### Block replay has no named contract

**You see.** A source that may deliver a block again after a crash (`[2, 87, 2, 87]`) matches
no contract name.

**Why.** `Stutters` treats an item repeated at once as one item. It does not treat a repeated
block as one block. Algebraically, `Square.not-a-band` shows that `[1, 2, 1, 2]` and `[1, 2]`
differ under `Stutters`.

**Instead.** Where the answer depends on neither order nor repeats, declare the set contract
(`Idempotent`, `AnyOrder`). Under it, a block and the same block twice are equal
(`Square.set-is-a-band`). Otherwise, remove repeats by a sequence number before the fold.

### There is no random source

**You see.** No source in the crate gives random numbers. A generator that keeps its seed
between calls is a loop with state, or a claim through `unfold`.

**Why.** A generator's next value depends on its last call, so the generator is a state. The
crate's sources keep no such state, except through a claim (`unfold`).

**Instead.** Compute each value from its index with a pure hash. The range keeps the list
contract, and you make no claim:

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
let noise: Vec<u64> = (0..4u64).map(|i| (i ^ 0x9e37_79b9).wrapping_mul(0xff51_afd7_ed55_8ccd)).collect();
# assert_eq!(noise.len(), 4);
```

## mtd

### A slice's own methods give std's iterators

**You see.** `s.iter().max()` or `s.windows(2).count()` on a `&[T]` fails:

```text
error[E0599]: the method `count` exists for struct `Windows<'_, u32>`, but its trait bounds were not satisfied
```

The help line suggests `use std::iter::Iterator`. Do not follow it. That import brings back
every method that the crate removes.

**Why.** The slice is std's type, and its methods return std's iterators. Those iterators
carry no contract.

**Instead.** Use one of these:

* `s.into_iter()` on a `&[T]`: it reads, and claims nothing;
* `machines::mtd::iter::from_std(s.iter())`;
* a `Seq`, from `vec.as_seq()`;
* the crate's `Vec` and its own methods: `vec.windows(2)`.

### A std `Vec` has no contract

**You see.** A fold rejects a std `Vec`:

```text
error[E0277]: `std::vec::Vec<u32>` has no contract
```

Read through `iter::from_std`, it reads for `max`, but `count` and `sum` fail on it:

```text
error[E0277]: items of this stream may arrive more than once, and this consumer sees each arrival
```

**Why.** A std `Vec` records nothing of what filled it. A `Vec` filled from a `HashSet` looks
ordered, and is not. So a std `Vec` does not implement the crate's `Iterator`.
`iter::from_std` gives its iterator the contract of std's iterators: it ends, and it claims
nothing else.

**Instead.** Use the crate's `Vec` (`vec![..]` under the prelude), or `Vec::from(array)`.
For a question that order and repeats cannot change, read the std `Vec` through `from_std`:
`max().fold_wrapped(from_std(std_vec.iter()).copied())`.

### A function generic over `BufRead` needs `OsReader`

**You see.** A function bounded by `R: BufRead` fails when it folds `r.lines()`:

```text
error[E0277]: `R` is not a reader of the operating system: its bytes may be a container's, in whatever order the container was filled
```

A `Cursor` or a `&[u8]` gives the same error.

**Why.** The crate gives `lines()` a contract only for a reader of the operating system: a
file, stdin, a socket or a pipe. A `Cursor` or a `&[u8]` reads a container's bytes, and the
crate cannot see in which order that container was filled.

**Instead.** Bound the reader with `OsReader` as well:

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::fold::count;
use ::machines::mtd::io::{BufRead, OsReader};

fn lines_in<R: BufRead + OsReader>(r: R) -> usize {
    count().fold(r.lines())
}
# let _ = lines_in::<::machines::mtd::io::StdinLock<'static>>;
```

In a test, write a temporary file and open it. Or let the function take the text as a
`&str`, and test it with a literal.

### rustc's suggested imports fail under `#![no_implicit_prelude]`

**You see.** rustc suggests an import such as `use machines::Machine;` (for `fold_wrapped`) or
`use std::convert::Infallible;`. In a module under `#![no_implicit_prelude]`, the import
fails:

```text
error[E0433]: cannot find module or crate `machines` in this scope
```

**Why.** The attribute removes the names of the crates from scope. A path that starts with a
bare crate name then does not resolve.

**Instead.** Start the path with `::`: `use ::machines::mtd::convert::Infallible;`. Or use the
name from the prelude: `use ::machines::mtd::prelude::*;` already holds `Machine`.

### An empty `Vec` needs a type

**You see.** `let v = Vec::new();` or `let v = vec![];` fails:

```text
error[E0282]: type annotations needed for `machines::collections::Vec<u32, _>`
```

**Why.** The second parameter is the contract of what fills the `Vec`. Nothing in an empty
literal shows it.

**Instead.** Write the type: `let v: Vec<u32> = Vec::new();`. The default contract is `Plain`.

### An integer range does not take a generic function's item type

**You see.** `takes(0..3)` fails where `takes` requires `Item = usize`. The same call
compiles under std:

```text
error[E0271]: type mismatch resolving `<Range<i32> as Faucet>::Item == usize`
```

**Why.** Inference does not reach through the crate's `Faucet` trait to the literal's type,
so the literal falls back to `i32`.

**Instead.** Give the literal its type: `takes(0..3usize)`.

### `rev` after an adapter

**You see.** `xs.map(f).rev()` fails:

```text
error[E0277]: `Through<…>` cannot be read from its far end
```

**Why.** A stream after an adapter is read from its front only. The crate's notes in the
error say this. (`step_by` and `cycle` work after `map`.)

**Instead.** Collect, then call `rev`: `xs.map(f).collect::<Vec<_>>().into_iter().rev()`.

### Converted code is slower

**You see.** Converted crates took 1.0x to 3x the time of the original loops.

**Why.** Each item passes through the fold's driver, and that costs time on small items such
as bytes.

**Instead.** Fold by value, and take runs (`chunks`, `split_inclusive`), not items. The
"Cost" section of [`docs/mtd.md`](https://github.com/Lambda-Logan/machines/blob/main/docs/mtd.md) and "Making converted code faster" in
[`docs/rewriting.md`](https://github.com/Lambda-Logan/machines/blob/main/docs/rewriting.md) give the figures and the fixes.

## Collections

### A `Vec` filled by hand has no length

**You see.** `v.len()` on a `Vec<T, ByHand>` fails with the general error, not the one for
`Counts`:

```text
error[E0277]: items of this stream may arrive more than once, and this consumer sees each arrival
```

`sorted()` keeps `Idempotent`, so a sorted `Vec` by hand has no length either.

**Why.** `push`, `retain` and `sort` give a `Vec<T, ByHand>`, which claims nothing. A count
changes when an item repeats, so it cannot read a stream that may repeat items.

Algebraically, a count's step `n ↦ n + 1` is not idempotent. By `Square.Laws.exact`, a state reads an
`Idempotent` stream exactly when its step is idempotent. Under a contract that claims
nothing (`Idempotent`, `AnyOrder`), `xs ++ xs` equals `xs` (`Square.set-is-a-band`). Under
`Idempotent` in order, `[x, x]` equals `[x]` (`Square.letters-idempotent`). Either way the
two lengths differ.

**Instead.** Fill a `Vec<T>` with `eat`. A `Vec<T>` filled this way keeps the list
contract, and so its length:

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
let mut kept: Vec<&str> = Vec::new();
kept.eat("a");
kept.eat("b");
assert_eq!(kept.len(), 2);
```

`examples/filter_a_log.rs` fills a `Vec` this way in `AtLeast`.

### The crate's `Vec` does not dereference to a slice

**You see.** A slice method that the `Vec` does not define, such as `first` on a `Vec` from a
`HashSet`, is not found.

**Why.** A `Deref` to `[T]` gives every slice method under every contract, without the
checks. A `Vec` from a `HashSet` then has a `first` item, which depends on the hash order.
Algebraically, `first` is not a function on the bag, because two orders of one bag have
different first items (argued).

**Instead.** Use the `Vec`'s own methods, or `as_seq()`. `as_slice()` gives std's slice, and
requires a `Vec` that keeps its positions. That slice's own iterators carry no contract.

### `Debug` output names the wrapper

**You see.** `println!("{m:?}")` prints `BTreeMap({1: 'a'})`, not `{1: 'a'}`. The same is true
of `BTreeSet`, `HashMap` and `HashSet`. A `Vec` prints as std's does.

**Why.** These four types derive `Debug`. They do not forward it to std's type.

**Instead.** Where the text matters, format the std value: `m.clone().into_std()`.

### Text made by `Debug` or `format!` has the text contract again

**You see.** A program that searches the printed text of a set compiles:

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::collections::HashSet;
let set: HashSet<u32> = (0..20u32).collect();
let text = format!("{set:?}");
let first = text.chars().find(|c| c.is_ascii_digit());
# assert!(first.is_some());
```

**Why.** `Debug` on a hashed map or set prints the items in storage order. A `Vec` with a
weak contract prints them in the order they were written. The `String` that `format!` gives
is text, and text has the list contract. So `first` depends on the storage order, and the
compiler accepts it. `HAZARDS.md` lists this as boundary 14.

**Instead.** Use text made by `Debug` or `format!` for people only, and read no meaning back
from it. Search or compare the values themselves. For a stable printed order, collect into
a `BTreeSet` first.

### A map key without `StableOrd`

**You see.** The error depends on how you write the map. With a turbofish
(`BTreeMap::<Id, u32>::new()`, or `FoldFrom(BTreeMap::<Id, Sum<u32>>::new())`):

```text
error[E0599]: the associated function or constant `new` exists for struct `machines::collections::BTreeMap<Id, u32>`, but its trait bounds were not satisfied
```

The note says `Id: StableOrd`. With the type on the binding, with `BTreeMap::from`, or with
`insert`:

```text
error[E0277]: `Id` has no order that is the same in every session
```

**Why.** The order of a `BTreeMap`'s entries is part of its answer. An order that changes
between runs gives a different answer each run.

**Instead.** Implement `StableOrd` for the key, where its order comes from its content. That
impl is unchecked boundary 6 in [`HAZARDS.md`](https://github.com/Lambda-Logan/machines/blob/main/HAZARDS.md). Otherwise, use a `HashMap`,
whose entries claim no order.

## Folds and machines

### `Mealy` drops its final state

**You see.** A `Mealy` machine gives its outputs, and its final state is lost. Its answer is
`()`.

**Why.** `Mealy::end` returns nothing.

**Instead.** Write a `MutatedBy` state, whose final value is the state. Or write a `Machine`
by hand, with an `end` that returns what you need.

### `try_fold` stops only on `Err`

**You see.** A search that stops on success has no `try_fold` form.

**Why.** `try_fold` stops on the first error, and treats every `Ok` as a reason to go on.

**Instead.** Use a machine that stops (`Break`). The pattern is "Stop on success: a machine"
in [`docs/rewriting.md`](https://github.com/Lambda-Logan/machines/blob/main/docs/rewriting.md).

### No state in the crate keeps some items and drops the others

**You see.** Collecting only the items that pass a test, inside a fold of several states,
needs a state of your own.

**Why.** The crate's collections take every item.

**Instead.** Where only that collection is needed, `filter` before the fold. Otherwise, write
a `MutatedBy` state. `AtLeast` in `examples/filter_a_log.rs` is one.

### No counting summary works as a map value

**You see.** `FoldFrom(BTreeMap::<K, Count>::new()).fold(pairs)` fails with E0599: the method
`fold` exists, but its trait bounds were not satisfied.

**Why.** `fold::Count` is a machine, not a summary. Its state is a `Sum<usize>`, and its
answer is a `usize`.

**Instead.** Map each item to `1`, and sum per key:

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::collections::BTreeMap;
use ::machines::mtd::fold::{FoldFrom, Sum};

let words = vec!["a", "b", "a"];
let counts = FoldFrom(BTreeMap::<&str, Sum<u32>>::new()).fold(words.into_iter().map(|w| (w, 1)));
assert_eq!(counts[&"a"], Sum(2));
```

`Tally` in `examples/filter_a_log.rs` is a counting state of your own.

### `EachKey` answers with std's `HashMap`

**You see.** The answer of `machines::EachKey` is `std::collections::HashMap<K, F>`. Clippy
rejects that type when you name it.

**Why.** `EachKey` builds its answer as std's map.

**Instead.** Convert it at once, at a crossing marked with
`#[allow(clippy::disallowed_types, reason = "..")]`:
`machines::mtd::collections::HashMap::from(answer)`. For summaries per key, `FoldFrom` gives
the crate's map directly.

### A loop that only asserts has no fold

**You see.** A loop whose body is `assert!(law(c))` has no direct form. A fold needs a state.

**Why.** An assertion gives no value to collect.

**Instead.** Search for a counterexample:

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
# let cases = vec![(1u32, 2u32), (3, 4), (5, 0)];
# fn law(c: &(u32, u32)) -> bool { c.0 + c.1 == c.1 + c.0 }
assert_eq!(cases.into_iter().find(|c| !law(c)), None);
```

Or write a state with `Contract = Any` that asserts on each item.
`tests/experimental_checkout.rs` defines one, `Checks`.

## cata and the derive

### The derive names `::machines`

**You see.** A crate that renames the dependency (`m = { package = "machines" }`) fails:

```text
error[E0433]: cannot find `machines` in the list of imported crates
```

**Why.** The derive writes every path from `::machines`.

**Instead.** Add one line at the crate root:

```text
extern crate m as machines;
```

### The positivity warning needs a mark or an outer `allow`

**You see.** A payload type that names `dyn` and the type itself gives:

```text
warning: use of deprecated function `__machines_positivity_suspect`: machines: this payload names `dyn ... Self ...`
```

`#[allow(deprecated)]` on the field or on the enum does not silence it.

**Why.** The derive emits the warning as a call to a deprecated function, outside the enum.
A proc macro on stable Rust has no other way to warn.

**Instead.** If the field is data, mark it `#[recursive(payload)]`: the derive then does not
check it. Otherwise, put `#[allow(deprecated)]` on an enclosing item, such as a `mod` or a
`fn`, or at the crate root. `examples/walls.rs` puts it on `fn main`.

### A borrowed `fold` over a tree with `Thunk` children

**You see.** `t.fold(&(), &alg)` on a tree whose children are `Thunk`s fails:

```text
error[E0599]: the method `fold` exists for enum `Expr`, but its trait bounds were not satisfied
```

The candidates it lists are `Machine` and the two `Iterator` traits. It does not mention
`into_fold`.

**Why.** The fold forces a `Thunk` by value, and a reference gives no value to force. So the
derive gives no borrowed `fold` for such a tree.

**Instead.** Write an `IntoFoldAlg`, and fold the tree by value:

```rust
# #![no_implicit_prelude]
# #[cfg(feature = "derive")]
# fn main() {
# use ::machines::mtd::prelude::*;
use ::machines::mtd::cata::{IntoFoldAlg, Thunk};

#[derive(::machines::Recursive)]
enum Expr { Lit(i64), Add(Thunk<Expr>, Thunk<Expr>) }

struct Total;
impl IntoFoldAlg<Expr, ()> for Total {
    type Out = i64;
    fn reduce(&self, _: &(), layer: ExprLayerOwned<i64>) -> i64 {
        match layer { ExprLayerOwned::Lit(n) => n, ExprLayerOwned::Add(a, b) => a + b }
    }
}

let t = Expr::Add(Thunk::new(|| Expr::Lit(1)), Thunk::new(|| Expr::Lit(2)));
assert_eq!(t.into_fold(&(), &Total), 3);
# }
# #[cfg(not(feature = "derive"))]
# fn main() {}
```

`pair_owned` in `examples/walls.rs` is another way.

### The derive knows its wrappers by their last name

**You see.** A child behind an alias (`type Lazy<T> = Thunk<T>`) fails, though the note lists
`Thunk`:

```text
error[E0277]: `Thunk<Expr>` does not hold recursive children of `Expr`
```

**Why.** The derive sees tokens, not types. It knows `Box`, `Vec`, `Option` and `Thunk` by
the last segment of the path. It does not follow an alias. A type of your own with one of
those names is read as the crate's.

**Instead.** Write the wrapper's own name, or its full path:
`::machines::mtd::cata::Thunk<Expr>`. Do not name a type of your own `Box`, `Vec`, `Option`
or `Thunk` in a derived tree.

## Experimental

<!-- Update this section when the experimental module changes. -->

This section describes `machines::nonblocking::experimental` and the `plan!` macro as the
code is at the time of writing. Each item gives the API as it is now.

The module is at an mtd path: `use ::machines::mtd::nonblocking::experimental::*;`. Its
API takes the crate's collections. `each!`, `first!` and the form `spawn!(xs, f)`, which
starts one request for each item of `xs`, build under `#![no_implicit_prelude]`.

### Three signatures still use std's types

**You see.** These parts of the public API name std's types:

* `Asks::new` takes std `Vec`s.
* `Racer::slots` writes to a std `Vec`.
* `map_async` returns an iterator of std's `Iterator` trait, not of the crate's.

**Why.** The module keeps std's collections inside, and these three signatures still show
them.

**Instead.** Give the answers of `map_async` a contract with `declare`, as
`examples/experimental_fetch.rs` does. Mark each site that names a std type with
`#[allow(clippy::disallowed_types, reason = "..")]`.

### A lint in a plan's body may be reported twice

**You see.** Clippy's disallowed lints reach the code in a `plan!` body, and one lint there
can be reported more than once. rustc's `unused_mut`, `unused_variables`, `unused_braces`,
`unreachable_code` and `unused_assignments` do not reach it.

**Why.** `plan!` writes your body into more than one generated item: a copy that the compiler
checks, the direct form, and the state machine. Each copy is linted. The module that `plan!`
generates allows those five rustc lints for all of its code.

**Instead.** Fix the lint once, in the body. Keep a plan's body to its asks and waits, and put
the rest in functions outside `plan!`.

### A world with state needs `RefCell`

**You see.** A mock world that records its requests needs a `Cell` or a `RefCell`. Clippy
rejects both, through `clippy.toml`.

**Why.** The trait that `protocol!` generates takes `&self`, and it stays so. Every request in
flight reads the world through a shared reference. So a world with state keeps that state
inside a `Cell` or a `RefCell`: interior state.

**Instead.** Mark the field and its constructor with
`#[allow(clippy::disallowed_types, reason = "..")]`. The reason states that the field is the
world's state. `Mock` in `examples/experimental_checkout.rs` does this.
