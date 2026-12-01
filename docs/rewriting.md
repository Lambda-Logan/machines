# Converting a project to `machines::mtd`

The `mtd` module gives this library's types at std's own module paths. This guide converts
an existing crate to them, one module at a time.

Read "Is this guide for you" before you convert anything. Every example here compiles, and
each example marked `compile_fail` shows the error the compiler gives. The last section,
"Why it works: the algebra", names and cites every structure this guide relies on.

Every example here omits two lines, which rustdoc hides: `#![no_implicit_prelude]` and
`use ::machines::mtd::prelude::*;`. Write both at the top of every module you convert.

## Is this guide for you

The `mtd` module replaces each loop with three decisions.

1. Name what the input means. That is its contract.
2. Name the answer. That is a state: a value that takes items one at a time.
3. Fold. The compiler checks decision 1 against decision 2.

Convert a crate when these three hold.

* The crate's work is folds and collections over data it holds.
* The crate's tests pass now, so you can compare every answer after each step.
* The crate's callers accept this library's types, or you accept a crossing at each public
  boundary.

### Do not convert this

Nothing here has a checked contract in version 0.4.0. Keep each one in std, and convert the
rest of the crate.

* **Async or parallel code.** A contract describes one stream read by one reader.
  `nonblocking::experimental` holds the effects work, and the library's version guarantee
  does not cover it.
* **Interior mutability by design.** Clippy rejects `Cell`, `RefCell`, `Mutex`, the atomics
  and `thread_local!`, because a shared cell carries a step's state outside the state.
* **A public API that must expose std types.** A std `Vec` has no contract, so every fold
  rejects it. Keep std's type at that boundary, and cross with `into_std()`.
* **Block replay.** At-least-once redelivery after a crash repeats a block,
  `[2, 87, 2, 87]`. No contract names that yet, and `Stutters` does not equate it with
  `[2, 87]`.

Cross to std at each of those, and record the reason at the crossing.

## Install

This guide is for version 0.4.0. That version is a pre-release, so a minor release may
break your code.

Two lines convert a module, and every example in this guide starts with them:
`#![no_implicit_prelude]` and `use ::machines::mtd::prelude::*;`. The attribute takes std's
prelude out of the module. The import puts this library's `Iterator`, `IntoIterator`,
`FromIterator`, `Vec` and `vec!` in its place, beside std's other prelude names.

A silent lint run may mean clippy never read `clippy.toml`. Before step 6, add
`let _ = std::iter::once(1).count();` and a `for` loop to one file. Run both tools: both
must fail on that file, and then delete the two added lines.

1. Add the dependency to your `Cargo.toml`:

   ```toml
   [dependencies]
   machines = "0.4"
   ```

   For `#[derive(Recursive)]`, `#[derive(Wysiwyg)]`, `#[derive(Finite)]` and
   `#[recursive_family]`, turn on the `derive` feature. The macros are then at
   the crate root, as `machines::Recursive` and the others:

   ```toml
   machines = { version = "0.4", features = ["derive"] }
   ```

   In a converted module, write the path from the root: `#[derive(::machines::Recursive)]`.
   There, a bare `machines::` path does not name the crate.

2. Copy `clippy.toml` from the repository root to your crate root. Instead of copying it,
   point `CLIPPY_CONF_DIR` at the repository from `.cargo/config.toml`:

   ```toml
   [env]
   CLIPPY_CONF_DIR = { value = "path/to/machines", relative = true }
   ```

3. Write `#![no_implicit_prelude]` as the first line of each module you convert.
4. Write `use ::machines::mtd::prelude::*;` under it.
5. Change each `use std::x;` in that module to `use ::machines::mtd::x;`.
6. Run both lints over the crate:

   ```text
   cargo clippy --all-targets -- -D clippy::disallowed_methods -D clippy::disallowed_types -D clippy::disallowed_macros
   cargo run --manifest-path path/to/machines/Cargo.toml --features lint --bin machines-lint -- path/to/crate
   ```

Clippy rejects std's iterator methods, std's collections and interior mutability.
`machines-lint` finds every `for`, `while`, `while let` and `loop`, in code, in macros and
in the Rust examples of doc comments and Markdown files.

## Convert your first module

`#![no_implicit_prelude]` is a module attribute, so one module converts while the rest of
the crate stays on std. Choose a module with few calls across its boundary. Each such call
is a crossing between std and the crate.

1. Pick a module whose tests pass, and whose functions take and give owned values.
2. Write `#![no_implicit_prelude]` as its first line, and
   `use ::machines::mtd::prelude::*;` under it.
3. Change each `use std::x;` in it to `use ::machines::mtd::x;`. The paths are std's own.
4. Change each `use core::x;` and each `use alloc::x;` the same way.
5. Write `use ::machines::mtd::prelude::*;` inside each `#[cfg(test)] mod tests` in it.
6. Build the module, and fix each error with "When the compiler rejects your code".
7. Replace each loop with its construct from "Replacements for common std code".
8. Run the module's tests, and compare every answer with the answer before the conversion.
9. Run both lints over the crate.
10. Convert the next module.

### A converted module beside an unconverted one

A converted module calls unconverted ones all through a conversion. Three rules keep that
state compiling.

* **Pass a std stream to a fold whole; do not chain on it.** A module that keeps std's
  prelude holds both `Iterator` traits in scope, so a method call on a std source is
  ambiguous (E0034). A fold takes the std source itself: `count().fold_wrapped(words)`.
* **A test module requires its own import.** The attribute reaches a nested module, and the
  parent's `use` does not. Step 5 writes the import there.
* **Cross at the boundary, with a reason.** A caller that requires std's collection gets it
  from `into_std()`, at a site marked
  `#[allow(clippy::disallowed_types, reason = "..")]`.

A std `Vec` has no contract, so a converted module cannot fold what an unconverted one gives
back. Read its iterator with `iter::from_std`, which gives the contract of that iterator's
type. For a slice's iterator, that contract is an end and nothing else: it reads for `max`,
not for `count`. Claim more only with `declare(items, lawful_reasoning)`, and test every
claim.

## One conversion, before and after

Do not convert a loop statement by statement. Name the algebra the loop computes.

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::fold::{Max, Sum};

// std: let mut t = 0; let mut m = 0; for c in &costs { t += c; m = m.max(*c); }
let costs = vec![3u32, 9, 4];
let (total, most) = costs.into_iter().fold((Sum(0), Max(0)));
assert_eq!((total, most), (Sum(16), Max(9)));
```

The state carries the laws. `Sum` ignores order. `Max` ignores order and repeats. So
`(Sum, Max)` requires each item once, in any order. A `vec!` gives more than that, so it
compiles. The compiler rejects a stream that may repeat items, because `Sum` counts a repeat
twice.

When stuck, ask one question: what is the answer, as a value that takes items one at a
time? Write that type. Then fold.

## Replacements for common std code

| you wrote | write |
|---|---|
| `for x in xs { t += x }` | `xs.sum()` or `xs.fold(Sum(0))` |
| `for x in xs { v.push(f(x)) }` | `xs.map(f).collect()` |
| `for x in xs { if p(&x) { return Some(x) } } None` | `xs.find(p)` |
| `for (i, x) in xs.iter().enumerate()` | `xs.enumerate()` |
| `for i in 0..n` | `(0..n).map(..)`: a finite range carries the list contract |
| nested `for`s | `flat_map` |
| `*counts.entry(k).or_default() += 1` | `FoldFrom(HashMap::<K, Sum<u32>>::new()).fold(keys.map(\|k\| (k, 1)))` |
| two answers from one pass | `xs.fold((a, b))`, or `Pair(m1, m2)` for machines |
| state carried item to item, output per item | `xs.through(Mealy(start, \|s, x\| ..))` |
| a running total | `xs.through(Running(sum()))` |
| `?` inside the loop | `let mut ok = xs.until_err();`, then `(&mut ok).fold(state)`, then `ok.end()?`. The fold reads the `Ok`s up to the first `Err`, and `end` gives that `Err`. `collect::<Result<Vec<_>, _>>()` also works. `xs.try_fold(state)` is for a state whose own step rejects an item. With no order, only `any` and `all` read the `Ok`s, and nothing reads the `Err` back. |
| remove repeats, and keep the order of first arrival | `xs.through(Mealy(HashSet::new(), \|seen: &mut HashSet<T>, x: T\| seen.insert(x.clone()).then_some(x))).only_some()`. Write both closure types. A `Mealy` state must be `Wysiwyg`, so `T` must be `Wysiwyg` too |
| the top `n` by count | count with `FoldFrom`, as above, then `counts.into_iter().rekey(\|(w, Sum(c))\| (Reverse(c), w)).sorted().take(n)`. `Reverse` is `std::cmp::Reverse` |
| `while` with no input stream | `unfold(seed, step, lawful_reasoning)`: a claim, in "Patterns from real conversions" |
| `while let Some(x) = it.next()` | not available: `next` is sealed. Fold, `first`, or `nth(0)` |
| recursion over a tree | `#[derive(Recursive)]` and a `FoldAlg` (`machines::mtd::cata`); many children in the module's `Vec`, whose answers come in order |
| writing into a slice by index | `machines::slots::Slots`, or `data::map_in_place` |
| `v.sort(); v` | `xs.sorted()` |

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::collections::HashMap;
use ::machines::mtd::fold::{FoldFrom, Sum};
use ::machines::mtd::machines::{Machine, Mealy};

let words = "a b a c a";
let counts = FoldFrom(HashMap::<&str, Sum<u32>>::new()).fold(words.split(' ').map(|w| (w, 1)));
assert_eq!(counts[&"a"], Sum(3));

let deltas = vec![5i64, -2, 3];
let balances: Vec<i64> = deltas.into_iter().through(Mealy(0i64, |b: &mut i64, d: i64| { *b += d; *b })).collect();
assert_eq!(balances, vec![5, 3, 6]);

let parsed: Result<Vec<u32>, _> = "1 2 x".split(' ').map(|s| s.parse::<u32>()).collect();
assert!(parsed.is_err());

let mut oks = "1 2 x".split(' ').map(|s| s.parse::<u32>()).until_err();
let total: u32 = (&mut oks).sum();
assert_eq!(total, 3);
assert!(oks.end().is_err());

fn total_of(text: &str) -> Result<Sum<u32>, ::machines::mtd::num::ParseIntError> {
    let mut ok = text.split(' ').map(|s| s.parse::<u32>()).until_err();
    let sum = (&mut ok).fold(Sum(0));
    ok.end()?;
    Ok(sum)
}
assert_eq!(total_of("1 2 3"), Ok(Sum(6)));
assert!(total_of("1 x 3").is_err());

use ::machines::mtd::collections::HashSet;
let ids = vec![3u32, 1, 3, 2, 1];
let firsts: Vec<u32> = ids
    .into_iter()
    .through(Mealy(HashSet::new(), |seen: &mut HashSet<u32>, x: u32| seen.insert(x).then_some(x)))
    .only_some()
    .collect();
assert_eq!(firsts, [3, 1, 2]);

use ::machines::mtd::cmp::Reverse;
let text = "a b a c a b";
let counts = FoldFrom(HashMap::<&str, Sum<u32>>::new()).fold(text.split(' ').map(|w| (w, 1)));
let top: Vec<(Reverse<u32>, &str)> =
    counts.into_iter().rekey(|(w, Sum(c))| (Reverse(c), w)).sorted().take(2).collect();
assert_eq!(top, [(Reverse(3), "a"), (Reverse(2), "b")]);
```

## When the compiler rejects your code

Each refusal names the clause that failed and lists the ways to fix it. Read the `note`
lines first.

An import from rustc's `help` text undoes the conversion, because a std trait reads a
stream with no contract. Do not add `use std::iter::IntoIterator`, or any other std import
a `help` line names. Run both lints after each fix, and keep both silent.

<!-- ste-exception(9): the error column quotes rustc's own text, which prints "eats" and "needs"; a paraphrase is not the string a reader greps for. -->

| error | meaning | fix |
|---|---|---|
| E0599 ``no method named `into_iter` found`` on an array or a std `Vec` | this library's `IntoIterator` is out of scope, or the value is a std `Vec`, which has no impl of it | import the prelude: `use ::machines::mtd::prelude::*;`. For a std `Vec`, take this library's `Vec` (`vec![..]`, `Vec::from(&array)`), or read its iterator with `iter::from_std`. Do not add the `use std::iter::IntoIterator` that rustc's `help` names |
| E0034 `multiple applicable items in scope` on a method of a std source | the module keeps std's prelude, so both `Iterator` traits are in scope | pass the source to a fold or a machine whole (`count().fold_wrapped(words)`), and do not chain on it; in a converted module, write `#![no_implicit_prelude]` |
| E0277 naming one clause of a generic stream (`needs CanExitEarly; the stream gives <I::Contract as Clauses>::ExitPolicy`) | a `Satisfies` bound on the input does not carry through an adapter, so that clause stays unknown | pin that clause by equality: `I::Contract: Clauses<ExitPolicy = CanExitEarly>`; leave every clause the pipeline does not read free |
| `this stream has no order that is the same on every run, and this consumer needs one` | you asked an order question of an unordered stream | ask an order-free question (`max`, `Sum`), collect into a set, or `sorted()` first |
| `` `X` is not a state that eats `Y` `` | `fold` takes a state, not `(init, closure)` | `xs.fold(Sum(0))`; for your own answer, implement `InfalliblyMutatedBy<Y>` |
| `this method takes 1 argument but 0 arguments were supplied` on `next()` | `next` is sealed | `first()`, `nth(0)`, or a fold |
| `` `Vec<T>` is not an iterator `` on a `for` loop | the `mtd` module's containers have no `for` | a fold, a `map`, or a `collect` |
| `no order` on a slice (`&[T]`) | a bare slice claims nothing | take a `Seq` (`vec.as_seq()`, `Seq::from(&array)`), or `Seq::declare` with its reasoning |
| E0271 on `Contract`, or E0277 naming `<_ as Faucet>::Contract` | a returned `impl Iterator` hides its contract, or a generic bound is too weak | name the contract: `Contract = Plain` |
| E0282 or E0283 `type annotations needed` on an empty `vec![]` (`the type must implement Clauses`) | an empty `vec![]` with no type | write the type: `let v: Vec<u8> = vec![];` |
| `` `X` cannot be read from its far end `` on `rev` | an adapter reads its input from the front, so its output has no far end until it is stored | `let v: Vec<_> = xs.collect();`, then `v.into_iter().rev()`; with no order, `xs.sorted().rev()` |
| `this stream is a part of a stream with no order (SoFar), and this consumer needs the whole` | `until_err`, `take_while` or `take` on a `HashSet` or another stream with no order: which items come before the stop depends on the arrival | read it with `any` or `all`, or `.sorted()` first, or keep every error (`errors_into`) |
| `only the whole of this stream is an answer, and this consumer reads part of it` | a fold's yields (provisional totals) read in part (`take`, `first`, `any`) | read the fold whole (`fold_wrapped`), or after every item: `.through(scan::Running(fold))` |
| `this stream may give items for ever, and this consumer reads to the end` | a fold or `collect` over `forever`, `0..`, or what `filter` or `cycle` leaves of one | `take(n)` first, or a reader that stops (`first`, `find`, `any`); if a source does end, say so (`unfold_ending`) |
| `this stream may end, and this consumer needs one that never ends` | a server fed a stream that ends | feed it `forever`, a `RangeFrom` or a listener's connections |
| `no stream meets this consumer's order clause (Refused)` | `EachSide` or `each_key` gave up the order, and an order reader (`last`, `first`, `find`) follows | read in no order (`max`, `any`, a total, a set), or `.sorted()` first |
| `no stream meets this consumer's finiteness clause (Refused)` | something that may stop feeds a server | give the server the stream itself, and stop inside it |
| `` `X: Clone` is not satisfied `` on `cycle` | `cycle` reads the stream again, and this one cannot be read again | collect it into a `Vec`, and cycle that |
| E0596 ``cannot borrow `seen` as mutable, as it is a captured variable in a `Fn` closure`` (E0594 for an assignment) | closures are `Fn`. The crate calls a closure through a shared reference, so it cannot mutate a capture. A `Cell` can, and the crate requires that it does not | move the state into a machine: `xs.through(Mealy(state, \|s, x\| ..))`. Where the step gives an `Option`, `only_some()` then keeps the `Some`s |

```rust,compile_fail
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::collections::HashSet;
let ids = HashSet::from([1u32, 2, 3]);
let _ = ids.into_iter().last(); // no order: there is no last member of a set
```

## Keeping a loop you cannot remove

One loop may have to stay: a crate's one driver, or a call into a C API that gives one item
at a time.

An unmarked loop is a loop that nothing checks, and `machines-lint` fails on it. Write
`// allow(loop): <reason>` on the loop's line, or on the line above it. Run `machines-lint`
again: it must report no unmarked loop.

A marker with no reason is not a marker. The reason records a claim the compiler cannot
check, so a hand-written loop is an unchecked boundary. Test its answer. `HAZARDS.md` lists
what to test at every claim.

## The contracts you write

A contract declares which streams count as the same input. Take `[2, 2, 87]`:

| contract | equal to `[2, 2, 87]` | not equal | think of |
|---|---|---|---|
| list contract: `RepeatsMatter`, `ConsistentOrder` | only `[2, 2, 87]` | everything else | lines of a file; a text; an array |
| `Stutters`: `Idempotent`, `ConsistentOrder` | `[2, 87]`, `[2, 87, 87, 87]` | `[87, 2]` | a retried step (the same event delivered again at once) |
| bag: `RepeatsMatter`, `AnyOrder` | `[87, 2, 2]`, `[2, 87, 2]` | `[2, 87]`, `[87, 2]` | costs to total; ages in a room |
| set: `Idempotent`, `AnyOrder` | `[87, 2]`, `[2, 87, 2, 2, 2]` | `[2]` | user IDs that opted out |

Block replay is at-least-once redelivery after a crash. It repeats a block:
`[2, 87, 2, 87]`. `Stutters` does not equate that with `[2, 87]`, so block replay is not
this contract. No named contract covers it yet.

* **Idempotence** is not "are there duplicates". It is "does a duplicate mean anything".
  `Idempotent`: a step may be retried, so an item may arrive again right after itself.
  `RepeatsMatter`: every arrival counts; each `2` is a different 2.
* **Consistency**: does order carry meaning. `ConsistentOrder`: the same order every run
  (not necessarily sorted). `AnyOrder`: order is an artefact.
* **Finiteness**: the set of what it may do: end, stall (a call that never returns), go on
  for ever. `AlwaysEnds`, `NeverEnds`, `EndsOrStalls` (a source the crate cannot see), and
  `AnyEnding` (all three; as a need, asks nothing).
* **Exit policy**: is a prefix an answer? `CanExitEarly`: `[2, 2]` is a valid partial
  answer, and nothing downstream is poisoned. `MustFinish`: only the whole stream is an
  answer. `SoFar`: the answer is what has arrived so far, a part.

  `until_err` on an unordered stream gives `SoFar`. Which `Ok`s come before the first `Err`
  depends on the arrival. So only a consumer that is commutative and safe to stop early reads
  them (`any`, `all`).

The list contract (`Plain`) is the default for arrays, `vec!`, a text's `chars()` and a
finite range. It does not satisfy every need: a server requires a stream that never ends
(`Meet.plain-is-not-top`). A file's `lines()` may stall, so it gives `EndsOrStalls`.

Each consumer declares what it requires. A stronger contract always satisfies a weaker
need.

| consumer | repeats | order | ending | exit |
|---|---|---|---|---|
| `sum`, `count`, `Sum`, `Count` | each item once | any | an end | reads the whole |
| `max`, `min`, `Max`, `Min` | any | any | an end | reads the whole |
| `any`, `all` | any | any | any | may stop early |
| `first`, `find` | any | in order | any | may stop early |
| `position` | each item once | in order | any | may stop early |
| `take` | each item once | any | any | may stop early |
| `take_while` | any | any | any | may stop early |
| `last`, `Last` | a retry in place is allowed | in order | an end | reads the whole |
| `enumerate`, `Mealy` | each item once | in order | any | any |
| `collect` into a `Vec<T, G>` | what `G` claims | what `G` claims | an end | reads the whole |
| `collect` into a `HashSet`/`BTreeSet` | any | any | an end | reads the whole |
| `collect` into a `HashMap`/`BTreeMap` | any | each key's values in order (the last one wins) | an end | reads the whole |

The default `Vec<T>` claims the list contract, so it requires each item once, in order. An
end is `EndsOrStalls`: a stall counts, and a stream that never ends does not. On a stream in
no order, `take` and `take_while` leave a part (`SoFar`).

## Patterns from real conversions

Each pattern here replaced a real loop in a real conversion.

**A parser is a state.** The old loop body becomes `try_eat`. Its `return Err` becomes a
refusal. `try_fold` stops at the first refusal.

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::execution::Strict;
use ::machines::mtd::machines::MutatedBy;

#[derive(Default)]
struct Minutes { total: u64, num: u64 }

impl MutatedBy<char> for Minutes {
    // A parse reads each char once, in order: the strictest need.
    type Contract = Strict;
    type Error = char;
    fn try_eat(&mut self, c: char) -> Result<(), char> {
        match c.to_digit(10) {
            Some(d) => self.num = self.num * 10 + u64::from(d),
            None => match c {
                'h' => self.total += ::std::mem::take(&mut self.num) * 60,
                'm' => self.total += ::std::mem::take(&mut self.num),
                ' ' => {}
                _ => return Err(c),
            },
        }
        Ok(())
    }
}

assert_eq!("1h 30m".chars().try_fold(Minutes::default()).map(|m| m.total), Ok(90));
assert_eq!("1x".chars().try_fold(Minutes::default()).map(|m| m.total), Err('x'));
```

**A table, row by row.** Edit distance: the outer loop is a fold into the current row. The
inner loop is a machine that carries the cell to the left.

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::std::convert::Infallible;
use ::machines::mtd::execution::Strict;
use ::machines::mtd::machines::{Mealy, MutatedBy};

struct Row<'b> { b: &'b str, row: Vec<usize> }

impl MutatedBy<char> for Row<'_> {
    type Contract = Strict;
    type Error = Infallible;
    fn try_eat(&mut self, ca: char) -> Result<(), Infallible> {
        let first = self.row[0] + 1;
        let rest = self.b.chars().zip(self.row.windows(2)).through(Mealy(
            first,
            move |left: &mut usize, (cb, w): (char, &[usize])| {
                *left = (w[1] + 1).min(*left + 1).min(w[0] + usize::from(ca != cb));
                *left
            },
        ));
        self.row = Some(first).into_iter().chain(rest).collect();
        Ok(())
    }
}

fn levenshtein(a: &str, b: &str) -> usize {
    let top = Row { b, row: (0..=b.chars().count()).collect() };
    a.chars().fold(top).row.last().copied().unwrap_or(0)
}
assert_eq!(levenshtein("kitten", "sitting"), 3);
```

**Read up to a delimiter.** Bound the stream, then consume it.

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
let field: String = "abc,def".chars().take_while(|c| *c != ',').collect();
assert_eq!((field.as_str(), field.len()), ("abc", 3)); // 3 bytes consumed
```

**Stop on success: a machine.** A state's step returns `Result`, so `try_fold` stops only on
a refusal. A machine's step returns `ControlFlow`: `Break` stops it, with or without an error,
and `end` gives the answer. In Haskell terms a state is a monoid action; a machine is a Mealy
machine that may halt. A Mealy machine takes one item, changes its state, and gives one
output.

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::std::ops::ControlFlow::{self, Break, Continue};
use ::machines::mtd::execution::Strict;
use ::machines::mtd::machines::{Folds, Machine};

/// The number at the front of a text: it stops at the first non-digit.
struct LeadingNumber;
impl Machine<char, Option<u64>> for LeadingNumber {
    type State = Option<u64>;
    type Yields = ();
    type InputContract = Strict;
    type YieldContract = Folds;
    fn first_step(&self, c: char) -> (Option<u64>, ControlFlow<(), ()>) {
        let mut n = None;
        let flow = self.next_step(&mut n, c);
        (n, flow)
    }
    fn next_step(&self, n: &mut Option<u64>, c: char) -> ControlFlow<(), ()> {
        match c.to_digit(10) {
            Some(d) => {
                *n = Some(n.unwrap_or(0) * 10 + u64::from(d));
                Continue(())
            }
            None => Break(()),
        }
    }
    fn end(&self, n: Option<u64>) -> Option<u64> {
        n
    }
}
assert_eq!(LeadingNumber.fold_wrapped("123abc".chars()), Some(Some(123)));
```

**A recursive-descent parser or a tokeniser: `unfold`.** The old function body is the step.
The seed is the rest of the input. Do not split the input first to make it fit a fold. In
one conversion, that split changed which error the parser reported, and only the converted
tests caught it.

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::iter::unfold;

let words = unfold(
    "let x  = 42",
    |rest: &str| {
        let rest = rest.trim_start();
        let end = rest.find(' ').unwrap_or(rest.len());
        (!rest.is_empty()).then(|| (&rest[..end], &rest[end..]))
    },
    "the seed is the text and the step reads only it: the same tokens on every run",
);
let words: Vec<&str> = words.collect();
assert_eq!(words, vec!["let", "x", "=", "42"]);
```

**A test over many inputs.** `find` keeps the counterexample. `all` loses it.

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
let law = |n: u32| n.to_string().parse::<u32>() == Ok(n);
assert_eq!((0..1000u32).find(|n| !law(*n)), None);
```

**Random tests.** A generator with state is a loop with state. Use a pure hash of the index
over a range: the same sample every run.

**Keep a std `Iterator` impl** for old callers. Implement `core::iter::Iterator`, and call
the crate's `next` with `Sealed::unchecked(lawful_reasoning)`. That call is an unchecked
boundary, so list it in `HAZARDS.md`.

## Arrays, slices and bytes

std hands back a std `Vec` in many places. A std `Vec` has no contract, and every fold rejects
it. For a question that order and repeats cannot change, read it through `from_std`:
`max().fold_wrapped(from_std(std_vec.iter()).copied())`. Otherwise, take the crate's `Vec`:

| std | mtd | contract |
|---|---|---|
| `b"ab".to_vec()`, `array.to_vec()` | `Vec::from(b"ab")`, `Vec::from(&array)`; moved: `Vec::from(array)` | list contract |
| `slice.to_vec()` | `seq.to_vec()` for a `Seq`; a bare slice: `Vec::<T, ByHand>::from(slice)` | the `Seq`'s; nothing |
| `s.into_bytes()` | `Vec::<u8, Text>::from(s)` (no copy) | `Text` |
| `fs::read(path)` | `machines::mtd::fs::read(path)` | `Text` |
| `r.read_to_end(&mut buf)` | `let buf = machines::mtd::io::read_to_end(r)?;` (a file, stdin, a socket, a pipe) | `Text` |
| `[a, b].concat()` | `vec![a, b].concat()`, `Seq::from(&[a, b]).concat()` (the module's `Vec`s or `Seq`s) | outer and inner, as `flatten` |
| `parts.join(", ")` | `parts.join(", ")` on the module's `Vec` of texts | (a `String`) |
| `a.push(x)`, `a.append(&mut b)`, `a.extend_from_slice(&arr)` | `a.eat(x)`, `a.eat(b)`, `a.eat(&arr)`: a `Vec`, a `Seq` or an array that claims at least `G` | `G` |
| `buf.extend_from_slice(s)` (a bare slice) | `buf.eat(s)`, on a `Vec<T, ByHand>` | nothing |
| `a.extend(xs)` | `xs.fold(&mut a)` (a map, last value winning: `xs.fold(map.overwrites())`); there is no `Extend` | what `collect` requires |
| `a.split_off(i)` | the same, with positions (list contract); a `Vec` by hand has no `split_off` | `G` |

A reader over a container (`&[u8]`, `Cursor`) is not read to a `Vec<u8, Text>`: its order is
the container's. Read the container.

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::execution::{ByHand, Text};

let method: Vec<u8> = Vec::from(b"GET ");                // std: b"GET ".to_vec()
let mut line = vec![method, Vec::from(b"/")].concat();   // std: [a, b].concat()
line.eat(b"a");                                          // std: line.extend_from_slice(b"a")
let path = line.split_off(4);
assert_eq!((line.clone(), path.first()), (Vec::from(b"GET "), Some(&b'/')));
line.eat(path);                                          // std: line.append(&mut path)
assert_eq!(line, Vec::from(b"GET /a"));
let body: Vec<u8, Text> = Vec::from(String::from("ok"));  // std: s.into_bytes()
assert_eq!(body.len(), 2);

let mut scratch: Vec<u8, ByHand> = Vec::from(&b"ab"[..]); // std: slice.to_vec()
scratch.eat(&b"c"[..]);                                  // a bare slice: by hand only
assert!(scratch.contains(&b'c'));
```

A `Vec<T, G>` is a state that takes at its end: an item, or a run whose contract gives what
`G` claims. These are its laws:

* `a.eat(b)` is `a.into_iter().chain(b).collect()` (argued: that is its definition).
* One `G` stream after another is `G` again, so `a` still claims `G` (`Meet.chained-idem`).
* An item or an array is list-like: a `Vec<T, G>` takes it where `Plain: Satisfies<G>`
  (argued).
* `split_off` then `eat` gives back the start (argued).
* `concat` is `flatten` then `collect` (argued).

In Haskell, these are `++` (`Vec<T, G>` is a monoid), `splitAt` and `concat`.

## Your public API

* **Take** `Seq<'_, T, G>` where you took `&[T]` (`G` the contract you need: `Seq<'_, T>` is
  the list contract), or `impl IntoIterator<Item = T, Contract = G>`. A bare `&[T]` claims
  nothing.
* **Return** `impl Iterator<Item = T, Contract = Plain>`. Name the contract. A bare
  `impl Iterator<Item = T>` hides it. A caller that counts or sums it then gets E0277, and a
  caller that requires a contract gets E0271.
* **Generic code:** pin the clauses your pipeline requires, by equality, and leave the rest
  free: `I::Contract: Clauses<Idempotence = RepeatsMatter, Consistency = ConsistentOrder>`.
  Pinned clauses carry through every adapter (`map`, `skip`, `take`, `enumerate`); a free
  clause meets every need that requires nothing of it. When the compiler names a clause
  (`needs CanExitEarly; the stream gives <..>::ExitPolicy`), pin that one too.
* **A generic fold** meets two needs, and writes both. One is the state's need. The other
  is `Ends`, because a fold reads to the end. For a machine, the fold pulls `Ends` back through what the machine yields, as
  `then` does. So a machine that stops (`take_first()`) reads a stream that never ends:
  `I::Contract: Satisfies<M::InputContract> + Satisfies<<M::YieldContract as ContractMorphism>::Requires<Ends>>`.
* **An empty `vec![]`** cannot infer its contract. Write the type: `let v: Vec<u32> = vec![];`.

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::collections::HashSet;
use ::machines::mtd::execution::{lattice::Yes, Clauses, Ending, Exits, No, Plain, RepeatsMatter};

// A total requires each item once, that the stream not go on for ever (one bit of the finiteness
// clause), and the whole stream, not a part an arrival chose (one bit of the exit clause).
// Order stays free, so a `HashSet`, a `vec!`, an array and a filtered range all fit.
fn total<I>(xs: I) -> u32
where
    I: IntoIterator<Item = u32>,
    I::Contract: Clauses<
        Idempotence = RepeatsMatter,
        Finiteness: Ending<Endless = No>,
        ExitPolicy: Exits<Whole = Yes>,
    >,
{
    xs.into_iter().sum()
}
fn evens(n: u32) -> impl Iterator<Item = u32, Contract = Plain> {
    (0..n).filter(|x| x % 2 == 0)
}
assert_eq!(total(vec![1, 2, 3]), 6);
assert_eq!(total(HashSet::from([1, 2, 3])), 6);
assert_eq!(total((0..4u32).filter(|x| x % 2 == 1)), 4);
assert_eq!(evens(5).sum::<u32>(), 6);
```

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::execution::{Ends, Satisfies};
use ::machines::mtd::fold::{take_first, Sum};
use ::machines::mtd::iter::forever;
use ::machines::mtd::machines::{ContractMorphism, InfalliblyMutatedBy, Machine};
use ::machines::mtd::push_based::{ended, Faucet, Sink, SinkEnds};

// Any state, over any stream that meets its need and ends.
fn fold_all<I, S>(xs: I, s: S) -> S
where
    I: IntoIterator,
    S: InfalliblyMutatedBy<I::Item>,
    I::Contract: Satisfies<S::Contract> + Satisfies<Ends>,
{
    xs.into_iter().fold(s)
}
// Any machine: its need, and an end of what it yields.
fn run<I, M, F>(m: &M, xs: I) -> Option<F>
where
    I: IntoIterator,
    M: Machine<I::Item, F>,
    I::Contract: Satisfies<M::InputContract>
        + Satisfies<<M::YieldContract as ContractMorphism>::Requires<Ends>>,
{
    m.fold_wrapped(xs)
}
// Any sink: its need, and `Ends` pulled back through what a sink yields.
fn pump_all<I, K>(xs: I, k: K) -> K::Footnote
where
    I: IntoIterator,
    K: Sink<I::Item, HeartBeat = ()>,
    I::Contract: Satisfies<K::Contract> + Satisfies<SinkEnds>,
{
    ended(xs.into_iter().pump_into(k))
}
let mut total = Sum(0u32);
pump_all(vec![1u32, 2], &mut total);
assert_eq!(total, Sum(3));
assert_eq!(fold_all(vec![1u32, 2], Sum(0)), Sum(3));
assert_eq!(run(&take_first(), forever(5u32, |n| (n, n + 1), "from n alone")), Some(5));
```

## Making converted code faster

Three changes make a converted module faster. Each one keeps a law, and each number here
comes from a measured conversion.

* **Take a run, not an item.** The item is your choice. A state may take a whole run when
  one step on the run equals the steps on its items in order:
  `feed (xs ++ ys) = feed ys . feed xs` (`Action.feed-++`). Then the step may
  use a whole-slice routine: `memchr`, `copy_from_slice`, a count.

  `Seq::chunks(n)` and `Vec::chunks(n)` give runs that keep the contract.
  `split_inclusive(stop)` gives runs that the items themselves cut. Each run ends at the next
  item in a class (a delimiter), and includes that item.

  A CSV reader that takes one byte at a time loses its copy-a-run fast path. In one
  conversion, it took 1.68x the original's time on `read_record` (16 MiB, best of 31,
  release). With `split_inclusive` runs, it took 1.28x. Each run held ordinary bytes, then
  the byte that the DFA tells apart. A state refuses, untouched, a run that it cannot take
  whole. The caller then feeds that run's items one at a time.
* **Tabulate dispatch.** A `match` on (state, byte) is a function. `DfaMachine::tabulate`
  memoises it into a table over finite types (`#[derive(Finite)]` on the state enum). It
  derives the byte classes, so each byte costs one class load and one cell load. On a lexer,
  the earlier byte-only table ran 2.5x faster than the `match`. Resume at a state with
  `start_at`. At a state, a DFA takes a `Seq` run whole, as its bytes in order
  (`Action.feed-++`).
* **Fold by value in hot code.** A fold into `&mut held` stopped vectorisation in one
  conversion (1.3x to 1.7x slower). Fold into a state you own and take it back.

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::std::convert::Infallible;
use ::machines::mtd::collections::Seq;
use ::machines::mtd::execution::Counted;
use ::machines::mtd::machines::MutatedBy;

/// Newlines, counted a run at a time. Law: eating a run = eating its bytes in order, and a
/// count ignores order, so runs may come in any order, each once.
#[derive(Default)]
struct Newlines(usize);
impl<'a> MutatedBy<Seq<'a, u8>> for Newlines {
    type Contract = Counted;
    type Error = Infallible;
    fn try_eat(&mut self, run: Seq<'a, u8>) -> Result<(), Infallible> {
        self.0 += run.iter().filter(|b| **b == b'\n').count(); // or memchr over the run
        Ok(())
    }
}

let text: Vec<u8> = vec![b'a', b'\n', b'b', b'\n', b'\n'];
assert_eq!(text.chunks(2).fold(Newlines::default()).0, 3);
```

## Prohibitions, and what to test

* **Do not `declare` to silence the compiler.** `declare` is a claim about what
  the stream means. A wrong claim compiles and gives a wrong answer.
* **Do not give every stream the strongest contract.** Declare what the data means.
* **Do not escape through std.** A `collect` into `std::vec::Vec`, and a loop over it,
  check nothing; clippy rejects std's collections. Cross to std only at an API boundary, marked
  `#[allow(clippy::disallowed_types, reason = "..")]`.
* **Do not write recursion as a loop substitute.** It is a loop on the stack.
* **Use `Sealed::unchecked` only at an exit to code that the contracts do not see.** Two
  exits qualify: a std `Iterator` impl that gives the stream to std, and a visitor that
  hands each item to a closure. Its `lawful_reasoning` states one of two reasons. Either the
  use of the items does not depend on what the contract leaves open, or the items go to code
  that nothing checks anyway.

Every call that takes a `lawful_reasoning` is a claim. `HAZARDS.md` lists the unchecked
boundaries: test those, not the folds.

Test these three, and stop when they pass.

* Every `declare`, `unfold`, `forever` and `Sealed::unchecked` call: each one is a claim.
* Each converted module's answers, against the answers before the conversion.
* Each crossing to std, which no contract covers.

## Reference: every contract value

Each table here lists every value of one clause. The finiteness clause and the exit clause
record how a stream is read.

| finiteness value | the set: what it may do | given by | as a need |
|---|---|---|---|
| `AlwaysEnds` | {ends} | arrays, `vec!`, ranges, a text, `unfold_ending` | only a stream that ends |
| `EndsOrStalls` | {ends, stalls} | `from_unseen`, `from_fn`, `unfold`, a channel, a file's lines, a directory | what reading to the end accepts (`Ends`) |
| `NeverEnds` | {never} | `forever`, `0..`, `iter::repeat` (also through `from_std`), a listener's connections | only an endless stream: a server |
| `NeverStalls` | {ends, never} | `cycle` of a stream that ends | |
| `StallsOrEndless` | {stalls, never} | `filter` of an endless stream | |
| `AnyEnding` | {ends, stalls, never} | a claim that knows nothing | asks nothing |
| `Refused` | {} | nothing | met by no stream |

*Ends*: `None` after finitely many items. *Stalls*: finitely many items, then a call never
returns. *Never*: an item at every call, for ever. A stream meets a need when the need
accepts every behaviour that the stream may show.

A source the crate cannot see (`from_unseen`, `unfold`'s step, another thread, the OS)
counts what it does after its last item as a stall. So a fold reads it. The compiler rejects
a fold over a stream that is known to go on for ever.

| exit value | given: a prefix is an answer / it is whole | as a need |
|---|---|---|
| `CanExitEarly` | yes / yes: `[2, 2]` is a valid answer of `[2, 2, 87]`, nothing downstream is poisoned | may stop early: reads `SoFar`, rejects `MustFinish` |
| `MustFinish` | no / yes: only `[2, 2, 87]` itself is (a fold's provisional totals) | requires the whole: rejects `SoFar` (`count`, `sum`, `collect`) |
| `SoFar` | yes / no: what has arrived so far, a part an arrival chose (`until_err`, `take_while`, `take` on a `HashSet`) | |
| `AnyExit` | no / no (a fold's yields over `SoFar`) | asks nothing |
| `EveryPrefix` | | may stop early and requires the whole |

A `HashSet` gives each member once, in any order: that is the **bag** row, not the set
row. Each item is distinct, so a sum of a set is fine. The set row is for streams where a
repeat is noise, like an at-least-once feed of IDs.

### Reading a need

In a `Needs<..>`, each clause names the **weakest** stream accepted:

| clause in a need | accepts |
|---|---|
| `RepeatsMatter` | only streams that never retry |
| `Idempotent` | any |
| `ConsistentOrder` | only ordered streams |
| `AnyOrder` | any |
| `AlwaysEnds` | only streams that end |
| `EndsOrStalls` | streams that end or may stall: what reading to the end accepts |
| `NeverEnds` | only streams that never end |
| `AnyEnding` | any |
| `CanExitEarly` | streams that may be cut short, and parts (`SoFar`) |
| `MustFinish` | streams that are whole, not a part (`SoFar`) |
| `EveryPrefix` | streams that may be cut short and are whole |
| `AnyExit` | any |

So `Needs<Idempotent, AnyOrder, AnyEnding, AnyExit>` (`Any`) requires nothing.

| name | provides or requires |
|---|---|
| `Plain` | provides the list contract: arrays, `vec!` |
| `Text` | provides the list contract, for texts |
| `Stutters` | provides an order whose repeats are noise: `[2, 2, 87]` = `[2, 87]`, not `[87, 2]` |
| `ByHand` | provides nothing: a hand-written `Vec`, a slice |
| `Any` | requires nothing (`max`, `any`) |
| `Counted` | requires each item once, any order (`sum`, `count`) |
| `InOrder` | requires an order; repeats may be noise: what `Stutters` meets (`last`) |
| `Strict` | requires each item once, in order (`Mealy`, a parser) |
| `Ends` | requires that it not go on for ever, and the whole (`EndsOrStalls`, `MustFinish`) |
| `MayStop<U, C>` | requires `U` and `C`, and may stop early (`first`, `find`, `nth`) |

### What a fold reads

**`fold_wrapped`** reads until the input ends or the machine stops. The machine takes the
item that it stops on. A fold is the machine, then a reader of its yields to the end. That
reader requires `Ends`. Pulled back through the machine's `YieldContract`, `Ends` is a need
that the input must also meet. A summary never stops, so its input must not go on for ever.

`take_first()` and `Take` stop after `n` (`Takes`), so their yields end, and they read a
stream that never ends. A server requires `NeverEnds` and stops (`Break`) on a shutdown
item. Its `YieldContract` declares that it may stop (`After<Folds, Stops>`), so a fold reads
it. The compiler rejects a server's fold beside a summary (`Pair`). The pair yields while
either part does, and the summary never stops. Beside `take_first()`, a fold reads it.

As a need, `AlwaysEnds` rejects a stream that may stall (a socket's lines).

## Why it works: the algebra

A contract is a quotient of sequences: two streams are the same when the consumer cannot tell
them apart. The four rows of the table in "The contracts you write" are four algebras:

* list contract: the free monoid (Haskell's `[a]`);
* bag: the free commutative monoid;
* set: the free commutative idempotent monoid (a semilattice);
* `Idempotent` in order (`Stutters`): sequences with each run of one item squashed to one.

`Square.list-corner` and `Square.set-exact` prove exactly which streams the list and the set
count as the same. `Square.bag-corner` proves only that two blocks commute under the bag.
`Square.stutter-exact` proves the classes of the last row for lists of naturals. For other
items, they are argued. `Square.not-a-band` proves that the last row is not a band. That the
first three rows are free is argued, not proved.

A state is a monoid action: folding two streams in turn equals folding their chain
(`Action.feed-++`). For the list, a fold is the unique list action that takes one item as
the step does (`Action.feed-unique`). For the bag and the set, that uniqueness is argued, not
proved.

A seeded fold is not a homomorphism in general: its answers can have no merge
(`Unit.seeded-no-merge`). For a monoid whose step merges in one item, the fold from the unit
is a monoid homomorphism: partial answers merge (`Action.Monoidal.hom`).

A state may claim a contract exactly when its step keeps that contract's equations. This
holds for the idempotence and order clauses (`Square.Laws.exact`; per key,
`Square.Keyed.keyed-sound` and `Square.Keyed.keyed-complete`). `Sum` commutes, so it accepts
a bag. `Max` commutes and is idempotent, so it accepts a set. The compiler compares declared
contracts; it does not check a step's equations (`HAZARDS.md`, boundary 3).

`Satisfies` is the refinement order on contracts: a stronger stream may stand in where a
weaker one is required.

### The lattices

`agda/Lattice.agda` models each lattice here. This section cites its theorems by name.

* Finiteness is the powerset lattice of three atoms {ends, stalls, never}, ordered by
  inclusion. A given set is what a stream may do, and a need is the set that it accepts.
  `Satisfies` is `⊆`, and `lattice::Subset` decides it exactly (`Lattice.sub?-sound`,
  `Lattice.sub?-complete`). The meet of two needs is `∩`, and the weaker of two givens is
  `∪` (`Lattice.meet-exact`, `Lattice.join-exact`). `Refused` is the empty set.
* The exit clause is two bits: a prefix is an answer, and the stream is whole. A need
  requires bits. The meet of two needs requires what either need requires
  (`Lattice.needMeet-exact`). Two streams together give the bits that both give
  (`Lattice.givenAnd-exact`).
* An adapter's effect on finiteness is a relation on atoms (`lattice::Rel`). Its image is
  what its output gives (`Provides`). Its universal preimage is what its input must give
  (`Requires`): the atoms whose every output the need accepts.
* Plainly, an adapter's output contract and its input requirement determine each other.
  Algebraically, image and universal preimage are a Galois connection:
  `Provides<G> ⊨ N` exactly when `G ⊨ Requires<N>`. `Lattice.galois` proves it for every
  relation.
* `then` composes adapters. Images compose in order, and preimages compose in the reverse
  order (`Lattice.image-⨾`, `Lattice.pre∀-⨾`).
* A fold is a machine, then a reader to the end. Its input meets the machine's need, and
  `Ends` pulled back through the machine's `YieldContract` (`Lattice.then-need`).

### For Haskellers

| mtd | Haskell |
|---|---|
| list contract, bag, set | `[a]`, `MultiSet a`, `Set a` |
| `xs.fold(state)` | `foldl' (flip eat) state xs`; for a monoid, `foldMap` |
| `Max`, `Min`, `First`, `Last`, `Sum` | `Data.Semigroup`'s `Max`, `Min`, `First`, `Last`; `Sum` |
| `xs.first()` (machine: `TakeFirst`), `fold::last()` | `listToMaybe`, which stops at the first item; `fmap getLast . foldMap (Just . Last)` |
| `FoldFrom(s)` | `foldl'` from `s`: a monoid action from a start |
| `fold::reduce()`, `fold_wrapped` | `sconcat`; `Maybe` lifts a semigroup to a monoid |
| `xs.fold((Sum(0), Max(0)))`, `Pair` | `Control.Foldl`: `(,) <$> L.sum <*> L.maximum` |
| `Mealy(s, step)` | `mapAccumL`; `Data.Machine.Mealy` |
| `through(machine)`, `then` | running a transducer; `>>>` (`Category`) |
| `machines::Map(f)`, `Pair`, `EachSide` | `arr f`, `&&&`, `+++` (`Arrow`, `ArrowChoice`) |
| `scan::Running(fold)` | `scanl` |
| `unfold`, `forever` | `unfoldr`, `iterate` |
| `#[derive(Recursive)]`, `FoldAlg` | `makeBaseFunctor`, `cata` (recursion-schemes) |
| `Holes::map_ref_until_with` | `traverse` in `Either b` with `mapAccumL`'s state |
| `MapOnce`, `MapFn` | `fmap`, graded by how often it calls `f` |
| `Comonoid::dup` | `\x -> (x, x)`: not free in Rust, which is affine (a value may be dropped, and it may not be copied for free) |
| `DfaMachine` | `foldl' step start`, with `step` memoised as a table (`Data.Machine.Mealy`, finite) |
