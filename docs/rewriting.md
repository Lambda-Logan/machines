# Rewriting a project with mtd

Read this before you rewrite anything. Every example here compiles; the ones marked
`compile_fail` show the error you will see.

## The shift

Do not translate loops. A loop says *how*. mtd wants *what*:

1. **What does the input mean?** That is its contract.
2. **What is the answer?** That is a state: a value that eats one item.
3. **Fold.** The compiler checks 1 against 2.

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
`(Sum, Max)` needs each item once, in any order. A `vec!` gives more than that, so it
compiles. A stream that may repeat items would be refused, because `Sum` would count a
repeat twice.

When stuck, ask: **what is the answer, as a value that eats one item?** Write that type.
Then fold.

## Contracts: which streams are the same

A contract says which streams count as the same input. Take `[2, 2, 87]`:

| contract | equal to `[2, 2, 87]` | not equal | think of |
|---|---|---|---|
| list contract: `RepeatsMatter`, `ConsistentOrder` | only `[2, 2, 87]` | everything else | lines of a file; a text; an array |
| `Stutters`: `Idempotent`, `ConsistentOrder` | `[2, 87]`, `[2, 87, 87, 87]` | `[87, 2]` | a retried step (the same event delivered again at once) |
| bag: `RepeatsMatter`, `AnyOrder` | `[87, 2, 2]`, `[2, 87, 2]` | `[2, 87]`, `[87, 2]` | costs to total; ages in a room |
| set: `Idempotent`, `AnyOrder` | `[87, 2]`, `[2, 87, 2, 2, 2]` | `[2]` | user IDs that opted out |

Block replay (at-least-once redelivery after a crash) repeats a block, `[2, 87, 2, 87]`,
which stuttering does not equate with `[2, 87]`: it is not this contract, and has no named
contract yet.

* **Idempotence** is not "are there duplicates". It is "does a duplicate mean anything".
  `Idempotent`: a step may be retried, so an item may arrive again right after itself.
  `RepeatsMatter`: every arrival counts; each `2` is a different 2.
* **Consistency**: does order carry meaning. `ConsistentOrder`: the same order every run
  (not necessarily sorted). `AnyOrder`: order is an artifact.
* **Finiteness**: the set of what it may do: end, stall (a call that never returns), go on
  for ever. `AlwaysEnds`, `NeverEnds`, `EndsOrStalls` (a source the crate cannot see), and
  `AnyEnding` (all three; as a need, asks nothing).
* **Exit policy**: `CanExitEarly`: `[2, 2]` is a valid partial answer, nothing downstream is
  poisoned. `MustFinish`: only the whole stream is an answer. `SoFar`: what has arrived so far, a part: `until_err` on an unordered stream, where which `Ok`s come before the first `Err`
  depends on the arrival, so only a consumer that is commutative and safe to stop early reads
  them (`any`, `all`).

The list contract is the strictest and the most boring. It is the default almost everywhere: arrays, `vec!`,
a text's `chars()`, a range, a file's `lines()`.

Two more clauses say how a stream is read:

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
returns. *Never*: an item at every call, for ever. A need is met when every behaviour the
stream may show is one it accepts. A source the crate cannot see (`from_unseen`, `unfold`'s
step, another thread, the OS) counts what it does after its last item as a stall, so folds
read it; what is known to go on for ever is refused.

| exit value | given: a prefix is an answer / it is whole | as a need |
|---|---|---|
| `CanExitEarly` | yes / yes: `[2, 2]` is a valid answer of `[2, 2, 87]`, nothing downstream is poisoned | may stop early: reads `SoFar`, refuses `MustFinish` |
| `MustFinish` | no / yes: only `[2, 2, 87]` itself is (a fold's provisional totals) | needs the whole: refuses `SoFar` (`count`, `sum`, `collect`) |
| `SoFar` | yes / no: what has arrived so far, a part an arrival chose (`until_err`, `take_while`, `take` on a `HashSet`) | |
| `AnyExit` | no / no (a fold's yields over `SoFar`) | asks nothing |
| `EveryPrefix` | | may stop early and needs the whole |

A `HashSet` gives each member once, in any order: that is the **bag** row, not the set
row. Each item is distinct, so a sum of a set is fine. The set row is for streams where a
repeat is noise, like an at-least-once feed of IDs.

Each consumer states what it needs. A stronger contract always satisfies a weaker need.

| consumer | needs |
|---|---|
| `sum`, `count`, `Sum`, `Count` | each item once; any order |
| `max`, `min`, `Max`, `Min`, `any`, `all` | nothing |
| `first`, `find`, `position` | an order; may stop early |
| `take_while`, `take` | may stop early; in no order, what is left is `SoFar` |
| `last`, `Last`, `enumerate`, `Mealy`, `collect` into a `Vec` | each item once, in order |
| `collect` into a `HashSet`/`BTreeSet` | nothing about order |
| `collect` into a `HashMap`/`BTreeMap` | each key's values in order (the last one wins) |

## Loop → construct

| you wrote | write |
|---|---|
| `for x in xs { t += x }` | `xs.sum()` or `xs.fold(Sum(0))` |
| `for x in xs { v.push(f(x)) }` | `xs.map(f).collect()` |
| `for x in xs { if p(&x) { return Some(x) } } None` | `xs.find(p)` |
| `for (i, x) in xs.iter().enumerate()` | `xs.enumerate()` |
| `for i in 0..n` | `(0..n).map(..)`: a range carries the list contract |
| nested `for`s | `flat_map` |
| `*counts.entry(k).or_default() += 1` | `FoldFrom(HashMap::<K, Sum<u32>>::new()).fold(keys.map(\|k\| (k, 1)))` |
| two answers from one pass | `xs.fold((a, b))`, or `Pair(m1, m2)` for machines |
| state carried item to item, output per item | `xs.through(Mealy(start, \|s, x\| ..))` |
| a running total | `xs.through(Running(sum()))` |
| `?` inside the loop | `collect::<Result<Vec<_>, _>>()`, `xs.try_fold(state)`, or `xs.until_err()` (the `Ok`s up to the first `Err`; in order, `.end()` gives it; with no order, only `any` and `all` read them, and the `Err` is not read back) |
| `while` with no input stream | `unfold(seed, step, lawful_reasoning)`: a claim, see below |
| `while let Some(x) = it.next()` | not available: `next` is sealed. Fold, `first`, or `nth(0)` |
| recursion over a tree | `#[derive(Recursive)]` and a `FoldAlg` (`machines::mtd::cata`); many children in mtd's `Vec`, whose answers come in order |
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
```

## Patterns

Each one replaced a real loop in a real port.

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
machine that may halt.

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

**A recursive-descent parser or a tokenizer: `unfold`.** The old function body is the step.
The seed is the rest of the input. Do not split the input first to make it fit a fold:
in one port that changed which error was reported, and only the ported tests caught it.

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

**Keep a std `Iterator` face** for old callers: implement `core::iter::Iterator` and call the
crate's `next` with `Sealed::unchecked(lawful_reasoning)`. That is a seam: list it.

## Speed, lawfully

Make the algebra do the work; do not undo it. Three moves, each with a law:

* **Eat a run, not an item.** The item is your choice. A state may eat a whole run where
  eating the run equals eating its items in order: `feed (xs ++ ys) = feed ys . feed xs`
  (`agda/Action.agda`: `feed-++`). Then the step may use a whole-slice routine: `memchr`,
  `copy_from_slice`, a count. `Seq::chunks(n)` and `Vec::chunks(n)` give runs that keep the
  contract; `split_inclusive(stop)` gives runs cut where the items say, each up to and
  including the next item in a class (a delimiter). A CSV reader that eats one byte at a time
  loses its copy-a-run fast path: one port took 1.68x the original's time on `read_record`
  (16 MiB, best of 31, release); eating `split_inclusive` runs (ordinary bytes, then the byte
  the DFA tells apart) brought it to 1.28x. A run the state cannot eat whole it refuses
  untouched, and the caller feeds that run's items one at a time.
* **Tabulate dispatch.** A `match` on (state, byte) is a function; `DfaMachine::tabulate`
  memoises it into a table over finite types (`#[derive(Finite)]` on the state enum), the
  byte classes derived: one class load and one cell load per byte. The earlier byte-only
  table ran 2.5x faster than the `match` on a lexer. Resume at a state with `start_at`; at
  a state, a DFA eats a `Seq` run whole, as its bytes in order (`feed-++`).
* **Fold by value in hot code.** A fold into `&mut held` stopped vectorization in one port
  (1.3x to 1.7x slower). Fold into a state you own and take it back.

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

## Public API

* **Take** `Seq<'_, T, G>` where you took `&[T]` (`G` the contract you need: `Seq<'_, T>` is
  the list contract), or `impl IntoIterator<Item = T, Contract = G>`. A bare `&[T]` claims
  nothing.
* **Return** `impl Iterator<Item = T, Contract = Plain>`. Name the contract. A bare
  `impl Iterator<Item = T>` hides it, and every caller gets E0271.
* **Generic code:** pin the clauses your pipeline needs, by equality, and leave the rest
  free: `I::Contract: Clauses<Idempotence = RepeatsMatter, Consistency = ConsistentOrder>`.
  Pinned clauses carry through every adapter (`map`, `skip`, `take`, `enumerate`); a free
  clause meets every need that asks nothing of it. When the compiler names a clause
  (`needs CanExitEarly; the stream gives <..>::ExitPolicy`), pin that one too.
* **A generic fold** meets two needs, and writes both: the state's, and `Ends` (a fold reads
  to the end). For a machine, `Ends` is pulled back through what it yields, as `then` does,
  so one that stops (`take_first()`) reads a stream that never ends:
  `I::Contract: Satisfies<M::InputContract> + Satisfies<<M::YieldContract as ContractMorphism>::Requires<Ends>>`.
* **An empty `vec![]`** cannot infer its contract. Write the type: `let v: Vec<u32> = vec![];`.

```rust
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::collections::HashSet;
use ::machines::mtd::execution::{lattice::Yes, Clauses, Ending, Exits, No, Plain, RepeatsMatter};

// A total needs each item once, that the stream not go on for ever (one bit of the finiteness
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

## Arrays, slices, bytes

std hands back a std `Vec` in many places. A std `Vec` claims nothing, and every fold refuses
it. Take the crate's `Vec` instead:

| std | mtd | contract |
|---|---|---|
| `b"ab".to_vec()`, `array.to_vec()` | `Vec::from(b"ab")`, `Vec::from(&array)`; moved: `Vec::from(array)` | list contract |
| `slice.to_vec()` | `seq.to_vec()` for a `Seq`; a bare slice: `Vec::<T, ByHand>::from(slice)` | the `Seq`'s; nothing |
| `s.into_bytes()` | `Vec::<u8, Text>::from(s)` (no copy) | `Text` |
| `fs::read(path)` | `machines::mtd::fs::read(path)` | `Text` |
| `r.read_to_end(&mut buf)` | `let buf = machines::mtd::io::read_to_end(r)?;` (a file, stdin, a socket, a pipe) | `Text` |
| `[a, b].concat()` | `vec![a, b].concat()`, `Seq::from(&[a, b]).concat()` (mtd `Vec`s or `Seq`s) | outer and inner, as `flatten` |
| `parts.join(", ")` | `parts.join(", ")` on a mtd `Vec` of texts | (a `String`) |
| `a.push(x)`, `a.append(&mut b)`, `a.extend_from_slice(&arr)` | `a.eat(x)`, `a.eat(b)`, `a.eat(&arr)`: a `Vec`, a `Seq` or an array that claims at least `G` | `G` |
| `buf.extend_from_slice(s)` (a bare slice) | `buf.eat(s)`, on a `Vec<T, ByHand>` | nothing |
| `a.extend(xs)` | `xs.fold(&mut a)` (a map, last value winning: `xs.fold(map.overwrites())`); there is no `Extend` | what `collect` needs |
| `a.split_off(i)` | the same, with positions (list contract) or on a `Vec` by hand | `G` |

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

A `Vec<T, G>` is a state that eats at its end: an item, or a run whose contract gives what
`G` claims. Laws: `a.eat(b)` is `a.into_iter().chain(b).collect()`, and one `G` stream after
another is `G` again (`Meet.chained-idem`), so `a` still claims `G`; an item or an array is
list-like, which gives every contract; `split_off` then `eat` gives back the start; `concat`
is `flatten` then `collect`. In Haskell: `++` (`Vec<T, G>` is a monoid), `splitAt`, `concat`.

## A need, read right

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

So `Needs<Idempotent, AnyOrder, AnyEnding, AnyExit>` (`Any`) needs nothing.

| name | provides or needs |
|---|---|
| `Plain` | provides the list contract: arrays, `vec!` |
| `Text` | provides the list contract, for texts |
| `Stutters` | provides an order whose repeats are noise: `[2, 2, 87]` = `[2, 87]`, not `[87, 2]` |
| `ByHand` | provides nothing: a hand-written `Vec`, a slice |
| `Any` | needs nothing (`max`, `any`) |
| `Counted` | needs each item once, any order (`sum`, `count`) |
| `InOrder` | needs an order; repeats may be noise: what `Stutters` meets (`last`) |
| `Strict` | needs each item once, in order (`Mealy`, a parser) |
| `Ends` | needs that it not go on for ever, and the whole (`EndsOrStalls`, `MustFinish`) |
| `MayStop<U, C>` | needs `U` and `C`, and may stop early (`first`, `find`, `nth`) |

**`fold_wrapped`** reads until the input ends or the machine stops. The item the machine
stops on is consumed. A fold is the machine, then a reader of its yields to the end, which
needs `Ends`; pulled back through the machine's `YieldContract`, that is what the input must
also meet. A summary never stops, so its input must not go on for ever. `take_first()` and
`Take` stop after `n` (`Takes`), so their yields end, and they read a stream that never ends.
A server needs `NeverEnds` and stops (`Break`) on a shutdown item: its `YieldContract` says
it may stop (`After<Folds, Stops>`), so a fold reads it. Beside a summary (`Pair`), a
server's fold is refused: the pair yields while either part does, and the summary never
stops. Beside `take_first()` it is read. `AlwaysEnds` refuses a stream that may stall (a
socket's lines).

### The algebra, after the rest works

* Finiteness is the powerset lattice of three atoms {ends, stalls, never}, ordered by
  inclusion: a given set is what a stream may do, a need the set it accepts, `Satisfies` is
  `⊆`, the meet of two needs `∩`, the weaker of two givens `∪`, `Refused` the empty set.
* The exit clause is two bits (a prefix is an answer; it is whole). A need requires bits; the
  meet of two needs requires what either does.
* An adapter's effect on finiteness is a relation on atoms (`lattice::Rel`). Its image is
  what its output gives (`Provides`); its universal preimage, the atoms every output of which
  a need accepts, is what its input must give (`Requires`). Image and universal preimage are
  a Galois connection: `Provides<G> ⊨ N` exactly when `G ⊨ Requires<N>`. `then` composes
  them, and a fold is a machine, then a reader to the end: its input meets the machine's
  need and `Ends` pulled back through its `YieldContract`.

## When the compiler says no

| error | meaning | fix |
|---|---|---|
| `this stream has no order that is the same on every run, and this consumer needs one` | you asked an order question of an unordered stream | ask an order-free question (`max`, `Sum`), collect into a set, or `sorted()` first |
| `` `X` is not a state that eats `Y` `` | `fold` takes a state, not `(init, closure)` | `xs.fold(Sum(0))`; for your own answer, implement `InfalliblyMutatedBy<Y>` |
| `this method takes 1 argument but 0 arguments were supplied` on `next()` | `next` is sealed | `first()`, `nth(0)`, or a fold |
| `` `Vec<T>` is not an iterator `` on a `for` loop | mtd containers have no `for` | a fold, a `map`, or a `collect` |
| `no order` on a slice (`&[T]`) | a bare slice claims nothing | take a `Seq` (`vec.as_seq()`, `Seq::from(&array)`), or `Seq::declare` with its reasoning |
| E0271 on `Contract` | a returned `impl Iterator` hides its contract, or a generic bound is too weak | name the contract: `Contract = Plain` |
| `multiple impls ... OrderMetBy<_>` | an empty `vec![]` with no type | write the type |
| `` `X` cannot be read from its far end `` on `rev` | an adapter reads its input from the front, so its output has no far end until it is stored | `let v: Vec<_> = xs.collect();`, then `v.into_iter().rev()`; with no order, `xs.sorted().rev()` |
| `this stream is a part of a stream with no order (SoFar), and this consumer needs the whole` | `until_err`, `take_while` or `take` on a `HashSet` or another stream with no order: which items come before the stop depends on the arrival | read it with `any` or `all`, or `.sorted()` first, or keep every error (`errors_into`) |
| `only the whole of this stream is an answer, and this consumer reads part of it` | a fold's yields (provisional totals) read in part (`take`, `first`, `any`) | read the fold whole (`fold_wrapped`), or after every item: `.through(scan::Running(fold))` |
| `this stream may give items for ever, and this consumer reads to the end` | a fold or `collect` over `forever`, `0..`, or what `filter` or `cycle` leaves of one | `take(n)` first, or a reader that stops (`first`, `find`, `any`); if a source does end, say so (`unfold_ending`) |
| `this stream may end, and this consumer needs one that never ends` | a server fed a stream that ends | feed it `forever`, a `RangeFrom` or a listener's connections |
| `no stream meets this consumer's finiteness clause (Refused)` | something that may stop feeds a server | give the server the stream itself, and stop inside it |
| `` `X: Clone` is not satisfied `` on `cycle` | `cycle` reads the stream again, and this one cannot be read again | collect it into a `Vec`, and cycle that |

```rust,compile_fail
# #![no_implicit_prelude]
# use ::machines::mtd::prelude::*;
use ::machines::mtd::collections::HashSet;
let ids = HashSet::from([1u32, 2, 3]);
let _ = ids.into_iter().last(); // no order: there is no last member of a set
```

## Do not

* **Do not `declare` to silence the compiler.** `declare` is a claim about what
  the stream means. A wrong claim compiles and gives a wrong answer.
* **Do not give every stream the strongest contract.** Say what the data means.
* **Do not escape through std.** Collecting into `std::vec::Vec` and looping over it checks
  nothing; clippy refuses std's collections. Cross to std only at an API boundary, marked
  `#[allow(clippy::disallowed_types, reason = "..")]`.
* **Do not write recursion as a loop substitute.** It is a loop on the stack.
* **`Sealed::unchecked`** is for a std `Iterator` impl that keeps an old API working.
  Nothing else.

Every call that takes a `lawful_reasoning` is a claim. `HAZARDS.md` lists the seams: test
those, not the folds.

## Lints

Copy `clippy.toml` into your crate, or point `CLIPPY_CONF_DIR` at it. Then:

```text
cargo clippy --all-targets -- -D clippy::disallowed_methods -D clippy::disallowed_types -D clippy::disallowed_macros
cargo run --manifest-path path/to/machines/machines-lint/Cargo.toml -- path/to/crate
```

A loop that must stay says why, on its line or the line above:
`// allow(loop): <reason>`.

## Why it works

A contract is a quotient of sequences: two streams are the same when the consumer cannot tell
them apart. The four rows of the first table are four free algebras:

* list contract: the free monoid (Haskell's `[a]`);
* bag: the free commutative monoid;
* set: the free commutative idempotent monoid (a semilattice);
* `Idempotent` in order (`Stutters`): sequences with each run of one item squashed to one.

A state is a monoid action: it eats items. A fold is the unique homomorphism out of the
free algebra. So a state may consume a stream exactly when its step respects that
stream's equations: `Sum` commutes, so it accepts a bag; `Max` commutes and is idempotent,
so it accepts a set. The checker compares those equations, nothing else. Proved in
`agda/Square.agda` (`list-corner`, `bag-corner`, `set-corner`, `stutter-exact`;
`not-a-band` says the last is not a band).

`Satisfies` is the refinement order on contracts: a stronger stream may stand in where a
weaker one is needed.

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
| `Comonoid::dup` | `\x -> (x, x)`: not free in Rust, whose values are affine |
| `DfaMachine` | `foldl' step start`, with `step` memoised as a table (`Data.Machine.Mealy`, finite) |
