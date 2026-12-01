# Where to test: the unchecked boundaries

When a stream meets a consumer, the compiler compares what the stream declares against what
the consumer requires. A contract declares four clauses: repeats, order, ending and early
exit. Where every declaration and every requirement is true, a program that compiles gives
an answer that does not depend on anything the contracts leave open.

A contract is a set of equations on sequences, not a convention. A state may claim a
contract exactly when its step keeps that contract's equations. This holds for the
idempotence and order clauses (`Square.Laws.exact`; per key, `Square.Keyed.keyed-sound` and
`Square.Keyed.keyed-complete`). A state is a monoid action: folding two streams in turn
equals folding their chain (`Action.feed-++`).

**The loss.** Without these tests, a program can give a wrong answer that looks right. Such
an answer depends on the arrival order, on an item that arrived twice, or on a stream that
ended early.

**The action.** Test every declaration that the compiler does not check.

**The test.** The table in `The unchecked boundaries` gives what to test at each one.

The compiler does not look inside a claim. It accepts the reason string as written, so a
false claim compiles and gives a wrong answer. Each place that holds a declaration the
compiler cannot check is an unchecked boundary. Between two unchecked boundaries the compiler
checks every pair of a stream and a consumer. So the tests of contracts belong at the
boundaries. Your closures, your algorithms and your input and output still require their own
tests: `Outside the library's view` lists them.

## The unchecked boundaries

| # | Unchecked boundary: how it looks in your code | What is claimed | What to test |
|---|---|---|---|
| 1 | `declare`, `unfold`, `unfold_ending`, `forever`, `Slots::declare`, each with its `lawful_reasoning`; `FromIterator::seal` given `Sealed::unchecked(lawful_reasoning)` | a std iterator's contract; for `seal`, the builder's contract for what a hand fed it | that the source gives each item once, or that a repeat changes no answer. Where the claim declares an order, test that the order is stable. Where it declares an end, test that the source ends |
| 2 | `impl Faucet` / `impl IntoIterator` / `faucet_by_pull!` with `type Contract = ..` | your own source's contract (safe code) | as for boundary 1 |
| 3 | `impl MutatedBy` with `type Contract = ..` | your state's requirement: which items it takes, and what a refused item leaves in the state | the laws that requirement allows, in `Testing a state's requirement`. After `Err`, test the documented refusal behaviour. By default, the state holds what it held before the item. A state that takes part of a refused item documents that |
| 4 | `impl Machine` (`InputContract`, `YieldContract`), `impl BlackboxMachine`, `impl Tee` (`Left`, `Right`, `Provides`), `impl ContractMorphism` | your machine's requirement, and what it does to a contract | as for boundary 3, on the machine's steps |
| 5 | `impl HasUnit`, `Monoid`, `Plus`, `Times`, `OfNothing`; `From<T>` for a state used with `reduce` | the algebra: the unit changes nothing; merging is associative; the answer for no items is the right one | each law on a few values |
| 6 | `impl StableOrd`, `impl StableEq` | that equal items cannot be told apart; for `StableOrd`, also that the order comes from the content and is the same in every run | that equality does not depend on case, on normalisation, or on a field left out. For `StableOrd`, also that the order does not depend on addresses, insertion ids, or hash order |
| 7 | `impl Wysiwyg` by hand (the derive checks the fields; a hand impl does not) | that a `&` reference never shows a change, and that a copy shares nothing with the original | that no `Cell`, `RefCell`, `Rc` shared state and no static sits behind it |
| 7a | `impl Comonoid` by hand, or `impl Clone` (every `Clone` type is a `Comonoid`) | that `dup` gives two copies, and that each copy, with the other dropped, is the original (the counit laws). The copies may share state: two copies of an `Rc<Cell<..>>` show each other's changes | that each copy equals the original. Where a reader requires copies that share nothing, it requires `Wysiwyg` too: test that as boundary 7 |
| 8 | `impl Recursive` / `Holes` by hand (the derive rejects a hidden child) | that every child is listed | a tree with every variant |
| 9 | the library's own claims about std and the OS (`std_iters`'s table) | for example, the behaviour of a directory listing or of a channel | that your platform behaves as the table describes, where your answer depends on it |
| 10 | a collection's `into_std()`, std types, `from_std`, `from_unseen`, `Sealed::unchecked(lawful_reasoning)` | nothing: contracts end here (`Sealed::unchecked` reads arrivals in the order they come, for a std `Iterator` impl or a visitor) | code after this point is std code; test it as std code |
| 11 | `impl Clone` on your own source, or a derived `Clone` over a shared field (`Rc<RefCell<..>>`, a file or socket handle); `cycle` reads the clone | that the clone reads the same stream again from the point the original reached, under the same contract | clone it part-way, and read both to the end: the same items, in the order claimed. Where they differ, `cycle`'s later passes repeat other items, or end where its contract declares it never does |
| 12 | `impl Finite` by hand (the derive numbers a fieldless enum's variants; a hand impl does not) | `index(x) < N` and `from_index(index(x)) == x`: a table indexed by it has a cell for each value | the round trip on every value (`DfaMachine::tabulate` checks it once, and panics) |
| 13 | `Effects::recorded` and `Cached::new`, each with its `lawful_reasoning` (behind the `experimental` feature) | `Effects::recorded`: the log is a full record of the run. `Cached::new`: the world answers a query the same way each time, until a command on its resource runs | `Effects::recorded`: that `replay` of the log gives the live answer. `Cached::new`: that a query asked twice, with no command between, gets one answer from the world |
| 14 | `Debug` and `format!`: `{:?}` of a hashed map or set, or of a `Vec` with a weak contract, and any `String` made from it | nothing: this text is for people. `Debug` prints the items in storage order, and the `String` has the text contract again | that no program reads meaning back from such text: no parse of it, no search in it, no comparison of it. Search or compare the values, or collect into a `BTreeSet` before you print |

Boundary 14 is text. Every other unchecked boundary is either a claim (a call that takes a
`lawful_reasoning`) or a trait impl that names a contract or a law. This command finds them:

```text
rg '\bdeclare\b|Effects::recorded|Cached::new|\bunfold(_ending)?\b|\bforever\b|Sealed::unchecked|type (Contract|InputContract|YieldContract|Left|Right|Provides)\b|impl.*\b(StableOrd|StableEq|Wysiwyg|Comonoid|HasUnit|Monoid|Plus|Times|OfNothing|Recursive|Holes|Tee|Clone|Finite)\b|into_std' src/
```

For boundary 14, search for `{:?}`, `{:#?}` and `format!` where a program reads the text
back.

Boundaries 7 and 7a exist because Rust is affine: a value may be dropped, and it may not be copied
for free. Copying is therefore a capability, and `base::Comonoid` names it. A lawful copy,
one that keeps the counit laws, is unique where it exists (`Comonoid.dup-unique`).

## Testing a state's requirement (boundary 3)

A requirement declares which streams the state treats as equal. Test exactly that, by giving
the state its items directly, with no contracts involved:

| the requirement | test that these give the same state |
|---|---|
| `Idempotent` | `x` once, and `x` twice in a row |
| `AnyOrder` | `x, y` and `y, x` |
| `Per<AnyOrder, ConsistentOrder>` (keyed) | two keys' items interleaved differently, each key's own order kept |
| `RepeatsMatter, ConsistentOrder` | nothing to test: this requirement treats no two different streams as equal |

Each requirement names the structure its equations generate. `RepeatsMatter,
ConsistentOrder` generates the free monoid, which is the list: two streams are equal only
when they are the same list (`Square.list-corner`). `RepeatsMatter, AnyOrder` generates the
free commutative monoid, which is the bag: `xs ++ ys` equals `ys ++ xs`
(`Square.bag-corner`). `Idempotent, AnyOrder` generates the free semilattice, which is the
set: two streams are equal exactly when they have the same members (`Square.set-exact`).

`Square.list-corner` and `Square.set-exact` prove exactly which streams are equal.
`Square.bag-corner` proves only that two blocks commute. That the bag's classes are exactly
the multisets is argued, and so is that each structure is free. For the list,
`Action.feed-unique` proves the universal property in the form of an action.

The test below is written as an application is: the two lines at its top put `machines::mtd`
in place of std.

```rust
#![no_implicit_prelude]
use ::machines::mtd::prelude::*;
use ::machines::mtd::collections::BTreeSet;
use ::machines::mtd::convert::Infallible;
use ::machines::mtd::execution::*;

/// The ids seen. Repeats and order change nothing in this state.
#[derive(Debug, Default, PartialEq)]
struct Seen(BTreeSet<u32>);
impl HasUnit for Seen {
    fn unit() -> Self { Seen::default() }
}
impl MutatedBy<u32> for Seen {
    type Contract = Needs<Idempotent, AnyOrder, AnyEnding, AnyExit>; // the claim under test
    type Error = Infallible;
    fn try_eat(&mut self, x: u32) -> Result<(), Infallible> {
        self.0.insert(x);
        Ok(())
    }
}

// Give the state each item by hand: no stream, no contract, and nothing checked for you.
let fed = |items: &dyn Fn(&mut Seen)| { let mut s = Seen::unit(); items(&mut s); s };
assert_eq!(fed(&|s| s.eat(7)), fed(&|s| { s.eat(7); s.eat(7) }));             // Idempotent
assert_eq!(fed(&|s| { s.eat(7); s.eat(9) }), fed(&|s| { s.eat(9); s.eat(7) })); // AnyOrder
```

A count (`self.0 += 1`) fails the first line. Its claim `Idempotent` is false. The compiler
accepts that claim. This test rejects it.

## Outside the library's view

These are not unchecked boundaries in the contracts, and each one can still change an
answer:

* **Closures** passed to `map`, `filter`, `Mealy` and the rest. A closure can have a side
  effect, panic, read shared state (`Rc`, `Cell`, a static), or read another container by
  index. Its bound is `Fn`, so the library calls it through a shared reference. `Fn` does
  not prevent interior mutability: a `move` closure that owns a `Cell` keeps state between
  calls. The library requires separately that a closure's answers not depend on the arrival
  order. Clippy, with this crate's `clippy.toml`, rejects `Cell`, `RefCell`, `Mutex`, the
  atomics and `thread_local!`, and it does not see `Rc` or a type of another crate.
* **Steps that reach past their state.** A `MutatedBy` or `Machine` step may read a
  static, a `thread_local!`, or a cell its machine holds. Every other step can reach that
  too. Two such states in a `Pair` then show the order of arrival, though each one is
  lawful alone. The tests of boundary 3 feed one state alone, so they do not find this.
  The library bounds what it copies or splits between two states (`Wysiwyg`), and no bound
  sees a static.
* **Floats in your own states.** Float addition gives a different answer in a different
  order, so a float total does not meet `AnyOrder`. The library's `Sum` rejects floats. Your
  own `Mean` rejects them only where you make it.
* **Loops you write by hand.** The compiler checks nothing inside them, and `machines-lint`
  finds them.
* **Time, input, output and other threads.** A contract declares only what it names about
  these.

## What not to test

* Whether a stream may meet a consumer. The compiler checks that.
* The library's own states, sources and machines. The library's tests cover them. `agda/`
  proves each law that the documentation cites by name. The documentation marks the other
  laws as argued or tested, such as those of `Product` and the category and arrow laws of
  machines.
