# Where to test: the unchecked boundaries

When a stream meets a consumer, the compiler compares what the stream declares against what
the consumer requires. A contract declares four clauses: repeats, order, ending and early
exit. Where every declaration and every requirement is true, a program that compiles gives
an answer that does not depend on anything the contracts leave open.

A contract is a set of equations on sequences, not a convention. A state may claim a
contract exactly when its step keeps that contract's equations (`Square.exact`), and a state
is a monoid action: folding two streams in turn equals folding their chain
(`Action.feed-++`).

<!-- ste-exception(10): README.md's front page carries this sentence word for word, and the two pages must agree. -->
**The loss.** The failure this guards against is a wrong answer that looks right: an answer
that quietly depended on the arrival order, on an item that was sent twice, or on a stream
that ended early.

**The action.** Test every declaration that the compiler does not check.

**The test.** The table in `The unchecked boundaries` states what to test at each one.

The compiler does not look inside a claim. It accepts the reason string as written, so a
false claim compiles and gives a wrong answer. Each place that holds a declaration the
compiler cannot check is an unchecked boundary. Between two unchecked boundaries the compiler
checks every pair, so your tests belong at the boundaries and nowhere else.

## The unchecked boundaries

| # | Unchecked boundary: how it looks in your code | What is claimed | What to test |
|---|---|---|---|
| 1 | `declare`, `unfold`, `unfold_ending`, `forever`, `Slots::declare`, each with its `lawful_reasoning` | a std iterator's contract | that the source gives each item once (or that a repeat changes no answer), in a stable order where the claim states one, and ends where the claim states it ends |
| 2 | `impl Faucet` / `impl IntoIterator` / `faucet_by_pull!` with `type Contract = ..` | your own source's contract (safe code) | as for boundary 1 |
| 3 | `impl MutatedBy` with `type Contract = ..` | your state's requirement: which items it takes, and that a rejected item leaves the state unchanged | the laws that requirement allows, in `Testing a state's requirement`; after `Err`, the state holds what it held before the item |
| 4 | `impl Machine` (`InputContract`, `YieldContract`), `impl BlackboxMachine`, `impl Tee` (`Left`, `Right`, `Provides`), `impl ContractMorphism` | your machine's requirement, and what it does to a contract | as for boundary 3, on the machine's steps |
| 5 | `impl HasUnit`, `Monoid`, `Plus`, `Times`, `OfNothing`; `From<T>` for a state used with `reduce` | the algebra: the unit changes nothing; merging is associative; the answer for no items is the right one | each law on a few values |
| 6 | `impl StableOrd`, `impl StableEq` | that equal items cannot be told apart; for `StableOrd`, also that the order comes from the content and is the same in every run | that equality does not depend on case, on normalisation, or on a field left out; that the order does not depend on addresses, insertion ids, or hash order |
| 7 | `impl Wysiwyg` or `Comonoid` by hand (the derive checks the fields; a hand impl does not) | that a `&` reference never shows a change, and that a copy shares nothing with the original | that no `Cell`, `RefCell`, `Rc` shared state and no static sits behind it |
| 8 | `impl Recursive` / `Holes` by hand (the derive rejects a hidden child) | that every child is listed | a tree with every variant |
| 9 | the library's own claims about std and the OS (`std_iters`'s table) | for example, the behaviour of a directory listing or of a channel | that your platform behaves as the table states, where your answer depends on it |
| 10 | a collection's `into_std()`, std types, `from_std`, `from_unseen`, `Sealed::unchecked(lawful_reasoning)` | nothing: contracts end here (`Sealed::unchecked` reads arrivals in the order they come, for a std `Iterator` impl or a visitor) | code after this point is std code; test it as std code |
| 11 | `impl Clone` on your own source, or a derived `Clone` over a shared field (`Rc<RefCell<..>>`, a file or socket handle); `cycle` reads the clone | that the clone reads the same stream again from the point the original reached, under the same contract | clone it part-way, and read both to the end: the same items, in the order claimed. Where they differ, `cycle`'s later passes repeat other items, or end where its contract states it never does |
| 12 | `impl Finite` by hand (the derive numbers a fieldless enum's variants; a hand impl does not) | `index(x) < N` and `from_index(index(x)) == x`: a table indexed by it has a cell for each value | the round trip on every value (`DfaMachine::tabulate` checks it once, and panics) |

Every unchecked boundary is either a claim (a call that takes a `lawful_reasoning`) or a
trait impl that names a contract or a law. This command finds them:

```text
rg '\bdeclare\b|\bunfold(_ending)?\b|\bforever\b|Sealed::unchecked|type (Contract|InputContract|YieldContract|Left|Right|Provides)\b|impl.*\b(StableOrd|StableEq|Wysiwyg|Comonoid|HasUnit|Monoid|Plus|Times|OfNothing|Recursive|Holes|Tee|Clone|Finite)\b|into_std' src/
```

Boundary 7 exists because Rust is affine: a value may be dropped, and it may not be copied
for free. Copying is therefore a capability. `base::Comonoid` names that capability, and the
capability is unique where it exists (`Comonoid.dup-unique`).

## Testing a state's requirement (boundary 3)

A requirement states which streams the state treats as equal. Test exactly that, by giving
the state its items directly, with no contracts involved:

| the requirement | test that these give the same state |
|---|---|
| `Idempotent` | `x` once, and `x` twice in a row |
| `AnyOrder` | `x, y` and `y, x` |
| `Per<AnyOrder, ConsistentOrder>` (keyed) | two keys' items interleaved differently, each key's own order kept |
| `RepeatsMatter, ConsistentOrder` | nothing to test: this requirement treats no two different streams as equal |

Each requirement names the free structure its equations generate. `RepeatsMatter,
ConsistentOrder` generates the free monoid, which is the list (`Square.list-corner`).
`RepeatsMatter, AnyOrder` generates the free commutative monoid, which is the bag
(`Square.bag-corner`). `Idempotent, AnyOrder` generates the free semilattice, which is the
set (`Square.set-corner`).

```rust
use machines::machines::{HasUnit, InfalliblyMutatedBy, MutatedBy};
use machines::execution::*;
use core::convert::Infallible;

/// The ids seen. Repeats and order change nothing in this state.
#[derive(Debug, Default, PartialEq)]
struct Seen(std::collections::BTreeSet<u32>);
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
  index. Its bound is `Fn`, which rules out state of its own and nothing more.
* **Floats in your own states.** Float addition gives a different answer in a different
  order, so a float total does not meet `AnyOrder`. The library's `Sum` rejects floats. Your
  own `Mean` rejects them only where you make it.
* **Loops you write by hand.** The compiler checks nothing inside them, and `machines-lint`
  finds them.
* **Time, input, output and other threads.** A contract states only what it names about
  these.

## What not to test

* Whether a stream may meet a consumer. The compiler checks that.
* The library's own states, sources and machines. They are tested here, and the laws they
  rest on are proved in `agda/`.
