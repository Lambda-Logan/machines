# Where to test: the seams

When a stream meets a consumer, the compiler checks that what the stream promises
(its contract: whether repeats matter, order, ending, early exit) is enough for what the
consumer needs. If every promise and every need is true, a program that compiles gives an
answer that does not depend on anything the contracts leave open.

**The loss** this guards against: a wrong answer that looks right, because it quietly
depended on arrival order, a resent item, or a stream that ended early.

**The hazard** that remains: a promise or a need that is *false*. The compiler cannot see
inside a claim; it takes the claim on trust. Those places are the seams. Between seams,
everything is checked, so your testing belongs at the seams and nowhere else.

## The seams

| # | Seam: how it looks in your code | What is claimed | What to test |
|---|---|---|---|
| 1 | `declare`, `unfold`, `unfold_ending`, `forever`, `Slots::declare`, each with its `lawful_reasoning` | a std iterator's contract | the source really gives each item once (or that a repeat means nothing), in a stable order (if claimed), and ends (if claimed) |
| 2 | `impl Faucet` / `impl IntoIterator` / `faucet_by_pull!` with `type Contract = ..` | your own source's contract (safe code) | as for 1 |
| 3 | `impl MutatedBy` with `type Contract = ..` | your state's need: what it can take; and that a refused item was not eaten | the laws that need allows (below); after `Err`, the state is as it was before the item |
| 4 | `impl Machine` (`InputContract`, `YieldContract`), `impl BlackboxMachine`, `impl Tee` (`Left`, `Right`, `Provides`), `impl ContractMorphism` | your machine's need, and what it does to a contract | as for 3, on the machine's steps |
| 5 | `impl HasUnit`, `Monoid`, `Plus`, `Times`, `OfNothing`; `From<T>` for a state used with `reduce` | algebra: the unit changes nothing; merging is associative; the answer for no items is the right one | each law on a few values |
| 6 | `impl StableOrd`, `impl StableEq` | equal means "cannot be told apart"; for `StableOrd`, also: the order comes from the content and is the same in every run | equality is not up to case, normalization or a field left out; the order is not addresses, insertion ids, or hash order |
| 7 | `impl Wysiwyg` or `Comonoid` by hand (the derive checks fields; a hand impl does not) | nothing seen through `&` changes; a copy is independent | no `Cell`, `RefCell`, `Rc` shared state, or statics behind it |
| 8 | `impl Recursive` / `Holes` by hand (the derive refuses hidden children) | every child is listed | a tree with every variant |
| 9 | the library's own claims about std and the OS (`std_iters`'s table) | e.g. a directory listing's or a channel's behaviour | that your platform behaves as the table says, if your answer depends on it |
| 10 | a collection's `into_std()`, std types, `from_std`, `from_unseen`, `Sealed::unchecked(lawful_reasoning)` | nothing: contracts end here (`Sealed::unchecked` reads arrivals as they come, for a std `Iterator` impl or a visitor) | code after this point is std code; test it as such |
| 11 | `impl Clone` on your own source, or a derived `Clone` over a shared field (`Rc<RefCell<..>>`, a file or socket handle); `cycle` reads the clone | a clone is another reading of the stream from where it stands: the same items, with the same contract | clone it part-way, read both to the end: the same items, in the order claimed. If not, `cycle`'s later passes repeat something else, or end where its contract says it never does |
| 12 | `impl Finite` by hand (the derive numbers a fieldless enum's variants; a hand impl does not) | `index(x) < N` and `from_index(index(x)) == x`: a table indexed by it has a cell for each value | the round trip on every value (`DfaMachine::tabulate` checks it once, and panics) |

Every seam is either a claim (a call that takes a `lawful_reasoning`), or a trait impl that names a contract or a law. To find them:

```text
rg '\bdeclare\b|\bunfold(_ending)?\b|\bforever\b|Sealed::unchecked|type (Contract|InputContract|YieldContract|Left|Right|Provides)\b|impl.*\b(StableOrd|StableEq|Wysiwyg|Comonoid|HasUnit|Monoid|Plus|Times|OfNothing|Recursive|Holes|Tee|Clone|Finite)\b|into_std' src/
```

## Testing a state's need (seam 3)

A need says which streams the state treats as equal. Test exactly that, by feeding the
state directly, with no contracts involved:

| the need says | test that these give the same state |
|---|---|
| `Idempotent` | `x` once, and `x` twice in a row |
| `AnyOrder` | `x, y` and `y, x` |
| `Per<AnyOrder, ConsistentOrder>` (keyed) | two keys' items interleaved differently, each key's own order kept |
| `RepeatsMatter, ConsistentOrder` | nothing to test: it trusts nothing |

```rust
use machines::machines::{HasUnit, InfalliblyMutatedBy, MutatedBy};
use machines::execution::*;
use core::convert::Infallible;

/// The ids seen: repeats and order mean nothing to it.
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

// Feed the state by hand: no stream, no contract, nothing checked for you.
let fed = |items: &dyn Fn(&mut Seen)| { let mut s = Seen::unit(); items(&mut s); s };
assert_eq!(fed(&|s| s.eat(7)), fed(&|s| { s.eat(7); s.eat(7) }));             // Idempotent
assert_eq!(fed(&|s| { s.eat(7); s.eat(9) }), fed(&|s| { s.eat(9); s.eat(7) })); // AnyOrder
```

A count (`self.0 += 1`) fails the first line. Its claim `Idempotent` is false. The compiler
would have let it through. This test catches it.

## Outside the library's view

These are not seams in the contracts, but they can still change an answer:

* **Closures** passed to `map`, `filter`, `Mealy`, ...: side effects, panics, shared state
  (`Rc`, `Cell`, statics), or reading another container by index. They are `Fn`, which rules
  out state of their own and nothing more.
* **Floats in your own states.** Float addition gives different results in different
  orders, so a float total does not really meet `AnyOrder`. The library's `Sum` refuses
  floats; your own `Mean` will not unless you make it.
* **Loops you write by hand**: the compiler checks nothing in them (`machines-lint` finds them).
* **Time, I/O and other threads**, beyond what a contract says about them.

## What not to test

* That a stream may meet a consumer. The compiler did that.
* The library's own states, sources and machines. They are tested here, and the laws they
  rest on are proved in `agda/`.
