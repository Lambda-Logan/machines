# `plan!`: straight-line code compiled to a machine whose state is data

Built on `effects-proto` (prototype; the crate itself is unchanged, b75f54d). Marks:
**[ran]** executed, **[read]** source read, **[argued]** reasoning only.

## The interface

Four ideas, each a universal construction rather than a control primitive.

| you write | what it is | what it guarantees |
|---|---|---|
| `query` / `command` on each protocol line | whether an operation commutes | queries are in flight together; a command starts only when everything asked before it is answered, and nothing after it starts until it is |
| `let a = ask!(A(..)); let b = ask!(B(..));` | a product, when neither uses the other's answer | both in flight at once; answers taken in the order written, so arrival order cannot be seen |
| `let xs = each!(items, \|i\| R(i));` | traverse | every request in flight at once; answers in the order of the items |
| `match first!(a, b) { Left(x) => .., Right(y) => .. }` | a sum | the one form that sees arrival order; it makes the plan `Strict`, so the types demand a recorded run |

Also: `call!(plan(args))` for a sub-plan (and recursion, since there are no loops), and
`spawn!` to start a request that a later `first!` will race.

```rust
protocol! {
    pub enum Req; pub enum Got;
    pub trait Shop {
        query   Price(Price) -> u64 = price;
        query   Stock(Stock) -> bool = stock;
        command Charge(Charge) -> Result<ChargeId, Fail> = charge;
    }
}
plan! {
    pub fn price_order(skus: Vec<u32>) -> (u64, bool) in Req, Got {
        let in_stock = ask!(Stock(skus[0]));
        let prices = each!(skus, |s| Price(s));
        (prices.iter().sum(), in_stock)
    }
}
```

The race, as a sum:

```rust
match first!(timer, quotes) {
    Either::Left(_) => best,
    Either::Right((s, price)) => { let better = ..; call!(collect(timer, quotes, better)) }
}
```

## How it is built

* **The transform** is core.async's `go`, narrowed **[read: `impl/go.clj` at 8e6e382]**:
  only the control flow around a wait is rewritten; everything else is kept as written.
* **Independence** is a rewrite before that: consecutive `let`s bound to `ask!` or `each!`
  that do not mention each other's names are started together, then waited for in order.
* **Commands** are ordered at run time by the plan's context, from a constant that
  `protocol!` puts on each request type. The macro never needs to know which is which.
* **Observability**: each place a plan waits is labelled in the user's words, and the graph
  of those places is a constant, known before the plan runs.
* A shadow copy of the body is type-checked as ordinary Rust, so errors point at user code.

## What ran

25 tests and 5 doctests (4 `compile_fail`, error codes checked); clippy clean.

| law | witness |
|---|---|
| Independent asks are in flight together | pricing 8 lines + 1 stock check: 9 requests before any answer; 100 ms of virtual time at 100 ms each, not 900 |
| A dependent ask waits | `chained`: one request, then one more after the first answer |
| `each!` is a product | same answer on 300 schedules; never slower than its slowest request |
| Commands reach the world in the order written | a bin that answers newest-first and runs the effect only then: `(0, 1)` every time; a query after a command sees its effect; a command after a query waits for it |
| A command wrongly declared a query is caught by running both orders | the same plan under the same bin gives `(1, 0)` |
| The checkout, one order under every fault plan (279,936) | the plan agrees with the hand-written machine and the `async fn` on every outcome and every ledger |
| 40 orders, random faults, 100 schedules | same outcomes; books kept |
| A copy of a plan's state between any two steps resumes | same end, 5 fault plans, every step |
| The quote race with `first!`, 500 seeds | same answer and same stopping time as the machine; replays from its log |
| A plan that races, run without a log | refused (E0277) with the crate's own order message |
| A stalled plan says where and what | `at: "charge = ask!(Charge), line 387"`, `waiting_on: [Charge(order 3)]` |
| The graph before running | after the charge step: ship, a status check, or a release (asserted) |

What a suspended checkout says **[ran]**:

```
at: ship = call!(ship_tries), line 396 > ask!(Ship), line 421
waiting on: [Ship(Ship(OrderId(7), HoldId(7)))]
```

The pricing plan's graph, from `dot("price_order", price_order::STEPS)` **[ran]**:

```
start -> "in_stock = ask!(Stock), line 33" -> "prices = each!(Price), line 34" -> done
```

## Sizes

| | lines |
|---|---|
| pricing plan (fan-out, in line order) | 5 |
| quote race, both plans | 32 |
| checkout policy as plans | 62 (`async fn`: 59; hand-written table: 66) |
| the macro | 1,381 |

## What is still a wall

1. **No generic plans.** The checkout has five near-identical retry plans, because a plan
   cannot take a closure (its state is data) and the macro has no generics yet. Macro work,
   not a limit of Rust **[argued]**.
2. **`query` is a claim nothing proves.** A wrong tag silently reorders effects. The defence
   is the test above: run the plan under a bin that reverses order. It is not automatic.
3. **Commands are a full barrier.** Two commands to unrelated services are still put in
   order. Finer grain (commands that commute with each other) is not expressed.
4. **Independence is found only among consecutive `let`s.** An ask after an unrelated
   plain statement is not hoisted over it, because the macro cannot know the statement is
   pure.
5. **Sub-plans run one at a time inside a plan.** `each!` takes requests, not plans; many
   plan instances at once is what `Plans` is for.
6. **`first!` is binary**, and its sides are handles from `spawn!`: racing is the one place
   handles show.
7. **Values kept across a wait need a written type** unless the wait itself gives the type
   (three in the checkout, none in pricing). No `?`; `plan!` sits at module level.
8. **No cancellation** of what a decided race leaves running. **Performance is unmeasured.**
