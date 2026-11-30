# `nonblocking::experimental`: docs

| file | what it is |
|---|---|
| `DESIGN.md` | The design as built: pieces, kinds and resources, the one loop, letting go of requests, `each!` with a fold, the term and the machine, generic plans; each law with the test that witnesses it; known limits. Start here. |
| `AGDA.md` | What the Agda in `../agda/` proves, assumes and refutes, with its transcript; and how each design flaw it found was resolved. |
| `PRIOR-WORK.md` | The prior work, in one synthesis: Hydro, Kammar–Plotkin's three properties, ApplicativeDo, what nobody was found to have proved. |
| `prior/` | The four deep-reading reports behind it, and the first survey, with their ledgers of what was read. |
| `MVC.md` | Gabriella Gonzalez's `mvc` read from the source: what it can teach this module, what was built from it, and its walls here. |

To run what the docs cite:

```sh
cargo test --release --features experimental --test 'experimental_*'
cargo test --features experimental --doc nonblocking::experimental
cargo run --release --features experimental --example experimental_checkout
src/nonblocking/experimental/agda/check.sh
```
