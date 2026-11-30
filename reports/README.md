# Reports

This directory holds development reports. They are a historical record, not
documentation for the library. Each one describes the project at the date it
was written, and no report is updated afterwards.

**Do not read these reports to learn the library.** They name an earlier API,
and some of their conclusions are now wrong. To learn the library, read
`README.md`, then `docs/rewriting.md`, then `HAZARDS.md`.

Every report predates the rename from `affine-cat` to `machines`, so each one
names the crate `affine-cat` and the module path `affine_cat::`. The reports
keep the old name, because changing it would misquote the record.

| Report | What it concluded | Status |
|---|---|---|
| `ports-round4-findings.md` | The decided state of the contract API, with the four clauses and the open questions. | The clearest short statement of the contract lattice. Its open items are stale: the crate rename is settled, and the crate is now `machines`. |
| `spreadsheet-on-ztd-report.md` | A 3,267-line spreadsheet engine works on the library. Every bug that mattered was in a claim the compiler cannot check. | The one end-to-end account of building an application on the library. It cites a `sheet/` directory that this repository does not contain. |
| `effects-ports-report.md` | When a data-shaped state machine beats an `async fn`, and when it loses. | Its verdict is sound and is the best short answer to "machines or async?". Its wall 2 is now resolved by the tape gate. |
| `plan-macro-report.md` | `plan!` compiles straight-line code with waits into a state machine whose state is plain data. | Its interface table is a good short explanation of `plan!`. Its walls 1 and 8 describe limits that the module no longer has. |
| `into-channel-proposals.md` | Proposed an `into_channel` design, and measured the cost of each channel shape. | Abandoned. The design that shipped is `Effects` with `plan!`. The performance table is the only published cost data for the channel shapes. |

Six further reports were removed, because a corrected copy of each is in the
tree. The successors are in `src/nonblocking/experimental/docs/`:
`PRIOR-WORK.md`, `MVC.md`, `AGDA.md` and `DESIGN.md`. `AGDA.md` matters most:
the report it replaces lists ten design faults as open, and `AGDA.md` records
that nine of the ten are fixed.
