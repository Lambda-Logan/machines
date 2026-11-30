# affine-cat / ztd: state and decisions (branch `decided`, head 9855497)

Witnessed at 9855497: checks.sh all green (14 test groups, clippy std/no_std, doc, MSRV 1.80,
ztd-lint); agda/check.sh 42 ok; all 14 port workspaces pass (1,570 in the 8 older ones;
remake4: adler2 21, semver 45, strsim 120, shlex 21, humantime 51, csv-core 111).

## Contracts (four clauses, each a lattice)
- `Execution<Idempotence, Consistency, Finiteness, ExitPolicy>`; `Satisfies` per clause.
- Finiteness: a set of behaviours over {ends, stalls, never}; accepted when ⊆ the need's set.
  AlwaysEnds {ends}, EndsOrStalls {ends, stalls} (= `Ends`), NeverEnds {never} (a need: servers),
  NeverStalls, StallsOrEndless, AlwaysStalls, AnyEnding (all), Refused (∅). `MayEnd` is gone.
- Exit: two bits, truncatable × whole. Given: CanExitEarly, MustFinish, SoFar (what has arrived
  so far), AnyExit. Needs: AnyExit, MustFinish (refuses SoFar), CanExitEarly, EveryPrefix.
- Adapters declare one relation on atoms; `Provides` = image, `Requires` = universal preimage
  (a Galois connection, proved in agda/Lattice). A fold = machine then reader-to-the-end: two
  plain meets. `Pair` stops when both parts stop.
- `Stutters` names Idempotent × ConsistentOrder ([2,2,87]==[2,87,87,87]); block replay
  (at-least-once redelivery) is NOT stuttering and has no contract yet.
- `StableEq` on hashed keys; `StableOrd = Ord + StableEq`.
- `from_std` gives each std iterator type its contract (StdContract); `from_unseen` for others.

## API decisions
- `fold::<S>()`, `scan::<S>()`: no argument, the type's unit. `fold_from(seed)`,
  `scan_from(seed)`: a value. `fold(seed)`, `fold_wrapped` removed; `m.or_none()`.
- `fold::First`/`Last` are summaries (per key, First stops early); `TakeFirst`/`xs.first()` reads.
- `until_err`: one method (Compose's) on streams and machines.
- A Vec is mutated with `eat`; `Extend`, `append`, `extend_from_slice` gone; clippy refuses std
  collections.
- `start_at(state)` → `StartAt` (a BlackboxMachine and a Machine); `Pulled(b)` pulls a blackbox
  (yield contract `Stops`); `pump_into` takes the fold's bound.
- DfaMachine v3: `DfaMachine<I, S, Y, F>`, `Finite` + derive, `tabulate(start, step, done)`,
  `of(&m, start)`, classes derived; run eating on `StartAt<DfaMachine>`. Agda: agda/Dfa.agda.

## Open (owner)
- Finiteness may/must rule (agreed in principle): a fold needing the whole stream is refused
  exactly when `ends` is impossible; exact encoding from agda/MayMust (list of sets to meet + set
  to stay inside). Consequence to confirm: `vec.cycle().count()` accepted (ends only if empty).
- Agda-found Rust bugs not yet fixed: stop relation (endless input → should include never);
  EachKey/EachSide lanes pull keyed needs back wrongly (each_key(Server) over endless accepted);
  Interleaved (tee) minor; docs: Plain is not top; chain reason incomplete.
- Other methods taking a value: `try_fold(state)`, `fold_with_default`, cata `Recursive::fold`.
- csv read_field 1.4x after DfaMachine v3 (run fold not inlined); segments deferred.
- G2-adjacent: B1 writable! vs eat; B4 Tee's second morphism; U3 bare E0599 on until_err.
- Awaitable/Process (variable-rate push/pull machines): designed, ON HOLD.
- Names: `Seq`, crate rename "loopless", `Plain` vs `List`.

## Design docs (delivered as files; sources in /root/wt on the work machine)
dfa-design-v2, bounds-audit, hack-audit, lattice-prior-work, dfa-runtime (verdict: good as a
sans-IO pattern, not as an executor), agda-report, awaitable-design.
