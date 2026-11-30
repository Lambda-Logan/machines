#!/bin/sh
# Checks every file of the corpus from scratch, as the README says. Exits non-zero on a failure.
cd "$(dirname "$0")"
export LC_ALL=C.UTF-8
STDLIB=/usr/share/agda-stdlib
rm -rf _build; find . -name '*.agdai' -delete
ok=0; bad=0
for f in FoldEnv Hylo AbsorbEnv Order Machine TwoAbsorb ScopedAbsorb GapClock FinishPair; do
  if agda --safe -i "$STDLIB" -i . "$f.agda" >/dev/null 2>&1; then echo "ok   $f"; ok=$((ok+1)); else echo "FAIL $f"; bad=$((bad+1)); fi
done
for f in Comonoid FoldScan Summaries ExitPolicy Push Yoneda YonedaAlg Concurrent Events Outstanding Square Kleisli Prelude Action Segments Meet TryFeed Cayley Updates Unit PushFeed TreeFold Slots Holes Keyed Sorted FirstSeen Dfa Lattice Behaviour MayMust Couplings; do
  if agda --safe --without-K -i "$STDLIB" -i . "$f.agda" >/dev/null 2>&1; then echo "ok   $f"; ok=$((ok+1)); else echo "FAIL $f"; bad=$((bad+1)); fi
done
if agda --safe --cubical --guardedness -i "$STDLIB" -i . MooreComonad.agda >/dev/null 2>&1; then echo "ok   MooreComonad"; ok=$((ok+1)); else echo "FAIL MooreComonad"; bad=$((bad+1)); fi
grep -lE "^ *postulate|\{!|TERMINATING|NO_POSITIVITY|primTrustMe|type-in-type" *.agda && echo "UNSAFE TEXT" 
echo "$ok ok, $bad failed"
rm -rf _build; find . -name '*.agdai' -delete
[ "$bad" = 0 ]
