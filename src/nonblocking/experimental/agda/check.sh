#!/bin/sh
# Checks the effects formalization against the crate's own Agda (`agda/` at the crate root),
# which it imports: Prelude, Square, Lattice, Behaviour, Meet, Keyed. Builtins only; the
# standard library is not imported. The interface files it writes (here, and beside the
# crate's files it imports) are removed at the end; ones that were there before are kept.
# Exits non-zero on any failure.
cd "$(dirname "$0")" || exit 1
export LC_ALL=C.UTF-8
CRATE_AGDA=../../../../agda
bad=0
stamp=$(mktemp)
agda --version
for f in Base Ordered Spine Plans Race Tuners Cancel Poly Defun; do
  echo "\$ agda --safe --without-K -i $CRATE_AGDA -i . $f.agda"
  if agda --safe --without-K -i "$CRATE_AGDA" -i . "$f.agda"; then echo "ok $f"; else echo "FAIL $f"; bad=$((bad+1)); fi
done
if grep -nE 'postulate|\{!|TERMINATING|NON_TERMINATING|NO_POSITIVITY|primTrustMe|type-in-type|--allow-unsolved|--cubical|--guardedness|--sized' *.agda; then
  echo "UNSAFE TEXT FOUND"; bad=$((bad+1))
fi
find . "$CRATE_AGDA" -maxdepth 1 -name '*.agdai' -newer "$stamp" -delete; rm -f "$stamp"
echo "$bad failed"
[ "$bad" = 0 ]
