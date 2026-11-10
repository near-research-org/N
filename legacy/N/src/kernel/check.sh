#!/bin/sh
# The kernel's gate: Bend checks every law, nothing is assumed, and the compiler reads N files right.
set -eu
cd "$(dirname "$0")"
BEND="${BEND:-$HOME/.bend/bin/bend}"
fail() { echo "FAIL: $1"; exit 1; }
PURE="N.bend LAWS.bend PROOF.bend Read.bend"

grep -n '@unsafe' $PURE main.bend && fail "@unsafe skips Bend's termination check"
grep -nE '^def [A-Za-z0-9_.]+\?\(' $PURE main.bend && fail "a def?( skips Bend's termination check"
grep -n '^law ' N.bend Read.bend main.bend && fail "claims go in LAWS.bend"
grep -nE '\b(F32|File|Socket|Listener|Window|Audio|Chan)\.' $PURE && fail "uses a part of Base that rests on open laws"

out=$("$BEND" PROOF.bend 2>&1 | grep -v 'is available' || true)
echo "$out"
[ "$out" = "All terms check." ] || fail "Bend did not accept every law"
laws=$(grep -c '^law ' LAWS.bend)
proofs=$(grep -cE '^def L\.' PROOF.bend)
[ "$laws" = "$proofs" ] || fail "$laws laws but $proofs proofs"
echo "ok: $laws laws, each proved; no axioms, no @unsafe"

"$BEND" main.bend test/holds.n > /dev/null 2>&1 || fail "a claim in test/holds.n does not hold"
tmp=$(mktemp)
for f in test/fails.n test/unread.n; do
  "$BEND" main.bend "$f" > "$tmp" 2>&1 && fail "$f was accepted"
  grep -q '^✓' "$tmp" && fail "a line of $f was accepted"
done
echo "ok: the compiler accepts test/holds.n and rejects every line of test/fails.n and test/unread.n"
