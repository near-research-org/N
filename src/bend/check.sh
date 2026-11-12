#!/bin/sh
set -eu

cd "$(dirname "$0")"
BEND="${BEND:-$HOME/.bend/bin/bend}"

PURE="FTN.bend LAWS.bend PROOF.bend Read.bend Emit.bend"

# 1. Soundness gates on Bend 2 kernel sources (modeled on Near/N/src/kernel/check.sh)
! grep -n '@unsafe' $PURE main.bend
! grep -nE 'def [A-Za-z0-9_.]+\?\(' $PURE main.bend
! grep -n '^law ' FTN.bend PROOF.bend Read.bend Emit.bend main.bend
! grep -nE '\b(F32|File|Socket|Listener|Window|Audio|Chan)\.' $PURE

# 2. Total proof verification of LAWS.bend + PROOF.bend
proof_out="$("$BEND" PROOF.bend | grep -v 'is available' | tr -d '\r')"
test "$proof_out" = "All terms check."
test "$(grep -c '^law ' LAWS.bend)" -eq "$(grep -cE '^def L\.' PROOF.bend)"

# 3. Total type & termination check of CLI + transpiler
main_check="$("$BEND" main.bend --check-only | grep -v 'is available' | tr -d '\r')"
test "$main_check" = "All terms check."

# 4. Behavioral checks on holds.n, fails.n, unread.n
"$BEND" main.bend test/holds.n

out="$("$BEND" main.bend test/fails.n || true)"
printf '%s\n' "$out"
test "$(printf '%s\n' "$out" | grep -c '^✓' || true)" -eq 0
! "$BEND" main.bend test/fails.n >/dev/null 2>&1
! "$BEND" main.bend transpile test/fails.n >/dev/null 2>&1

out="$("$BEND" main.bend test/unread.n || true)"
printf '%s\n' "$out"
test "$(printf '%s\n' "$out" | grep -c '^✓' || true)" -eq 0
! "$BEND" main.bend test/unread.n >/dev/null 2>&1
! "$BEND" main.bend transpile test/unread.n >/dev/null 2>&1

echo "Bend 2 FTN kernel & transpiler checks passed."
