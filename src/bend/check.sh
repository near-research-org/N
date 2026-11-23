#!/bin/sh
set -eu

cd "$(dirname "$0")"
BEND="${BEND:-$HOME/.bend/bin/bend}"

PURE="FTN.bend LAWS.bend PROOF.bend Read.bend Emit.bend Canonical.bend UnicodeLetters.bend"

# 1. Soundness gates on historical kernel and canonical frontend sources
! grep -n '@unsafe' $PURE main.bend
! grep -nE 'def [A-Za-z0-9_.]+\?\(' $PURE main.bend
! grep -n '^law ' FTN.bend PROOF.bend Read.bend Emit.bend Canonical.bend UnicodeLetters.bend main.bend
! grep -nE '\b(F32|File|Socket|Listener|Window|Audio|Chan)\.' $PURE
# The old binary kernel excludes tau. The canonical language requires it.
! grep -n 'τ' FTN.bend LAWS.bend PROOF.bend Read.bend

# 2. Binary N3D v1 magic & non-UTF-8 gate on .n corpus (and UTF-8 text fixture check)
python3 - <<'PY'
from pathlib import Path

MAGIC = b"\x89N3D\x01"
for rel in ("../lean/FTN.n", "test/holds.n", "test/fails.n"):
    raw = Path(rel).read_bytes()
    assert raw[:5] == MAGIC, f"{rel}: bad N3D v1 magic {raw[:5]!r}"
    try:
        raw.decode("utf-8")
    except UnicodeDecodeError:
        pass
    else:
        raise AssertionError(f"{rel}: unexpectedly decoded as UTF-8 text")

unread_raw = Path("test/unread.n").read_bytes()
assert unread_raw[:5] != MAGIC, "test/unread.n must be a non-N3D text fixture"
unread_raw.decode("utf-8")
PY

# 3. Total proof verification of LAWS.bend + PROOF.bend
proof_out="$("$BEND" PROOF.bend | grep -v 'is available' | tr -d '\r')"
test "$proof_out" = "All terms check."
test "$(grep -c '^law ' LAWS.bend)" -eq "$(grep -cE '^def L\.' PROOF.bend)"

# 4. Total type & termination check of pure reader/emitter + CLI entrypoint
read_check="$("$BEND" Read.bend --check-only | grep -v 'is available' | tr -d '\r')"
test "$read_check" = "All terms check."
emit_check="$("$BEND" Emit.bend --check-only | grep -v 'is available' | tr -d '\r')"
test "$emit_check" = "All terms check."
main_check="$("$BEND" main.bend --check-only | grep -v 'is available' | tr -d '\r')"
case "$main_check" in
  "All terms check"*) ;;
  *) echo "$main_check" >&2; exit 1 ;;
esac
for module in Canonical.bend UnicodeLetters.bend; do
  canonical_check="$("$BEND" "$module" --check-only | grep -v 'is available' | tr -d '\r')"
  test "$canonical_check" = "All terms check."
done

# 5. Behavioral checks on binary holds.n, binary fails.n, and UTF-8 text unread.n
"$BEND" main.bend legacy-check test/holds.n

out="$("$BEND" main.bend legacy-check test/fails.n || true)"
printf '%s\n' "$out"
test "$(printf '%s\n' "$out" | grep -c '^✗' || true)" -ge 1
test "$(printf '%s\n' "$out" | grep -c '^✓' || true)" -eq 0
test "$(printf '%s\n' "$out" | grep -c '^?' || true)" -eq 0
! "$BEND" main.bend legacy-check test/fails.n >/dev/null 2>&1
! "$BEND" main.bend legacy-transpile test/fails.n >/dev/null 2>&1

out="$("$BEND" main.bend legacy-check test/unread.n || true)"
printf '%s\n' "$out"
test "$(printf '%s\n' "$out" | grep -c '^?' || true)" -ge 1
test "$(printf '%s\n' "$out" | grep -c '^✓' || true)" -eq 0
test "$(printf '%s\n' "$out" | grep -c '^✗' || true)" -eq 0
! "$BEND" main.bend legacy-check test/unread.n >/dev/null 2>&1
! "$BEND" main.bend legacy-transpile test/unread.n >/dev/null 2>&1

echo "Bend 2 canonical frontend and legacy kernel checks passed."
