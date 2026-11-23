#!/usr/bin/env bash
# Run with the repository's pinned Bend and a Lean path containing Mathlib.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
export N_ROOT=$root
export FTN_BEND=${FTN_BEND:-"$HOME/.bend/bin/bend"}
package=$("$root/inventions/n/bin/n-build" PackageImports.bend)
frontend=$("$root/inventions/n/bin/n-build" main.bend)
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
export N_PATH="$fixture/modules"
mkdir -p "$N_PATH/Left" "$N_PATH/Right" "$fixture/work"
printf '%s\n' 'ε↑τ ≅ ε↑shared ε↑shared' > "$N_PATH/Left/shared.n"
cp "$N_PATH/Left/shared.n" "$N_PATH/Right/shared.n"
printf '%s\n' 'ε↑τ ≅ ε↑leftonly ε↑leftonly' > "$N_PATH/Left/leftonly.n"
printf '%s\n' 'ε↑τ ≅ ε↑rightonly ε↑rightonly' > "$N_PATH/Right/rightonly.n"
printf '%s\n' 'ε↑τ ≅ ε↑clash ε↑clash' > "$N_PATH/Left/clash.n"
printf '%s\n' 'ε↑τ ≅ ε↑clash ε↑clash ε↑clash' > "$N_PATH/Right/clash.n"

stage() {
    mkdir "$fixture/$1"
    "$package" link "$root" "$fixture/work/$1.n" "$fixture/$1" explicit
    cat "$fixture/$1/entry"
}

printf '%s\n' 'ε↑shared ε↑leftonly ε↑rightonly ≅? ε↑τ ε↑shared' > "$fixture/work/Overlap.n"
entry=$(stage Overlap)
"$frontend" lean "$entry" "$fixture/Overlap.lean"
"${FTN_LEAN:-lean}" "$fixture/Overlap.lean"
"$package" annotate "$fixture/Overlap" "$fixture/Overlap.lean" > "$fixture/used.json"
grep -Fq 'Left.shared' "$fixture/used.json"
grep -Fq 'Left.leftonly' "$fixture/used.json"
grep -Fq 'Right.rightonly' "$fixture/used.json"
if grep -Eq 'Right.shared|clash' "$fixture/used.json"; then
    echo 'The proof recorded an unused module declaration.' >&2
    exit 1
fi
"$package" save "$fixture/Overlap" "$fixture/work/Overlap.n" "$fixture/used.json"
cp "$fixture/work/Overlap.n" "$fixture/work/Replay.n"
entry=$(stage Replay)
"$frontend" lean "$entry" "$fixture/Replay.lean"
"${FTN_LEAN:-lean}" "$fixture/Replay.lean"

printf '%s\n' 'ε↑clash ≅ ε↑answer ε↑answer' > "$fixture/work/Ambiguous.n"
entry=$(stage Ambiguous)
if "$frontend" "$entry" > "$fixture/ambiguous.out" 2>&1; then
    echo 'An ambiguous amount resolved without a selection.' >&2
    exit 1
fi
grep -qi 'ambiguous.*clash' "$fixture/ambiguous.out"

printf '%s\n' 'ε↑Right.clash ≅ ε↑answer ε↑answer' > "$fixture/work/Qualified.n"
entry=$(stage Qualified)
"$frontend" lean "$entry" "$fixture/Qualified.lean"
grep -Fq 'Right.clash' "$fixture/Qualified.lean"

printf '%s\n' 'from Left import clash' 'ε↑clash ≅ ε↑answer ε↑answer' > "$fixture/work/Explicit.n"
entry=$(stage Explicit)
"$frontend" lean "$entry" "$fixture/Explicit.lean"
grep -Fq 'Left.clash.n defines clash' "$fixture/Explicit.lean"


# Right-side introductions remain local inside their own scope.
printf '%s\n' 'ε↑τ ≅ ε↑clash' 'ε↑clash ≅? ε↑τ' > "$fixture/work/Local.n"
entry=$(stage Local)
"$frontend" lean "$entry" "$fixture/Local.lean"
if grep -q 'defines clash' "$fixture/Local.lean"; then
    echo 'Installed exports overrode a scope-local label.' >&2
    exit 1
fi

# A discovered declaration can express the conjecture without proving it.
printf '%s\n' 'ε↑τ ≅? ε↓τ' > "$N_PATH/Left/Unproved.conjecture.n"
printf '%s\n' 'ε↑τ ≅? ε↓τ' > "$fixture/work/Unproved.n"
mkdir "$fixture/Unproved"
"$package" link "$root" "$fixture/work/Unproved.n" "$fixture/Unproved" discover
entry=$(cat "$fixture/Unproved/entry")
if "$frontend" lean "$entry" "$fixture/Unproved.lean" &&
    "${FTN_LEAN:-lean}" "$fixture/Unproved.lean" > "$fixture/unproved.out" 2>&1; then
    echo 'A discovered conjecture was accepted as proof.' >&2
    exit 1
fi
