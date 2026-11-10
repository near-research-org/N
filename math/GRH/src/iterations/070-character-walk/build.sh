#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
WALK_SLICE="$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice"
WALK_BUILD="$PWD/build"
WALK_PATH="$WALK_SLICE/.lake/build/lib/lean:$WALK_BUILD:$PWD/../068-grh/build:$PWD/../047-walk-to-rh/build"
for package in "$WALK_SLICE"/.lake/packages/*/.lake/build/lib/lean; do
  WALK_PATH="$WALK_PATH:$package"
done
export LEAN_PATH="$WALK_PATH"
WALK_LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
WALK_GATE="$PWD/../024-parallel-search/lean_gate.py"
mkdir -p "$WALK_BUILD"
if (( $# == 0 )); then
  WALK_SOURCES=(
    ../041-glyph-bridge/SquaresUnmatched.lean
    ../046-the-half/Stacking.lean
    ../045-rh-no-priors/NoPriors.lean
    ../047-walk-to-rh/InverseStacking.lean
    ../047-walk-to-rh/ClassBound.lean
    ../047-walk-to-rh/Reflect.lean
    ../047-walk-to-rh/NoZerosRight.lean
    ../068-grh/GRH.lean
    CharacterStacking.lean
    CharacterWalk.lean
  )
else
  WALK_SOURCES=("$@")
fi
for source in "${WALK_SOURCES[@]}"; do
  (
    cd "${source:h}"
    python3 -B "$WALK_GATE" -- "$WALK_LEAN" -j 1 -M 4096 --root=. \
      -o "$WALK_BUILD/${source:t:r}.olean" "${source:t}"
  )
done
