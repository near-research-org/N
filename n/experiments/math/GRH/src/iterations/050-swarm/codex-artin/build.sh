#!/usr/bin/env bash
set -euo pipefail
ARTIN_HERE=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
ARTIN_ITERATIONS=$(cd -- "$ARTIN_HERE/../.." && pwd)
ARTIN_SLICE=${ARTIN_SLICE:-"$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice"}
ARTIN_LEAN=${ARTIN_LEAN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"}
ARTIN_BUILD="$ARTIN_HERE/build"
mkdir -p "$ARTIN_BUILD"
ARTIN_PATH="$ARTIN_BUILD:$ARTIN_SLICE/.lake/build/lib/lean"
for ARTIN_PACKAGE in "$ARTIN_SLICE"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$ARTIN_PACKAGE" ]]; then ARTIN_PATH="$ARTIN_PATH:$ARTIN_PACKAGE"; fi
done
export LEAN_PATH="$ARTIN_PATH"
"$ARTIN_LEAN" --version | tee "$ARTIN_BUILD/verification.log"
for ARTIN_SOURCE in "$ARTIN_ITERATIONS/042-artin-first-digit/LargeFactors.lean" \
    "$ARTIN_HERE/RoughCofactor.lean" "$ARTIN_HERE/SemiprimeCriterion.lean"; do
  ARTIN_MODULE=$(basename "$ARTIN_SOURCE" .lean)
  printf '\n== %s\n' "$ARTIN_SOURCE" | tee -a "$ARTIN_BUILD/verification.log"
  "$ARTIN_LEAN" -j 1 -M 4096 --root="$(dirname "$ARTIN_SOURCE")" \
    -o "$ARTIN_BUILD/$ARTIN_MODULE.olean" "$ARTIN_SOURCE" 2>&1 | tee -a "$ARTIN_BUILD/verification.log"
done
