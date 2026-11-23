#!/usr/bin/env bash
set -euo pipefail
WEIL_HERE=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
WEIL_SLICE=${WEIL_SLICE:-"$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice"}
WEIL_LEAN=${WEIL_LEAN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"}
WEIL_BUILD="$WEIL_HERE/build"
mkdir -p "$WEIL_BUILD"
WEIL_PATH="$WEIL_BUILD:$WEIL_SLICE/.lake/build/lib/lean"
for WEIL_PACKAGE in "$WEIL_SLICE"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$WEIL_PACKAGE" ]]; then WEIL_PATH="$WEIL_PATH:$WEIL_PACKAGE"; fi
done
export LEAN_PATH="$WEIL_PATH"
WEIL_GAMMA_MODULE="PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Gamma/DigammaSeries"
WEIL_GAMMA_SOURCE="$WEIL_SLICE/.lake/packages/PrimeNumberTheoremAnd/$WEIL_GAMMA_MODULE.lean"
if [[ ! -f "$WEIL_BUILD/$WEIL_GAMMA_MODULE.olean" ||
      "$WEIL_GAMMA_SOURCE" -nt "$WEIL_BUILD/$WEIL_GAMMA_MODULE.olean" ]]; then
  mkdir -p "$(dirname "$WEIL_BUILD/$WEIL_GAMMA_MODULE.olean")"
  "$WEIL_LEAN" -j 1 -M 4096 --root="$WEIL_SLICE/.lake/packages/PrimeNumberTheoremAnd" \
    -o "$WEIL_BUILD/$WEIL_GAMMA_MODULE.olean" "$WEIL_GAMMA_SOURCE"
fi
if [[ $# -eq 0 ]]; then
  set -- PilotConstants Archimedean FiniteReduction MatrixCertificate TailControl
fi
for WEIL_MODULE in "$@"; do
  "$WEIL_LEAN" -j 1 -M 4096 --root="$WEIL_HERE" \
    -o "$WEIL_BUILD/$WEIL_MODULE.olean" "$WEIL_HERE/$WEIL_MODULE.lean" \
    2>&1 | tee "$WEIL_BUILD/$WEIL_MODULE.log"
done
