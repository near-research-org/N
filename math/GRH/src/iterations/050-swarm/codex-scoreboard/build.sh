#!/usr/bin/env bash
set -euo pipefail
N_HERE=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
N_SLICE=${N_SLICE:-"$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice"}
N_LEAN=${N_LEAN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"}
N_BUILD="$N_HERE/.build"
mkdir -p "$N_BUILD"
N_PATH="$N_BUILD:$N_SLICE/.lake/build/lib/lean"
for N_PACKAGE in "$N_SLICE"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$N_PACKAGE" ]]; then N_PATH="$N_PATH:$N_PACKAGE"; fi
done
export LEAN_PATH="$N_PATH"
"$N_LEAN" --version | tee "$N_BUILD/verification.log"
for N_MODULE in CountGain SystemLowerBound RationalCertificate Scoreboard BaselineCertificate ParameterCurve; do
  printf '\n== %s\n' "$N_MODULE" | tee -a "$N_BUILD/verification.log"
  "$N_LEAN" -j 1 -M 4096 --root="$N_HERE" -o "$N_BUILD/$N_MODULE.olean" \
    "$N_HERE/$N_MODULE.lean" 2>&1 | tee "$N_BUILD/$N_MODULE.log" | tee -a "$N_BUILD/verification.log"
done
