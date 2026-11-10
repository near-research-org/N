#!/usr/bin/env bash
set -euo pipefail
N_HERE=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
N_REPO=$(cd -- "$N_HERE/../../.." && pwd)
N_SLICE=${N_SLICE:-"$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice"}
N_LEAN=${N_LEAN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"}
N_BUILD="$N_HERE/build"
mkdir -p "$N_BUILD"
N_PATH="$N_BUILD:$N_REPO/research/math/rh/iterations/047-walk-to-rh/build:$N_SLICE/.lake/build/lib/lean"
for N_PACKAGE in "$N_SLICE"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$N_PACKAGE" ]]; then N_PATH="$N_PATH:$N_PACKAGE"; fi
done
export LEAN_PATH="$N_PATH"
"$N_LEAN" -j 1 -M 6144 --root="$N_HERE" -o "$N_BUILD/ScaleTransfer.olean" \
  "$N_HERE/ScaleTransfer.lean" 2>&1 | tee "$N_BUILD/verification.log"
