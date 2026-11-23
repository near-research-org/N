#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
GRH_SLICE="$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice"
GRH_BUILD="$PWD/build"
GRH_PATH="$GRH_SLICE/.lake/build/lib/lean:$GRH_BUILD"
for package in "$GRH_SLICE"/.lake/packages/*/.lake/build/lib/lean; do
  GRH_PATH="$GRH_PATH:$package"
done
export LEAN_PATH="$GRH_PATH"
GRH_LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
GRH_GATE="$PWD/../024-parallel-search/lean_gate.py"
mkdir -p "$GRH_BUILD"
(
  cd ../047-walk-to-rh
  python3 -B "$GRH_GATE" -- "$GRH_LEAN" -j 1 -M 4096 --root=. -o "$GRH_BUILD/Reflect.olean" Reflect.lean
)
python3 -B "$GRH_GATE" -- "$GRH_LEAN" -j 1 -M 4096 --root=. -o "$GRH_BUILD/GRH.olean" GRH.lean
