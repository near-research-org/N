#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B test_checker.py
SLICE="$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice"
LP="$SLICE/.lake/build/lib/lean:$PWD/build"
for package in "$SLICE"/.lake/packages/*/.lake/build/lib/lean; do LP="$LP:$package"; done
export LEAN_PATH="$LP"
mkdir -p build
LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
GATE=../024-parallel-search/lean_gate.py
python3 -B "$GATE" -- "$LEAN" -j 1 -M 4096 --root=. -o build/Kernel.olean Kernel.lean
if [ "$#" -eq 0 ]; then set -- Examples.lean; fi
for source in "$@"; do
  python3 -B "$GATE" -- "$LEAN" -j 1 -M 4096 --root=. "$source"
done
