#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
SLICE="$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice"
LP="$SLICE/.lake/build/lib/lean:$PWD/build"
for package in "$SLICE"/.lake/packages/*/.lake/build/lib/lean; do LP="$LP:$package"; done
export LEAN_PATH="$LP"
LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
GATE="$PWD/../024-parallel-search/lean_gate.py"
mkdir -p build
(
  cd ../067-n1-checker
  python3 -B "$GATE" -- "$LEAN" -j 1 -M 4096 --root=. -o ../069-bsd-placement/build/Kernel.olean Kernel.lean
)
python3 -B "$GATE" -- "$LEAN" -j 1 -M 4096 --root=. -o build/FiniteRecord.olean FiniteRecord.lean
