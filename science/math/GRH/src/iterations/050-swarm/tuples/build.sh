#!/bin/zsh
# Check Isolation.lean against Mathlib (from the OpenAI library slice). No local dependencies.
set -e
cd "${0:A:h}"
SLICE=$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice/.lake
LP=""; for p in $SLICE/packages/*/; do LP="$LP:${p}.lake/build/lib/lean"; done
B=$PWD/build; mkdir -p $B
export LEAN_PATH="${LP#:}:$SLICE/build/lib/lean:$B"
LEAN=~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean
for f in ${@:-Isolation.lean}; do
  echo "== $f"
  $LEAN --root=. -o $B/${f%.lean}.olean $f 2>&1
done
