#!/bin/zsh
# Check this folder's Lean files against the 047 chain (oleans in ../../047-walk-to-rh/build)
# and the OpenAI library slice. Run ../../047-walk-to-rh/build.sh first if those oleans are missing.
set -e
cd "${0:A:h}"
SLICE=$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice/.lake
LP=""; for p in $SLICE/packages/*/; do LP="$LP:${p}.lake/build/lib/lean"; done
B047=$PWD/../../047-walk-to-rh/build
B=$PWD/build; mkdir -p $B
export LEAN_PATH="${LP#:}:$SLICE/build/lib/lean:$B047:$B"
LEAN=~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean
for f in ${@:-Parity.lean}; do
  echo "== $f"
  $LEAN --root=. -o $B/${f%.lean}.olean $f 2>&1 || true
done
