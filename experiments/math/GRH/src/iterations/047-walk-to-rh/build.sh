#!/bin/zsh
# Check the whole chain from source, in import order. Oleans go to ./build.
set -e
cd "${0:A:h}"
SLICE=$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice/.lake
LP=""; for p in $SLICE/packages/*/; do LP="$LP:${p}.lake/build/lib/lean"; done
B=$PWD/build; mkdir -p $B
export LEAN_PATH="${LP#:}:$SLICE/build/lib/lean:$B"
LEAN=~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean
for f in ../041-glyph-bridge/SquaresUnmatched.lean ../046-the-half/Stacking.lean \
         ../045-rh-no-priors/NoPriors.lean InverseStacking.lean ClassBound.lean \
         Reflect.lean NoZerosRight.lean WalkToRH.lean Unconditional.lean; do
  echo "== $f"
  (cd ${f:h} && $LEAN --root=. -o $B/${${f:t}%.lean}.olean ${f:t}) 2>&1 | grep -E 'error|sorry|axioms' || true
done
