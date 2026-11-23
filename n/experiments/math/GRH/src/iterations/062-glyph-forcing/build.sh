#!/bin/zsh
# Check 052 against the 047 oleans (rebuild 047 first with its build.sh) and the slice.
set -e
cd "${0:A:h}"
SLICE=$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice/.lake
LP=""; for p in $SLICE/packages/*/; do LP="$LP:${p}.lake/build/lib/lean"; done
B=$PWD/build; mkdir -p $B
export LEAN_PATH="${LP#:}:$SLICE/build/lib/lean:${PWD:h}/047-walk-to-rh/build:${PWD:h}/052-one-sided/build:${PWD:h}/057-constants/build:${PWD:h}/060-hodge-index/build:$B"
LEAN=~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean
for f in "$@"; do
  echo "== $f"
  $LEAN --root=. -o $B/${f%.lean}.olean $f 2>&1 | grep -E 'error|sorry|axioms' -A12 || true
done
