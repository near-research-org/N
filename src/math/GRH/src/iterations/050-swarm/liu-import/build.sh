#!/bin/zsh
# Compile Liu's consolidated Lean proof against the slice's Mathlib/PNT+/Rellich builds.
# Same Lean 4.34.1 and Mathlib d13f23b7 as his pinned manifest. Oleans go to ./build.
set -e
cd "${0:A:h}"
SLICE=$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice/.lake
LP=""; for p in $SLICE/packages/*/; do LP="$LP:${p}.lake/build/lib/lean"; done
B=$PWD/build; mkdir -p $B logs
export LEAN_PATH="${LP#:}:$B"
LEAN=~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean
for m in OAI01 OAI02 OAI03 OAI04 OAI05 OAI06 OAI07 OAI08 PartsI_III PartIV; do
  if [[ -f $B/$m.olean && $B/$m.olean -nt repo/$m.lean ]]; then echo "skip $m"; continue; fi
  echo "== $m $(date -u +%H:%M:%S)"
  (cd repo && $LEAN --root=. -o $B/$m.olean $m.lean) > logs/$m.log 2>&1 || { echo "FAILED $m"; grep -m20 error logs/$m.log; exit 1; }
  grep -c "error" logs/$m.log || true
done
echo "== done $(date -u +%H:%M:%S)"
