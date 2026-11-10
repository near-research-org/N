#!/bin/zsh
# Check from source: 041 SquaresUnmatched (dependency) then Nyman.lean. Oleans go to ./build.
set -e
cd "${0:A:h}"
SLICE=$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice/.lake
LP=""; for p in $SLICE/packages/*/; do LP="$LP:${p}.lake/build/lib/lean"; done
B=$PWD/build; mkdir -p $B
export LEAN_PATH="${LP#:}:$SLICE/build/lib/lean:$B"
LEAN=~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean
(cd ../../041-glyph-bridge && $LEAN --root=. -o $B/SquaresUnmatched.olean SquaresUnmatched.lean) 2>&1 | grep -E 'error' || true
$LEAN -o $B/Nyman.olean Nyman.lean
