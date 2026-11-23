#!/bin/zsh
# Build Freq.lean against the 047 oleans and the mirror oleans (050/mirror/build). Oleans go to ./build.
set -e
cd "${0:A:h}"
SLICE=$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice/.lake
LP=""; for p in $SLICE/packages/*/; do LP="$LP:${p}.lake/build/lib/lean"; done
B=$PWD/build; mkdir -p $B
export LEAN_PATH="${LP#:}:$SLICE/build/lib/lean:$HOME/Developer/Near/GRH/src/iterations/047-walk-to-rh/build:$HOME/Developer/Near/GRH/src/iterations/050-swarm/mirror/build:$B"
LEAN=~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean
$LEAN --root=. -o $B/Freq.olean Freq.lean
