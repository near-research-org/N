#!/bin/sh
set -eu
HERE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
SLICE="$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice"
LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
mkdir -p "$HERE/build"
LEAN_PATH="$HERE/build:$SLICE/.lake/build/lib/lean"
for PACKAGE in "$SLICE"/.lake/packages/*; do
  LEAN_PATH="$LEAN_PATH:$PACKAGE/.lake/build/lib/lean"
done
export LEAN_PATH
cd "$HERE"
exec "$LEAN" -j 1 -M 4096 --root="$HERE" -o "$HERE/build/Landau.olean" Landau.lean
