#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
slice="${N1_LEAN_SLICE:-$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice}"
lean="${N_LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean}"
test -x "$lean"
export LEAN_PATH="$slice/.lake/build/lib/lean"
for package in "$slice"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
done
build="$PWD/.build"
mkdir -p "$build"
export LEAN_PATH="$build:$LEAN_PATH"
shasum -a 256 Birth.lean build.sh ../067-n1-checker/Kernel.lean > "$build/source.sha256"
{
  "$lean" --version
  "$lean" -j 1 -M 4096 --root=../067-n1-checker -o "$build/Kernel.olean" ../067-n1-checker/Kernel.lean
  "$lean" -j 1 -M 4096 Birth.lean
} 2>&1 | tee "$build/verification.log"
