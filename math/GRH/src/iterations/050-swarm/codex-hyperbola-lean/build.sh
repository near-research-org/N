#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
REPO=$(cd -- "$HERE/../../../.." && pwd)
SLICE="$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice"
LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
mkdir -p "$HERE/build"
LP="$HERE/build:$REPO/build/littlewood-048:$SLICE/.lake/build/lib/lean"
for P in "$SLICE"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$P" ]]; then LP="$LP:$P"; fi
done
export LEAN_PATH="$LP"
"$LEAN" -j 1 -M 4096 --root="$HERE" -o "$HERE/build/Hyperbola.olean" "$HERE/Hyperbola.lean"
