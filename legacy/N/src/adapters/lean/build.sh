#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]]; then
  echo 'usage: build.sh OUTPUT_DIR' >&2
  exit 2
fi
mkdir -p "$1"
output=$(cd "$1" && pwd)
cd "$(dirname "$0")"
lean=${N_LEAN:-lean}
version=$("$lean" --version)
if [[ "$version" != *'version 4.34.1,'* ]]; then
  echo "Lean 4.34.1 is required; got: $version" >&2
  exit 1
fi
export LEAN_PATH="$output${LEAN_PATH:+:$LEAN_PATH}"
for module in KernelArchive Export Audit Replay ReplayChecks; do
  "$lean" -j 1 -M "${N_LEAN_MEMORY_MB:-4096}" --root=. -o "$output/$module.olean" "$module.lean"
done
