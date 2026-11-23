#!/bin/sh
# Re-check every N1 theorem with the independent Swift kernel.
#   ./check.sh [-v]                              the library (n1.py export, n1-export-v1)
#   ./check.sh --mm SET.MM [--upto LABEL] [--only LABEL ...]
#                                                set.mm's translation (tactics/export_mm.py, n1-export-v2)
# Exports with the Python front end to a temporary file, builds n1check if it is missing or older than
# its sources, and runs it. Exit code 0 iff every theorem checks.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
lang=$(dirname "$here")
bin="$here/n1check"
if [ ! -x "$bin" ] || [ "$here/N1Kernel.swift" -nt "$bin" ] || [ "$here/main.swift" -nt "$bin" ] \
   || [ "$here/Stream.swift" -nt "$bin" ]; then
    echo "building $bin"
    swiftc -O -o "$bin" "$here/N1Kernel.swift" "$here/main.swift" "$here/Stream.swift"
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/n1swift.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
if [ "${1:-}" = "--mm" ]; then
    [ $# -ge 2 ] || { echo "usage: ./check.sh --mm SET.MM [--upto LABEL] [--only LABEL ...]"; exit 2; }
    mm=$2
    shift 2
    python3 -B "$lang/tactics/export_mm.py" "$mm" "$tmp/export.n1x" "$@"
    "$bin" "$tmp/export.n1x" -q
else
    python3 -B "$lang/n1.py" export "$tmp/export.json"
    "$bin" "$tmp/export.json" "$@"
fi
