#!/bin/bash
# Compile one module of 108-chain against the chain overlay.
# usage: ./build.sh File.lean [-o out/File.olean]
# Intermediate .olean files go to ./olean (prepended to LEAN_PATH); not committed.
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
O=/Users/pedroantoniovillanuevajuarez/Developer/Near/N-rh-consequences/n1/.build/chain-overlay
mkdir -p "$HERE/olean"
export LEAN_PATH="$HERE/olean:$(cat $O/LEAN_PATH)"
LEAN=$(cat $O/LEAN)
cd "$HERE"
exec "$LEAN" "$@"
