#!/bin/bash
# Compile against the chain overlay plus 108-chain's oleans (build 108 first).
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
O=/Users/pedroantoniovillanuevajuarez/Developer/Near/N-rh-consequences/n1/.build/chain-overlay
mkdir -p "$HERE/olean"
export LEAN_PATH="$HERE/olean:$HERE/../125-split/olean:$HERE/../124-step/olean:$HERE/../108-chain/olean:$HERE/../116-merged-clock/olean:$HERE/../122-reflection/olean:$HERE/../123-short-reach/olean:$(cat $O/LEAN_PATH)"
cd "$HERE"
exec "$(cat $O/LEAN)" "$@"
