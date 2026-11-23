#!/bin/bash
# The Fundamental Theorem of N — press play yourself.
# Runs the pinned Lean 4.34.1 on the capstone file; the kernel prints its own receipts.
set -e
cd "$(dirname "$0")/../../.."
eval "$(python3 - <<'PY'
import sys
sys.path.insert(0, 'src')
from build_support import compiler_environment
cfg = compiler_environment()
print(f'LEAN_BIN="{cfg["lean"]}"')
extra = ':src/iterations/089-near-ring/.build:src/iterations/090-n-kernel/.build:src/iterations/093-ftm/.build'
print(f'export LEAN_PATH="{cfg["LEAN_PATH"]}{extra}"')
PY
)"
echo "N, pressed play — checking The Fundamental Theorem of N"
echo "(pinned Lean 4.34.1; every line below is the kernel's own receipt)"
echo
"$LEAN_BIN" src/iterations/093-ftm/FundamentalTheoremOfN.lean
echo
echo "the books balance to 1."
