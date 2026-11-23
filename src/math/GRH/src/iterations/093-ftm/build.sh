#!/bin/bash
# Historical 093 build, now importing the shared Lean foundation.
set -euo pipefail
cd "$(dirname "$0")/../../.."
eval "$(python3 - <<'PYENV'
import shlex
import sys
sys.path.insert(0, 'src')
from build_support import compiler_environment
cfg = compiler_environment()
print('LEAN_BIN=' + shlex.quote(cfg['lean']))
print('export LEAN_PATH=' + shlex.quote('../../.build:' + cfg['LEAN_PATH'] + ':src/iterations/093-ftm/.build'))
PYENV
)"
D=src/iterations/093-ftm
mkdir -p "$D/.build" ../../.build
(
  cd ../..
  "$LEAN_BIN" -o .build/FTN.olean FTN.lean
)
"$LEAN_BIN" -o "$D/.build/MuPNT.olean" "$D/MuPNT.lean"
"$LEAN_BIN" -o "$D/.build/N.olean" "$D/N.lean"
"$LEAN_BIN" -o "$D/.build/Feedback.olean" "$D/Feedback.lean"
"$LEAN_BIN" -o "$D/.build/Diagnostics.olean" "$D/Diagnostics.lean"
"$LEAN_BIN" "$D/RH.lean"
