#!/bin/zsh
# Rebuild from scratch against the prebuilt Mathlib slice (Lean 4.34.1, Mathlib d13f23b).
# Override SLICE to point at any lake workspace whose packages are built for that toolchain.
set -e
cd "$(dirname "$0")"
SLICE=${SLICE:-$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice/.lake}
LEAN=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean}
RHROOT=$(cd ../../.. && pwd)
FTMBUILD=${FTMBUILD:-$RHROOT/foundations/.build}
if [ ! -f "$FTMBUILD/Rules.olean" ]; then
  printf '%s\n' 'Build src/foundations/build.py Rules RingEnergy SmoothedIntegral first.' >&2
  exit 1
fi
LP="$FTMBUILD:$PWD/build"
for p in $SLICE/packages/*/; do LP="$LP:${p}.lake/build/lib/lean"; done
export LEAN_PATH="$LP:$SLICE/build/lib/lean"
mkdir -p build/RH
for m in Notches RH/F001BwdNative RH/Xi RH/MertensBridge NotchesRH Pulls ZetaReciprocal ZetaInverse Unsmoothing SmoothedPerron ContourShift PerronEnvelope; do
  "$LEAN" -o build/$m.olean $m.lean
done
"$LEAN" PrintAxioms.lean
# EnergyRH imports Codex's RingEnergy, Baseline imports Codex's SmoothedIntegral, both from the
# retained RH foundation build (read-only, first in the search path). Current source provenance
# is recorded in src/provenance/source-map.json; older build receipts remain in Git history.
# Recreate it with: python3 -B src/foundations/build.py (from the repository root).
if [ -f "$FTMBUILD/RingEnergy.olean" ]; then
  "$LEAN" -o build/EnergyRH.olean EnergyRH.lean
fi
if [ -f "$FTMBUILD/RingEnergy.olean" ] && [ -f "$FTMBUILD/SmoothedIntegral.olean" ]; then
  "$LEAN" -o build/Baseline.olean Baseline.lean
fi
