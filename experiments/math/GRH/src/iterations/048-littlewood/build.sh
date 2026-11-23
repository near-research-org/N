#!/usr/bin/env bash
set -euo pipefail

N_HERE=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
N_REPO=$(cd -- "$N_HERE/../../.." && pwd)
N_SLICE=${N_SLICE:-"$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice"}
N_LEAN=${N_LEAN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"}
N_BUILD=${N_BUILD:-"$N_REPO/build/littlewood-048"}
mkdir -p "$N_BUILD"
N_BUILD=$(cd -- "$N_BUILD" && pwd)

N_PATH="$N_BUILD:$N_SLICE/.lake/build/lib/lean"
for N_PACKAGE in "$N_SLICE"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$N_PACKAGE" ]]; then N_PATH="$N_PATH:$N_PACKAGE"; fi
done
export LEAN_PATH="$N_PATH"

N_SOURCES=(
  "$N_REPO/research/math/rh/iterations/041-glyph-bridge/SquaresUnmatched.lean"
  "$N_REPO/research/math/rh/iterations/046-the-half/Stacking.lean"
  "$N_REPO/research/math/rh/iterations/045-rh-no-priors/NoPriors.lean"
  "$N_REPO/research/math/rh/iterations/047-walk-to-rh/InverseStacking.lean"
  "$N_REPO/research/math/rh/iterations/047-walk-to-rh/ClassBound.lean"
  "$N_REPO/research/math/rh/iterations/047-walk-to-rh/Reflect.lean"
  "$N_REPO/research/math/rh/iterations/047-walk-to-rh/NoZerosRight.lean"
  "$N_REPO/research/math/rh/iterations/047-walk-to-rh/WalkToRH.lean"
  "$N_REPO/research/math/rh/foundations/SmoothedIntegral.lean"
  "$N_HERE/ThetaReciprocal.lean"
  "$N_HERE/ThetaInverse.lean"
  "$N_HERE/ThetaUnsmoothing.lean"
  "$N_HERE/ThetaSmoothedPerron.lean"
  "$N_HERE/ThetaContour.lean"
  "$N_HERE/ThetaEnvelope.lean"
  "$N_HERE/ThetaLittlewood.lean"
  "$N_HERE/ThetaStacking.lean"
  "$N_HERE/RationalGlyph.lean"
  "$N_HERE/Results.lean"
)

"$N_LEAN" --version | tee "$N_BUILD/verification.log"
shasum -a 256 "${N_SOURCES[@]}" > "$N_BUILD/sources.sha256"
for N_SOURCE in "${N_SOURCES[@]}"; do
  N_MODULE=$(basename "$N_SOURCE" .lean)
  printf '\n== %s\n' "$N_SOURCE" | tee -a "$N_BUILD/verification.log"
  "$N_LEAN" -j 1 -M 4096 --root="$(dirname "$N_SOURCE")" \
    -o "$N_BUILD/$N_MODULE.olean" "$N_SOURCE" 2>&1 | tee -a "$N_BUILD/verification.log"
done
printf '\nAll %s source files checked successfully.\n' "${#N_SOURCES[@]}" | tee -a "$N_BUILD/verification.log"
