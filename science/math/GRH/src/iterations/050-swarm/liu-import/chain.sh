#!/bin/zsh
# Build the 041–048 chain against Liu's merged OAI (not the slice's OAI build), then LiuGlyph.
set -e
cd "${0:A:h}"
SLICE=$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice/.lake
LP=""; for p in $SLICE/packages/*/; do LP="$LP:${p}.lake/build/lib/lean"; done
C=$PWD/build-chain; mkdir -p $C
export LEAN_PATH="${LP#:}:$PWD/build:$C"
LEAN=~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean
I=$HOME/Developer/Near/GRH/src
for f in $I/iterations/041-glyph-bridge/SquaresUnmatched.lean $I/iterations/046-the-half/Stacking.lean \
         $I/iterations/045-rh-no-priors/NoPriors.lean $I/iterations/047-walk-to-rh/InverseStacking.lean \
         $I/iterations/047-walk-to-rh/ClassBound.lean $I/foundations/SmoothedIntegral.lean \
         $PWD/chain/ThetaReciprocal.lean $I/iterations/048-littlewood/ThetaInverse.lean \
         $I/iterations/048-littlewood/ThetaUnsmoothing.lean $I/iterations/048-littlewood/ThetaSmoothedPerron.lean \
         $I/iterations/048-littlewood/ThetaContour.lean $I/iterations/048-littlewood/ThetaEnvelope.lean \
         $I/iterations/048-littlewood/ThetaLittlewood.lean $I/iterations/048-littlewood/ThetaStacking.lean \
         $I/iterations/048-littlewood/RationalGlyph.lean $PWD/chain/LiuGlyph.lean; do
  echo "== ${f:t}"
  (cd ${f:h} && $LEAN --root=. -o $C/${${f:t}%.lean}.olean ${f:t}) 2>&1 | grep -E '^[^ ].*error|sorry|axioms' | grep -v "warning" || true
done
