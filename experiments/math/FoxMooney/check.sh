#!/usr/bin/env bash
set -euo pipefail
project=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$project/../../../inventions/n" && pwd)
env_project=${FOX_MOONEY_LAKE_PROJECT:-$project}
build=$(mktemp -d "${TMPDIR:-/tmp}/fox-mooney.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
cd "$env_project"
pin=$(sed -nE 's/^ *rev *= *"([0-9a-f]{40})".*/\1/p' "$project/lakefile.toml")
if [[ -z "$pin" || "$(cat lean-toolchain)" != "$(cat "$project/lean-toolchain")" ]] ||
   [[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" != "$pin" ]]; then
  echo 'Fox–Mooney requires the Lean and Mathlib versions configured by the root flake.' >&2
  exit 1
fi
bend=${FTN_BEND:-$(command -v bend || printf '%s' "$HOME/.bend/bin/bend")}
"$bend" "$repo/inventions/n/bend/main.bend" -o "$build/n-compiler"
for name in EightLabels Factorial BlockCount; do
  source="$project/native/$name.n"
  [[ "$name" == BlockCount ]] && source="$project/native/BlockCount.conjecture.n"
  "$build/n-compiler" lean "$source" "$build/$name.lean" --namespace "$name"
done

# The original proof indexes the witness by bitmask. Read the observations
# in source order so the kernel checks exactly the assignment from N.
{
  # Select Bend's closed Nat projections. The graph checker only consumes
  # these values, so the large exponential and circular views need no olean.
  echo 'namespace EightLabels'
  awk '
  /^\/-- Scope / {scopes++}
  /^  line[0-9]+ :/ {exit 1}
  /^def Scope[0-9]+\.value[0-9]+ / {observations++}
  /^def Scope1\.countValue[0-9]+ : Nat := [0-9]+$/ {
    sub(/^Scope1\./, "", $2)
    n++
    if ($2 != ("countValue" n)) exit 1
    print
  } END { if (scopes != 1 || observations != 254 || n != observations) exit 1 }' "$build/EightLabels.lean"
  echo 'end EightLabels'
  echo 'def primeLabels : Array Nat := #['
  for ((i=1; i<=254; i++)); do
    if ((i > 1)); then printf ', '; fi
    printf 'EightLabels.countValue%d' "$i"
  done
  echo ']'
} > "$build/LabelingData.lean"
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
for module in LabelingData PrimeLabeling Factorial BlockCount GeneralModel GeneralAssembly IntervalBound GeneralBounds TailBounds FiniteBounds GeneralTheorem CoverCertificate CoverData Coverage IntervalCertificates GeneralExceptions FiniteCases PrimeCertificates ChunkCertificates CoverPrimes FoxMooney; do
  source_dir="$project/lean"
  [[ -f "$build/$module.lean" ]] && source_dir="$build"
  echo "Checking $module"
  lean -j 1 -R "$source_dir" -o "$build/$module.olean" "$source_dir/$module.lean"
done

# Exercise the production importer on the original results and on the two
# graph-independent lemmas reused by the three-field proof.
imports=(PrimeLabeling.prime_labeling_eight PrimeSquare.General.fox_mooney_conjecture_4_4
         PrimeSquare.General.exists_cover_labeling PrimeSquare.General.high_coprime)
{
  printf '%s\n' 'import Mathlib' 'import PrimeLabeling' 'import FoxMooney'
  cat "$repo"/src/lean/{TypedExtract,NativeExtract,Extract}.lean
  printf '#n_extract "%s"\n' "${imports[@]}"
} > "$build/ExtractLabelings.lean"
lean "$build/ExtractLabelings.lean" > "$build/labelings.tsv"
for theorem in "${imports[@]}"; do
  name=${theorem##*.}
  awk -F '\t' -v theorem="$theorem" '$1 == "NEXTRACT" && $2 == theorem {
    sub(/^NEXTRACT\t/, ""); print; found++
  } END { if (found != 1) exit 1 }' "$build/labelings.tsv" > "$build/$name.tsv"
  "$bend" "$repo/inventions/n/bend/TypedMain.bend" -- from-lean "$build/$name.tsv" "$build/$name.n"
  "$bend" "$repo/inventions/n/bend/TypedMain.bend" -- lean "$build/$name.n" "$build/$name.lean" "$name"
  {
    printf '%s\n' 'import PrimeLabeling' 'import FoxMooney'
    cat "$build/$name.lean"
    proof=proves_exists
    [[ "$name" == high_coprime ]] && proof=proves_equality
    printf '#print axioms NCanonical.%s.Scope1.%s\n' "$name" "$proof"
  } > "$build/CheckImported.lean"
  lean "$build/CheckImported.lean"
done
