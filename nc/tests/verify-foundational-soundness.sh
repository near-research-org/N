#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
compiler=${1:-nc/bin/nc-arm64}
work=$(mktemp -d)
trap 'find "$work" -depth -delete' EXIT

reject() {
  local label=$1 diagnostic
  shift
  {
    cat <<'N'
theory Soundness (stage 9) {
  reflect root from FTN_Synthesis.ftn_theorem
  thm grounded : cad_prop("FTN_Synthesis.ftn_theorem") = cad_wit("FTN_Synthesis.ftn_theorem");
N
    cat
    echo '}'
  } > "$work/case.n"
  if "$compiler" check "$work/case.n" > "$work/log" 2>&1; then
    echo "Unexpected acceptance of $label" >&2
    exit 1
  fi
  for diagnostic in "$@"; do
    if ! grep -E "$diagnostic" "$work/log"; then
      cat "$work/log" >&2
      exit 1
    fi
  done
}

reject 'duplicate carrier' 'MLTT-DEF\] Carrier : duplicate' <<'N'
  def Carrier : U(0) = Unit;
  def Carrier : U(0) = Empty;
N
reject 'duplicate theorem' 'MLTT-THM\] witness : duplicate' <<'N'
  thm witness : Unit = tt;
  thm witness : Unit = tt;
N
reject 'duplicate record' 'MLTT-DEF\] Token : duplicate' <<'N'
  record Token : U(0) { count : Nat }
  record Token : U(0) { active : Bool }
N
for level in 9223372036854775807 18446744073709551616 '999999 + 1' 'max(0,1000000)' '-1'; do
  reject "$level" '[Uu]niverse level' <<< "def Boundary : U($level) = Unit;"
done
reject 'successor at the limit' '[Uu]niverse level' <<< 'def Boundary : U(999999) = Unit;'

{
  printf 'unconditional thm telescope ('
  for ((i=1; i<=64; i++)); do printf 'x%d : Nat,' "$i"; done
  echo 'hyp : Empty) : Unit = tt;'
} | reject 'complete telescope' 'COND-BLK\] telescope .*hyp'

for name in Frac Complex CauchyName SliceName Count_IntPair WrappedHassePartial; do
  reject "$name" "FTN-GUARD\] $name :" <<< "record $name : U(0) { coordinate : Nat }"
done
names=(StripRational LaurentFraction SignedCount Real Fraction Rat Rational Cauchy CauchySeq Float Dyadic SignedNat IntPair RealPair ComplexPair
       HassePartial ExpHorner AtanhHorner COMPLEXPAIR pre_signed_nat suffixReal)
diagnostics=()
for name in "${names[@]}"; do diagnostics+=("FTN-GUARD\] $name :"); done
for name in "${names[@]}"; do
  printf 'def %s : U(0) = Pair(Nat,Nat);\n' "$name"
done | reject 'parallel type names' "${diagnostics[@]}"
reject Foo 'FTN-GUARD\] Foo :' <<< 'record Foo : U(0) { num : Nat, den : Nat }'
reject Bar 'FTN-GUARD\] Bar :' <<< 'record Bar : U(0) { re : Nat, im : Nat }'
reject Stream 'FTN-GUARD\] Stream :' <<< 'def Stream : U(0) = Nat -> Pair(Nat,Nat);'
reject Clone 'FTN-GUARD\] Clone :' <<< 'def Clone.{u} : U(u+1) = Sig(A : U(u)) => Sig(B : U(u)) => (A -> B -> Empty);'

cat > "$work/positive.n" <<'N'
use "nc/nt/FTN_v2_4Pillar.n"
space SoundGeometry (stage 9) {
  reflect norm from FTN_RecursiveCompass_Chain.prime_norm_multiplicative
  var q : HQ
  var p : HQ
  claim slice_norm : norm_sq(quat(re(q),re(p),0,0)) == re(q)^2 + re(p)^2
}
theory SoundFoundation (stage 10) {
  reflect arithmetic from FTN_V2_Four_Pillars.add_zero_r
  reflect generators from FTN_V2_NTheory_Core.𝒩_generators_irreducible
  reflect composition from FTN_V2_NTheory_Core.𝒩∘
  reflect slice from SoundGeometry.slice_norm
  def lifted : 𝒩.{1} = 𝒩↑.{0}(𝒩⊗.{0}(𝒩⊤,𝒩⊥.{0}(𝒩⊤)));
  thm neutral (n : Nat) : Eq(Nat,add(n,zero),n) = add_zero_r(n);
  thm geometry : cad_prop("SoundGeometry.slice_norm") = cad_wit("SoundGeometry.slice_norm");
}
N
"$compiler" check "$work/positive.n" > "$work/log" || { cat "$work/log" >&2; exit 1; }
grep -E '^KERNEL SUMMARY: .*0 unexpected failures\.$' "$work/log"
"$compiler" export-lean "$work/positive.n" -o "$work/positive.lean"
perl -CSDA -ne 'chomp; $max = length if length > $max;
  END { print "Maximum Lean line width: $max\n"; exit !($max && $max <= 160) }' "$work/positive.lean"
lean "$work/positive.lean"
