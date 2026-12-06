#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
compiler=${1:-nc/bin/nc-arm64}
work=$(mktemp -d)
trap 'find "$work" -depth -delete' EXIT

reject() {
  local label=$1 diagnostic status=0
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
  "$compiler" check "$work/case.n" > "$work/log" 2>&1 || status=$?
  if [[ $status != 1 ]]; then
    echo "Expected rejection of $label with exit 1, got $status" >&2
    cat "$work/log" >&2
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

reject 'both Boolean branches' 'COND-BLK\] byFlag .*yesHyp.*noHyp' <<'N'
  unconditional thm byFlag : Pi(b : Bool) => bool_ind(lam(_) => U(0), b,
    Pi(yesHyp : Empty) => Unit, Pi(noHyp : Empty) => Nat) =
    lam(b) => bool_ind(lam(v) => bool_ind(lam(_) => U(0), v,
      Pi(h : Empty) => Unit, Pi(h : Empty) => Nat), b, lam(_) => tt, lam(_) => zero);
N
reject 'applied Boolean type family' 'FAIL *\| COND-BLK\] byAppliedFlag .*h\b' <<'N'
  def FlagFamily (b : Bool) : Nat -> U(0) =
    bool_ind(lam(_) => Nat -> U(0),b,lam(_) => Pi(h : Empty) => Unit,lam(_) => Unit);
  unconditional thm byAppliedFlag (b : Bool) : FlagFamily(b)(zero) =
    bool_ind(lam(v) => FlagFamily(v)(zero),b,lam(_) => tt,tt);
N
reject 'both sum branches' 'COND-BLK\] bySide .*leftHyp.*rightHyp' <<'N'
  def Side (s : Sum(Unit,Nat)) : U(0) = sum_ind(lam(_) => U(0),s,
    lam(_) => Pi(leftHyp : Empty) => Unit,lam(_) => Pi(rightHyp : Empty) => Nat);
  unconditional thm bySide (s : Sum(Unit,Nat)) : Side(s) =
    sum_ind(Side,s,lam(_,_) => tt,lam(_,_) => zero);
N
reject 'both natural branches' 'COND-BLK\] byCount .*baseHyp.*stepHyp' <<'N'
  def CountCase (n : Nat) : U(0) = nat_ind(lam(_) => U(0),n,
    Pi(baseHyp : Empty) => Unit,lam(_,_) => Pi(stepHyp : Empty) => Nat);
  unconditional thm byCount (n : Nat) : CountCase(n) =
    nat_ind(CountCase,n,lam(_) => tt,lam(_,_,_) => zero);
N
reject 'equality branch' 'COND-BLK\] byEq .*reflHyp' <<'N'
  def Transport (y : Nat,p : Eq(Nat,zero,y)) : U(0) =
    eq_ind(Nat,zero,lam(_,_) => U(0),Pi(reflHyp : Empty) => Unit,y,p);
  unconditional thm byEq (y : Nat,p : Eq(Nat,zero,y)) : Transport(y,p) =
    eq_ind(Nat,zero,Transport,lam(_) => tt,y,p);
N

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
reject 'type-valued theorem' 'FTN-GUARD\] Fraction :' <<'N'
  def Level : U(1) = U(0);
  thm Fraction : Level = Pair(Nat,Nat);
N
reject 'aliased Chu codomain' 'FTN-GUARD\] Clone :' <<'N'
  def Void : U(0) = Empty;
  def Clone : U(1) = Sig(P : U(0)) => Sig(N : U(0)) => P -> N -> Void;
N
reject 'aliased Chu universes' 'FTN-GUARD\] Clone :' <<'N'
  def Small : U(1) = U(0);
  def Clone : U(1) = Sig(P : Small) => Sig(N : Small) => P -> N -> Empty;
N
reject 'arbitrary coordinate fields' 'FTN-GUARD\] Q2 :' <<'N'
  def Count : U(0) = Nat;
  record Q2 : U(0) { a : Count, b : Count }
N
reject 'anonymous coordinate arithmetic' 'FTN-GUARD\] combine :' <<'N'
  def Q2 : U(0) = Pair(Nat,Nat);
  def combine (x : Q2,y : Q2) : Q2 = dpair(add(fst(x),fst(y)),add(snd(x),snd(y)));
N
reject 'parameterized coordinate arithmetic' 'FTN-GUARD\] combineAt :' <<'N'
  def combineAt : Pi(k : Nat) => Pair(Nat,Nat) -> Pair(Nat,Nat) -> Pair(Nat,Nat) =
    lam(k,x,y) => dpair(add(k,add(fst(x),fst(y))),add(snd(x),snd(y)));
N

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
  record CertifiedCoordinates : U(0) {
    a : Nat, b : Nat, geometry : cad_prop("SoundGeometry.slice_norm")
  }
  unconditional thm knownBranch : bool_ind(lam(_) => U(0),bfalse,Empty -> Unit,Unit) = tt;
}
N
"$compiler" check "$work/positive.n" > "$work/log" || { cat "$work/log" >&2; exit 1; }
grep -E '^KERNEL SUMMARY: .*0 unexpected failures\.$' "$work/log"
"$compiler" export-lean "$work/positive.n" -o "$work/positive.lean"
perl -CSDA -ne 'chomp; $max = length if length > $max;
  END { print "Maximum Lean line width: $max\n"; exit !($max && $max <= 160) }' "$work/positive.lean"
if [[ ${N1_VERIFY_LEAN:-0} == 1 ]]; then
  lean "$work/positive.lean"
fi

cat > "$work/strip.n" <<'N'
use "nc/nt/RH_Ladder_Map.n"
theory StripRegression (stage 12) {
  reflect ladder from RH_Divisors.rh_ladder_map_architecture
  thm geometry : cad_prop("RH_Spectral_Geometry.shifted_reciprocal_numerator") =
    cad_wit("RH_Spectral_Geometry.shifted_reciprocal_numerator");
  thm atEveryPoint.{u} (S : U(u),atCenter : S -> Bool,s : S) :
    Eq(LocalOrder,productOrder(ShiftedOffLineCountermodel(atCenter(s)),
      PoleAtThreeQuartersCofactor(atCenter(s))),regularOrder(zero)) =
    pole_cancellation_countermodel.{u}.reciprocalOrders.productIsUnit(S,atCenter,s);
}
N
"$compiler" check "$work/strip.n" > "$work/log" || { cat "$work/log" >&2; exit 1; }
grep -E '\[PROVED +\| CertMLTT *\] atEveryPoint ' "$work/log"
