#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."

compiler=${1:-nc/bin/nc-arm64}
limit=${NC_POLY_TIMEOUT:-30}
# A declaration reads its floor from `U(u)` and `left0(0)` supplies it. An older
# compiler given for the baseline only knows the LEGACY(v2-compat) `.{u}`.
head='' open='(' close=')'
if [[ $# != 0 ]]; then head='.{u}' open='.{' close='}'; fi
work=$(mktemp -d)
trap 'find "$work" -depth -delete' EXIT

# The two spines have distinct identities. Their unfolded trees double at every
# level, while each binding adds only one node with two edges to its predecessor.
fixture() {
  local depth=$1 shape=$2 side i node=Sum
  cat <<'N'
theory SharedConversion (stage 8) {
  reflect root from FTN_Synthesis.ftn_theorem
  thm grounded : cad_prop("FTN_Synthesis.ftn_theorem") = cad_wit("FTN_Synthesis.ftn_theorem");
N
  if [[ $shape == polymorphic ]]; then
    printf '  def left0%s : U(u + 1) = U(u);\n  def right0%s : U(u + 1) = U(u);\n' "$head" "$head"
    printf '  probe_paradox distinct_universes : Eq(U(2), left0%s0%s, left0%s1%s) = refl;\n' \
      "$open" "$close" "$open" "$close"
    for ((i = 1; i <= depth; i++)); do
      for side in left right; do
        printf '  def %s%d%s : U(u + 1) = Sum(%s%d%su%s, %s%d%su%s);\n' "$side" "$i" "$head" \
          "$side" "$((i - 1))" "$open" "$close" "$side" "$((i - 1))" "$open" "$close"
      done
    done
  elif [[ $shape == nested ]]; then
    for side in left right; do
      printf '  def %s%d : U(0) =\n    let %s0 = Nat in\n' "$side" "$depth" "$side"
      for ((i = 1; i <= depth; i++)); do
        printf '    let %s%d = Sum(%s%d, %s%d) in\n' "$side" "$i" "$side" "$((i - 1))" "$side" "$((i - 1))"
      done
      printf '    %s%d;\n' "$side" "$depth"
    done
    cat <<'N'
  def constant : U(0) -> U(0) = lam(T) => Nat;
  def identity : U(0) -> U(0) = lam(T) => T;
  thm delta_fallback : Eq(U(0), constant(Nat), constant(Bool)) = refl;
  probe_paradox different_args : Eq(U(0), identity(Nat), identity(Bool)) = refl;
  def first : Nat -> Nat -> Nat = lam(x, y) => x;
  thm capture : Pi(y : Nat) => Eq(Nat, first(y, zero), y) = lam(y) => refl;
N
  else
    if [[ $shape == subtype ]]; then node=Pair; fi
    cat <<'N'
  def left0 : U(0) = Nat;
  def right0 : U(0) = Nat;
N
    for ((i = 1; i <= depth; i++)); do
      if [[ $shape == named ]]; then
        for side in left right; do
          printf '  def %s%d : U(0) = let a = %s%d in Pi(x : a) => a;\n' "$side" "$i" "$side" "$((i - 1))"
        done
      else
        printf '  def left%d : U(0) = let a = left%d in %s(a, a);\n' "$i" "$((i - 1))" "$node"
        printf '  def right%d : U(0) = let b = right%d in %s(b, b);\n' "$i" "$((i - 1))" "$node"
      fi
    done
  fi
  if [[ $shape == subtype ]]; then
    printf '  thm shared : left%d -> right%d = lam(x) => x;\n}\n' "$depth" "$depth"
  elif [[ $shape == polymorphic ]]; then
    printf '  thm shared : Eq(U(1), left%d%s0%s, right%d%s0%s) = refl;\n}\n' \
      "$depth" "$open" "$close" "$depth" "$open" "$close"
  else
    printf '  thm shared : Eq(U(0), left%d, right%d) = refl;\n}\n' "$depth" "$depth"
  fi
}

check_fixture() {
  local depth=$1 shape=$2 status=0 elapsed rss
  fixture "$depth" "$shape" > "$work/shared.n"
  {
    LC_ALL=C /usr/bin/time "${time_args[@]}" perl -e 'alarm shift; exec @ARGV or die "exec: $!"' \
      "$limit" "$compiler" check "$work/shared.n" > "$work/log" || status=$?
  } 2> "$work/time"
  elapsed=$(awk '$1 == "real" { print $2 }' "$work/time")
  rss=$(awk '/maximum resident set size/ { print int(($1 + 1023) / 1024) } $1 == "rss" { print $2 }' "$work/time")
  if [[ $status == 0 ]] && grep -Eq '\[PROVED +\| CertMLTT *\] shared :' "$work/log"; then
    if [[ $shape == nested ]]; then
      grep -Eq '\[PROVED +\| CertMLTT *\] delta_fallback :' "$work/log"
      grep -Eq '\[PARADOX BLOCKED +\] different_args :' "$work/log"
      grep -Eq '\[PROVED +\| CertMLTT *\] capture :' "$work/log"
    elif [[ $shape == polymorphic ]]; then
      grep -Eq '\[PARADOX BLOCKED +\] distinct_universes :' "$work/log"
    fi
    [[ -n $elapsed && $rss -gt 0 ]]
    printf '%s\t%s\t%s\t%s\tproved\n' "$shape" "$depth" "$elapsed" "$rss"
  elif [[ $status == $((128 + $(kill -l ALRM))) ]]; then
    printf '%s\t%s\t%s\t%s\ttimed out\n' "$shape" "$depth" "$elapsed" "$rss"
    failed=1
  else
    cat "$work/log" "$work/time" >&2
    exit 1
  fi
}

time_args=(-l -p)
if [[ $(uname -s) != Darwin ]]; then time_args=(-f $'real %e\nrss %M'); fi
printf 'shape\tdepth\twall seconds\tpeak RSS KiB\tresult\n'
failed=0
for depth in 16 32 64 128; do
  for shape in definitions nested subtype polymorphic named; do
    check_fixture "$depth" "$shape"
  done
done
[[ $failed == 0 ]] || exit "$failed"
# The timing table also measures an older compiler given as the first argument.
# The clean universe syntax below needs the current one.
if [[ $# != 0 ]]; then exit 0; fi

# --- Clean cumulative universes: `U(u)`, `Name(u)` and inferred floors ---
# `NAlg` is the polarized Chu carrier of the foundation. A post-FTN theory may
# not declare a second one, so the record under test is a span.
clean_head() {
  cat <<'N'
theory CleanUniverses (stage 8) {
  reflect root from FTN_Synthesis.ftn_theorem
  thm grounded : cad_prop("FTN_Synthesis.ftn_theorem") = cad_wit("FTN_Synthesis.ftn_theorem");
  let ident : Pi(A : U(u), x : A) => A = lam(A, x) => x;
  record Span(u) : U(u + 1) {
    Src : U(u),
    Tgt : U(u),
    rel : Src -> Tgt -> U(u)
  }
  let span0 : Span(0) = Span(0) { Src = Unit, Tgt = Empty, rel = lam(_, e) => Empty };
N
}
{
  clean_head
  cat <<'N'
  thm at_zero : ident(Nat, 2) == 2 = refl;
  thm at_one : ident(NAlg(0), NTop) == NTop = refl;
  thm at_one_record : ident(Span(0), span0) == span0 = refl;
  let span_lift : Span(u) -> Span(u + 1) = lam(s) => Span(u + 1) { Src = s.Src, Tgt = s.Tgt, rel = lam(a, b) => s.rel(a, b) };
  thm lifted : span_lift(span0).Tgt == Empty = refl;
  let chu_lift : NAlg(u) -> NAlg(u + 1) = lam(X) => NLift(X);
  thm chu_lifted : chu_lift(NTop) == NLift(NTop) = refl;
  let Cumulative : U(1) = Pair(Nat, Pair(NAlg(0), Span(0)));
  thm cumulative : Cumulative -> Nat = lam(p) => p.1;
  thm legacy_instance : (NAlg(0) == NAlg.{0}) /\ (Span(u + 1) == Span.{u + 1}) = (refl, refl);
  thm shorthand : (U(0) == U₀) /\ (U0 == U₀) /\ (U(1) == U₁) /\ (U1 == U₁) /\ (U(2) == U₂) /\ (U2 == U₂) =
    (refl, refl, refl, refl, refl, refl);
}
N
} > "$work/clean.n"
"$compiler" check "$work/clean.n" > "$work/log"
for name in at_zero at_one at_one_record lifted chu_lifted cumulative legacy_instance shorthand; do
  grep -Eq "\[PROVED +\| CertMLTT *\] $name :" "$work/log"
done
grep -Eq '\] at_zero : .* verified in U\(0\)' "$work/log"
grep -Eq '\] at_one : .* verified in U\(1\)' "$work/log"
grep -Eq '\] at_one_record : .* verified in U\(1\)' "$work/log"
grep -Fq ' 0 unexpected failures.' "$work/log"

# The kernel still decides every level. Each line below must fail on its own.
clean_reject() {
  local label=$1 pattern=$2 status=0
  { clean_head; cat; printf '}\n'; } > "$work/reject.n"
  "$compiler" check "$work/reject.n" > "$work/log" 2>&1 || status=$?
  if [[ $status != 1 ]] || ! grep -Eq "$pattern" "$work/log" || ! grep -Fq ' 1 unexpected failures.' "$work/log"; then
    echo "clean universes: $label was not rejected as expected" >&2
    cat "$work/log" >&2
    exit 1
  fi
}
clean_reject 'U(u) : U(u)' 'MLTT-DEF\] girard : Type mismatch' <<'N'
  let girard : U(u) = U(u);
N
clean_reject 'U(u + 1) : U(u)' 'MLTT-DEF\] descent : Type mismatch' <<'N'
  let descent : U(u) = U(u + 1);
N
clean_reject 'NAlg(0) : U(0)' 'MLTT-DEF\] small_chu : Type mismatch' <<'N'
  let small_chu : U(0) = NAlg(0);
N
clean_reject 'Span(0) : U(0)' 'MLTT-DEF\] small_span : Type mismatch' <<'N'
  let small_span : U(0) = Span(0);
N
clean_reject 'Span(u) : U(u)' 'MLTT-DEF\] flat : Type mismatch' <<'N'
  let flat : U(u) = Span(u);
N
clean_reject 'a universe in a U(0) field' 'MLTT-DEF\] large : Type mismatch' <<'N'
  let large : Span(0) = Span(0) { Src = U(0), Tgt = Empty, rel = lam(_, e) => Empty };
N
clean_reject 'Span(u + 1) -> Span(u)' 'MLTT-DEF\] lower : Type mismatch' <<'N'
  let lower : Span(u + 1) -> Span(u) = lam(s) => s;
N
clean_reject 'a value in a floor position' "MLTT-DEF\] no_floor : Argument 1 of 'Span' must be a universe floor" <<'N'
  let no_floor : U(1) = Span(Nat);
N
clean_reject 'a floor that nothing determines' "MLTT-DEF\] bare : 'Span' takes 1 universe floor" <<'N'
  let bare : U(1) = Span;
N
clean_reject 'arithmetic outside a floor' 'MLTT-DEF\] arith : Theory term forbids the arithmetic operator \+' <<'N'
  let arith : Nat -> Nat = lam(n) => succ(n + 1);
N
clean_reject 'a second Chu carrier' 'FTN-GUARD\] Chu :' <<'N'
  record Chu(u) : U(u + 1) { Pos : U(u), Neg : U(u), clash : Pos -> Neg -> Empty }
N

# The Lean export names each floor and every instance explicitly.
"$compiler" export-lean "$work/clean.n" -o "$work/clean.lean" > "$work/log"
sed -n '/^namespace CleanUniverses$/,/^end CleanUniverses$/p' "$work/clean.lean" > "$work/clean-theory.lean"
for line in \
  'def ident.{nu_u} : (A : Type nu_u) -> (x : A) -> A :=' \
  'def Span.{nu_u} : Type (max 1 (nu_u + 1)) :=' \
  'def span0 : CleanUniverses.Span.{0} :=' \
  'def span_lift.{nu_u} : CleanUniverses.Span.{nu_u} -> CleanUniverses.Span.{max 1 (nu_u + 1)} :=' \
  'def Cumulative : Type 1 :='; do
  grep -Fxq "$line" "$work/clean-theory.lean"
done
grep -Fq 'CleanUniverses.ident.{0} Nat 2' "$work/clean-theory.lean"
grep -Fq 'CleanUniverses.ident.{1} FTN_NTheory_Ceiling.NAlg.{0} FTN_NTheory_Ceiling.NTop' "$work/clean-theory.lean"
grep -Fq 'CleanUniverses.ident.{1} CleanUniverses.Span.{0} CleanUniverses.span0' "$work/clean-theory.lean"
! grep -Fq 'sorry' "$work/clean-theory.lean"
echo 'clean universes: implicit floors, Name(u), inferred instances, cumulativity, 11 rejections and Lean export passed'
