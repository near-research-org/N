#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."

compiler=${1:-nc/bin/nc-arm64}
limit=${NC_POLY_TIMEOUT:-30}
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
    cat <<'N'
  def left0.{u} : U(u + 1) = U(u);
  def right0.{u} : U(u + 1) = U(u);
  probe_paradox distinct_universes : Eq(U(2), left0.{0}, left0.{1}) = refl;
N
    for ((i = 1; i <= depth; i++)); do
      for side in left right; do
        printf '  def %s%d.{u} : U(u + 1) = Sum(%s%d.{u}, %s%d.{u});\n' \
          "$side" "$i" "$side" "$((i - 1))" "$side" "$((i - 1))"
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
      printf '  def left%d : U(0) = let a = left%d in %s(a, a);\n' "$i" "$((i - 1))" "$node"
      printf '  def right%d : U(0) = let b = right%d in %s(b, b);\n' "$i" "$((i - 1))" "$node"
    done
  fi
  if [[ $shape == subtype ]]; then
    printf '  thm shared : left%d -> right%d = lam(x) => x;\n}\n' "$depth" "$depth"
  elif [[ $shape == polymorphic ]]; then
    printf '  thm shared : Eq(U(1), left%d.{0}, right%d.{0}) = refl;\n}\n' "$depth" "$depth"
  else
    printf '  thm shared : Eq(U(0), left%d, right%d) = refl;\n}\n' "$depth" "$depth"
  fi
}

check_fixture() {
  local depth=$1 shape=$2 status=0 elapsed
  fixture "$depth" "$shape" > "$work/shared.n"
  {
    LC_ALL=C /usr/bin/time -p perl -e 'alarm shift; exec @ARGV or die "exec: $!"' \
      "$limit" "$compiler" check "$work/shared.n" > "$work/log" || status=$?
  } 2> "$work/time"
  elapsed=$(awk '$1 == "real" { print $2 }' "$work/time")
  if [[ $status == 0 ]] && grep -Eq '\[PROVED +\| CertMLTT *\] shared :' "$work/log"; then
    if [[ $shape == nested ]]; then
      grep -Eq '\[PROVED +\| CertMLTT *\] delta_fallback :' "$work/log"
      grep -Eq '\[PARADOX BLOCKED +\] different_args :' "$work/log"
      grep -Eq '\[PROVED +\| CertMLTT *\] capture :' "$work/log"
    elif [[ $shape == polymorphic ]]; then
      grep -Eq '\[PARADOX BLOCKED +\] distinct_universes :' "$work/log"
    fi
    printf '%s\t%s\t%s\tproved\n' "$shape" "$depth" "$elapsed"
  elif [[ $status == $((128 + $(kill -l ALRM))) ]]; then
    printf '%s\t%s\t%s\ttimed out\n' "$shape" "$depth" "$elapsed"
    failed=1
  else
    cat "$work/log" "$work/time" >&2
    exit 1
  fi
}

printf 'shape\tdepth\twall seconds\tresult\n'
failed=0
for depth in 16 32 64 128; do
  check_fixture "$depth" definitions
done
check_fixture 128 nested
check_fixture 128 subtype
check_fixture 128 polymorphic
exit "$failed"
