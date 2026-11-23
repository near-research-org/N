#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
fixture=$(mktemp -d)
trap 'rm -rf -- "$fixture"' EXIT
cd -- "$root"
source inventions/n/bin/n-lean-env
n_lean_environment "$root"

round_trip() {
    local declaration=$1 label=$2
    ./n from-lean "$declaration" -o "$fixture/$label.n"
    ./n lean "$fixture/$label.n" --namespace "$label" --check -o "$fixture/$label.lean"
}

round_trip Nat.add_comm Equality
round_trip Nat.succ_ne_zero Inequality
round_trip GT.gt.lt Strict
round_trip GE.ge.le Weak
round_trip LT.lt.gt ReverseStrict
round_trip LE.le.ge ReverseWeak
round_trip not_le_of_gt NegatedWeak
round_trip not_lt_of_ge NegatedStrict
round_trip LT.lt.false ExplicitContradiction
round_trip WeierstrassCurve.natDegree_Φ_pos CurveOrder
round_trip WeierstrassCurve.Affine.polynomial_ne_zero CurveInequality

grep -F 'Contradiction ≅ ε ↑ False' "$fixture/Inequality.n"
test "$(wc -l < "$fixture/Inequality.n" | tr -d " ")" = 2
grep -F 'Greater_' "$fixture/ReverseStrict.n"
grep -F 'GreaterOrEqual_' "$fixture/ReverseWeak.n"
grep -F 'LessOrEqual_' "$fixture/NegatedWeak.n"

# Check the generated proofs at explicit types. Bare LT and LE instances
# let the kernel catch both unintended instance constraints and swaps.
{
    printf 'import Mathlib\n\n'
    for label in Equality Inequality Strict Weak ReverseStrict ReverseWeak NegatedWeak NegatedStrict ExplicitContradiction; do
        sed '1d' "$fixture/$label.lean"
    done
    cat <<'LEAN'

universe u

example (a b : Nat) : a + b = b + a :=
  NCanonical.Equality.Scope1.proves_equality a b

example (n : Nat) : n.succ = 0 → False :=
  NCanonical.Inequality.Scope1.proves_contradiction n

example : True := by
  fail_if_success
    have bad (n : Nat) : n.succ = 0 :=
      NCanonical.Inequality.Scope1.proves_contradiction n
  trivial

example {α : Type u} [LT α] {a b : α} : a > b → b < a :=
  NCanonical.Strict.Scope1.proves_order
example {α : Type u} [LE α] {a b : α} : a ≥ b → b ≤ a :=
  NCanonical.Weak.Scope1.proves_order
example {α : Type u} [LT α] {a b : α} : a < b → b > a :=
  NCanonical.ReverseStrict.Scope1.proves_order
example {α : Type u} [LE α] {a b : α} : a ≤ b → b ≥ a :=
  NCanonical.ReverseWeak.Scope1.proves_order

example {α : Type u} [Preorder α] {a b : α} : a < b → b ≤ a → False :=
  NCanonical.NegatedWeak.Scope1.proves_contradiction
example {α : Type u} [Preorder α] {a b : α} : a ≤ b → b < a → False :=
  NCanonical.NegatedStrict.Scope1.proves_contradiction
example {α : Type u} [Preorder α] {a : α} : a < a → False :=
  NCanonical.ExplicitContradiction.Scope1.proves_contradiction
LEAN
} > "$fixture/Proof.lean"
"$FTN_LEAN" "$fixture/Proof.lean"
