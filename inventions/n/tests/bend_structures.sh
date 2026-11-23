#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
fixture=$(mktemp -d)
trap 'rm -rf -- "$fixture"' EXIT
cd -- "$root"
source inventions/n/bin/n-lean-env
n_lean_environment "$root" inherit

source_file="$fixture/Curve.n"
certificate="$fixture/Curve.lean"
./n from-lean WeierstrassCurve -o "$source_file"
./n compile "$source_file" -o "$fixture/curve.json"
jq -e '
  (.scopes | length) == 1 and
  (.structure.parameters[0] | .label == "R" and .type == "Type u" and .binder == "explicit") and
  (.structure.constructorParameters[0].binder == "implicit") and
  ([.structure.fields[].slot.label] == ["a1", "a2", "a3", "a4", "a6"]) and
  ([.structure.fields[].slot.type] | all(. == "R"))
' "$fixture/curve.json"
./n lean "$source_file" --check -o "$certificate"
cp "$certificate" "$fixture/Proof.lean"
cat >> "$fixture/Proof.lean" <<'LEAN'

open NCanonical.WeierstrassCurve.Scope1

universe v

example : ParameterTypes.R.{v} = Type v := rfl
example (R : Type v) : @FieldTypes.a1 R = R := rfl
example {R : Type v} (x₁ x₂ x₃ x₄ x₆ : R) :
    Fields.a1 (construct x₁ x₂ x₃ x₄ x₆) = x₁ ∧
    Fields.a2 (construct x₁ x₂ x₃ x₄ x₆) = x₂ ∧
    Fields.a3 (construct x₁ x₂ x₃ x₄ x₆) = x₃ ∧
    Fields.a4 (construct x₁ x₂ x₃ x₄ x₆) = x₄ ∧
    Fields.a6 (construct x₁ x₂ x₃ x₄ x₆) = x₆ :=
  ⟨recovers.a1 x₁ x₂ x₃ x₄ x₆, recovers.a2 x₁ x₂ x₃ x₄ x₆,
    recovers.a3 x₁ x₂ x₃ x₄ x₆, recovers.a4 x₁ x₂ x₃ x₄ x₆,
    recovers.a6 x₁ x₂ x₃ x₄ x₆⟩
example {R : Type v} (curve : Carrier R) :
    construct (Fields.a1 curve) (Fields.a2 curve) (Fields.a3 curve) (Fields.a4 curve) (Fields.a6 curve) = curve :=
  rebuilds curve
#print axioms NCanonical.WeierstrassCurve.Scope1.rebuilds
LEAN
"$FTN_LEAN" "$fixture/Proof.lean" >"$fixture/replay.log"
grep -F 'does not depend on any axioms' "$fixture/replay.log"

./n from-lean WeierstrassCurve.mk -o "$fixture/Constructor.n"
./n from-lean WeierstrassCurve.a₁ -o "$fixture/Projection.n"
cmp "$source_file" "$fixture/Constructor.n"
cmp "$source_file.scope" "$fixture/Projection.n.scope"

cp "$source_file" "$fixture/Tampered.n"
sed 's/"type":"R"/"type":"Nat"/' "$source_file.scope" > "$fixture/Tampered.n.scope"
if ./n lean "$fixture/Tampered.n" --check -o "$fixture/Tampered.lean" >"$fixture/tampered.log" 2>&1; then
    echo 'Expected Lean to reject a tampered structure signature.' >&2
    exit 1
fi
grep -F 'structure signature differs' "$fixture/tampered.log"
test ! -e "$fixture/Tampered.lean"

cat > "$fixture/Dependent.lean" <<'LEAN'
structure Dependent where
  index : Nat
  value : Fin index
LEAN
if ./n from-lean Dependent --source "$fixture/Dependent.lean" -o "$fixture/Dependent.n" >"$fixture/dependent.log" 2>&1; then
    echo 'Expected a dependent record to be outside the supported fragment.' >&2
    exit 1
fi
grep -F 'does not yet support dependent fields' "$fixture/dependent.log"
test ! -e "$fixture/Dependent.n"
