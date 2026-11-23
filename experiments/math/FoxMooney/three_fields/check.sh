#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../../../inventions/n" && pwd)
lake_project=${FOX_MOONEY_LAKE_PROJECT:-$here/..}
cd "$lake_project"
[[ $(cat lean-toolchain) == "$(cat "$here/../lean-toolchain")" ]]
[[ $(git -C .lake/packages/mathlib rev-parse HEAD) == 56a005855ea17e0b0958f73ec801ae140b0a1679 ]]
tmp=$(mktemp -d "${TMPDIR:-/tmp}/fox-three-fields.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
bend=${FTN_BEND:-"$HOME/.bend/bin/bend"}
"$bend" "$repo/inventions/n/bend/TypedMain.bend" -o "$tmp/typed"
lean -R "$here" -o "$tmp/Statements.olean" "$here/Statements.lean"
steps=(DisjointSupport ThirdCoordinateCover SingletonCover NonunitCriterion ProperSupport VertexCriterion SupportClassSizes ComplementCount ZeroThirdCount VertexSetFormula VertexCount SingletonsCount)
targets=(Conjecture43 "${steps[@]}")
edge=(Prod.ext_iff mul_eq_zero Prod.fst_mul Prod.snd_mul Prod.fst_zero Prod.snd_zero)
nonunit=(isUnit_iff_mem_nonZeroDivisors_of_finite notMem_nonZeroDivisors_iff_left)
support=(Prod.isUnit_iff isUnit_iff_ne_zero)
sizes=(Set.ncard_prod Set.ncard_sdiff_singleton_of_mem Set.ncard_univ Set.ncard_singleton Nat.card_zmod one_mul mul_one)
shape=(Set.ext_iff Set.mem_ofPred_eq Set.mem_sdiff Set.mem_compl_iff Set.mem_prod Set.mem_singleton_iff Set.sdiff_eq Set.univ_inter Set.mem_inter_iff)
count=(Set.ncard_compl Nat.card_prod)
union=(Set.ncard_union_eq Set.disjoint_prod disjoint_sup_left)
rules=("${union[@]}" Nat.card_coe_set_eq "${shape[@]}" "${count[@]}" "${sizes[@]}" "${edge[@]}" "${nonunit[@]}" "${support[@]}")
{
  echo 'import Statements'
  cat "$repo"/src/lean/{TypedExtract,NativeExtract,Extract}.lean
  printf '#n_extract "FoxMooney.Triple.%s"\n' "${targets[@]}"
  printf '#n_extract "%s"\n' "${rules[@]}"
} > "$tmp/Export.lean"
lean "$tmp/Export.lean" > "$tmp/rows" || { cat "$tmp/rows" >&2; exit 1; }
make_scope() {
  awk -F '\t' -v n="$1" '$1=="NEXTRACT" && $2==n {sub(/^NEXTRACT\t/,""); print; count++} END {if(count!=1) exit 1}' "$tmp/rows" > "$tmp/input.tsv"
  "$tmp/typed" from-lean "$tmp/input.tsv" "$2"
}
for goal in "${targets[@]}"; do
  make_scope "FoxMooney.Triple.$goal" "$tmp/$goal.conjecture.n"
done
for rule in "${rules[@]}"; do
  make_scope "$rule" "$tmp/$rule.n"
done
# Importing a proposition definition checks that its reconstructed type agrees.
# Each subsequent step constructs and audits a fresh theorem.
"$tmp/typed" lean "$tmp/Conjecture43.conjecture.n" "$tmp/target.lean"
{ echo 'import Statements'; cat "$tmp/target.lean"; } > "$tmp/CheckTarget.lean"
lean "$tmp/CheckTarget.lean"
for goal in "${steps[@]}"; do
  dependencies=()
  case "$goal" in
    SingletonsCount) selected=("${union[@]}" "${sizes[@]}");;
    SupportClassSizes) selected=("${sizes[@]}");;
    VertexCriterion) dependencies=(ProperSupport); selected=("${nonunit[@]}");;
    ComplementCount|ZeroThirdCount) selected=("${count[@]}" "${sizes[@]}");;
    VertexSetFormula) dependencies=(VertexCriterion); selected=("${shape[@]}");;
    VertexCount) dependencies=(VertexSetFormula ComplementCount); selected=(Nat.card_coe_set_eq);;
    NonunitCriterion) selected=("${nonunit[@]}");;
    ProperSupport) selected=("${support[@]}");;
    *) selected=("${edge[@]}");;
  esac
  facts=()
  for rule in "${dependencies[@]}" "${selected[@]}"; do facts+=("$tmp/$rule.n"); done
  "$tmp/typed" normalize "$tmp/$goal.conjecture.n" "$tmp/replay.lean" "${facts[@]}"
  {
    echo 'import Statements'
    for dependency in "${dependencies[@]}"; do echo "import Step$dependency"; done
    cat "$tmp/replay.lean"
    scope=$(awk '/^namespace NCanonical\./ {print $2; exit}' "$tmp/replay.lean")
    printf '#print axioms %s.Scope1.by_rewriting\n' "$scope"
  } > "$tmp/CheckStep.lean"
  mv "$tmp/CheckStep.lean" "$tmp/Step$goal.lean"
  lean -R "$tmp" -o "$tmp/Step$goal.olean" "$tmp/Step$goal.lean" > "$tmp/audit" || { cat "$tmp/audit"; exit 1; }
  python3 - "$tmp/audit" "$scope.Scope1.by_rewriting" <<'AUDIT'
from pathlib import Path
import re
import sys
decl = sys.argv[2]
log = Path(sys.argv[1]).read_text()
match = re.search(re.escape(f"'{decl}' depends on axioms: [") + r"([^\]]*)\]", log)
if match:
    axioms = {item.strip() for item in match[1].split(",") if item.strip()}
    if axioms - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected dependencies for {decl}: {axioms}")
elif f"'{decl}' does not depend on any axioms" not in log:
    raise SystemExit(f"Missing axiom audit for {decl}")
print(f"Kernel checked {decl}")
AUDIT
  if [[ $goal == ProperSupport || $goal == VertexCriterion || $goal == VertexSetFormula || $goal == ComplementCount ]]; then
    {
      echo "import Step$goal"
      cat "$repo"/src/lean/{TypedExtract,NativeExtract,Extract}.lean
      printf '#n_extract "%s.Scope1.by_rewriting"\n' "$scope"
    } > "$tmp/ExportDerived.lean"
    lean "$tmp/ExportDerived.lean" >> "$tmp/rows"
    make_scope "$scope.Scope1.by_rewriting" "$tmp/$goal.n"
  fi
done
