#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'find "$work" -depth -delete' EXIT

cat > "$work/library.n" <<'N'
# A library definition.
def double(q) = q + q
# A space from a dependency.
space Imported (stage 7) {
  reflect norm from FTN_RecursiveCompass_Chain.prime_norm_multiplicative
  var q : HQ
  # Delimiters /- and -/ are literal source documentation.
  claim double_agrees : double(q) == q + q
}
N
cat > "$work/Example.n" <<'N'
use "library.n"
# Stage documentation.
theory Example (stage 8) {
  reflect agreement from Imported.double_agrees
  thm grounded : cad_prop("Imported.double_agrees") = cad_wit("Imported.double_agrees");
  # Fields may depend on earlier fields.
  record Packed : U(1) { Carrier : U(0), value : Carrier }
  # A transparent pair type.
  def Two : U(0) = Pair(Nat, Nat);
  # This comment belongs to neither declaration.

  def eight : Nat = succ(succ(succ(succ(succ(succ(succ(succ(zero))))))));
  # A pair of literal stage indices.
  unconditional thm indices : Two = dpair(eight, eight);
  # A second line of evidence.
  # Keep the original line break.
  thm same : Eq(Nat, eight, eight) = refl;
}
N
artifact="$work/Example.lean"
nc/bin/nc export-lean "$work/Example.n" -o "$artifact" --print-axioms
python3 - "$artifact" <<'PY'
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
width = max(map(len, source.splitlines()))
assert width <= 160, f"Lean max line width {width} exceeds 160"
for comment, decl in [
    ("A library definition.", "def double "),
    ("A space from a dependency.", "namespace Imported"),
    ("Delimiters /- and -/ are literal source documentation.", "theorem double_agrees"),
    ("Stage documentation.", "namespace Example"),
    ("Fields may depend on earlier fields.", "def Packed"),
    ("A transparent pair type.", "def Two"),
    ("A pair of literal stage indices.", "def indices "),
    ("A second line of evidence.\n-- Keep the original line break.", "def same "),
]:
    assert f"-- {comment}\n{decl}" in source, (comment, decl)
assert "This comment belongs to neither declaration" not in source
assert "N1.Pair Nat Nat" in source
assert "N1.atStage 8 indices" in source
assert "def eight : Nat :=\n  8" in source
PY
if [ "${N1_VERIFY_LEAN:-0}" = 1 ]; then
  lean "$artifact" > "$work/audit"
  for name in Imported.double_agrees Example.indices Example.same; do
    grep -Fx "'$name' does not depend on any axioms" "$work/audit"
  done
  test "$(grep -c 'does not depend on any axioms$' "$work/audit")" -eq 308
  test "$(wc -l < "$work/audit")" -eq 308
fi
