#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."

test_root=$(mktemp -d)
trap 'find "$test_root" -depth -delete' EXIT
commit=$(git rev-parse HEAD)
export SOURCE_DATE_EPOCH
SOURCE_DATE_EPOCH=$(git show -s --format=%ct "$commit")
fixture=nc/tests/paper-pipeline.n
pillar=nc/nt/FTN_v2_4Pillar.n
base=https://github.com/near-research-org/N
other=1111111111111111111111111111111111111111
[[ $commit != "$other" ]] || other=2222222222222222222222222222222222222222

reject() {
  local expected=$1 log=$work/${2##*/}.log
  shift
  if "$compiler" peer-review-paper "$@" > "$log" 2>&1; then
    echo "$compiler accepted $1 unexpectedly" >&2
    exit 1
  fi
  if ! grep -F -- "$expected" "$log" || ! grep -Fq '[PEER REVIEW FAIL]' "$log"; then
    cat "$log" >&2
    exit 1
  fi
}

check_pipeline() {
  local compiler=$1 work=$test_root/${1##*/} tex md output pid status=0
  local jobs=()
  mkdir "$work"
  tex=$work/fixture.tex
  md=$work/fixture.md
  "$compiler" export-paper "$pillar" -o "$work/pillar.tex" --md "$work/pillar.md" --commit "$commit" &
  pid=$!
  "$compiler" export-paper "$fixture" -o "$tex" --md "$md" --title 'A Literate Proof' || status=1
  wait "$pid" || status=1
  [[ $status == 0 ]]

  for output in "$tex" "$md"; do
    grep -Fq "$base/blob/$commit/$fixture#L14" "$output"
    grep -Fq 'This declaration exhibits the canonical inhabitant of Unit.' "$output"
    grep -Fq 'CertRefl' "$output"
    grep -Fq 'CertMLTT' "$output"
  done
  grep -Fq '\lean{PaperWitness.unit_witness}' "$tex"
  grep -Fq '\textbf{Lean 4}' "$tex"
  grep -Fq 'def unit_witness' "$md"
  for output in "$work/pillar.tex" "$work/pillar.md"; do
    grep -Fq "$base/blob/$commit/$pillar#L4" "$output"
    grep -Fq 'FTN_V2_Four_Pillars.add_zero_r' "$output"
  done

  sed "s@/blob/$commit/@/blob/main/@" "$tex" > "$work/floating.tex"
  reject 'blob/main must use a 40-hex commit SHA' "$work/floating.tex" "$fixture" --no-pdf &
  jobs+=("$!")

  sed "s@/blob/$commit/@/tree/$other/@" "$tex" > "$work/mismatched.tex"
  reject "differs from --commit $commit" "$work/mismatched.tex" "$fixture" --commit "$commit" --no-pdf &
  jobs+=("$!")

  sed 's/PaperWitness\.unit_witness/PaperWitness.absent_witness/g' "$tex" > "$work/missing.tex"
  reject '[MISSING]' "$work/missing.tex" "$fixture" --no-pdf &
  jobs+=("$!")

  sed -E '/^[[:space:]]*(#|--)/d' "$fixture" > "$work/undocumented.n"
  cp "$tex" "$work/undocumented.tex"
  reject 'has no section or explanatory comments' "$work/undocumented.tex" "$work/undocumented.n" --no-pdf &
  jobs+=("$!")

  {
    head -n 13 "$fixture"
    printf '  -- %0160d is too wide\n' 0
    tail -n +14 "$fixture"
  } > "$work/commented.n"
  cp "$tex" "$work/wide.tex"
  reject 'exceeds 160 on line' "$work/wide.tex" "$work/commented.n" --no-pdf &
  jobs+=("$!")

  sed '/\\end{document}/d' "$tex" > "$work/warnings.tex"
  cat >> "$work/warnings.tex" <<'TEX'
\ref{missing-label}\cite{missing-citation}
\char"1F600
\hbox to 1pt{This text overfills the box.}
\end{document}
TEX
  reject 'Tectonic reported undefined references or citations' "$work/warnings.tex" "$fixture" --pdf-out "$work/warnings.pdf" &
  jobs+=("$!")

  "$compiler" peer-review-paper "$tex" "$fixture" --commit "$commit" --pdf-out "$work/reviewed.pdf" > "$work/review.log" || status=1
  cat "$work/review.log"
  grep -Fq '[PEER REVIEW PASSED]' "$work/review.log"
  grep -Fq '[N1 READABILITY]' "$work/review.log"
  grep -Eq '\[LEAN READABILITY\] max line width [0-9]+ <= 160, comments preserved' "$work/review.log"
  grep -Fq '0 imports, 0 axioms, 0 sorry/sorryAx' "$work/review.log"
  [[ $(head -c 5 "$work/reviewed.pdf") == %PDF- ]]
  for pid in "${jobs[@]}"; do
    wait "$pid" || status=1
  done
  [[ $status == 0 ]]
  grep -E '^\[PDF AUDIT\].*Reference .*undefined' "$work/warnings.tex.log"
  grep -E '^\[PDF AUDIT\].*Citation .*undefined' "$work/warnings.tex.log"
  grep -E '^\[PDF AUDIT\].*Missing character' "$work/warnings.tex.log"
  grep -F '[PDF AUDIT] Overfull \hbox' "$work/warnings.tex.log"
  [[ ! -e "$work/warnings.pdf" ]]
  "$compiler" peer-review-paper "$work/pillar.tex" "$pillar" --commit "$commit" --no-pdf
  printf '%s\n' "$compiler: paper pipeline checks passed"
}

check_pipeline nc/bin/nc &
c_pid=$!
check_pipeline nc/bin/nc-arm64 &
arm_pid=$!
status=0
wait "$c_pid" || status=1
wait "$arm_pid" || status=1
if [[ $status == 0 ]]; then
  for artifact in fixture.tex fixture.md pillar.tex pillar.md reviewed.pdf; do
    cmp "$test_root/nc/$artifact" "$test_root/nc-arm64/$artifact"
  done
fi
exit "$status"
