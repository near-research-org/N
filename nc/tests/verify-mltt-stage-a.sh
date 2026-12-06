#!/bin/sh
# Run after bootstrapping both compilers.
set -eu
cd "$(dirname "$0")/../.."

match_output() {
  if ! printf '%s\n' "$output" | grep -Eiq -- "$1"; then
    printf '%s\n' "$compiler: missing diagnostic matching $1" "$output" >&2
    exit 1
  fi
}

for compiler in nc/bin/nc nc/bin/nc-arm64; do
  status=0
  output=$("$compiler" check nc/tests/mltt-stage-a.n 2>&1) || status=$?
  if [ "$status" -ne 1 ]; then
    printf '%s\n' "$compiler: expected exit 1, got $status" "$output" >&2
    exit 1
  fi
  output=$(printf '%s\n' "$output" | sed -n '/^THEORY StageAPlus /,$p')
  for name in chain succ_cong add_zero_r binary_app function_app quotient_rounds \
      pair_cong fst_cong snd_cong inl_cong inr_cong; do
    match_output "\\[PROVED +\\| CertMLTT *\\] $name :"
  done
  match_output '\[PARADOX BLOCKED *\] unrelated'
  match_output '1 unexpected failures?\.'
  output=$(printf '%s\n' "$output" | sed -n '/\[FAIL/,$p')
  match_output 'MLTT-THM *\] stuck_add_zero'
  match_output 'lhs *[:=] *nat_ind'
  match_output 'rhs *[:=] *n([^[:alnum:]_]|$)'
  match_output 'add_zero_r'
  match_output 'nat_ind.*[^[:alnum:]_]n([^[:alnum:]_]|$)'
  printf '%s\n' "$compiler: MLTT Stage A checks passed"
done
