#!/bin/sh
# Run after bootstrapping both compilers.
set -eu
cd "$(dirname "$0")/../.."

work=$(mktemp -d)
trap 'find "$work" -depth -delete' 0
log="$work/output"

fail() {
  printf '%s\n' "$compiler: $*" >&2
  cat "$log" >&2
  exit 1
}

run_exit_one() {
  status=0
  "$compiler" "$@" >"$log" 2>&1 || status=$?
  [ "$status" -eq 1 ] || fail "expected exit 1 from $*, got $status"
}

contains() {
  grep -Fq -- "$1" "$log" || fail "missing diagnostic: $1"
}

for compiler in nc/bin/nc nc/bin/nc-arm64; do
  run_exit_one check nc/tests/strict-conjecture.n
  contains '  [FAIL   | CONJECTURE] open_foo : Empty (UNPROVED CONJECTURE — BUILD FAILED)'
  contains "  [PARADOX BLOCKED   ] use_open_foo : Kernel rejected (Unbound variable 'open_foo')"
  contains '  [PROVED | CertMLTT ] downstream : [UNCONDITIONAL]'
  contains '  [PROVED | CertMLTT ] with_hyp : [CONDITIONAL: 1 hyps (hyp)]'
  contains '31 CAD tear/saddle/Lob probes verified, 1 unexpected failures.'

  run_exit_one check nc/tests/strict-conjecture-type-errors.n
  contains '  [FAIL   | MLTT-TY ] ill_typed : Expected a type in some universe U(k)'
  contains '  [FAIL   | COND-BLK] blocked : Unconditional theorem rejected (1 uninstantiated hypothesis/parameter(s): hyp)'
  contains '  [FAIL   | CONJECTURE] open_poly : Pi(A : U(u)) => Pi(a : A) => Eq(A, a, a) (UNPROVED CONJECTURE — BUILD FAILED)'
  contains "  [PARADOX BLOCKED   ] use_open_poly : Kernel rejected (Unknown universe-polymorphic declaration 'open_poly')"
  contains '31 CAD tear/saddle/Lob probes verified, 3 unexpected failures.'

  run_exit_one check nc/tests/strict-conjecture-removed-syntax.n
  contains "Unexpected token 'conditional' in theory RemovedConditionalSyntax"

  run_exit_one export-lean nc/tests/strict-conjecture.n -o "$work/unproved.lean"
  contains 'Lean export blocked by unproved conjecture: StrictConjecture.open_foo'
  [ ! -e "$work/unproved.lean" ] || fail "export wrote a Lean file"
  printf '%s\n' "$compiler: strict conjecture checks passed"
done
