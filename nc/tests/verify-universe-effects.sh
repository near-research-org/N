#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

cat > "$work/equations.n" <<'N'
category Arithmetic @ U₀ {
  enum Number { Value(x), Zero }
  plus(x, y) @ U₀ := x + y
  twice(x: u64) @ U₀ → u64 := x · 2
  magnitude(x) @ U₀ := if x ≥ 0 then x else −x
  unpack(v, bias) @ U₀ := bias + (match v { Value(x) ↦ x, Zero ↦ 0 })
  nested(v, x) @ U₀ := match v {
    Value(x) ↦ match Value(x + 1) { Value(x) ↦ x, Zero ↦ 0 }
    Zero ↦ x
  }
  count(n, acc) @ U₀ := match Value(n) {
    Value(x) ↦ if x ≤ 0 then acc else count(x − 1, acc + 1)
    Zero ↦ acc
  }
  check_result(v) := if v == 9 then "passed" else exit_code(9)
  main() := {
    result := −3 ▷ magnitude ▷ twice ▷ plus(3)
    if ¬(nested(Value(8), 42) == result ∧ unpack(Zero, 7) == 7) ∨ count(100000, 0) ≠ 100000 {
      exit_code(8)
    }
    match Value(result) { Value(x) ↦ x, Zero ↦ 0 } ▷ check_result ▷ print
  }
}
N

python3 nc/stage0_boot.py "$work/equations.n" -o "$work/stage0.c"
printf 'passed\n' > "$work/expected"
for compiler in nc/bin/nc nc/bin/nc-arm64; do
  "$compiler" compile "$work/equations.n" -o "$work/program.c" --rt "$(pwd -P)/nc/runtime/n_rt.h"
  cmp "$work/stage0.c" "$work/program.c"
  "${CC:-cc}" -std=c17 -O0 "$work/program.c" -lm -o "$work/c"
  "$work/c" > "$work/actual"
  cmp "$work/expected" "$work/actual"
  "$compiler" compile-arm64 "$work/equations.n" -o "$work/native"
  "$work/native" > "$work/actual"
  cmp "$work/expected" "$work/actual"
done

reject() {
  local source=$1 expected=$2
  shift 2
  printf 'previous artifact\n' > "$work/output"
  cp "$work/output" "$work/before"
  if "$@" "$source" -o "$work/output" > "$work/log" 2>&1; then
    echo "$* accepted $source" >&2
    exit 1
  fi
  grep -Fq "$expected" "$work/log" || { cat "$work/log" >&2; exit 1; }
  cmp "$work/before" "$work/output"
}

check_bad() {
  reject "$1" "$2" python3 nc/stage0_boot.py
  for compiler in nc/bin/nc nc/bin/nc-arm64; do
    reject "$1" "$2" "$compiler" compile
    reject "$1" "$2" "$compiler" compile-arm64
  done
}

check_bad nc/tests/universe-syscall.n 'Effect violation in pure: __svc'
check_bad nc/tests/universe-write.n 'Effect violation in pure: write_file'
cat > "$work/cycle.n" <<'N'
pure(x) @ U₀ := x ▷ first
first(x) := second(x)
second(x) := if x == 0 then first(1) else __ld64(x)
N
check_bad "$work/cycle.n" 'Effect violation in pure:'
echo 'Equation, pipeline, match, tail recursion and transitive U₀ checks passed.'
