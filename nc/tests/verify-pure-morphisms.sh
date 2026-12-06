#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
compiler=nc/bin/nc-arm64
work=$(mktemp -d)
trap 'find "$work" -depth -delete' EXIT

# Put the forbidden statement in a second input and inside a nested arm.
printf '%s\n' 'enum Path { Walk }' 'main() := 0' > "$work/main.n"
cat > "$work/loop.n" <<'N'
bad_loop(path) := {
  match path {
    Walk ↦ {
      while false { 0 }
      0
    }
  }
}
N
cat > "$work/assign.n" <<'N'
bad_assign() := {
  x := 0
  x = x + 1
  x
}
N

cat > "$work/branch.n" <<'N'
branch(c) := {
  if c { 1 } else { 2 }
}
N
cat > "$work/select.n" <<'N'
select(c) := match c { true ↦ [if c then 1 else 2], false ↦ [] }
N
cat > "$work/nil.n" <<'N'
empty(c) := match c { true ↦ [nil], false ↦ [] }
N
cat > "$work/empty-result.n" <<'N'
empty_result() := {
  return;
}
N
cat > "$work/missing-bool.n" <<'N'
incomplete(x) := [match x { true ↦ 1 }]
N
cat > "$work/missing-enum.n" <<'N'
incomplete(x) := {
  match x { Box(Empty) ↦ Empty }
}
enum E { Box(v), Empty }
N
cat > "$work/missing-int.n" <<'N'
incomplete(x) := match x { -4 ↦ 1, 0 ↦ 2 }
N
printf '%s\n' 'incomplete(x) := match x {}' > "$work/no-arms.n"
printf '%s\n' 'enum First { Shared }' 'enum Second { Shared(v) }' > "$work/duplicate.n"
printf '%s\n' 'bad(x) := match x { 1 ↦ 1, true ↦ 2, _ ↦ 0 }' > "$work/mixed-scalars.n"
printf '%s\n' 'bad(x) := { match x { A ↦ 1, B ↦ 2 } }' \
  'enum First { A }' 'enum Second { B }' > "$work/mixed-enums.n"
printf '%s\n' 'bad() := match 1 { true ↦ 1, false ↦ 0 }' > "$work/int-bool.n"
printf '%s\n' 'bad() := match -010 { true ↦ 1, _ ↦ 0 }' > "$work/neg-bool.n"
printf '%s\n' 'bad() := match false { 0 ↦ 1, _ ↦ 0 }' > "$work/bool-int.n"
printf '%s\n' 'bad() := { match Empty { true ↦ 1, false ↦ 0 } }' \
  'enum E { Empty }' > "$work/enum-bool.n"
printf '%s\n' 'bad() := match Box(1) { Empty ↦ 1, _ ↦ 0 }' \
  'enum E { Empty }' 'enum Other { Box(n) }' > "$work/wrong-enum.n"

cat > "$work/missing-pos.n" <<'N'
incomplete(x) := match x { Neg(r) ↦ r }
N
cat > "$work/missing-neg.n" <<'N'
incomplete(x) := match x { Pos(v) ↦ v }
N
printf '%s\n' 'enum BadPos { Pos(v) }' > "$work/dup-pos.n"
printf '%s\n' 'enum BadNeg { Neg }' > "$work/dup-neg.n"
printf '%s\n' 'bad(x) := match x { Pos(v) ↦ v, true ↦ 1, _ ↦ 0 }' > "$work/mixed-chu-bool.n"
printf '%s\n' 'bad(x) := match x { Pos(v) ↦ v, 1 ↦ 1, _ ↦ 0 }' > "$work/mixed-chu-int.n"
printf '%s\n' 'bad(x) := match x { Pos(v) ↦ v, Walk ↦ 1, _ ↦ 0 }' > "$work/mixed-chu-enum.n"
printf '%s\n' 'bad(x) := match x { 1 | true ↦ 0, _ ↦ 1 }' > "$work/or-mixed.n"
printf '%s\n' 'bad(x) := match x { Pos(v) | Neg ↦ 0 }' > "$work/or-binder-lhs.n"
printf '%s\n' 'bad(x) := match x { Walk | Pos(v) ↦ 0 }' > "$work/or-binder-rhs.n"
printf '%s\n' 'bad(x) := match x { _ | 1 ↦ 0 }' > "$work/or-wild-lhs.n"
printf '%s\n' 'bad(x) := match x { 1 | _ ↦ 0 }' > "$work/or-wild-rhs.n"
printf '%s\n' 'bad(x) := match x { Pos | Neg ↦ 0 }' > "$work/or-non-nullary.n"
printf '%s\n' 'bad() := match (1 == 1) { 0 ↦ 7, _ ↦ 9 }' > "$work/cmp-int.n"
printf '%s\n' 'bad() := match (true ∧ false) { 0 ↦ 7, _ ↦ 9 }' > "$work/logic-int.n"
printf '%s\n' 'bad() := match (¬true) { 0 ↦ 7, _ ↦ 9 }' > "$work/not-int.n"
printf '%s\n' 'bad() := match "x" { true ↦ 1, false ↦ 0 }' > "$work/str-bool.n"
printf '%s\n' 'bad() := match 1.5 { 0 ↦ 1, _ ↦ 2 }' > "$work/float-int.n"
printf '%s\n' 'bad() := match [1] { true ↦ 1, false ↦ 0 }' > "$work/arr-bool.n"
printf '%s\n' 'id_pos(v) := Pos(v)' 'bad() := 1 ▷⁺ id_pos' > "$work/chu-int-scrut.n"
printf '%s\n' 'id_pos(v) := Pos(v)' 'bad() := true ▷⁺ id_pos' > "$work/chu-bool-scrut.n"
printf '%s\n' 'id_pos(v) := Pos(v)' 'bad() := Walk ▷⁻ id_pos' > "$work/chu-enum-scrut.n"
printf '%s\n' 'bad(x) := match {' '  a := x' '  2' '} { true ↦ 1, false ↦ 0 }' > "$work/bind-int-scrut.n"
printf '%s\n' 'bad(x) := match {' '  a := x' '  _ := a' '  x == a' '} { 0 ↦ 7, _ ↦ 9 }' > "$work/bind-cmp-scrut.n"

printf '%s\n' 'unannotated(x) := x' > "$work/unannotated.n"
printf '%s\n' 'bad_grade() @ [Bogus] := 0' > "$work/unknown-grade.n"
printf '%s\n' 'dup_grade() @ [Ram, Ram] := 0' > "$work/dup-grade.n"
printf '%s\n' 'bad_direct() @ [Sys] := print("nope")' > "$work/direct-grade.n"
printf '%s\n' 'loud(v) := {' '  print("x")' '  Pos(v)' '}' 'entry(x) @ [Ram] := x ▷⁺ loud' > "$work/chu-pos-effect.n"
printf '%s\n' 'loud(v) := {' '  print("x")' '  Neg(v)' '}' 'entry(x) @ [Ram] := x ▷⁻ loud' > "$work/chu-neg-effect.n"
printf '%s\n' 'loud(v) @ [Ram, Sys, Out] := {' '  print("x")' '  Pos(v)' '}' 'entry(x) @ [Ram] := x ▷⁺ loud' > "$work/chu-graded-effect.n"
printf '%s\n' 'callee() @ [Ram, Sys] := 0' 'caller() @ [Ram] := callee()' > "$work/callee-boundary.n"
printf '%s\n' 'bad_hv() @ [Ram] := __hv_vm_create(0)' > "$work/hv-effect.n"

reject() {
  local command=$1 file=$2 form=$3 flag=$4 status=0
  local args=("$command" "$work/main.n" "$flag" "$work/$file.n")
  if [[ $command == compile-hv ]]; then args=("$command" "$flag" "$work/$file.n"); fi
  if [[ $command != check ]]; then args+=(-o "$work/output"); fi
  "$compiler" "${args[@]}" > "$work/log" 2>&1 || status=$?
  [[ $status == 1 ]]
  grep -F '[FAIL | FTN-SYNTAX]' "$work/log" | grep -F "$work/$file.n:${5:-}" | grep -F "$form"
  [[ ! -e $work/output ]]
}
reject_effect() {
  local command=$1 file=$2 pattern=$3 flag=$4 status=0
  local args=("$command" "$flag" "$work/$file.n")
  if [[ $command != check ]]; then args+=(-o "$work/output"); fi
  "$compiler" "${args[@]}" > "$work/log" 2>&1 || status=$?
  [[ $status == 1 ]]
  grep -F '[FAIL | FTN-EFFECT]' "$work/log" | grep -F "$pattern"
  [[ ! -e $work/output ]]
}
for command in compile-arm64 compile-hv compile check; do
  for flag in --pure-morphisms --no-if; do
    reject "$command" loop StWhile "$flag"
    reject "$command" assign StAssign "$flag"
  done
  reject "$command" branch StIf --no-if
  reject "$command" select ExSelect --no-if
  reject "$command" nil ExNil --no-if
  reject "$command" empty-result ExNil --no-if '2 forbids'
  reject "$command" missing-bool 'non-exhaustive match (missing false)' --no-if 1
  reject "$command" missing-enum 'non-exhaustive match (missing Empty)' --no-if 2
  reject "$command" missing-int 'non-exhaustive match (missing _)' --no-if 1
  reject "$command" no-arms 'non-exhaustive match (missing _)' --no-if 1
  reject "$command" duplicate 'duplicate constructor Shared' --no-if 2
  reject "$command" missing-pos 'non-exhaustive match (missing Pos)' --no-if 1
  reject "$command" missing-neg 'non-exhaustive match (missing Neg)' --no-if 1
  reject "$command" dup-pos 'duplicate constructor Pos' --no-if 1
  reject "$command" dup-neg 'duplicate constructor Neg' --no-if 1
  for file in mixed-scalars mixed-enums mixed-chu-bool mixed-chu-int mixed-chu-enum or-mixed; do
    if [[ $command == compile-hv && $file == mixed-chu-enum ]]; then continue; fi
    reject "$command" "$file" 'mixed match domains' --no-if 1
  done
  for file in or-binder-lhs or-binder-rhs or-wild-lhs or-wild-rhs; do
    if [[ $command == compile-hv && $file == or-binder-rhs ]]; then continue; fi
    reject "$command" "$file" 'or-pattern with binders or wildcard' --no-if 1
  done
  reject "$command" or-non-nullary 'wrong binder count for Pos' --no-if 1
  for file in int-bool neg-bool bool-int enum-bool wrong-enum cmp-int logic-int not-int str-bool float-int arr-bool \
              bind-int-scrut bind-cmp-scrut; do
    reject "$command" "$file" 'match domain contradicts scrutinee' --no-if 1
  done
  for file in chu-int-scrut chu-bool-scrut chu-enum-scrut; do
    if [[ $command == compile-hv && $file == chu-enum-scrut ]]; then continue; fi
    reject "$command" "$file" 'match domain contradicts scrutinee' --no-if 2
  done
  reject_effect "$command" unannotated 'missing grade annotation on unannotated' --graded-io
  reject_effect "$command" unknown-grade 'unknown or duplicate grade Bogus' --graded-io
  reject_effect "$command" dup-grade 'unknown or duplicate grade Ram' --graded-io
  reject_effect "$command" direct-grade 'Effect violation in bad_direct: print requires Ram, Out outside @ [Sys]' --graded-io
  reject_effect "$command" chu-pos-effect 'Effect violation in entry: print requires Sys, Out outside @ [Ram]' --no-if
  reject_effect "$command" chu-neg-effect 'Effect violation in entry: print requires Sys, Out outside @ [Ram]' --no-if
  reject_effect "$command" chu-graded-effect 'Effect violation in entry: loud requires Sys, Out outside @ [Ram]' --graded-io
  reject_effect "$command" callee-boundary 'Effect violation in caller: callee requires Sys outside @ [Ram]' --graded-io
  reject_effect "$command" hv-effect 'Effect violation in bad_hv: __hv_vm_create requires Sys outside @ [Ram]' --graded-io
done

# Stage0 C bootstrap enforces the same graded-IO violations.
for spec in \
  "unannotated|--graded-io|missing grade annotation on unannotated" \
  "unknown-grade|--graded-io|unknown or duplicate grade Bogus" \
  "dup-grade|--graded-io|unknown or duplicate grade Ram" \
  "direct-grade|--graded-io|Effect violation in bad_direct: print requires Ram, Out outside @ [Sys]" \
  "chu-pos-effect|--no-if|Effect violation in entry: print requires Sys, Out outside @ [Ram]" \
  "chu-neg-effect|--no-if|Effect violation in entry: print requires Sys, Out outside @ [Ram]" \
  "chu-graded-effect|--graded-io|Effect violation in entry: loud requires Sys, Out outside @ [Ram]" \
  "callee-boundary|--graded-io|Effect violation in caller: callee requires Sys outside @ [Ram]" \
  "hv-effect|--graded-io|Effect violation in bad_hv: __hv_vm_create requires Sys outside @ [Ram]"; do
  IFS='|' read -r file flag expected <<< "$spec"
  status=0
  python3 nc/stage0_boot.py "$flag" "$work/$file.n" -o "$work/output" > "$work/log" 2>&1 || status=$?
  [[ $status != 0 && ! -e $work/output ]]
  grep -F '[FAIL | FTN-EFFECT]' "$work/log" | grep -F "$expected"
done

# Built-in Pos/Neg redeclaration is also rejected in ordinary mode and stage0.
for dup_file in dup-pos dup-neg; do
  cname=Pos
  if [[ $dup_file == dup-neg ]]; then cname=Neg; fi
  for runner in "$compiler compile" "python3 nc/stage0_boot.py"; do
    if $runner "$work/$dup_file.n" -o "$work/output" > "$work/log" 2>&1; then
      echo "$runner accepted redeclaration of $cname" >&2
      exit 1
    fi
    grep -F "duplicate constructor $cname" "$work/log"
    [[ ! -e $work/output ]]
  done
done

# The constructor namespace is shared across input files in ordinary mode too.
printf '%s\n' 'enum OtherPath { Walk(n) }' > "$work/duplicate-file.n"
reject_duplicate() {
  if "$@" "$work/main.n" "$work/duplicate-file.n" -o "$work/output" > "$work/log" 2>&1; then
    echo "$* accepted a duplicate constructor" >&2
    exit 1
  fi
  grep -F 'duplicate constructor Walk' "$work/log"
  [[ ! -e $work/output ]]
}
reject_duplicate "$compiler" compile
reject_duplicate python3 nc/stage0_boot.py

# Check both runtime selection paths using a disposable compiler checkout.
mkdir -p "$work/build/nc/src"
absolute_compiler=$PWD/$compiler
runtime=nc/src/09_runtime_n1.n
cp "$work/main.n" "$work/build/nc/src/11_hv_host.n"

reject_runtime() {
  local path=$1 form=$2 status=0
  shift 2
  (cd "$work/build" && "$absolute_compiler" "$@" -o "$work/rejected-runtime") > "$work/log" 2>&1 || status=$?
  [[ $status == 1 && ! -e $work/rejected-runtime ]]
  grep -F "[FAIL | FTN-SYNTAX] $path:" "$work/log" | grep -F "$form"
}

for fixture in loop assign; do
  form=StWhile
  if [[ $fixture == assign ]]; then form=StAssign; fi
  cp "$work/$fixture.n" "$work/build/$runtime"
  reject_runtime "$work/$fixture.n" "$form" \
    compile-arm64 --pure-morphisms --runtime "$work/$fixture.n" "$work/main.n"
  reject_runtime "$runtime" "$form" compile-arm64 --pure-morphisms "$work/main.n"
  reject_runtime "$runtime" "$form" compile-arm64 --no-if "$work/main.n"
  reject_runtime "$runtime" "$form" compile-hv --no-if "$work/main.n"
  reject_runtime "$runtime" "$form" build-hv
done
mkdir -p "$work/custom/nc/src"
custom_runtime="$work/custom/$runtime"
cp "$work/branch.n" "$custom_runtime"
reject_runtime "$custom_runtime" StIf compile-arm64 --no-if --runtime "$custom_runtime" "$work/main.n"

# build-hv also checks the implicit host after accepting the runtime. The host
# is graded, so an ungraded morphism stops at its head and a graded one still
# reaches the conditional inside its body.
cp "$runtime" "$work/build/$runtime"
cp "$work/select.n" "$work/build/nc/src/11_hv_host.n"
status=0
(cd "$work/build" && "$absolute_compiler" build-hv -o "$work/rejected-host") > "$work/log" 2>&1 || status=$?
[[ $status == 1 && ! -e $work/rejected-host ]]
grep -F '[FAIL | FTN-EFFECT] nc/src/11_hv_host.n:1' "$work/log" | grep -F 'missing grade annotation on select'
printf '%s\n' 'select(c) @ [Ram, Sys] := match c { true ↦ [if c then 1 else 2], false ↦ [] }' \
  > "$work/build/nc/src/11_hv_host.n"
status=0
(cd "$work/build" && "$absolute_compiler" build-hv -o "$work/rejected-host") > "$work/log" 2>&1 || status=$?
[[ $status == 1 && ! -e $work/rejected-host ]]
grep -F '[FAIL | FTN-SYNTAX] nc/src/11_hv_host.n:' "$work/log" | grep -F ExSelect

# Alternate the two recursive sites. Each needs the old values of both a and
# b. A normal call would consume at least 80 bytes per step in arguments alone.
cat > "$work/count.n" <<'N'
enum Route { Left(step), Right }
count(n, a, b, total, route, other) @ U₀ := {
  match route {
    Left(step) ↦ {
      next := n − step
      match n {
        0 ↦ total + a
        _ ↦ count(next, b, a, total + n, other, route)
      }
    }
    Right ↦ match n {
      0 ↦ total + a
      _ ↦ match other {
        Left(step) ↦ count(n − step, b, a, total + n, other, route)
        Right ↦ 0
      }
    }
  }
}
main() := print(int_to_str(count(1000001, 17, 91, 0, Left(1), Right)))
N

printf '%s\n' '500001500092' > "$work/expected"
"$compiler" compile-arm64 --no-if --runtime "$PWD/$runtime" "$work/count.n" -o "$work/count"
"$work/count" > "$work/native"
cmp "$work/expected" "$work/native"
echo "Native ARM64, 1,000,001 steps: $(cat "$work/native")"

# count and main are the last two emitted functions. Locate count's actual
# body after its SP subtraction, then inspect both recursive branch sites.
otool -tvV "$work/count" | awk '
  function address(s) { sub(/^0x/, "", s); sub(/^0+/, "", s); return s }
  $2 == "stp" && $3 == "x29," && $4 == "x30," { ++f; entry[f] = address($1) }
  $2 == "sub" && $3 == "sp," && $4 == "sp," && $5 == "x9" { body[f] = NR + 1 }
  NR == body[f] { target[f] = address($1) }
  $2 == "b" && address($3) == target[f] { ++edges[f] }
  $2 == "bl" && address($3) == entry[f] { ++calls[f] }
  END { exit !(f >= 2 && edges[f-1] == 2 && !calls[f-1]) }
'
echo 'ARM64 disassembly: both recursive branches reuse the allocated frame.'

# Both C tail branches must lower to staged arguments followed by a back edge.
"$compiler" compile --no-if "$work/count.n" -o "$work/count.c"
[[ $(grep -c 'goto _recur;' "$work/count.c") == 2 ]]
"${CC:-cc}" -std=c17 -D_POSIX_C_SOURCE=200809L -I nc/runtime "$work/count.c" -o "$work/count-c"
"$work/count-c" > "$work/c-output"
cmp "$work/expected" "$work/c-output"

"$compiler" build-hv -o "$work/nc-hv"
"$compiler" compile-hv --no-if "$work/count.n" -o "$work/count.bin"
"$work/nc-hv" "$work/count.bin" > "$work/guest"
cmp "$work/expected" "$work/guest"
echo "EL1 ARM64, 1,000,001 steps: $(cat "$work/guest")"

# Resolve the enum after reading both files. Exercise statement and expression
# binders, a parameter in an inline intrinsic, and a block-local declaration.
cat > "$work/shadow.n" <<'N'
unbox(x) := {
  match x { Box(Empty) ↦ Empty, Empty ↦ 0 }
}
in_expr(x) := 1 + match x { Box(Empty) ↦ Empty, Empty ↦ 0 }
param(Empty) := match Empty { 23 ↦ u64_band(15, Empty), _ ↦ 0 }
local(x) := {
  Empty := x
  match Empty { 7 ↦ Empty, _ ↦ 0 }
}
bound(x) := match x { Box(Empty) ↦ match Empty { true ↦ 9, false ↦ 0 }, Empty ↦ 0 }
main() := {
  print(int_to_str(unbox(Box(7))))
  print(int_to_str(in_expr(Box(7))))
  print(int_to_str(param(23)))
  print(int_to_str(local(7)))
  print(int_to_str(unbox(Empty)))
  print(int_to_str(bound(Box(true))))
}
N
printf '%s\n' 'enum E { Box(v), Empty }' > "$work/enum.n"
"$compiler" compile-arm64 --no-if "$work/shadow.n" "$work/enum.n" -o "$work/shadow"
"$compiler" compile --no-if "$work/shadow.n" "$work/enum.n" -o "$work/shadow.c"
"${CC:-cc}" -std=c17 -D_POSIX_C_SOURCE=200809L -I nc/runtime "$work/shadow.c" -o "$work/shadow-c"
printf '%s\n' 7 8 7 7 0 9 > "$work/shadow-expected"
for binary in shadow shadow-c; do
  "$work/$binary" > "$work/shadow-output"
  cmp "$work/shadow-expected" "$work/shadow-output"
done
echo 'C and ARM64 shadowing: 7, 8, 7, 7, 0, 9.'

# An exhaustive Boolean table can still receive a foreign tag at an untyped
# call boundary. Reaching the following print would expose a silent fallback.
cat > "$work/wrong-tag.n" <<'N'
bit(x) := match x { true ↦ 1, false ↦ 0 }
main() := print(int_to_str(bit(1)))
N
"$compiler" compile-arm64 --no-if "$work/wrong-tag.n" -o "$work/wrong-tag"
"$compiler" compile --no-if "$work/wrong-tag.n" -o "$work/wrong-tag.c"
"${CC:-cc}" -std=c17 -D_POSIX_C_SOURCE=200809L -I nc/runtime "$work/wrong-tag.c" -o "$work/wrong-tag-c"
for binary in wrong-tag wrong-tag-c; do
  status=0
  "$work/$binary" > "$work/wrong-tag-output" || status=$?
  [[ $status == 1 && ! -s $work/wrong-tag-output ]]
done
echo 'C and ARM64 reject a foreign tag at the exhaustive Boolean table.'

# Ordinary mode permits heterogeneous arms and must distinguish their tags.
cat > "$work/literals.n" <<'N'
enum Payload { Box(n) }
enum Marker { Empty }
integer_arm(v) := match v { 0 ↦ 20, 1 ↦ 21, _ ↦ 22 }
which(x) := 10 + match x {
  false ↦ 1, 0 ↦ 2, true ↦ 3, 1 ↦ 4, −9 ↦ 5, 0008 ↦ 6, Box(n) ↦ n
  -4 ↦ 9, _ ↦ 8
}
main() := {
  print(int_to_str(which(false)))
  print(int_to_str(which(0)))
  print(int_to_str(which(true)))
  print(int_to_str(which(1)))
  print(int_to_str(which(−9)))
  print(int_to_str(which(8)))
  print(int_to_str(which(Box(7))))
  print(int_to_str(which(9)))
  print(int_to_str(which(-4)))
  print(int_to_str(which([])))
  print(int_to_str(integer_arm(0)))
  print(int_to_str(integer_arm(1)))
  print(int_to_str(integer_arm(false)))
  print(int_to_str(integer_arm(true)))
  print(int_to_str(integer_arm(Empty)))
  print(int_to_str(integer_arm("heap" + int_to_str(1))))
}
N
"$compiler" compile-arm64 --runtime "$runtime" "$work/literals.n" -o "$work/literals"
"$compiler" compile "$work/literals.n" -o "$work/literals.c"
"${CC:-cc}" -std=c17 -D_POSIX_C_SOURCE=200809L -I nc/runtime "$work/literals.c" -o "$work/literals-c"
printf '%s\n' 11 12 13 14 15 16 17 18 19 18 20 21 22 22 22 22 > "$work/literal-expected"
for binary in literals literals-c; do
  "$work/$binary" > "$work/literal-output"
  cmp "$work/literal-expected" "$work/literal-output"
done

# Both minus spellings and leading zeros denote the same decimal integer.
cat > "$work/decimal.n" <<'N'
main() := {
  print(int_to_str(-010))
  print(int_to_str(match -010 { −010 ↦ 1, _ ↦ 0 }))
  print(int_to_str(match −010 { -010 ↦ 2, _ ↦ 0 }))
  print(int_to_str(match 010 { 10 ↦ 3, _ ↦ 0 }))
  print(int_to_str(0008))
  print(int_to_str(match true { _ ↦ 000 }))
}
N
"$compiler" compile-arm64 --no-if "$work/decimal.n" -o "$work/decimal"
"$compiler" compile --no-if "$work/decimal.n" --rt "$PWD/nc/runtime/n_rt.h" -o "$work/decimal.c"
python3 nc/stage0_boot.py "$work/decimal.n" -o "$work/decimal-stage0.c"
cmp "$work/decimal.c" "$work/decimal-stage0.c"
"${CC:-cc}" -std=c17 -D_POSIX_C_SOURCE=200809L "$work/decimal.c" -o "$work/decimal-c"
printf '%s\n' -10 1 2 3 8 0 > "$work/decimal-expected"
for binary in decimal decimal-c; do
  "$work/$binary" > "$work/decimal-output"
  cmp "$work/decimal-expected" "$work/decimal-output"
done
echo 'C, stage0 C, and ARM64 agree on signed decimal literals.'

# Read the actual HVC results in X0, including an empty write and a guest
# exit whose numeric value coincides with the host framework failure status.
cat > "$work/abi.n" <<'N'
main() := {
  print(int_to_str(__svc(4, 3, 0, 0, 0, 0, 0)))
  print(int_to_str(__svc(4, 1, 0, 1, 0, 0, 0)))
  print(int_to_str(__svc(4, 1, 0, 0, 0, 0, 0)))
  print(int_to_str(__svc(197, 0, 0, 0, 0, 0, 0)))
  print(int_to_str(__svc(999, 0, 0, 0, 0, 0, 0)))
  exit_code(70)
}
N
"$compiler" compile-hv --no-if "$work/abi.n" -o "$work/abi.bin"
printf '%s\n' -9 -14 0 -12 -78 > "$work/abi-expected"
status=0
"$work/nc-hv" "$work/abi.bin" > "$work/abi-output" 2> "$work/abi-error" || status=$?
[[ $status == 70 && ! -s $work/abi-error ]]
cmp "$work/abi-expected" "$work/abi-output"
echo 'HVC X0 results: -9, -14, 0, -12, -78. Guest exit 70, empty stderr.'

# The statement-form conditional also lowers the last value of each block
# to a tail position, including a nested arm with a local binding.
cat > "$work/block.n" <<'N'
enum BlockRoute { Repeat }
block_count(n, total, route) := {
  if n == 0 {
    total
  } else {
    match route {
      Repeat ↦ {
        next := total + 1
        block_count(n − 1, next, route)
      }
    }
  }
}
main() := print(int_to_str(block_count(1000001, 0, Repeat)))
N
"$compiler" compile-arm64 --pure-morphisms "$work/block.n" -o "$work/block"
[[ $("$work/block") == 1000001 ]]
echo 'Nested conditional and match blocks: 1,000,001 steps.'

hook=(plugins/n1/server/n1_json.n plugins/n1/hooks/enforce_n1_mcp.n)
"$compiler" check --no-if nc/src/11_hv_host.n > "$work/host-check"
"$compiler" check --graded-io nc/src/11_hv_host.n > "$work/host-graded-check"
! grep -Eq '@ \[[^]]*\b(Disk|Clock)\b' nc/src/11_hv_host.n
"$compiler" check --pure-morphisms "${hook[@]}" > "$work/hook-check"
"$compiler" compile-arm64 --pure-morphisms "${hook[@]}" -o "$work/hook"
printf '{}\n' | "$work/hook" | grep -Fx '{"decision":"allow"}'
echo 'AST & graded-IO audit passed for 11_hv_host.n (--graded-io, zero Disk/Clock), n1_json.n and enforce_n1_mcp.n (--pure-morphisms).'

# End-to-end Polarized Chu composition, or-patterns, tag safety, short-circuiting,
# non-colliding binders, graded IO, and 1,000,001-step ARM64/C/EL1 TCO through ▷⁺.
cat > "$work/chu_io.n" <<'N'
enum Tag { Alpha, Beta, Gamma }
enum Shadow { Empty }

add_pos(v, delta) @ U₀ := Pos(v + delta)
recover(r, bias) @ U₀ := Pos(r + bias)
bomb(x) @ [Sys] := {
  exit_code(99)
  Pos(x)
}

unwrap_chu(x) @ U₀ := match x { Pos(v) ↦ v, Neg(r) ↦ −r }

or_int(v) @ U₀ := match v {
  1 | 2 ↦ 10
  −4 | 0 ↦ 20
  _ ↦ 30
}

or_bool(b) @ U₀ := match b { true | false ↦ 1 }

or_enum(t) @ U₀ := match t {
  Alpha | Beta ↦ 11
  Gamma ↦ 22
}

# Prove fresh synthetic binders never collide with user __chu_0 / __chu_1 locals.
nested_chu(__chu_0, __chu_1) @ U₀ :=
  Pos(__chu_0) ▷⁺ (x ↦ Pos(__chu_1) |+> (y ↦ {
    sum := x · 10 + y
    Pos(sum) ▷⁺ add_pos(1)
  }))

# Inline binder must shadow global nullary constructor Empty.
shadow_chu() @ U₀ := Pos(7) ▷⁺ (Empty ↦ match Empty { 7 ↦ Pos(Empty + 2), _ ↦ Neg(1) })

# 1,000,001-step tail recursion through both inline ▷⁺ and named-fn ▷⁺.
chu_step(n) @ U₀ := Pos(n − 1)
chu_count(n, acc) @ U₀ := match n {
  0 ↦ Pos(acc)
  _ ↦ match n % 2 {
    0 ↦ chu_step(n) ▷⁺ (next ↦ {
      updated := acc + n
      chu_count(next, updated)
    })
    _ ↦ chu_step(n) |+> chu_count(acc + n)
  }
}

len_ram(xs) @ [Ram] := vec_len(xs)
say(n) @ [Ram, Sys, Out] := print(int_to_str(n))

main() @ [Ram, Sys, In, Out] := {
  _args := cli_args()
  say(unwrap_chu(Pos(10) ▷⁺ add_pos(5)))
  say(unwrap_chu(Pos(10) |+> add_pos(7)))
  say(unwrap_chu(Neg(3) ▷⁻ recover(100)))
  say(unwrap_chu(Neg(4) |-> recover(200)))
  say(unwrap_chu(Neg(9) ▷⁺ bomb))
  say(unwrap_chu(Neg(8) ▷⁺ (v ↦ bomb(v))))
  say(unwrap_chu(Pos(6) ▷⁻ bomb))
  say(unwrap_chu(Pos(5) ▷⁻ (r ↦ bomb(r))))
  say(unwrap_chu(Pos(3) ▷⁺ (_ ↦ Pos(44))))
  say(unwrap_chu(nested_chu(5, 6)))
  say(unwrap_chu(shadow_chu()))
  say(or_int(1))
  say(or_int(2))
  say(or_int(−4))
  say(or_int(0))
  say(or_int(9))
  say(or_int(false))
  say(or_int(true))
  say(or_int(Alpha))
  say(or_int("hi"))
  say(or_bool(true) + or_bool(false))
  say(or_enum(Alpha) + or_enum(Beta) + or_enum(Gamma))
  say(len_ram([1, 2, 3]))
  say(unwrap_chu(chu_count(1000001, 0)))
}
N

printf '%s\n' 15 17 103 204 -9 -8 6 5 44 57 9 10 10 20 20 30 30 30 30 30 2 44 3 500001500001 > "$work/chu-expected"
"$compiler" compile-arm64 --graded-io "$work/chu_io.n" -o "$work/chu-native"
"$work/chu-native" > "$work/chu-native-out"
cmp "$work/chu-expected" "$work/chu-native-out"

# Verify zero recursive bl in ARM64 disassembly for chu_count (2 back edges, 0 recursive bl).
otool -tvV "$work/chu-native" | awk '
  function address(s) { sub(/^0x/, "", s); sub(/^0+/, "", s); return s }
  $2 == "stp" && $3 == "x29," && $4 == "x30," { ++f; entry[f] = address($1) }
  $2 == "sub" && $3 == "sp," && $4 == "sp," && $5 == "x9" { body[f] = NR + 1 }
  NR == body[f] { target[f] = address($1) }
  $2 == "b" && address($3) == target[f] { ++edges[f] }
  $2 == "bl" && address($3) == entry[f] { ++calls[f] }
  END { exit !(f >= 4 && edges[f-3] == 2 && !calls[f-3]) }
'

"$compiler" compile --graded-io "$work/chu_io.n" --rt "$PWD/nc/runtime/n_rt.h" -o "$work/chu.c"
python3 nc/stage0_boot.py --graded-io "$work/chu_io.n" -o "$work/chu-stage0.c"
cmp "$work/chu.c" "$work/chu-stage0.c"
[[ $(grep -c 'goto _recur;' "$work/chu.c") == 2 ]]
"${CC:-cc}" -std=c17 -D_POSIX_C_SOURCE=200809L "$work/chu.c" -o "$work/chu-c"
"$work/chu-c" > "$work/chu-c-out"
cmp "$work/chu-expected" "$work/chu-c-out"

"$compiler" compile-hv --graded-io "$work/chu_io.n" -o "$work/chu.bin"
"$work/nc-hv" "$work/chu.bin" > "$work/chu-guest-out"
cmp "$work/chu-expected" "$work/chu-guest-out"
echo 'Polarized Chu (▷⁺/▷⁻), or-patterns, tag safety, graded IO, and 1,000,001-step TCO passed (C, stage0 C, ARM64, EL1).'

# A match binder, an inline ▷⁺ binder or a block-local declaration that reuses
# the name of an enclosing sequence binding must read the inner value. The
# enclosing binding lives in a _caseK slot when the sequence is a tail value.
cat > "$work/bind_shadow.n" <<'N'
enum Cell { Wrap(v) }
enum Shadow { Empty }

arm_shadow(n, acc, cell) @ U₀ := match n {
  0 ↦ acc
  _ ↦ {
    a := 1000
    match cell {
      Wrap(a) ↦ arm_shadow(n − 1, acc + a, cell)
    }
  }
}

chu_shadow(n, acc) @ U₀ := match n {
  0 ↦ Pos(acc)
  _ ↦ {
    a := 0
    Pos(n − 1) ▷⁺ (a ↦ chu_shadow(a, acc + a + 1))
  }
}

deep_shadow(n, acc, cell) @ U₀ := match n {
  0 ↦ acc
  _ ↦ {
    a := 500
    match cell {
      Wrap(a) ↦ {
        b := a + 1
        a := b · 2
        deep_shadow(n − 1, acc + a, cell)
      }
    }
  }
}

expr_shadow(x, cell) @ U₀ := 1 + {
  a := x + 1
  b := {
    a := a · 10
    a + 1
  }
  a + b + match cell { Wrap(a) ↦ a }
}

let_shadow(x, cell) @ U₀ := {
  a := x + 1
  match cell {
    Wrap(v) ↦ {
      a := v · 2
      a + 1
    }
  }
}

outer_after(x, cell) @ U₀ := {
  a := x + 1
  inner := match cell { Wrap(a) ↦ a · 100 }
  inner + a
}

discard(x) @ U₀ := 0 + {
  _ := x · 3
  x + 1
}

# The bound name hides the nullary constructor, so no enum domain is inferred.
bound_scrut(x) @ U₀ := match {
  Empty := x
  Empty
} { true ↦ 1, false ↦ 0 }

unwrap(x) @ U₀ := match x { Pos(v) ↦ v, Neg(r) ↦ −r }
say(n) @ [Ram, Sys, Out] := print(int_to_str(n))

main() @ [Ram, Sys, Out] := {
  say(arm_shadow(3, 0, Wrap(7)))
  say(unwrap(chu_shadow(4, 0)))
  say(deep_shadow(2, 0, Wrap(4)))
  say(expr_shadow(2, Wrap(5)))
  say(let_shadow(2, Wrap(5)))
  say(outer_after(2, Wrap(5)))
  say(discard(6))
  say(bound_scrut(true) + bound_scrut(false) · 10)
  say(arm_shadow(1000001, 0, Wrap(2)))
}
N
printf '%s\n' 21 10 20 40 11 503 7 1 2000002 > "$work/bind-shadow-expected"
"$compiler" compile-arm64 --graded-io "$work/bind_shadow.n" -o "$work/bind-shadow-native"
"$work/bind-shadow-native" > "$work/bind-shadow-native-out"
cmp "$work/bind-shadow-expected" "$work/bind-shadow-native-out"
"$compiler" compile --graded-io "$work/bind_shadow.n" --rt "$PWD/nc/runtime/n_rt.h" -o "$work/bind-shadow.c"
python3 nc/stage0_boot.py --graded-io "$work/bind_shadow.n" -o "$work/bind-shadow-stage0.c"
cmp "$work/bind-shadow.c" "$work/bind-shadow-stage0.c"
[[ $(grep -c 'goto _recur;' "$work/bind-shadow.c") == 3 ]]
"${CC:-cc}" -std=c17 -D_POSIX_C_SOURCE=200809L "$work/bind-shadow.c" -o "$work/bind-shadow-c"
"$work/bind-shadow-c" > "$work/bind-shadow-c-out"
cmp "$work/bind-shadow-expected" "$work/bind-shadow-c-out"
"$compiler" compile-hv --graded-io "$work/bind_shadow.n" -o "$work/bind-shadow.bin"
"$work/nc-hv" "$work/bind-shadow.bin" > "$work/bind-shadow-guest-out"
cmp "$work/bind-shadow-expected" "$work/bind-shadow-guest-out"
for file in bind-int-scrut bind-cmp-scrut; do
  status=0
  python3 nc/stage0_boot.py --no-if "$work/$file.n" -o "$work/output" > "$work/log" 2>&1 || status=$?
  [[ $status != 0 && ! -e $work/output ]]
  grep -F '[FAIL | FTN-SYNTAX]' "$work/log" | grep -F 'match domain contradicts scrutinee'
done
echo 'Inner binders shadow an enclosing sequence binding (C, stage0 C, ARM64, EL1): 21, 10, 20, 40, 11, 503, 7, 1, 2000002.'

# Verify custom runtime also enforces --graded-io.
cp "$work/unannotated.n" "$custom_runtime"
status=0
(cd "$work/build" && "$absolute_compiler" compile-arm64 --graded-io --runtime "$custom_runtime" "$work/chu_io.n" -o "$work/rejected-graded-rt") > "$work/log" 2>&1 || status=$?
[[ $status == 1 && ! -e $work/rejected-graded-rt ]]
grep -F "[FAIL | FTN-EFFECT] $custom_runtime:" "$work/log" | grep -F 'missing grade annotation on unannotated'

# Simulate a checkout upgrade. The cached executable predates the seed and
# cannot compile a hook. The launcher must provision the real new compiler.
cache="$work/checkout"
mkdir -p "$cache"/nc/{bin,seed,src,runtime} "$cache"/plugins/n1/{server,hooks}
cp nc/seed/nc-arm64.gz "$cache/nc/seed/"
cp nc/src/09_runtime_n1.n "$cache/nc/src/"
cp nc/runtime/n_rt.h "$cache/nc/runtime/"
cp "${hook[0]}" "$cache/plugins/n1/server/"
cp "${hook[1]}" plugins/n1/hooks/enforce-n1-mcp "$cache/plugins/n1/hooks/"
printf '#!/bin/sh\nexit 1\n' > "$cache/nc/bin/nc-arm64"
chmod +x "$cache/nc/bin/nc-arm64"
touch -t 200001010000 "$cache/nc/bin/nc-arm64"
printf '{}' | NC_ARM64_COMPILER= N_REPO_ROOT="$cache" "$cache/plugins/n1/hooks/enforce-n1-mcp" |
  grep -Fx '{"decision":"allow"}'
gzip -dc "$cache/nc/seed/nc-arm64.gz" | cmp - "$cache/nc/bin/nc-arm64"
echo 'Hook upgrade: stale cached compiler refreshed from the bundled seed.'
