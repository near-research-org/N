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
  for file in mixed-scalars mixed-enums; do
    reject "$command" "$file" 'mixed match domains' --no-if 1
  done
  for file in int-bool neg-bool bool-int enum-bool wrong-enum; do
    reject "$command" "$file" 'match domain contradicts scrutinee' --no-if 1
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

# build-hv also checks the implicit host after accepting the runtime.
cp "$runtime" "$work/build/$runtime"
cp "$work/select.n" "$work/build/nc/src/11_hv_host.n"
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
"$compiler" check --pure-morphisms "${hook[@]}" > "$work/hook-check"
"$compiler" compile-arm64 --pure-morphisms "${hook[@]}" -o "$work/hook"
printf '{}\n' | "$work/hook" | grep -Fx '{"decision":"allow"}'
echo 'AST audit passed for 11_hv_host.n (--no-if), n1_json.n and enforce_n1_mcp.n (--pure-morphisms).'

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
