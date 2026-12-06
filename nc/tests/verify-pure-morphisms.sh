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

reject() {
  local command=$1 file=$2 form=$3 status=0
  local args=("$command" "$work/main.n" --pure-morphisms "$work/$file.n")
  if [[ $command != check ]]; then args+=(-o "$work/output"); fi
  "$compiler" "${args[@]}" > "$work/log" 2>&1 || status=$?
  [[ $status == 1 ]]
  grep -F '[FAIL | FTN-SYNTAX]' "$work/log" | grep -F "$work/$file.n:" | grep -F "$form"
  [[ ! -e $work/output ]]
}
for command in compile-arm64 compile check; do
  reject "$command" loop StWhile
  reject "$command" assign StAssign
done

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
  reject_runtime "$runtime" "$form" build-hv
done

# build-hv also checks the implicit host after accepting the runtime.
cp "$runtime" "$work/build/$runtime"
cp "$work/assign.n" "$work/build/nc/src/11_hv_host.n"
status=0
(cd "$work/build" && "$absolute_compiler" build-hv -o "$work/rejected-host") > "$work/log" 2>&1 || status=$?
[[ $status == 1 && ! -e $work/rejected-host ]]
grep -F '[FAIL | FTN-SYNTAX] nc/src/11_hv_host.n:' "$work/log" | grep -F StAssign

# Alternate the two recursive sites. Each needs the old values of both a and
# b. A normal call would consume at least 80 bytes per step in arguments alone.
cat > "$work/count.n" <<'N'
enum Route { Left, Right }
count(n, a, b, total, route, other) @ U₀ := {
  match route {
    Left ↦ {
      next := n − 1
      if n == 0 then total + a else count(next, b, a, total + n, other, route)
    }
    Right ↦ if n == 0 then total + a else match other {
      Left ↦ count(n − 1, b, a, total + n, other, route)
      Right ↦ 0
    }
  }
}
main() := print(int_to_str(count(1000001, 17, 91, 0, Left, Right)))
N

printf '%s\n' '500001500092' > "$work/expected"
"$compiler" compile-arm64 --pure-morphisms "$work/count.n" -o "$work/count"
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
"$compiler" compile --pure-morphisms "$work/count.n" -o "$work/count.c"
[[ $(grep -c 'goto _recur;' "$work/count.c") == 2 ]]

"$compiler" build-hv -o "$work/nc-hv"
"$compiler" compile-hv "$work/count.n" -o "$work/count.bin"
"$work/nc-hv" "$work/count.bin" > "$work/guest"
cmp "$work/expected" "$work/guest"
echo "EL1 ARM64, 1,000,001 steps: $(cat "$work/guest")"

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
"$compiler" check --pure-morphisms nc/src/11_hv_host.n > "$work/host-check"
"$compiler" check --pure-morphisms "${hook[@]}" > "$work/hook-check"
"$compiler" compile-arm64 --pure-morphisms "${hook[@]}" -o "$work/hook"
printf '{}\n' | "$work/hook" | grep -Fx '{"decision":"allow"}'
echo 'AST audit passed for 11_hv_host.n, n1_json.n and enforce_n1_mcp.n (0 StWhile, 0 StAssign).'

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
