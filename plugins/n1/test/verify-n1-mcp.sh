#!/bin/sh
set -eu

root=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd -P)
cd "$root"
server=${1:-"$root/plugins/n1/bin/launch-n1-mcp"}
hook="$root/plugins/n1/hooks/enforce-n1-mcp"
work=$(mktemp -d "${TMPDIR:-/tmp}/verify-n1-mcp.XXXXXXXX")
client=
test_path=nc/demos/_n1_mcp_test_$$.n
second_path=nc/demos/_n1_mcp_second_$$.n
tex_path=nc/demos/_n1_mcp_test_$$.tex
cleanup() {
  if [ -n "$client" ]; then
    kill "$client" 2>/dev/null || :
    wait "$client" 2>/dev/null || :
  fi
  for file in "$test_path" "$second_path" "$tex_path"; do
    [ ! -f "$file" ] || unlink "$file"
  done
  find "$work" -depth -delete
}
test ! -e "$test_path" && test ! -e "$second_path" && test ! -e "$tex_path"
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
export N1_MCP_CACHE_DIR="$work/cache"
reply="$work/reply"
helper="$work/json"
json_source=plugins/n1/server/n1_json.n
test_source=plugins/n1/test/n1_test_json.n

if [ "$server" = "$root/plugins/n1/bin/launch-n1-mcp" ]; then
  "$server" --build-only
fi
if [ "$(uname -sm)" = 'Darwin arm64' ]; then
  nc/bin/nc-arm64 compile-arm64 --pure-morphisms "$json_source" "$test_source" -o "$helper"
  binary=$server
  if [ "$server" = "$root/plugins/n1/bin/launch-n1-mcp" ]; then binary=$root/nc/bin/n1-mcp; fi
  test "$(/usr/bin/otool -L "$binary")" = "$binary:"
else
  nc/bin/nc compile --pure-morphisms "$json_source" "$test_source" -o "$work/json.c" --rt "$root/nc/runtime/n_rt.h"
  "${CC:-cc}" -std=c17 -D_POSIX_C_SOURCE=200809L -O2 "$work/json.c" -o "$helper" -lm
fi

fail() {
  printf '%s\n' "FAIL: $*" >&2
  if [ -f "$reply" ]; then cut -c 1-2500 "$reply" >&2; fi
  exit 1
}
quote() { "$helper" quote "$1"; }
get() { "$helper" get "$reply" "$@"; }
text() { get result content 0 text; }
data() { get result content 0 text --parse "$@"; }
ok() { ! get result isError >/dev/null || fail "unexpected tool error in $label"; }
bad() { [ "$(get result isError)" = true ] || fail "expected tool error in $label"; }
has() { text | grep -Fq -- "$1" || fail "missing '$1' in $label"; }
matches() { text | grep -Eq -- "$1" || fail "missing pattern '$1' in $label"; }
equal() { [ "$1" = "$2" ] || fail "expected '$2' in $label, got '$1'"; }

mkfifo "$work/in" "$work/out"
"$server" --root "$root" < "$work/in" > "$work/out" &
client=$!
exec 3>"$work/in" 4<"$work/out"
id=0

request() {
  label=$1
  id=$((id + 1))
  printf '{"jsonrpc":"2.0","id":%s,"method":"%s","params":%s}\n' "$id" "$1" "$2" >&3
  IFS= read -r response <&4 || fail "server closed the JSONL stream"
  printf '%s\n' "$response" > "$reply"
  equal "$(get id)" "$id"
  equal "$(get jsonrpc)" 2.0
}
call() {
  request tools/call '{"name":"n1","arguments":'"$1"'}'
  label=$1
}
input() { call '{"input":'"$(quote "$1")"'}'; }
check_source() { call '{"action":"check","source":'"$(quote "$1")"',"format":"'${2:-chalkboard}'"}'; }

request initialize '{"protocolVersion":"2024-11-05"}'
equal "$(get result serverInfo name)" n1
equal "$(get result protocolVersion)" 2024-11-05
printf '%s\n' '{"jsonrpc":"2.0","method":"notifications/initialized"}' >&3
request ping '{}'
equal "$(get result)" '{}'
request tools/list '{}'
equal "$(get result tools)" 1
equal "$(get result tools 0 name)" n1

input /
ok
has '@/  [N1 category web'
has 'FTN(U₄,s4'
has HurwitzLedger
has HostileIO
has '> go <name|file|sym|obs>'
input 'go FTN'
ok
has '@FTN < '
has '[U₄ · s4 theory · nc/ftn/FTN.n]'
if text | grep -Fq 'lean✓'; then fail 'graph navigation claimed Lean verification'; fi
has 'scope:'
has '> go <name|..|/>'
input 'go 01_photon'
ok
has '@Rung1_Photon_UnitaryBoundary < FTN'
has 'vars   q:ℍ[‖q‖² = 1]'
has 'V̇(q, om·q) = 0'
has '⊘'
input 'read nc/demos/showcase.n'
ok
has 'ℍ'
has '‖q‖² = 1'
has '✓'
call '{"action":"status","format":"json"}'
ok
equal "$(data compiler)" nc
call '{"action":"ls","path":"nc/demos","pattern":"showcase","format":"json"}'
ok
equal "$(data files 0)" nc/demos/showcase.n
call '{"action":"search","query":"photon_unitary_no_decay","path":"nc/toe","max_results":1,"format":"json"}'
ok
equal "$(data matches 0 path)" nc/toe/rungs/01_photon.n
input 'read nc/demos/showcase.n 1 2'
ok
has '2 │'

printf '%s\n' 'Checking compiler fixed point and FTN parity'
call '{"action":"bootstrap","format":"json"}'
ok
data fixed_point_sha256 | grep -Eq '^[a-f0-9]{64}$' || fail 'invalid bootstrap digest'
call '{"action":"check","path":"nc/ftn/FTN.n","format":"json"}'
ok
summary='KERNEL SUMMARY: 302 proved, 30 CAD tear/saddle/Lob probes verified, 0 unexpected failures.'
equal "$(data summary)" "$summary"
call '{"action":"export_lean","path":"nc/ftn/FTN.n","format":"json"}'
ok
equal "$(data lean_verified)" null
data lean_code > "$work/FTN.lean"
cmp "$work/FTN.lean" nc/lean_out/FTN.lean || fail 'FTN.lean differs byte-for-byte'
if [ "${N1_VERIFY_LEAN:-0}" = 1 ]; then
  command -v lean >/dev/null 2>&1 || fail 'Lean 4 requested but lean is missing from PATH'
  call '{"action":"export_lean","path":"nc/ftn/FTN.n","verify_lean":true,"print_axioms":true,"format":"json"}'
  ok
  equal "$(data lean_verified ok)" true
  data lean_verified output > "$work/lean-axioms"
  equal "$(grep -c "does not depend on any axioms$" "$work/lean-axioms")" 302
  if grep -vE "^'[^']+' does not depend on any axioms$" "$work/lean-axioms"; then
    fail 'unexpected Lean axiom audit output'
  fi
  printf '%s\n' 'Lean 4 verified FTN with 302 zero-axiom results'
else
  printf '%s\n' 'Lean 4 verification skipped (set N1_VERIFY_LEAN=1 to enable)'
fi

input 'new HurwitzChalk space 5 FTN'
ok
matches '@HurwitzChalk < FTN.*\[U₀ · s5 space'
input 'UnitHQ := { ‖q‖² = 1 }
TEST_P5 := 5 ± 0
gen, norm_acc := 0
‖a·b‖² = ‖a‖²·‖b‖²
a·b ≠ b·a
In(1B*) ▷ to_upper ▷ fnv_step ▷ Out
write(pay) ▷ fsync() ▷ commit(super)
¬(@ U₀ ▷ ram.load64(p))'
ok
has '@HurwitzChalk'
has '+   UnitHQ := { ‖q‖² = 1 }'
has '+   state  gen, norm_acc := 0'
has '+    1  ‖a·b‖² = ‖a‖²·‖b‖²  ✓'
has '+    2  a·b ≠ b·a  ⊘'
has '+    3  In(1B*) ▷ to_upper ▷ fnv_step ▷ Out  ✓ [In,Out · streaming IO safe]'
has '+    4  write(pay) ▷ fsync() ▷ commit(super)  ✓ [Disk · Disk:Clean]'
has '+    5  ¬(@ U₀ ▷ ram.load64(p))  ⊘'
for type in ℝ ℂ; do
  input "x : $type"
  bad
  matches 'FTN-GUARD.*4D HQ'
done
input '? a·b = b·a'
bad
has '⊘ rejected'
input 'write(pay) ▷ commit(super)'
bad
has 'fsync'
input '!lean'
ok
has prelude
input '!run hello n1!'
bad
has 'No executable N1 program on @HurwitzChalk'
call '{"action":"obs_add","name":"  MCP_READING  ","op":"=","spec":" 5.25 +- 0.1 ","format":"json"}'
ok
equal "$(data ok)" true
equal "$(data obs id)" MCP_READING
equal "$(data obs kind)" data
equal "$(data obs value)" 5.25
equal "$(data obs error)" 0.1
equal "$(data obs source)" session
call '{"input":"obs MCP_LIMIT ≤ 12","format":"json"}'
ok
equal "$(data ok)" true
equal "$(data obs id)" MCP_LIMIT
equal "$(data obs kind)" bound
equal "$(data obs bound)" 12
equal "$(data obs source)" session
for observation in 'obs X=5' 'obs X =5' 'obs X= 5' 'obs X = 5'; do
  call '{"input":'"$(quote "$observation")"',"format":"json"}'
  ok
  equal "$(data obs id)" X
  equal "$(data obs kind)" data
  equal "$(data obs value)" 5
done
for observation in 'obs Y<=5' 'obs Y <=5' 'obs Y<= 5' 'obs Y <= 5'; do
  call '{"input":'"$(quote "$observation")"',"format":"json"}'
  ok
  equal "$(data obs id)" Y
  equal "$(data obs kind)" bound
  equal "$(data obs bound)" 5
done
input '!export'
ok
has 'category HurwitzChalk'
if text | grep -Eq 'MCP_READING|MCP_LIMIT'; then fail 'session observations leaked into the board source'; fi
input 'rm 5'
ok
input undo
ok
has 'undid last chalkboard edit'
input undo
ok
has 'undid last chalkboard edit'
input '!clear'
ok
input show
ok
has '@HurwitzChalk'
input 'go obs:MCP_READING'
ok
has '@obs:MCP_READING'
has '= 5.25 ± 0.1'
input 'go obs:MCP_LIMIT'
ok
has '@obs:MCP_LIMIT'
has '≤ 12'
input 'go obs:X'
ok
has '@obs:X'
has '= 5 ± 0'

printf '%s\n' 'Checking native execution of live board programs'
input 'new BoardProgram io 5 FTN'
ok
input 'score(count) @ U0 := count * 7
main() := {
  count := uio_sys_in(0, 32)
  result := count |> score |> int_to_str
  output := "BOARD_COMPUTED:" + result
  output |> uio_sys_out_str
}'
ok
call '{"input":"!run shared","format":"json"}'
ok
equal "$(data native)" true
equal "$(data exit_code)" 0
equal "$(data stdout)" BOARD_COMPUTED:42
if [ "$(uname -sm)" = 'Darwin arm64' ]; then
  equal "$(data io_ops)" 2
  equal "$(data io_trace 0)" 'In(6B)'
  equal "$(data io_trace 1)" 'Out(17B)'
fi
input 'score() @ U0 := 9 * 9
main () := {
  result := score() |> int_to_str
  output := "BOARD_SECOND:" + result
  output |> uio_sys_out_str
  exit_code(23)
}'
ok
call '{"input":"!run shared","format":"json"}'
bad
equal "$(data native)" true
equal "$(data exit_code)" 23
equal "$(data stdout)" BOARD_SECOND:81
equal "$(data io_ops)" 1
equal "$(data io_trace 0)" 'Out(15B)'
input undo
ok
call '{"input":"!run shared","format":"json"}'
ok
equal "$(data stdout)" BOARD_COMPUTED:42
input 'fn main() {
  uio_sys_out_str("BOARD_LEGACY");
}'
ok
call '{"input":"!run","format":"json"}'
ok
equal "$(data stdout)" BOARD_LEGACY

for type in R R_nonneg C; do
  check_source "space BadScalarEscape (stage 5) {
  reflect ftn_norm from FTN_RecursiveCompass_Chain.prime_norm_multiplicative
  var x : $type
  claim trivial: x == x
}"
  bad
  matches 'FTN-GUARD.*non-4D variable'
done
check_source 'P5_NORM := 5 ± 0
P13_NORM := 13 ± 0
category NativeN1Chalkboard @ U₀ {
  ← FTN_RecursiveCompass_Chain.prime_norm_multiplicative
  ‖a·b‖² = ‖a‖²·‖b‖²
  ‖ā‖² = ‖a‖²
  a·b ≠ b·a
  ‖P₅‖² ≈ P5_NORM
  ‖P₅‖² ≉ P13_NORM
}' json
ok
equal "$(data chalkboard)" false
data summary | grep -Fq '306 proved, 32 CAD tear/saddle/Lob probes verified, 0 unexpected failures' ||
  fail 'native chalkboard proof summary'
check_source 'category BadU @ U₆ {
  ← FTN_RecursiveCompass_Chain.prime_norm_multiplicative
  ‖a·b‖² = ‖a‖²·‖b‖²
}'
bad
has 'Universe inflation'

check_source 'category Inflated @ U₆ {
  math sq(x) = x²
  fn main() → u64 { sq(3) }
}'
bad
has 'Universe inflation'
check_source 'category Leaky @ U₀ {
  obs SECRET = 5 ± 0
  law sneak(x) @ U₀ : x + SECRET = x + 5
}'
bad
has 'quarantine violation'
check_source 'category BadEff @ U₀ {
  fn sneak(p: u64) @ U₀ → u64 { ram.load64(p) }
}'
bad
matches '[Ee]ffect violation'
check_source 'category BadDisk @ U₀ {
  region BUF: u8[32]
  fn buggy() [Ram, Disk] → u64 {
    disk.write(2, &BUF)
    disk.commit(0, &BUF)
    0
  }
}'
bad
has 'crash-safety typestate'
check_source 'category BadMatch @ U₀ {
  enum Outcome { Ok(v: u64), Err }
  fn test() @ U₀ → u64 {
    match Outcome.Ok(1) {
      Outcome.Ok(v) ⇒ v
    }
  }
}'
bad
matches '[Nn]on-exhaustive match.*Outcome\.Err'
check_source 'category BadOob @ U₀ {
  region BUF: u8[16]
  fn main() [Ram] → u64 { BUF[16] }
}'
bad
has 'out-of-bounds'

printf '%s\n' 'Checking Universal IO streaming and power-loss recovery'
hostile='category HostileIO @ U₀ {
  region IN: u8[16]
  region OUT: u8[16]
  fn main() [Ram, In, Out] → u64 {
    let mut total = 0
    let mut reads = 0
    while 1 {
      let n = sys.in(&IN, 8)
      if n == 0 { break }
      reads = reads + 1
      let mut i = 0
      while i < n {
        let ch = IN[i]
        if ch ≥ 97 && ch ≤ 122 { OUT[i] = ch − 32 } else { OUT[i] = ch }
        total = total + 1
        i = i + 1
      }
      sys.out(&OUT, n)
    }
    0
  }
}'
call '{"action":"run","source":'"$(quote "$hostile")"',"stdin":"hello n1!","chunk_size":1,"format":"json"}'
ok
equal "$(data ok)" true
equal "$(data native)" true
equal "$(data stdout)" 'HELLO N1!'
ledger=nc/demos/n1_hurwitz_ledger.n
call '{"action":"check","path":"'"$ledger"'"}'
ok
has '✓ verified'
call '{"action":"run","path":"'"$ledger"'","format":"json"}'
ok
equal "$(data ok)" true
data stdout | grep -Fq 'committed gen=2 norm_acc=131 cube(3)=27' || fail 'ledger initial run'
disk_snapshot() {
  state='{'
  block=0
  while [ "$block" -le 16 ]; do
    if value=$(data disk_state "$block"); then
      [ "$state" = '{' ] || state=$state,
      state=$state'"'$block'":"'$value'"'
    fi
    block=$((block + 1))
  done
  printf '%s}' "$state"
}
disk=$(disk_snapshot)
test "$disk" != '{}' || fail 'missing ledger snapshot'
call '{"action":"run","path":"'"$ledger"'","format":"json","crash_after_writes":1,"disk_state":'"$disk"'}'
equal "$(data exit_code)" 99
data crashed | grep -Fq POWER_LOSS || fail 'power loss was not reported'
disk=$(disk_snapshot)
call '{"action":"run","path":"'"$ledger"'","format":"json","disk_state":'"$disk"'}'
ok
data stdout | grep -Fq 'recovered gen=2 txs=2 norm_acc=131' || fail 'ledger recovery'
data stdout | grep -Fq 'committed gen=3 norm_acc=182' || fail 'ledger next commit'

printf '%s\n' 'Checking compile-gated transactions, Paper locks, and TeX export destinations'
wrong='category BadWrite @ U₀ {
  law wrong(x) @ U₀ : x² = x
}'
good='category GoodWrite @ U₀ {
  law norm_mult(a: ℍ, b: ℍ) @ U₀ : ‖a·b‖² = ‖a‖²·‖b‖²
}'
call '{"action":"write","path":"'"$test_path"'","content":'"$(quote "$wrong")"'}'
bad
test ! -e "$test_path" || fail 'rejected write reached disk'
call '{"action":"write","path":"'"$test_path"'","content":'"$(quote "$good")"'}'
ok
test -f "$test_path" || fail 'accepted write missing'
call '{"action":"edit","path":"'"$test_path"'","target":"GoodWrite","replacement":"EditedWrite"}'
ok
grep -Fq EditedWrite "$test_path" || fail 'accepted edit missing'
call '{"action":"apply","changes":[{"path":"'"$test_path"'","target":"EditedWrite","replacement":"BatchWrite"},{"path":"'"$second_path"'","content":'"$(quote "$wrong")"'}]}'
bad
grep -Fq EditedWrite "$test_path" || fail 'rejected transaction changed first file'
test ! -e "$second_path" || fail 'rejected transaction created second file'
call '{"action":"apply","changes":[{"path":"'"$test_path"'","target":"EditedWrite","replacement":"BatchWrite"},{"path":"'"$second_path"'","content":'"$(quote "$good")"'}]}'
ok
grep -Fq BatchWrite "$test_path" || fail 'accepted transaction did not edit first file'
test -f "$second_path" || fail 'accepted transaction did not create second file'
call '{"action":"write","path":"nc/ftn/FTN.n","content":"# blocked\n"}'
bad
has 'Paper 1 locked'
for destination in PAPER.tex paper.tex nc/ftn/FTN.n nc/lean_out/FTN.lean; do
  call '{"action":"export_tex_table","path":"nc/ftn/FTN.n","output_path":"'"$destination"'","allow_locked":true}'
  bad
  has 'Paper 1 locked'
done
for destination in PAPER_v2.tex nc/nt/FTN_v2_4Pillar.n nc/lean_out/FTN_v2_4Pillar.lean; do
  call '{"action":"export_tex_table","path":"nc/ftn/FTN.n","output_path":"'"$destination"'","allow_locked":true}'
  bad
  has 'Paper 2 locked'
done
cp "$test_path" "$work/before-export.n"
call '{"action":"export_tex_table","path":"nc/ftn/FTN.n","output_path":"'"$test_path"'"}'
bad
has 'expected .tex'
cmp "$work/before-export.n" "$test_path" || fail 'TeX export changed N1 source'
call '{"action":"export_tex_table","path":"nc/ftn/FTN.n","output_path":"'"$tex_path"'","format":"json"}'
ok
equal "$(data output_path)" "$tex_path"
grep -Fq '\providecommand{\FTNTheoremCount}{302}' "$tex_path" || fail 'missing verified TeX table'
call '{"action":"delete","path":"'"$test_path"'"}'
ok
test ! -e "$test_path" || fail 'file remained after delete'
call '{"action":"delete","path":"'"$second_path"'"}'
ok
test ! -e "$second_path" || fail 'file remained after delete'
exec 3>&- 4<&-
wait "$client"
client=

printf '%s\n' 'Checking persisted chalkboard compatibility'
legacy="$work/legacy"
mkdir -p "$legacy/state"
if command -v sha256sum >/dev/null 2>&1; then
  digest=$(printf '%s' "$root" | sha256sum | cut -c 1-12)
else
  digest=$(printf '%s' "$root" | shasum -a 256 | cut -c 1-12)
fi
printf '%s\n' '{"version":3,"cursor":"LegacyBoard","nodes":{"LegacyBoard":{"id":"LegacyBoard","kind":"space","stage":5,"parent":"FTN","entries":[{"op":"claim","raw":"‖q‖² = ‖q‖²"}]}},"undoStack":[{"cursor":"/","nodes":{}}]}' \
  > "$legacy/state/board_$digest.json"
printf '%s\n' '{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"n1","arguments":{"input":"show"}}}' \
  '{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"n1","arguments":{"input":"undo"}}}' |
  N1_MCP_CACHE_DIR="$legacy" "$server" --root "$root" > "$work/legacy-replies"
label=legacy
sed -n '1p' "$work/legacy-replies" > "$reply"
ok
has '‖q‖² = ‖q‖²'
sed -n '2p' "$work/legacy-replies" > "$reply"
ok
has 'undid last chalkboard edit'

printf '%s\n' 'Checking Content-Length framing and the PreToolUse hook'
payload='{"jsonrpc":"2.0","id":"ℍ","method":"initialize","params":{"protocolVersion":"2024-11-05"}}'
size=$(LC_ALL=C printf '%s' "$payload" | wc -c | tr -d ' ')
{
  printf 'content-type: application/json\r\ncOnTeNt-LeNgTh: %s\r\n\r\n' "$size"
  printf '%s' "$payload"
} | "$server" --root "$root" > "$work/framed"
{
  IFS= read -r header
  IFS= read -r separator
  equal "$separator" "$(printf '\r')"
  size=$(printf '%s' "${header#Content-Length: }" | tr -d '\r')
  cat > "$reply"
  equal "$(wc -c < "$reply" | tr -d ' ')" "$size"
} < "$work/framed"
equal "$(get result serverInfo name)" n1
equal "$(get id)" ℍ

hook_decision() {
  label=$2
  printf '{"hookEventName":"PreToolUse","toolCall":%s}\n' "$2" | "$hook" > "$reply"
  equal "$(get decision)" "$1"
}
hook_decision deny '{"name":"edit_file","args":{"Path":"/repo/nc/demos/a.n"}}'
hook_decision deny '{"name":"write_file","args":{"Path":"/repo/foo.n"}}'
hook_decision deny '{"name":"delete_file","args":{"path":"/repo/foo.N"}}'
hook_decision allow '{"name":"edit_file","args":{"Path":"/repo/README.md"}}'
hook_decision deny '{"name":"run_command","args":{"CommandLine":"./nc/bin/nc check nc/ftn/FTN.n"}}'
hook_decision deny '{"name":"run_command","args":{"CommandLine":"nc check nc/demos/showcase.n"}}'
hook_decision deny '{"name":"run_command","args":{"CommandLine":"./nc/bootstrap.sh"}}'
hook_decision deny '{"name":"run_command","args":{"CommandLine":"cat > nc/demos/bad.n"}}'
hook_decision allow '{"name":"run_command","args":{"CommandLine":"git status && nix flake check"}}'

printf '%s\n' 'ALL N1 MCP PLUGIN TESTS PASSED'
