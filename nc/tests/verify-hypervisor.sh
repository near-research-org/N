#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."

if [[ $(uname -sm) != 'Darwin arm64' || $(sysctl -n kern.hv_support) != 1 ]]; then
  echo 'Apple Silicon macOS with Hypervisor.framework support is required.' >&2
  exit 1
fi

tmp=$(mktemp -d)
trap 'rm -R "$tmp"' EXIT

mkdir -p nc/bin
gzip -dc nc/seed/nc-arm64.gz > "$tmp/seed"
chmod 755 "$tmp/seed"
"$tmp/seed" bootstrap-arm64
compiler=nc/bin/nc-arm64

otool -L "$compiler" > "$tmp/compiler-libs"
[[ $(wc -l < "$tmp/compiler-libs") -eq 1 ]]
otool -l "$compiler" > "$tmp/compiler-load-commands"
awk '$2 == "LC_MAIN" { entry = 1 } entry && $1 == "stacksize" { ok = ($2 == 67108864) }
     END { exit !ok }' "$tmp/compiler-load-commands"
echo 'nc-arm64: 0 dylibs, 64 MiB stack'

"$compiler" build-hv -o "$tmp/nc-hv"
codesign --verify --strict "$tmp/nc-hv"
codesign --display --xml --entitlements - "$tmp/nc-hv" > "$tmp/entitlements.plist" 2> "$tmp/codesign.log"
[[ $(/usr/libexec/PlistBuddy -c 'Print :com.apple.security.hypervisor' "$tmp/entitlements.plist") == true ]]
otool -L "$tmp/nc-hv" > "$tmp/host-libs"
grep -Fq '/System/Library/Frameworks/Hypervisor.framework/Versions/A/Hypervisor' "$tmp/host-libs"
echo 'nc-hv: emitted by nc-arm64, linked to Hypervisor.framework, entitlement verified'

"$compiler" compile-hv nc/tests/arm64_hypervisor.n -o "$tmp/guest.bin"
printf 'EL1 native ARM64\nsum=45\n' > "$tmp/expected"
rc=0
"$tmp/nc-hv" "$tmp/guest.bin" > "$tmp/stdout" 2> "$tmp/stderr" || rc=$?
if [[ $rc -ne 37 || -s "$tmp/stderr" ]]; then
  cat "$tmp/stdout" "$tmp/stderr" >&2
  echo "Guest exited $rc (expected 37 and empty stderr)." >&2
  exit 1
fi
cmp "$tmp/expected" "$tmp/stdout"
cat "$tmp/stdout"
echo "Guest exit status: $rc"

reject_guest() {
  local message=$1 bytes=$2 rc=0
  printf '%b' "$bytes" > "$tmp/rejected.bin"
  "$tmp/nc-hv" "$tmp/rejected.bin" > "$tmp/stdout" 2> "$tmp/stderr" || rc=$?
  [[ $rc -eq 70 && ! -s "$tmp/stdout" ]]
  printf 'nc-hv: %s\n' "$message" > "$tmp/expected"
  cmp "$tmp/expected" "$tmp/stderr"
  cat "$tmp/stderr"
}

reject_guest 'unsupported HVC immediate 1' '\0042\0000\0000\0324'
reject_guest 'unsupported SMC' '\0003\0000\0000\0324'
# mov x1,#0 / ldr x0,[x1]
reject_guest 'guest data abort or unmapped MMIO at IPA 0' '\0001\0000\0200\0322\0040\0000\0100\0371'
reject_guest 'expected a word-aligned raw ARM64 image of 4 bytes to 8 MiB' '\0000'

"$compiler" check nc/ftn/FTN.n > "$tmp/ftn-check"
grep -Fx 'KERNEL SUMMARY: 302 proved, 30 CAD tear/saddle/Lob probes verified, 0 unexpected failures.' "$tmp/ftn-check"
"$compiler" export-lean nc/ftn/FTN.n -o "$tmp/FTN.lean"
cmp "$tmp/FTN.lean" nc/lean_out/FTN.lean
echo 'FTN.lean: byte-identical'
