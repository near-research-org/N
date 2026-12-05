#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p nc/build nc/bin
if [[ ${1:-} == --arm64 ]]; then
  shift
  exec nc/bootstrap-arm64.sh "$@"
fi
RT_ABS="$(pwd -P)/nc/runtime/n_rt.h"

if [[ -n "${CC:-}" ]]; then
  CC_BIN="$CC"
elif command -v clang >/dev/null 2>&1; then
  CC_BIN="clang"
elif command -v cc >/dev/null 2>&1; then
  CC_BIN="cc"
elif command -v gcc >/dev/null 2>&1; then
  CC_BIN="gcc"
else
  echo "ERROR: no C compiler found (tried \$CC, clang, cc, gcc)" >&2
  exit 1
fi

sha256_files() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$@"
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$@"
  else
    echo "ERROR: neither sha256sum nor shasum found" >&2
    exit 1
  fi
}

SRCS=(
  nc/src/01_ast_lex.n
  nc/src/02_parser_emit.n
  nc/src/03_poly_hq.n
  nc/src/04_sos_cad_kernel.n
  nc/src/06_mltt_kernel.n
  nc/src/07_lean_export.n
  nc/src/08_lean_theory_export.n
  nc/src/10_arm64_macho.n
  nc/src/05_driver.n
)
python3 nc/stage0_boot.py "${SRCS[@]}" -o nc/build/stage1.c
"$CC_BIN" -O2 -Wall -Wno-unused-function -Wno-unused-variable nc/build/stage1.c -o nc/bin/nc_stage1 -lm
./nc/bin/nc_stage1 compile "${SRCS[@]}" -o nc/build/stage2.c --rt "$RT_ABS"
"$CC_BIN" -O2 -Wall -Wno-unused-function -Wno-unused-variable nc/build/stage2.c -o nc/bin/nc -lm
./nc/bin/nc compile "${SRCS[@]}" -o nc/build/stage3.c --rt "$RT_ABS"
cmp -s nc/build/stage1.c nc/build/stage2.c
cmp -s nc/build/stage2.c nc/build/stage3.c
sha256_files nc/build/stage1.c nc/build/stage2.c nc/build/stage3.c
echo "Self-hosted fixed point verified: stage1.c == stage2.c == stage3.c -> nc/bin/nc"
