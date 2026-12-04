#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p nlang/build nlang/bin
RT_ABS="$(pwd -P)/nlang/runtime/n_rt.h"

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
  nlang/src/01_ast_lex.n
  nlang/src/02_parser_emit.n
  nlang/src/03_poly_hq.n
  nlang/src/04_sos_cad_kernel.n
  nlang/src/06_mltt_kernel.n
  nlang/src/07_lean_export.n
  nlang/src/08_lean_theory_export.n
  nlang/src/05_driver.n
)
python3 nlang/stage0_boot.py "${SRCS[@]}" -o nlang/build/stage1.c
"$CC_BIN" -O2 -Wall -Wno-unused-function -Wno-unused-variable nlang/build/stage1.c -o nlang/bin/nc_stage1 -lm
./nlang/bin/nc_stage1 compile "${SRCS[@]}" -o nlang/build/stage2.c --rt "$RT_ABS"
"$CC_BIN" -O2 -Wall -Wno-unused-function -Wno-unused-variable nlang/build/stage2.c -o nlang/bin/nc -lm
./nlang/bin/nc compile "${SRCS[@]}" -o nlang/build/stage3.c --rt "$RT_ABS"
cmp -s nlang/build/stage1.c nlang/build/stage2.c
cmp -s nlang/build/stage2.c nlang/build/stage3.c
sha256_files nlang/build/stage1.c nlang/build/stage2.c nlang/build/stage3.c
echo "Self-hosted fixed point verified: stage1.c == stage2.c == stage3.c -> nlang/bin/nc"
