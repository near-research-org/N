#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p nc/build nc/bin
platform=$(uname -sm)
if [[ ${1:-} == --arm64 ]]; then
  shift
  [[ $platform == 'Darwin arm64' ]] || { echo 'Native bootstrap requires Apple Silicon macOS' >&2; exit 2; }
fi
if [[ $platform == 'Darwin arm64' ]]; then
  if [[ ${1:-} == --c ]]; then
    echo '--c is for non-Darwin cross-bootstrap' >&2
    exit 2
  fi
  if [[ $# -gt 0 && $1 != -o ]]; then
    seed=$1
    shift
  else
    seed=$(mktemp nc/build/.nc-arm64-seed.XXXXXXXX)
    trap 'unlink "$seed"' EXIT
    gzip -dc nc/seed/nc-arm64.gz > "$seed"
    chmod 755 "$seed"
  fi
  "$seed" bootstrap-arm64 "$@"
  if [[ $# == 0 || ( ${1:-} == -o && ${2:-} == nc/bin/nc-arm64 ) ]]; then
    ln -sfn nc-arm64 nc/bin/nc
  fi
  exit 0
fi

if [[ ${1:-} == --c && $platform != Darwin\ * ]]; then
  shift
fi
if [[ $# != 0 ]]; then
  echo 'Usage: bootstrap.sh [--arm64 [seed] [-o output] | --c (non-Darwin)]' >&2
  exit 2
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
# The compiler is a single translation unit. Inlining its mutually recursive
# kernel and emitter functions exceeds the bootstrap's memory budget.
CFLAGS_BOOT=(-O2 -fno-inline-functions -Wall -Wno-unused-function -Wno-unused-variable)
"$CC_BIN" "${CFLAGS_BOOT[@]}" nc/build/stage1.c -o nc/bin/nc_stage1 -lm
./nc/bin/nc_stage1 compile "${SRCS[@]}" -o nc/build/stage2.c --rt "$RT_ABS"
"$CC_BIN" "${CFLAGS_BOOT[@]}" nc/build/stage2.c -o nc/bin/nc -lm
./nc/bin/nc compile "${SRCS[@]}" -o nc/build/stage3.c --rt "$RT_ABS"
cmp -s nc/build/stage1.c nc/build/stage2.c
cmp -s nc/build/stage2.c nc/build/stage3.c
sha256_files nc/build/stage1.c nc/build/stage2.c nc/build/stage3.c
echo "Self-hosted fixed point verified: stage1.c == stage2.c == stage3.c -> nc/bin/nc"
