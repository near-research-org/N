#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p nlang/build nlang/bin
RT_ABS="$(pwd)/nlang/runtime/n_rt.h"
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
clang -O2 -Wall -Wno-unused-function -Wno-unused-variable nlang/build/stage1.c -o nlang/bin/nc_stage1 -lm
./nlang/bin/nc_stage1 compile "${SRCS[@]}" -o nlang/build/stage2.c --rt "$RT_ABS"
clang -O2 -Wall -Wno-unused-function -Wno-unused-variable nlang/build/stage2.c -o nlang/bin/nc -lm
./nlang/bin/nc compile "${SRCS[@]}" -o nlang/build/stage3.c --rt "$RT_ABS"
cmp -s nlang/build/stage1.c nlang/build/stage2.c
cmp -s nlang/build/stage2.c nlang/build/stage3.c
shasum -a 256 nlang/build/stage1.c nlang/build/stage2.c nlang/build/stage3.c
echo "Self-hosted fixed point verified: stage1.c == stage2.c == stage3.c -> nlang/bin/nc"
