#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Darwin arm64' ]] || { echo 'Native bootstrap requires Apple Silicon macOS' >&2; exit 2; }
mkdir -p nc/build nc/bin
work=$(mktemp -d nc/build/arm64-bootstrap.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
if (($# == 0)); then
  gzip -dc nc/seed/nc-arm64.gz > "$work/seed"
  chmod 755 "$work/seed"
  seed="$work/seed"
elif (($# == 1)); then
  seed=$1
else
  echo 'usage: nc/bootstrap.sh --arm64 [bootstrap-compiler]' >&2
  exit 2
fi
/usr/bin/codesign --verify --strict "$seed"
sources=(nc/src/01_ast_lex.n nc/src/02_parser_emit.n nc/src/03_poly_hq.n
         nc/src/04_sos_cad_kernel.n nc/src/06_mltt_kernel.n nc/src/07_lean_export.n
         nc/src/08_lean_theory_export.n nc/src/10_arm64_macho.n nc/src/05_driver.n)
for stage in 1 2 3; do
  next="$work/stage$stage"
  NC_ARM64_COMPILER="$seed" nc/compile-arm64 "${sources[@]}" -o "$next"
  seed="$next"
done
cmp "$work/stage1" "$work/stage2"
cmp "$work/stage2" "$work/stage3"
shasum -a 256 "$work"/stage{1,2,3}
cp "$work/stage3" "$work/nc-arm64"
mv -f "$work/nc-arm64" nc/bin/nc-arm64
echo 'Native fixed point verified: stage1 == stage2 == stage3 -> nc/bin/nc-arm64'
