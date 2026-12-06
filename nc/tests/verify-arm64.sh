#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'find "$tmp" -depth -delete' EXIT
nc/bin/nc-arm64 compile-arm64 nc/tests/arm64_directory.n -o "$tmp/list" --runtime nc/src/09_runtime_n1.n
file "$tmp/list"
otool -L "$tmp/list"
[[ $(otool -L "$tmp/list" | wc -l) -eq 1 ]]
mkdir "$tmp/input"
printf 'four\n' > "$tmp/input/sample.txt"
printf 'sample.txt (5 bytes)\nfour\n' > "$tmp/expected"
"$tmp/list" "$tmp/input" sample.txt > "$tmp/actual"
cmp "$tmp/expected" "$tmp/actual"
rc=0
"$tmp/list" "$tmp/input" absent.txt > "$tmp/actual" || rc=$?
[[ $rc -eq 4 && $(cat "$tmp/actual") == 'missing absent.txt' ]]

# Supply a complete program on stdin to the native compiler. Check binary64
# ties, subnormals and scientific output alongside arbitrary-size arithmetic.
nc/bin/nc-arm64 compile-arm64 /dev/stdin -o "$tmp/numbers" <<'N'
fn main() {
  let args = cli_args();
  let i = 1;
  while (i < vec_len(args)) {
    print(float_to_str(str_to_float(vec_get(args, i))));
    i = i + 1;
  }
  print(bi_to_str(bi_mul(bi_from_str("12345678901234567890"), bi_from_int(-7))));
  print(float_to_str(fl_sin(6.28)));
  print(float_to_str(fl_cos(str_to_float("1e100"))));
  # This seed angle exposed a one-ulp drift in the exported CAD witness.
  print(int_to_str(__raw(fl_cos(str_to_float("51.38388")))));
}
N
"$tmp/numbers" 1.234565 999999.5 -0.0 5e-324 1e309 0.0000123456 > "$tmp/actual"
printf '%s\n' 1.23456 1e+06 -0 4.94066e-324 inf 1.23456e-05 -86419752308641975230 -0.0031853 0.924724 4601546150516234033 > "$tmp/expected"
cmp "$tmp/expected" "$tmp/actual"
cp "$tmp/list" "$tmp/before"
if nc/bin/nc-arm64 compile-arm64 /dev/stdin -o "$tmp/list" <<< 'fn main() { uio_disk_fsync(); }'; then
  echo 'unsupported disk primitive compiled' >&2
  exit 1
fi
cmp "$tmp/list" "$tmp/before"
if nc/bin/nc-arm64 compile-arm64 nc/tests/arm64_directory.n -o "$tmp/input"; then
  echo 'published over a directory' >&2
  exit 1
fi
[[ -z $(find "$tmp" -name '.nc-arm64.*' -print) ]]
echo 'Native directory, exit status, numeric conversion and failed-publication checks passed.'
