#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

cat > "$work/arena.n" <<'N'
enum Node { Leaf(value), Branch(left, right) }
fn main() {
  let keys = map_new();
  rt_begin_temp_allocations();
  let outer = vec_new();
  rt_begin_temp_allocations();
  let cycle = map_new();
  let key = "bi" + "g";
  map_set(cycle, key, Leaf(bi_from_str("123456789012345678901")));
  map_set(cycle, "self", cycle);
  let graph = rt_persist(Branch(cycle, cycle));
  # A snapshot must preserve the environment passed to child processes.
  if (rt_run_process(["/usr/bin/printenv", "NC_ARENA_TEST_ENV"]) != 0) { exit_code(6); }
  # Grow older containers while the inner arena is active.
  let i = 0;
  while (i < 48) {
    vec_push(outer, i);
    map_set(keys, rt_persist(int_to_str(i)), graph);
    i = i + 1;
  }
  rt_end_temp_allocations();
  if (vec_get(outer, 47) != 47) { exit_code(1); }
  rt_end_temp_allocations();
  match (map_get(keys, "47")) {
    Branch(left, right) => {
      if (left != right || map_get(left, "self") != left) { exit_code(2); }
      match (map_get(right, "big")) {
        Leaf(n) => { if (bi_to_str(n) != "123456789012345678901") { exit_code(3); } }
        _ => { exit_code(4); }
      }
    }
    _ => { exit_code(5); }
  }
}
N
nc/bin/nc compile "$work/arena.n" -o "$work/arena.c" --rt "$(pwd -P)/nc/runtime/n_rt.h"
"${CC:-cc}" "$work/arena.c" -o "$work/c" -lm
export NC_ARENA_TEST_ENV=arena
"$work/c"
nc/bin/nc-arm64 compile-arm64 "$work/arena.n" -o "$work/native"
"$work/native"
echo 'C and native nested arena, collection growth and graph persistence checks passed.'
