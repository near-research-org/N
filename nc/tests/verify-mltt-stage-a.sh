#!/bin/sh
# Run after bootstrapping both compilers.
set -eu
cd "$(dirname "$0")/../.."

match_output() {
  if ! printf '%s\n' "$output" | grep -Eiq -- "$1"; then
    printf '%s\n' "$compiler: missing diagnostic matching $1" "$output" >&2
    exit 1
  fi
}

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# One elaborator owns each domain and names the form it refuses.
reject() {
  printf '%s\n' "$2" > "$work/$1.n"
  status=0
  output=$("$compiler" check "$work/$1.n" 2>&1) || status=$?
  if [ "$status" -ne 1 ]; then
    printf '%s\n' "$compiler: $1 expected exit 1, got $status" "$output" >&2
    exit 1
  fi
  match_output "$3"
}

accept() {
  printf '%s\n' "$2" > "$work/$1.n"
  status=0
  output=$("$compiler" check "$work/$1.n" 2>&1) || status=$?
  if [ "$status" -ne 0 ]; then
    printf '%s\n' "$compiler: $1 expected exit 0, got $status" "$output" >&2
    exit 1
  fi
}

for compiler in nc/bin/nc nc/bin/nc-arm64; do
  status=0
  output=$("$compiler" check nc/tests/mltt-stage-a.n 2>&1) || status=$?
  if [ "$status" -ne 1 ]; then
    printf '%s\n' "$compiler: expected exit 1, got $status" "$output" >&2
    exit 1
  fi
  output=$(printf '%s\n' "$output" | sed -n '/^THEORY StageAPlus /,$p')
  for name in chain succ_cong add_zero_r binary_app function_app quotient_rounds \
      pair_cong fst_cong snd_cong inl_cong inr_cong; do
    match_output "\\[PROVED +\\| CertMLTT *\\] $name :"
  done
  match_output '\[PARADOX BLOCKED *\] unrelated'
  match_output '1 unexpected failures?\.'
  output=$(printf '%s\n' "$output" | sed -n '/\[FAIL/,$p')
  match_output 'MLTT-THM *\] stuck_add_zero'
  match_output 'lhs *[:=] *nat_ind'
  match_output 'rhs *[:=] *n([^[:alnum:]_]|$)'
  match_output 'add_zero_r'
  match_output 'nat_ind.*[^[:alnum:]_]n([^[:alnum:]_]|$)'
  printf '%s\n' "$compiler: MLTT Stage A checks passed"

  # `parse_term` reads `match` and `cases` in a theory through one arm grammar.
  status=0
  output=$("$compiler" check nc/tests/unified-term.n 2>&1) || status=$?
  if [ "$status" -ne 0 ]; then
    printf '%s\n' "$compiler: unified-term.n expected exit 0, got $status" "$output" >&2
    exit 1
  fi
  output=$(printf '%s\n' "$output" | sed -n '/^THEORY UnifiedTerm /,$p')
  for name in match_nat match_nat_is_cases match_pred match_sum_is_cases match_bool \
      match_bool_is_cases tuple_path curried_call compose_pipe right_nested \
      floor_zero floor_one floor_partial floor_generic floor_theorem floor_record floor_lift \
      floor_chu_lift floor_legacy floor_cumulative floor_explicit floor_shorthand \
      map_is_lam arrow_is_pi map_tuple arrow_groups map_typed map_typed_groups arrow_shared \
      arrow_dependent map_wildcard map_pipe plus_is_sum plus_swap plus_left \
      dual_is_ndual dual_top dual_floor dual_twice bottom_is_empty; do
    match_output "\\[PROVED +\\| CertMLTT *\\] $name :"
  done
  # The floor of `ident` is inferred per call: `Nat` at U(0), `NAlg(0)` at U(1).
  match_output '\] floor_zero : \[UNCONDITIONAL\] .* verified in U\(0\)'
  match_output '\] floor_one : \[UNCONDITIONAL\] .* verified in U\(1\)'
  match_output ' 0 unexpected failures\.'

  reject expr-cases 'f(x) := cases x { true ↦ 1, false ↦ 2 }' 'line 1: executable code forbids cases'
  # Finite products read the same in a function body and in a theory.
  accept expr-products 'record P { a, b }
swap(x) @ U₀ := (x.2, x.1)
pack(x) @ U₀ := let (a, b) = x in P { b, a }
open(p) @ U₀ := let P { a, b = other } = p in (a, other).2
first(p) @ U₀ := { (a, _) := p
  a }'
  reject expr-projection 'f(x) := x.nope' 'FTN-RECORD\] line 1 unknown field \.nope'
  reject expr-pair-index 'f(x) := x.3' 'FTN-RECORD\] line 1 unknown tuple projection \.3'
  reject expr-record 'f(x) := Q { a = x }' 'FTN-RECORD\] line 1 unknown record Q'
  reject expr-curried 'f(x) := g(x)(x)' 'line 1: executable code forbids applying the result of a term'
  reject expr-arrow 'f(x) := x -> x' 'line 1: executable code forbids the theory connective ->'
  reject expr-compose 'f(x) := x >> x' 'line 1: executable code forbids the theory connective >>'
  reject expr-reference 'f(x) := @x' 'line 1: executable code forbids a theory form'
  reject space-tuple 'space S { (x, y) == 0 }' 'Space expression at line 1 forbids a tuple'
  reject space-projection 'space S { x.1 == 0 }' 'Space expression at line 1 forbids the projection \.1'
  reject space-reference 'space S { @x == 0 }' 'Space expression at line 1 forbids the reference @x'
  reject space-curried 'space S { (x)(x) == 0 }' 'Space expression at line 1 forbids applying the result of a term'
  reject space-string 'space S { "x" == 0 }' 'Space expression at line 1 forbids an executable form'
  reject theory-select 'theory T (stage 8) { let f : Bool -> Bool = lam(b) => if b then b else b; }' \
    'Theory term at line 1 forbids if/then/else'
  reject theory-arithmetic 'theory T (stage 8) { let f : Nat -> Nat = lam(n) => n + 1; }' \
    'Theory term at line 1 forbids the arithmetic operator \+'
  # `A + B` is the sum of two types. A numeral or a value is not a type.
  reject theory-sum-numeral 'theory T (stage 8) { let f : U0 = Nat + 1; }' \
    'Theory term at line 1 forbids the arithmetic operator \+'
  reject theory-sum-value 'theory T (stage 8) { let n : Nat = 2; let f : U0 = n + n; }' \
    'MLTT-DEF *\] f : Expected a type'
  reject theory-binder-group 'theory T (stage 8) { let f : Nat -> Nat = (n : Nat) zero; }' \
    "expected OP =>, got IDENT 'zero'"
  # The polarized forms of a function body: the flip `e⊥` and the inline stage.
  accept expr-polarized 'flip(x) @ U₀ := x⊥
twice(x) @ U₀ := (x⊥)⊥
step(x) @ U₀ := x ▷ (v ↦ v + 1) ▷ (_ ↦ 0)
bind(x) @ U₀ := {
  v :=⁺ x
  w := Pos(v) ⇄ Pos(w)
  Pos(w)
}'
  reject expr-map 'f(x) := x ↦ x' "expected OP ;, got OP '=>'"
  reject expr-bottom 'f(x) := x ⊥' 'expected OP ;, got IDENT'
  reject theory-array 'theory T (stage 8) { let f : Nat = [zero]; }' 'Theory term at line 1 forbids an executable form'
  reject theory-chu 'theory T (stage 8) { let f : Nat = zero |+> g; }' 'Theory term at line 1 forbids a polarized Chu stage'
  reject theory-block 'theory T (stage 8) { let f : Nat = { zero }; }' "Unexpected theory term token '\\{' at line 1"
  reject theory-one-arm 'theory T (stage 8) { let f : Nat -> Nat = lam(n) => match n { zero ↦ zero }; }' \
    'Theory term at line 1 forbids a match without exactly two arms'
  reject theory-enum-arm 'theory T (stage 8) { let f : Nat -> Nat = lam(n) => match n { A ↦ zero, B ↦ zero }; }' \
    'Theory term at line 1 forbids the match arm A'
  printf '%s\n' "$compiler: unified term checks passed"
done
