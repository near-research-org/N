# Formal specification laws for N's Stage-0 prefix grammar and pure standard library in Bend 2.
import Base
import ./src/parser/ast.bend as Ast
import ./stdlib/core/control.bend as Ctrl
import ./stdlib/core/pair.bend as Pr
import ./stdlib/core/option.bend as Opt
import ./stdlib/core/result.bend as Res
import ./stdlib/collections/list.bend as Lst
import ./stdlib/collections/assoc.bend as Assoc
import ./stdlib/collections/smap.bend as SMap
import ./stdlib/collections/binder.bend as Binder
import ./stdlib/text/ident.bend as Ident
import ./stdlib/text/utf8.bend as Utf8
import ./stdlib/graph/topo.bend as Topo
import ./stdlib/graph/reach.bend as Reach
import ./stdlib/math/int.bend as Int
import ./stdlib/math/bigint.bend as Big
import ./stdlib/math/big_ops.bend as Bops
import ./stdlib/math/decimal.bend as Dec
import ./stdlib/math/rational.bend as Rat
import ./stdlib/algebra/poly.bend as Poly
import ./stdlib/algebra/hq.bend as Hq
import ./stdlib/bytes/bytes.bend as Bytes
import ./stdlib/bytes/rope.bend as Rope
import ./stdlib/crypto/sha256.bend as Sha

# ---- 1. N Six-Generator Prefix Grammar & Total Stack Parser ----
law six_generators_classified:
  {Ast.is_primitive("⊤") && Ast.is_primitive("⊥") && Ast.is_primitive("↑") &&
   Ast.is_primitive("▸") && Ast.is_primitive("⊗") && Ast.is_primitive("∘") &&
   Bool.not(Ast.is_primitive("ℕ")) && Bool.not(Ast.is_primitive("𝒩⊤"))
   == True{} : Bool}

law parse_encode_stack:
  for +e: Ast.Expr
  for +rest: List<&2, Ast.Tok>
  for +stack: List<&2, Ast.Frame>
  {Ast.parse_toks(Ast.encode_toks_acc(e, rest), Inr{stack})
   == Ast.parse_toks(rest, Ast.reduce_frames(stack, e))
   : Maybe<(Ast.Expr & List<&2, Ast.Tok>)>}

law parse_encode_roundtrip:
  for +e: Ast.Expr
  {Ast.parse_one(Ast.encode_toks(e))
   == Some{(e, Nil{})}
   : Maybe<(Ast.Expr & List<&2, Ast.Tok>)>}

# ---- 2. Core Combinators (`Ctrl`, `Pr`, `Opt`, `Res`) ----
law ctrl_when_matches_pick:
  for +b: Bool
  for +x: U32
  for +y: U32
  {Ctrl.when(U32, b, _ => x, _ => y) == Bool.pick(U32, b, x, y) : U32}

law sig_swap_involutive:
  for +p: Sigma<&2, &2, U32, _ => String>
  {Pr.sig_swap(String, U32, Pr.sig_swap(U32, String, p)) == p
   : Sigma<&2, &2, U32, _ => String>}

law opt_map_id:
  for +m: Maybe<&2, U32>
  {Opt.opt_map(U32, U32, m, x => x) == m : Maybe<&2, U32>}

law opt_unwrap_some:
  for +x: U32
  for +d: U32
  {Opt.opt_unwrap_or(U32, Some{x}, d) == x : U32}

law opt_prepend_some:
  for +h: String
  for +xs: List<&2, String>
  {Opt.opt_prepend(String, h, Some{xs}) == Some{Con{h, xs}} : Maybe<&2, List<&2, String>>}

law res_map_id:
  for +r: Result<&2, &2, String, U32>
  {Res.res_map(String, U32, U32, r, x => x) == r : Result<&2, &2, String, U32>}

law res_roundtrip_some:
  for +x: U32
  for +e: String
  {Res.res_to_opt(String, U32, Res.res_from_opt(String, U32, Some{x}, e)) == Some{x}
   : Maybe<&2, U32>}

# ---- 3. Collections & Hygiene (`Lst`, `Assoc`, `SMap`, `Binder`) ----
law list_take_zero:
  for +xs: List<&2, U32>
  {Lst.list_take(U32, 0n, xs) == Nil{} : List<&2, U32>}

law list_drop_zero:
  for +xs: List<&2, U32>
  {Lst.list_drop(U32, 0n, xs) == xs : List<&2, U32>}

law list_unsnoc_sample:
  {Lst.list_unsnoc(U32, [10, 20, 30]) == Some{([10, 20], 30)}
   : Maybe<&2, Sigma<&2, &2, List<&2, U32>, _ => U32>>}

law str_list_dups_law:
  {Lst.str_list_has_dups(["a", "b", "a"]) &&
   Bool.not(Lst.str_list_has_dups(["a", "b", "c"]))
   == True{} : Bool}

law assoc_lookup_set_hit:
  for +xs: List<&2, Sigma<&2, &2, String, _ => U32>>
  for +v: U32
  {Assoc.assoc_lookup(U32, Assoc.assoc_set(U32, xs, "k", v), "k") == Some{v}
   : Maybe<&2, U32>}

law smap_multimap_dedup:
  {SMap.multimap_get(
     SMap.multimap_add_keys(["f", "g"], "Rec",
       SMap.multimap_add_unique(SMap.multimap_new(), "f", "Rec")),
     "f")
   == ["Rec"] : List<&2, String>}

law binder_wild_binds:
  for +in_env: Bool
  for +is_g: Bool
  for +allow_g: Bool
  for +is_f: Bool
  for +used: Bool
  for +is_par: Bool
  {Binder.decide_binder(Binder.BinderHint{
     True{}, True{}, in_env, is_g, allow_g, is_f, False{}, False{}, False{}, False{}, used, is_par, False{}
   }) == True{} : Bool}

law binder_upper_in_env_not_lam:
  for +is_g: Bool
  for +used: Bool
  for +is_par: Bool
  {Binder.decide_binder(Binder.BinderHint{
     False{}, True{}, True{}, is_g, False{}, False{}, False{}, True{}, False{}, False{}, used, is_par, False{}
   }) == False{} : Bool}

law binder_record_field_rejects_upper:
  {Bool.not(Binder.is_record_field(True{}, "PrimeArithmetic")) &&
   Bool.not(Binder.is_record_field(True{}, "_")) &&
   Binder.is_record_field(True{}, "velocity")
   == True{} : Bool}

law binder_fresh_alpha_samples:
  {Binder.is_fresh_alpha(Binder.fresh_name(0)) &&
   Binder.is_fresh_alpha(Binder.fresh_name(1181)) &&
   Bool.not(Binder.is_fresh_alpha("_")) &&
   Bool.not(Binder.is_fresh_alpha("x"))
   == True{} : Bool}

law binder_prep_wild_keeps_wild:
  for +avoid: List<&2, String>
  for +u: U32
  {Binder.prep_rename(String, "_", Nil{}, avoid, u, s => s)
   == ("_", (Nil{}, (avoid, u)))
   : Sigma<&2, &2, String, _ => (Sigma<&2, &2, List<&2, Sigma<&2, &2, String, _ => String>>, _ => (Sigma<&2, &2, List<&2, String>, _ => U32>)>)>}

# ---- 4. Text & UTF-8 (`Ident`, `Utf8`) ----
law ident_tokenize_and_strip:
  {Lst.u32_list_eq(
     [U32.from_nat(List.length(&2, String, Ident.split_ws("  ∘   + ⊗ 21 21\n")))],
     [5]) &&
   String.eq(Ident.strip_dot_slash("./stdlib/Nat.n"), "stdlib/Nat.n") &&
   String.eq(Ident.strip_suffix("NatChecked", "Checked"), "Nat")
   == True{} : Bool}

law utf8_bmp_and_astral_roundtrip:
  {String.eq(
     Utf8.decode(Utf8.encode("⊤ ⊥ ↑ ▸ ⊗ ∘ ℕ ℋ 𝒩")),
     "⊤ ⊥ ↑ ▸ ⊗ ∘ ℕ ℋ 𝒩")
   == True{} : Bool}

# ---- 5. Directed Graph Algorithms (`Topo`, `Reach`) ----
def sample_adj(u: Unit, node: String) -> List<&2, String>:
  +n = node
  Bool.pick(List<&2, String>, String.eq(n, "root"), ["a", "b"],
    Bool.pick(List<&2, String>, String.eq(n, "a") || String.eq(n, "b"), ["leaf"], Nil{}))

law topo_sort_dag_and_cycle:
  {Topo.topo_sort([
     Topo.TopoEdge{"a", ["b", "c"]},
     Topo.TopoEdge{"b", ["c"]},
     Topo.TopoEdge{"c", []}
   ]) == Topo.TopoResult{["c", "b", "a"], []}
   : Topo.TopoResult}

law topo_sort_isolates_cycle:
  {Topo.topo_sort([
     Topo.TopoEdge{"x", ["y"]},
     Topo.TopoEdge{"y", ["x"]}
   ]) == Topo.TopoResult{[], ["x", "y"]}
   : Topo.TopoResult}

law reach_closure_finds_leaf:
  {Lst.str_list_has(Reach.reachable_with(~Unit, ~sample_adj, Unit{}, 16n, ["root"]), "leaf") &&
   Bool.not(Lst.str_list_has(Reach.reachable_with(~Unit, ~sample_adj, Unit{}, 16n, ["root"]), "unseen"))
   == True{} : Bool}

# ---- 6. Exact Arithmetic (`Int`, `Big`, `Bops`, `Dec`, `Rat`) ----
law int_u16_and_radix:
  {U32.is_eq(Int.U16.to_u32(Int.U16.xor(Int.U16.from_u32(65535), Int.U16.from_u32(255))), 65280) &&
   U32.is_eq(Int.Radix.value(65), 10)
   == True{} : Bool}

law bigint_and_bops_laws:
  {String.eq(Big.BigInt.show(Big.BigInt.gcd(Big.BigInt.from_u32(84), Big.BigInt.from_u32(126))), "42") &&
   Bops.big_eq(Bops.big_shl(Big.BigInt.from_u32(21), 1), Big.BigInt.from_u32(42)) &&
   Bops.big_eq(Bops.big_monus(Big.BigInt.from_u32(3), Big.BigInt.from_u32(9)), Big.BigInt.zero()) &&
   Lst.u32_list_eq(Bops.unpack_be(2n, Big.BigInt.from_u32(258), Nil{}), [1, 2])
   == True{} : Bool}

law decimal_rational_exact_quarter:
  {Opt.opt_map(Rat.Rational, String,
     Opt.opt_map(Dec.Decimal, Rat.Rational, Dec.Decimal.read("0.25"), d => Rat.Rational.from_decimal(d)),
     r => Rat.Rational.show(r))
   == Some{"1/4"} : Maybe<&2, String>}

# ---- 7. Exact Algebra (`Poly`, `Hq`) ----
def x_sq_minus_1() -> List<&2, Poly.Term>:
  Poly.poly_sub(Poly.poly_var_sq("x"), Poly.poly_const(Poly.rat_one()))

def x_fourth_minus_1() -> List<&2, Poly.Term>:
  Poly.poly_sub(Poly.poly_pow(4n, Poly.poly_var("x")), Poly.poly_const(Poly.rat_one()))

law poly_ideal_and_sos:
  {Poly.poly_is_zero(
     Poly.reduce_poly(2n, x_fourth_minus_1(),
       Lst.list_push_opt(Poly.IdealRule, Poly.extract_rule_from_zero_poly(x_sq_minus_1()), Nil{}))) &&
   Poly.poly_is_sos(Poly.poly_add(Poly.poly_var_sq("x"), Poly.poly_const(Poly.rat_one())))
   == True{} : Bool}

law hq_i_sq:
  {Hq.hq_eq(Hq.hq_mul(Hq.hq_i(), Hq.hq_i()), Hq.hq_neg(Hq.hq_one()))
   == True{} : Bool}

law hq_ij_eq_k:
  {Hq.hq_eq(Hq.hq_mul(Hq.hq_i(), Hq.hq_j()), Hq.hq_k())
   == True{} : Bool}

law hq_omega_norm:
  {Hq.hq_eq(Hq.hq_norm_sq(Hq.hq_omega()), Hq.hq_one())
   == True{} : Bool}

# ---- 8. Bytes, Ropes, & SHA-256 (`Bytes`, `Rope`, `Sha`) ----
law br_cat_left_id:
  for +r: Rope.ByteRope
  {Rope.br_cat(Rope.BR0{}, r) == r : Rope.ByteRope}

law br_cat_right_id:
  for +r: Rope.ByteRope
  {Rope.br_cat(r, Rope.BR0{}) == r : Rope.ByteRope}

law bytes_rope_hex_and_utf8:
  {String.eq(Bytes.to_hex(Bytes.from_list([222, 173, 190, 239])), "deadbeef") &&
   String.eq(Rope.br_to_utf8(Rope.br_from_utf8("⊗∘")), "⊗∘")
   == True{} : Bool}

law sha256_empty_fips_180_4:
  {String.eq(
     Sha.sha256_hex(""),
     "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
   == True{} : Bool}
