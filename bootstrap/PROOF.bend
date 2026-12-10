# Machine-checked proofs of N's Stage-0 prefix grammar and pure standard-library laws.
import Base
import ./src/parser/ast.bend as Ast
import ./stdlib/bytes/rope.bend as Rope
import ./LAWS.bend as Laws

# ---- 1. N Six-Generator Prefix Grammar & Total Stack Parser ----
def Laws.six_generators_classified():
  {==}

def Laws.parse_encode_stack(e, rest, stack):
  match e:
    case Ast.Top{}:
      {==}
    case Ast.Atom{name}:
      {==}
    case Ast.Bot{a}:
      Laws.parse_encode_stack(a, rest, Con{Ast.FBot{}, stack})
    case Ast.Lift{a}:
      Laws.parse_encode_stack(a, rest, Con{Ast.FLift{}, stack})
    case Ast.Seal{a}:
      Laws.parse_encode_stack(a, rest, Con{Ast.FSeal{}, stack})
    case Ast.Par{+a, +b}:
      ih_a = Laws.parse_encode_stack(a, Ast.encode_toks_acc(b, rest), Con{Ast.FPar1{}, stack})
      ih_b = Laws.parse_encode_stack(b, rest, Con{Ast.FPar2{a}, stack})
      %ih_b : {Ast.parse_toks(Ast.encode_toks_acc(a, Ast.encode_toks_acc(b, rest)), Inr{Con{Ast.FPar1{}, stack}}) == _ : Maybe<(Ast.Expr & List<&2, Ast.Tok>)>}
      ih_a
    case Ast.Seq{+a, +b}:
      ih_a = Laws.parse_encode_stack(a, Ast.encode_toks_acc(b, rest), Con{Ast.FSeq1{}, stack})
      ih_b = Laws.parse_encode_stack(b, rest, Con{Ast.FSeq2{a}, stack})
      %ih_b : {Ast.parse_toks(Ast.encode_toks_acc(a, Ast.encode_toks_acc(b, rest)), Inr{Con{Ast.FSeq1{}, stack}}) == _ : Maybe<(Ast.Expr & List<&2, Ast.Tok>)>}
      ih_a

def Laws.parse_encode_roundtrip(e):
  match e:
    case Ast.Top{}:
      {==}
    case Ast.Atom{name}:
      {==}
    case Ast.Bot{a}:
      Laws.parse_encode_stack(a, Nil{}, [Ast.FBot{}])
    case Ast.Lift{a}:
      Laws.parse_encode_stack(a, Nil{}, [Ast.FLift{}])
    case Ast.Seal{a}:
      Laws.parse_encode_stack(a, Nil{}, [Ast.FSeal{}])
    case Ast.Par{+a, +b}:
      ih_a = Laws.parse_encode_stack(a, Ast.encode_toks_acc(b, Nil{}), [Ast.FPar1{}])
      ih_b = Laws.parse_encode_stack(b, Nil{}, [Ast.FPar2{a}])
      %ih_b : {Ast.parse_toks(Ast.encode_toks_acc(a, Ast.encode_toks_acc(b, Nil{})), Inr{[Ast.FPar1{}]}) == _ : Maybe<(Ast.Expr & List<&2, Ast.Tok>)>}
      ih_a
    case Ast.Seq{+a, +b}:
      ih_a = Laws.parse_encode_stack(a, Ast.encode_toks_acc(b, Nil{}), [Ast.FSeq1{}])
      ih_b = Laws.parse_encode_stack(b, Nil{}, [Ast.FSeq2{a}])
      %ih_b : {Ast.parse_toks(Ast.encode_toks_acc(a, Ast.encode_toks_acc(b, Nil{})), Inr{[Ast.FSeq1{}]}) == _ : Maybe<(Ast.Expr & List<&2, Ast.Tok>)>}
      ih_a

# ---- 2. Core Combinators ----
def Laws.ctrl_when_matches_pick(b, x, y):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.sig_swap_involutive(p):
  match p:
    case (a, b):
      {==}

def Laws.opt_map_id(m):
  match m:
    case None{}:
      {==}
    case Some{x}:
      {==}

def Laws.opt_unwrap_some(x, d):
  {==}

def Laws.opt_prepend_some(h, xs):
  {==}

def Laws.res_map_id(r):
  match r:
    case Fail{e}:
      {==}
    case Done{x}:
      {==}

def Laws.res_roundtrip_some(x, e):
  {==}

# ---- 3. Collections & Hygiene ----
def Laws.list_take_zero(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

def Laws.list_drop_zero(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

def Laws.list_unsnoc_sample():
  {==}

def Laws.str_list_dups_law():
  {==}

def Laws.assoc_lookup_set_hit(xs, v):
  {==}

def Laws.smap_multimap_dedup():
  {==}

def Laws.binder_wild_binds(in_env, is_g, allow_g, is_f, used, is_par):
  {==}

def Laws.binder_upper_in_env_not_lam(is_g, used, is_par):
  {==}

def Laws.binder_record_field_rejects_upper():
  {==}

def Laws.binder_fresh_alpha_samples():
  {==}

def Laws.binder_prep_wild_keeps_wild(avoid, u):
  {==}

# ---- 4. Text & UTF-8 ----
def Laws.ident_tokenize_and_strip():
  {==}

def Laws.utf8_bmp_and_astral_roundtrip():
  {==}

# ---- 5. Directed Graph Algorithms ----
def Laws.topo_sort_dag_and_cycle():
  {==}

def Laws.topo_sort_isolates_cycle():
  {==}

def Laws.reach_closure_finds_leaf():
  {==}

# ---- 6. Exact Arithmetic ----
def Laws.int_u16_and_radix():
  {==}

def Laws.bigint_and_bops_laws():
  {==}

def Laws.decimal_rational_exact_quarter():
  {==}

# ---- 7. Exact Algebra ----
def Laws.poly_ideal_and_sos():
  {==}

def Laws.hq_i_sq():
  {==}

def Laws.hq_ij_eq_k():
  {==}

def Laws.hq_omega_norm():
  {==}

# ---- 8. Bytes, Ropes, & SHA-256 ----
def Laws.br_cat_left_id(r):
  match r:
    case Rope.BR0{}:
      {==}
    case Rope.BR1{b}:
      {==}
    case Rope.BR2{n, l, rt}:
      {==}

def Laws.br_cat_right_id(r):
  match r:
    case Rope.BR0{}:
      {==}
    case Rope.BR1{b}:
      {==}
    case Rope.BR2{n, l, rt}:
      {==}

def Laws.bytes_rope_hex_and_utf8():
  {==}

def Laws.sha256_empty_fips_180_4():
  {==}
