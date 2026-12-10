# Layer 3 exact rational 4D quaternion (`HQ`) multivariate polynomial & SOS seal verifier.
import Base
import ../../stdlib/math/bigint.bend as Big
import ../../stdlib/math/big_ops.bend as Bops
import ../../stdlib/math/rational.bend as Rat
import ../../stdlib/core/control.bend as Ctrl
import ../../stdlib/core/option.bend as Opt
import ../../stdlib/core/result.bend as Res
import ../../stdlib/collections/list.bend as Lst
import ../../stdlib/collections/assoc.bend as Assoc
import ../../stdlib/text/ident.bend as Ident
import ../../stdlib/algebra/poly.bend as Poly
import ../../stdlib/algebra/hq.bend as Hq
import ../parser/ast.bend as Ast
import ../parser/syntax.bend as Syn

type AlgDef is Data:
  ADVal{hq: Hq.HQPoly}
  ADMacro{params: List<&2, String>, body: Ast.Expr}

type AlgEnv is Data:
  AlgEnv{binds: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, rules: List<&2, Poly.IdealRule>}

def peel_macro_params(
  e: Ast.Expr, +bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, +acc_rev: List<&2, String>
) -> Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>:
  match e:
    case Ast.Seq{Ast.Atom{+p}, +body}:
      is_op = Ast.is_primitive(p) || String.eq(p, "+") || String.eq(p, "-") || String.eq(p, "−") ||
        String.eq(p, "*") || String.eq(p, "/") || String.eq(p, "^") || String.eq(p, "∗") ||
        String.eq(p, "‖") || String.eq(p, "ℜ") || String.eq(p, "ℑ₁") || String.eq(p, "ℑ₂") ||
        String.eq(p, "ℑ₃") || String.eq(p, "Δ") || String.eq(p, "ℋ") || String.eq(p, "=") ||
        String.eq(p, "≥") || String.eq(p, "✓") || String.eq(p, "✗") ||
        Opt.opt_is_some(Big.BigInt, Ident.parse_nat_lit(p)) ||
        Assoc.assoc_has(AlgDef, bs, p)
      Ctrl.when(Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>, is_op,
        u => (List.reverse(&2, String, acc_rev), Ast.Seq{Ast.Atom{p}, body}),
        u => peel_macro_params(body, bs, Con{p, acc_rev}))
    case other:
      (List.reverse(&2, String, acc_rev), other)

def bind_alg_vals(
  ps: List<&2, String>, vs: List<&2, Hq.HQPoly>,
  acc: List<&2, Sigma<&2, &2, String, _ => AlgDef>>
) -> Result<&2, &2, String, List<&2, Sigma<&2, &2, String, _ => AlgDef>>>:
  match ps vs:
    case Nil{} Nil{}:
      Done{acc}
    case Con{p, pt} Con{v, vt}:
      bind_alg_vals(pt, vt, Con{(p, ADVal{v}), acc})
    case _ _:
      Fail{"macro arity mismatch in algebraic seal"}

def hq_make_var(+name: String, +sort: String) -> Hq.HQPoly:
  Bool.pick(Hq.HQPoly, String.eq(sort, "ℋ") || String.eq(sort, "ℍ"),
    Hq.HQPoly{Poly.poly_var(name ++ ".0"), Poly.poly_var(name ++ ".1"), Poly.poly_var(name ++ ".2"), Poly.poly_var(name ++ ".3")},
    Bool.pick(Hq.HQPoly, String.eq(sort, "PureHQ"),
      Hq.HQPoly{Nil{}, Poly.poly_var(name ++ ".1"), Poly.poly_var(name ++ ".2"), Poly.poly_var(name ++ ".3")},
      Bool.pick(Hq.HQPoly, String.eq(sort, "ℂ"),
        Hq.HQPoly{Poly.poly_var(name ++ ".0"), Poly.poly_var(name ++ ".1"), Nil{}, Nil{}},
        Bool.pick(Hq.HQPoly, String.eq(sort, "ℝ"),
          Hq.HQPoly{Poly.poly_var(name ++ ".0"), Nil{}, Nil{}, Nil{}},
          Hq.HQPoly{Poly.poly_var_sq(name ++ ".0"), Nil{}, Nil{}, Nil{}}))))

def is_hq_sort_name(+s: String) -> Bool:
  String.eq(s, "ℋ") || String.eq(s, "ℍ") || String.eq(s, "PureHQ") ||
  String.eq(s, "ℂ") || String.eq(s, "ℝ") || String.eq(s, "ℝ≥0")

def hq_atom_lit(+s: String) -> Maybe<&2, Hq.HQPoly>:
  Opt.opt_or_else(Hq.HQPoly,
    Opt.opt_map(Big.BigInt, Hq.HQPoly, Ident.parse_nat_lit(s), n => Hq.hq_const(Rat.Rational.from_bigint(n))),
    u => Bool.pick(Maybe<&2, Hq.HQPoly>, String.eq(s, "i"), Some{Hq.hq_i()},
      Bool.pick(Maybe<&2, Hq.HQPoly>, String.eq(s, "j"), Some{Hq.hq_j()},
      Bool.pick(Maybe<&2, Hq.HQPoly>, String.eq(s, "k"), Some{Hq.hq_k()},
      Bool.pick(Maybe<&2, Hq.HQPoly>, String.eq(s, "ω"), Some{Hq.hq_omega()}, None{})))))

type HQFocus is Data:
  HFExpr{e: Ast.Expr, bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>}
  HFVal{q: Hq.HQPoly}
  HFErr{msg: String}

type HQKont is Data:
  HKOp1{op: String}
  HKBin1{op: String, eb: Ast.Expr, bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>}
  HKBin2{op: String, qa: Hq.HQPoly, eb: Ast.Expr}
  HKQuad{shift_half: Bool, rem: List<&2, Ast.Expr>, bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, acc_rev: List<&2, Hq.HQPoly>}
  HKDelta{rem: List<&2, Ast.Expr>, bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, acc_rev: List<&2, Hq.HQPoly>}
  HKCall{ps: List<&2, String>, body: Ast.Expr, rem: List<&2, Ast.Expr>, arg_bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, call_bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, acc_rev: List<&2, Hq.HQPoly>}

type HQState is Data:
  HQState{focus: HQFocus, ks: List<&2, HQKont>}

def hq_res_to_focus(r: Result<&2, &2, String, Hq.HQPoly>) -> HQFocus:
  match r:
    case Done{q}:
      HFVal{q}
    case Fail{e}:
      HFErr{e}

def hq_eval.pow(qa: Hq.HQPoly, exp_e: Ast.Expr) -> Result<&2, &2, String, Hq.HQPoly>:
  match exp_e:
    case Ast.Atom{s}:
      Res.res_map(String, Big.BigInt, Hq.HQPoly,
        Res.res_from_opt(String, Big.BigInt, Ident.parse_nat_lit(s), "invalid exponent in algebraic seal"),
        n => Hq.hq_pow(Bops.big_to_nat_small(n), qa))
    case _:
      Fail{"non-literal exponent in algebraic seal"}

def hq_apply_op1(+op: String, +q: Hq.HQPoly) -> HQFocus:
  Ctrl.when(HQFocus, String.eq(op, "−"), u => HFVal{Hq.hq_neg(q)},
  u => Ctrl.when(HQFocus, String.eq(op, "∗"), u => HFVal{Hq.hq_conj(q)},
  u => Ctrl.when(HQFocus, String.eq(op, "‖"), u => HFVal{Hq.hq_norm_sq(q)},
  u => Ctrl.when(HQFocus, String.eq(op, "ℜ"), u => HFVal{Hq.hq_real(Hq.hq_w(q))},
  u => Ctrl.when(HQFocus, String.eq(op, "ℑ₁"), u => HFVal{Hq.hq_real(Hq.hq_x(q))},
  u => Ctrl.when(HQFocus, String.eq(op, "ℑ₂"), u => HFVal{Hq.hq_real(Hq.hq_y(q))},
  u => Ctrl.when(HQFocus, String.eq(op, "ℑ₃"), u => HFVal{Hq.hq_real(Hq.hq_z(q))},
  u => HFErr{"unknown unary HQ op " ++ op})))))))

def hq_apply_op2(+op: String, +qa: Hq.HQPoly, +qb: Hq.HQPoly, +eb: Ast.Expr) -> HQFocus:
  Ctrl.when(HQFocus, String.eq(op, "+"), u => HFVal{Hq.hq_add(qa, qb)},
  u => Ctrl.when(HQFocus, String.eq(op, "-"), u => HFVal{Hq.hq_sub(qa, qb)},
  u => Ctrl.when(HQFocus, String.eq(op, "*"), u => HFVal{Hq.hq_mul(qa, qb)},
  u => Ctrl.when(HQFocus, String.eq(op, "/"), u => hq_res_to_focus(Hq.hq_div(qa, qb)),
  u => Ctrl.when(HQFocus, String.eq(op, "^"), u => hq_res_to_focus(hq_eval.pow(qa, eb)),
  u => HFErr{"unknown binary HQ op " ++ op})))))

def hq_finish_quad(+shift_half: Bool, qs: List<&2, Hq.HQPoly>) -> HQFocus:
  match qs:
    case Con{qw, Con{qx, Con{qy, Con{qz, Nil{}}}}}:
      HFVal{Hq.hq_hurwitz_quad(shift_half, qw, qx, qy, qz)}
    case _:
      HFErr{"malformed 4D tuple in algebraic seal"}

def hq_finish_delta(qs_list: List<&2, Hq.HQPoly>) -> HQFocus:
  match qs_list:
    case Con{qs, Con{qk, Con{qv, Nil{}}}}:
      HFVal{Hq.hq_delta_proj(qs, qk, qv)}
    case _:
      HFErr{"malformed Δ arguments in algebraic seal"}

def hq_finish_call.bound(
  body: Ast.Expr,
  bnds: Result<&2, &2, String, List<&2, Sigma<&2, &2, String, _ => AlgDef>>>
) -> HQFocus:
  match bnds:
    case Fail{e}:
      HFErr{e}
    case Done{bs2}:
      HFExpr{body, bs2}

def hq_eval.atom_hit(
  mlit: Maybe<&2, Hq.HQPoly>, mad: Maybe<&2, AlgDef>, +s: String
) -> HQFocus:
  match mlit mad:
    case Some{q} _:
      HFVal{q}
    case None{} Some{ADVal{q}}:
      HFVal{q}
    case None{} Some{ADMacro{_, _}}:
      HFErr{"unapplied macro " ++ s ++ " in algebraic seal"}
    case None{} None{}:
      HFErr{"unbound symbol " ++ s ++ " in algebraic seal"}

def hq_start_call(
  +ps: List<&2, String>, body: Ast.Expr, arg_list: List<&2, Ast.Expr>,
  +arg_bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>,
  call_bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>,
  ks: List<&2, HQKont>
) -> Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>:
  match arg_list:
    case Nil{}:
      (hq_finish_call.bound(body, bind_alg_vals(ps, Nil{}, call_bs)), ks)
    case Con{e0, erest}:
      (HFExpr{e0, arg_bs}, Con{HKCall{ps, body, erest, arg_bs, call_bs, Nil{}}, ks})

def hq_step_head_macro(
  mad: Maybe<&2, AlgDef>, +hd: String, +arg: Ast.Expr,
  +bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, ks: List<&2, HQKont>
) -> Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>:
  match mad:
    case Some{ADMacro{+ps, body}}:
      splits = Nat.sub(List.length(&2, String, ps), 1n)
      hq_start_call(ps, body, Syn.unpack_n_args(splits, arg), bs, bs, ks)
    case _:
      (HFErr{"unknown algebraic operator or macro " ++ hd}, ks)

def hq_step_inline_lam(
  peeled: Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>,
  +arg: Ast.Expr, +bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, ks: List<&2, HQKont>
) -> Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>:
  match peeled:
    case (Con{p0, pt}, body):
      +ps = {Con{p0, pt} : List<&2, String>}
      splits = Nat.sub(List.length(&2, String, ps), 1n)
      hq_start_call(ps, body, Syn.unpack_n_args(splits, arg), bs, bs, ks)
    case (Nil{}, _):
      (HFErr{"unsupported compound application in algebraic seal"}, ks)

def hq_step_bin_arg(
  +hd: String, arg: Ast.Expr, +bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, ks: List<&2, HQKont>
) -> Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>:
  match arg:
    case Ast.Par{ea, eb}:
      (HFExpr{ea, bs}, Con{HKBin1{hd, eb, bs}, ks})
    case _:
      (HFErr{"binary HQ op " ++ hd ++ " expected pair argument"}, ks)

def hq_step_hurwitz_ctor(
  arg: Ast.Expr, +bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, ks: List<&2, HQKont>
) -> Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>:
  match arg:
    case Ast.Par{ew, Ast.Par{ex, Ast.Par{ey, ez}}}:
      (HFExpr{ew, bs}, Con{HKQuad{False{}, [ex, ey, ez], bs, Nil{}}, ks})
    case _:
      (HFErr{"ℋ constructor expected 4 coordinates"}, ks)

def hq_step_delta_arg(
  arg: Ast.Expr, +bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, ks: List<&2, HQKont>
) -> Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>:
  match arg:
    case Ast.Par{es, Ast.Par{ek, ev}}:
      (HFExpr{es, bs}, Con{HKDelta{[ek, ev], bs, Nil{}}, ks})
    case _:
      (HFErr{"Δ expected 3 arguments (S, key, val)"}, ks)

def hq_step_expr(
  e: Ast.Expr, +bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, +ks: List<&2, HQKont>
) -> Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>:
  match e:
    case Ast.Atom{+s}:
      (hq_eval.atom_hit(hq_atom_lit(s), Assoc.assoc_lookup(AlgDef, bs, s), s), ks)
    case Ast.Par{Ast.Atom{+flag}, Ast.Par{+ew, Ast.Par{+ex, Ast.Par{+ey, +ez}}}}:
      Ctrl.when(Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>,
        String.eq(flag, "✓") || String.eq(flag, "✗"),
        u => (HFExpr{ew, bs}, Con{HKQuad{String.eq(flag, "✓"), [ex, ey, ez], bs, Nil{}}, ks}),
        u => (HFErr{"invalid 5-tuple head in algebraic seal: " ++ flag}, ks))
    case Ast.Par{ew, Ast.Par{ex, Ast.Par{ey, ez}}}:
      (HFExpr{ew, bs}, Con{HKQuad{False{}, [ex, ey, ez], bs, Nil{}}, ks})
    case Ast.Seq{Ast.Atom{+hd}, +arg}:
      is_op1 = String.eq(hd, "−") || String.eq(hd, "∗") || String.eq(hd, "‖") ||
        String.eq(hd, "ℜ") || String.eq(hd, "ℑ₁") || String.eq(hd, "ℑ₂") || String.eq(hd, "ℑ₃")
      is_op2 = String.eq(hd, "+") || String.eq(hd, "-") || String.eq(hd, "*") ||
        String.eq(hd, "/") || String.eq(hd, "^")
      Ctrl.when(Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>, is_op1,
        u => (HFExpr{arg, bs}, Con{HKOp1{hd}, ks}),
        u => Ctrl.when(Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>, is_op2,
          x => hq_step_bin_arg(hd, arg, bs, ks),
          x => Ctrl.when(Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>, String.eq(hd, "ℋ"),
            y => hq_step_hurwitz_ctor(arg, bs, ks),
            y => Ctrl.when(Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>, String.eq(hd, "Δ"),
              z => hq_step_delta_arg(arg, bs, ks),
              z => hq_step_head_macro(Assoc.assoc_lookup(AlgDef, bs, hd), hd, arg, bs, ks)))))
    case Ast.Seq{fn_e, arg}:
      hq_step_inline_lam(peel_macro_params(fn_e, bs, Nil{}), arg, bs, ks)
    case _:
      (HFErr{"unsupported AST form in algebraic seal"}, ks)

def hq_step_kont(
  q: Hq.HQPoly, k: HQKont, ks: List<&2, HQKont>
) -> Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>:
  match k:
    case HKOp1{op}:
      (hq_apply_op1(op, q), ks)
    case HKBin1{op, +eb, bs}:
      (HFExpr{eb, bs}, Con{HKBin2{op, q, eb}, ks})
    case HKBin2{op, qa, eb}:
      (hq_apply_op2(op, qa, q, eb), ks)
    case HKQuad{shift_half, Nil{}, _, acc_rev}:
      (hq_finish_quad(shift_half, List.reverse(&2, Hq.HQPoly, Con{q, acc_rev})), ks)
    case HKQuad{shift_half, Con{ne, rem}, +bs, acc_rev}:
      (HFExpr{ne, bs}, Con{HKQuad{shift_half, rem, bs, Con{q, acc_rev}}, ks})
    case HKDelta{Nil{}, _, acc_rev}:
      (hq_finish_delta(List.reverse(&2, Hq.HQPoly, Con{q, acc_rev})), ks)
    case HKDelta{Con{ne, rem}, +bs, acc_rev}:
      (HFExpr{ne, bs}, Con{HKDelta{rem, bs, Con{q, acc_rev}}, ks})
    case HKCall{ps, body, Nil{}, _, call_bs, acc_rev}:
      (hq_finish_call.bound(body, bind_alg_vals(ps, List.reverse(&2, Hq.HQPoly, Con{q, acc_rev}), call_bs)), ks)
    case HKCall{ps, body, Con{ne, rem}, +arg_bs, call_bs, acc_rev}:
      (HFExpr{ne, arg_bs}, Con{HKCall{ps, body, rem, arg_bs, call_bs, Con{q, acc_rev}}, ks})

def hq_wrap_st(p: Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>) -> HQState:
  (f, ks) = p
  HQState{f, ks}

def hq_cek(
  fuel: Nat, st: HQState
) -> Result<&2, &2, String, Hq.HQPoly>:
  match fuel st:
    case _ HQState{HFErr{msg}, _}:
      Fail{msg}
    case _ HQState{HFVal{q}, Nil{}}:
      Done{q}
    case 0n _:
      Fail{"algebraic evaluation fuel exhausted"}
    case 1n+p HQState{HFVal{q}, Con{k, krest}}:
      hq_cek(p, hq_wrap_st(hq_step_kont(q, k, krest)))
    case 1n+p HQState{HFExpr{e, bs}, ks}:
      hq_cek(p, hq_wrap_st(hq_step_expr(e, bs, ks)))

def hq_eval(
  e: Ast.Expr, bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>
) -> Result<&2, &2, String, Hq.HQPoly>:
  hq_cek(16384n, HQState{HFExpr{e, bs}, Nil{}})

def seal_item_names(e: Ast.Expr) -> List<&2, String>:
  match e:
    case Ast.Atom{s}:
      [s]
    case Ast.Par{a, b}:
      List.append(&2, String, seal_item_names(a), seal_item_names(b))
    case _:
      Nil{}

def decl_is_hq_var(body: Ast.Expr) -> Bool:
  match body:
    case Ast.Atom{s}:
      is_hq_sort_name(s)
    case Ast.Par{Ast.Atom{s}, _}:
      is_hq_sort_name(s)
    case _:
      False{}

def decl_body_if_named(+nm: String, d: Ast.Decl) -> Maybe<&2, Ast.Expr>:
  Ast.Decl{_, dname, dbody} = d
  Bool.pick(Maybe<&2, Ast.Expr>, String.eq(dname, nm), Some{dbody}, None{})

def find_decl_body(ds: List<&2, Ast.Decl>, nm: String) -> Maybe<&2, Ast.Expr>:
  Lst.list_find_map_with(~String, ~Ast.Decl, ~Ast.Expr, ~(k => d => decl_body_if_named(k, d)), nm, ds)

def item_is_hq_var(+ds: List<&2, Ast.Decl>, nm: String) -> Bool:
  Opt.opt_any(Ast.Expr, find_decl_body(ds, nm), b => decl_is_hq_var(b))

def any_item_is_hq_var(items: List<&2, String>, ds: List<&2, Ast.Decl>) -> Bool:
  Lst.list_any_with(~List<&2, Ast.Decl>, ~String, ~(dlist => nm => item_is_hq_var(dlist, nm)), ds, items)

def collect_alg_seal_items(ds: List<&2, Ast.Decl>, +all_ds: List<&2, Ast.Decl>) -> List<&2, String>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Ast.Decl{_, _, Ast.Seal{inner}}, rest}:
      +items = seal_item_names(inner)
      +more = collect_alg_seal_items(rest, all_ds)
      Ctrl.when(List<&2, String>, any_item_is_hq_var(items, all_ds),
        u => List.append(&2, String, items, more),
        u => more)
    case Con{_, rest}:
      collect_alg_seal_items(rest, all_ds)

def check_eq_claim.eval(
  +rel: String, +ln: U32, +nm: String, +is_where: Bool, +negated: Bool,
  ra: Result<&2, &2, String, Hq.HQPoly>, rb: Result<&2, &2, String, Hq.HQPoly>,
  +env: AlgEnv
) -> Result<&2, &2, String, AlgEnv>:
  match ra rb:
    case Fail{e} _:
      Fail{rel ++ ":" ++ U32.show(ln) ++ " (`" ++ nm ++ "`): " ++ e}
    case _ Fail{e}:
      Fail{rel ++ ":" ++ U32.show(ln) ++ " (`" ++ nm ++ "`): " ++ e}
    case Done{qa} Done{qb}:
      AlgEnv{+bs, +rules} = env
      +raw_diff = Hq.hq_sub(qa, qb)
      Bool.pick(Result<&2, &2, String, AlgEnv>, is_where,
        Done{AlgEnv{bs, Lst.list_push_opt(Poly.IdealRule, Poly.extract_rule_from_zero_poly(Hq.hq_w(raw_diff)), rules)}},
        (
          +red = Hq.hq_reduce(4n, raw_diff, rules)
          +iz = Hq.hq_is_zero(red)
          Bool.pick(Result<&2, &2, String, AlgEnv>, negated,
            Bool.pick(Result<&2, &2, String, AlgEnv>, Bool.not(iz),
              Done{AlgEnv{bs, rules}},
              Fail{rel ++ ":" ++ U32.show(ln) ++ ": algebraic refutation `" ++ nm ++ "` failed (sides are identically equal!)"}),
            Bool.pick(Result<&2, &2, String, AlgEnv>, iz,
              Done{AlgEnv{bs, rules}},
              Fail{rel ++ ":" ++ U32.show(ln) ++ ": algebraic identity `" ++ nm ++ "` failed (non-zero 4D HQ polynomial residual!)"}))))

def check_ge_claim.eval(
  +rel: String, +ln: U32, +nm: String,
  ra: Result<&2, &2, String, Hq.HQPoly>, rb: Result<&2, &2, String, Hq.HQPoly>,
  +env: AlgEnv
) -> Result<&2, &2, String, AlgEnv>:
  match ra rb:
    case Fail{e} _:
      Fail{rel ++ ":" ++ U32.show(ln) ++ " (`" ++ nm ++ "`): " ++ e}
    case _ Fail{e}:
      Fail{rel ++ ":" ++ U32.show(ln) ++ " (`" ++ nm ++ "`): " ++ e}
    case Done{qa} Done{qb}:
      AlgEnv{bs, +rules} = env
      +raw_diff = Hq.hq_sub(qa, qb)
      +red_diff = Hq.hq_reduce(4n, raw_diff, rules)
      ok = Hq.hq_is_real(red_diff) && (Poly.poly_is_sos(Hq.hq_w(raw_diff)) || Poly.poly_is_sos(Hq.hq_w(red_diff)))
      Bool.pick(Result<&2, &2, String, AlgEnv>, ok,
        Done{AlgEnv{bs, rules}},
        Fail{rel ++ ":" ++ U32.show(ln) ++ ": SOS positivity check `" ++ nm ++ "` failed (not a non-negative sum of squares!)"})

def step_alg_let.eval(
  +rel: String, +ln: U32, +nm: String,
  rq: Result<&2, &2, String, Hq.HQPoly>, env: AlgEnv
) -> Result<&2, &2, String, AlgEnv>:
  AlgEnv{bs, rules} = env
  Res.res_map_err(String, String, AlgEnv,
    Res.res_map(String, Hq.HQPoly, AlgEnv, rq, q => AlgEnv{Con{(nm, ADVal{q}), bs}, rules}),
    e => rel ++ ":" ++ U32.show(ln) ++ " (`" ++ nm ++ "`): " ++ e)

def step_constrained_var(
  +rel: String, +ln: U32, +nm: String, constraint: Ast.Expr, +env: AlgEnv
) -> Result<&2, &2, String, AlgEnv>:
  match constraint:
    case Ast.Seq{Ast.Atom{eq_op}, Ast.Par{+lhs, +rhs}}:
      AlgEnv{+bs, +rules} = env
      Ctrl.when(Result<&2, &2, String, AlgEnv>, String.eq(eq_op, "="),
        u => check_eq_claim.eval(rel, ln, nm, True{}, False{}, hq_eval(lhs, bs), hq_eval(rhs, bs), AlgEnv{bs, rules}),
        u => Fail{rel ++ ":" ++ U32.show(ln) ++ ": unsupported constraint on `" ++ nm ++ "`"})
    case _:
      Fail{rel ++ ":" ++ U32.show(ln) ++ ": malformed constrained variable `" ++ nm ++ "`"}

def step_alg_eq(
  +rel: String, +ln: U32, +nm: String, arg: Ast.Expr, +env: AlgEnv
) -> Result<&2, &2, String, AlgEnv>:
  match arg:
    case Ast.Par{+lhs, +rhs}:
      AlgEnv{+bs, +rules} = env
      +is_wh = String.starts_with(nm, "where_")
      check_eq_claim.eval(rel, ln, nm, is_wh, False{}, hq_eval(lhs, bs), hq_eval(rhs, bs), AlgEnv{bs, rules})
    case _:
      Fail{rel ++ ":" ++ U32.show(ln) ++ ": malformed `=` in algebraic seal `" ++ nm ++ "`"}

def step_alg_ge(
  +rel: String, +ln: U32, +nm: String, arg: Ast.Expr, +env: AlgEnv
) -> Result<&2, &2, String, AlgEnv>:
  match arg:
    case Ast.Par{+lhs, +rhs}:
      AlgEnv{+bs, +rules} = env
      check_ge_claim.eval(rel, ln, nm, hq_eval(lhs, bs), hq_eval(rhs, bs), AlgEnv{bs, rules})
    case _:
      Fail{rel ++ ":" ++ U32.show(ln) ++ ": malformed `≥` in algebraic seal `" ++ nm ++ "`"}

def step_alg_peeled(
  +rel: String, +ln: U32, +nm: String, +full: Ast.Expr,
  peeled: Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>, +env: AlgEnv
) -> Result<&2, &2, String, AlgEnv>:
  match peeled:
    case (Con{p0, pt}, body):
      AlgEnv{bs, rules} = env
      Done{AlgEnv{Con{(nm, ADMacro{Con{p0, pt}, body}), bs}, rules}}
    case (Nil{}, _):
      AlgEnv{+bs, rules} = env
      step_alg_let.eval(rel, ln, nm, hq_eval(full, bs), AlgEnv{bs, rules})

def step_alg_maybe_macro(
  +rel: String, +ln: U32, +nm: String, +full: Ast.Expr, +env: AlgEnv
) -> Result<&2, &2, String, AlgEnv>:
  AlgEnv{+bs, rules} = env
  step_alg_peeled(rel, ln, nm, full, peel_macro_params(full, bs, Nil{}), AlgEnv{bs, rules})

def step_alg_seq_other(
  +rel: String, +ln: U32, +nm: String, +op: String, arg: Ast.Expr,
  +known_seals: List<&2, String>, +env: AlgEnv
) -> Result<&2, &2, String, AlgEnv>:
  match arg:
    case Ast.Atom{+sname}:
      AlgEnv{+bs, +rules} = env
      Ctrl.when(Result<&2, &2, String, AlgEnv>, Lst.str_list_has(known_seals, sname),
        u => Done{AlgEnv{bs, rules}},
        u => step_alg_maybe_macro(rel, ln, nm, Ast.Seq{Ast.Atom{op}, Ast.Atom{sname}}, AlgEnv{bs, rules}))
    case other_arg:
      step_alg_maybe_macro(rel, ln, nm, Ast.Seq{Ast.Atom{op}, other_arg}, env)

def step_alg_item(
  +rel: String, +ln: U32, +nm: String, body: Ast.Expr,
  +known_seals: List<&2, String>, +env: AlgEnv
) -> Result<&2, &2, String, AlgEnv>:
  match body:
    case Ast.Atom{+s}:
      AlgEnv{+bs, +rules} = env
      Ctrl.when(Result<&2, &2, String, AlgEnv>, is_hq_sort_name(s),
        u => Done{AlgEnv{Con{(nm, ADVal{hq_make_var(nm, s)}), bs}, rules}},
        u => step_alg_let.eval(rel, ln, nm, hq_eval(Ast.Atom{s}, bs), AlgEnv{bs, rules}))
    case Ast.Par{Ast.Atom{+s}, +constraint}:
      AlgEnv{+bs, +rules} = env
      Ctrl.when(Result<&2, &2, String, AlgEnv>, is_hq_sort_name(s),
        u => step_constrained_var(rel, ln, nm, constraint, AlgEnv{Con{(nm, ADVal{hq_make_var(nm, s)}), bs}, rules}),
        u => step_alg_let.eval(rel, ln, nm, hq_eval(Ast.Par{Ast.Atom{s}, constraint}, bs), AlgEnv{bs, rules}))
    case Ast.Bot{Ast.Seq{Ast.Atom{+op}, Ast.Par{+lhs, +rhs}}}:
      AlgEnv{+bs, +rules} = env
      Ctrl.when(Result<&2, &2, String, AlgEnv>, String.eq(op, "="),
        u => check_eq_claim.eval(rel, ln, nm, False{}, True{}, hq_eval(lhs, bs), hq_eval(rhs, bs), AlgEnv{bs, rules}),
        u => Fail{rel ++ ":" ++ U32.show(ln) ++ ": unsupported negated algebraic claim `" ++ nm ++ "`"})
    case Ast.Seq{Ast.Atom{+op}, +arg}:
      Ctrl.when(Result<&2, &2, String, AlgEnv>, String.eq(op, "="),
        u => step_alg_eq(rel, ln, nm, arg, env),
        u => Ctrl.when(Result<&2, &2, String, AlgEnv>, String.eq(op, "≥"),
          x => step_alg_ge(rel, ln, nm, arg, env),
          x => step_alg_seq_other(rel, ln, nm, op, arg, known_seals, env)))
    case +other:
      AlgEnv{+bs, +rules} = env
      step_alg_let.eval(rel, ln, nm, hq_eval(other, bs), AlgEnv{bs, rules})

def register_helper_macro(
  nm: String, peeled: Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>, env: AlgEnv
) -> AlgEnv:
  match peeled:
    case (Con{p0, pt}, body):
      AlgEnv{bs, rules} = env
      AlgEnv{Con{(nm, ADMacro{Con{p0, pt}, body}), bs}, rules}
    case (Nil{}, _):
      env

def verify_alg_decls(
  ds: List<&2, Ast.Decl>,
  cur: Result<&2, &2, String, AlgEnv>,
  +rel: String,
  +alg_items: List<&2, String>, +known_seals: List<&2, String>
) -> Result<&2, &2, String, Unit>:
  match ds cur:
    case _ Fail{e}:
      Fail{e}
    case Nil{} Done{_}:
      Done{Unit{}}
    case Con{Ast.Decl{_, +sname, Ast.Seal{_}}, rest} Done{AlgEnv{bs, _}}:
      verify_alg_decls(rest, Done{AlgEnv{bs, Nil{}}}, rel, alg_items, Con{sname, known_seals})
    case Con{Ast.Decl{+ln, +nm, +body}, rest} Done{AlgEnv{+bs, +rules}}:
      next_cur = Ctrl.when(Result<&2, &2, String, AlgEnv>, Lst.str_list_has(alg_items, nm),
        u => step_alg_item(rel, ln, nm, body, known_seals, AlgEnv{bs, rules}),
        u => Done{register_helper_macro(nm, peel_macro_params(body, bs, Nil{}), AlgEnv{bs, rules})})
      verify_alg_decls(rest, next_cur, rel, alg_items, known_seals)

def verify_module_alg_seals(
  m: Ast.Module, +imported_seals: List<&2, String>
) -> Result<&2, &2, String, List<&2, String>>:
  Ast.Module{+rel, _, +ds} = m
  +alg_items = collect_alg_seal_items(ds, ds)
  Ctrl.when(Result<&2, &2, String, List<&2, String>>, List.is_empty(&2, String, alg_items),
    u => Done{Nil{}},
    u => Res.res_map(String, Unit, List<&2, String>,
      verify_alg_decls(ds, Done{AlgEnv{Nil{}, Nil{}}}, rel, alg_items, imported_seals),
      _ => alg_items))
