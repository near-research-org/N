# Layer 3 exact rational 4D quaternion (`HQ`) multivariate polynomial & SOS seal verifier.
import Base
import ../../stdlib/math/bigint.bend as Big
import ../../stdlib/math/rational.bend as Rat
import ../../stdlib/core/control.bend as Ctrl
import ../../stdlib/core/option.bend as Opt
import ../../stdlib/collections/list.bend as Lst
import ../../stdlib/collections/assoc.bend as Assoc
import ../../stdlib/algebra/poly.bend as Poly
import ../../stdlib/algebra/hq.bend as Hq
import ../parser/ast.bend as Ast

type IdealRule is Data:
  IdealRule{vname: String, exp: U32, repl: List<&2, Poly.Term>}

type AlgDef is Data:
  ADVal{hq: Hq.HQPoly}
  ADMacro{params: List<&2, String>, body: Ast.Expr}

type AlgEnv is Data:
  AlgEnv{binds: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, rules: List<&2, IdealRule>}

# Ideal reduction (`v^e -> repl`) for constrained variables and `where_*` equations.
def mono_split_var.tail(
  head: Poly.VarPow, sub: Maybe<&2, Sigma<&2, &2, Nat, _ => List<&2, Poly.VarPow>>>
) -> Maybe<&2, Sigma<&2, &2, Nat, _ => List<&2, Poly.VarPow>>>:
  match sub:
    case None{}:
      None{}
    case Some{(q, rvs)}:
      Some{(q, Con{head, rvs})}

def mono_split_var(
  vs: List<&2, Poly.VarPow>, +vname: String, +r_exp: U32
) -> Maybe<&2, Sigma<&2, &2, Nat, _ => List<&2, Poly.VarPow>>>:
  match vs:
    case Nil{}:
      None{}
    case Con{Poly.VarPow{+n, +e}, +rest}:
      Ctrl.when(Maybe<&2, Sigma<&2, &2, Nat, _ => List<&2, Poly.VarPow>>>,
        String.eq(n, vname) && U32.is_ge(e, r_exp),
        u => (
          +q = (e / r_exp : U32)
          +rem = (e % r_exp : U32)
          rem_vs = Bool.pick(List<&2, Poly.VarPow>, U32.is_eq(rem, 0), rest, Con{Poly.VarPow{n, rem}, rest})
          Some{(U32.to_nat(q), rem_vs)}),
        u => mono_split_var.tail(Poly.VarPow{n, e}, mono_split_var(rest, vname, r_exp)))

def apply_rule_term.hit(
  hit: Maybe<&2, Sigma<&2, &2, Nat, _ => List<&2, Poly.VarPow>>>, orig_vs: List<&2, Poly.VarPow>, c: Rat.Rational, +repl: List<&2, Poly.Term>
) -> List<&2, Poly.Term>:
  match hit:
    case None{}:
      [Poly.Term{orig_vs, c}]
    case Some{(q, rem_vs)}:
      Poly.poly_mul([Poly.Term{rem_vs, c}], Poly.poly_pow(q, repl))

def apply_rule_poly(p: List<&2, Poly.Term>, rule: IdealRule) -> List<&2, Poly.Term>:
  match p rule:
    case Nil{} _:
      Nil{}
    case Con{Poly.Term{+vs, c}, rest} IdealRule{+vn, +rexp, +repl}:
      first = apply_rule_term.hit(mono_split_var(vs, vn, rexp), vs, c, repl)
      Poly.poly_add(first, apply_rule_poly(rest, IdealRule{vn, rexp, repl}))

def reduce_poly_once(rules: List<&2, IdealRule>, p: List<&2, Poly.Term>) -> List<&2, Poly.Term>:
  match rules:
    case Nil{}:
      p
    case Con{r, rest}:
      reduce_poly_once(rest, apply_rule_poly(p, r))

def reduce_poly(passes: Nat, p: List<&2, Poly.Term>, +rules: List<&2, IdealRule>) -> List<&2, Poly.Term>:
  match passes:
    case 0n:
      p
    case 1n+k:
      reduce_poly(k, reduce_poly_once(rules, p), rules)

def reduce_hq(q: Hq.HQPoly, +rules: List<&2, IdealRule>) -> Hq.HQPoly:
  Hq.HQPoly{w, x, y, z} = q
  Hq.HQPoly{reduce_poly(4n, w, rules), reduce_poly(4n, x, rules), reduce_poly(4n, y, rules), reduce_poly(4n, z, rules)}

def find_last_univar(ts: List<&2, Poly.Term>, cur: Maybe<&2, Poly.Term>) -> Maybe<&2, Poly.Term>:
  match ts:
    case Nil{}:
      cur
    case Con{Poly.Term{Con{vp, Nil{}}, c}, rest}:
      find_last_univar(rest, Some{Poly.Term{[vp], c}})
    case Con{_, rest}:
      find_last_univar(rest, cur)

def extract_rule.scale(minv: Maybe<&2, Rat.Rational>, vn: String, ve: U32, diff: List<&2, Poly.Term>) -> Maybe<&2, IdealRule>:
  match minv:
    case None{}:
      None{}
    case Some{neg_inv}:
      Some{IdealRule{vn, ve, Poly.poly_scale(neg_inv, diff)}}

def extract_rule.hit(mt: Maybe<&2, Poly.Term>, p: List<&2, Poly.Term>) -> Maybe<&2, IdealRule>:
  match mt:
    case None{}:
      None{}
    case Some{Poly.Term{Con{Poly.VarPow{+vn, +ve}, Nil{}}, +c}}:
      rest_poly = Poly.poly_sub(p, [Poly.Term{[Poly.VarPow{vn, ve}], c}])
      extract_rule.scale(Rat.Rational.div(Rat.Rational.neg(Poly.rat_one()), c), vn, ve, rest_poly)
    case _:
      None{}

def extract_rule_from_zero_poly(+p: List<&2, Poly.Term>) -> Maybe<&2, IdealRule>:
  extract_rule.hit(find_last_univar(p, None{}), p)

def vars_all_even(vs: List<&2, Poly.VarPow>) -> Bool:
  match vs:
    case Nil{}:
      True{}
    case Con{Poly.VarPow{_, e}, rest}:
      U32.is_eq((e .&. 1 : U32), 0) && vars_all_even(rest)

def poly_is_sos(p: List<&2, Poly.Term>) -> Bool:
  match p:
    case Nil{}:
      True{}
    case Con{Poly.Term{vs, c}, rest}:
      Poly.rat_is_pos(c) && vars_all_even(vs) && poly_is_sos(rest)

def parse_uint_str(+s: String) -> Maybe<&2, Big.BigInt>:
  Ctrl.when(Maybe<&2, Big.BigInt>, String.starts_with(s, "-"), u => None{}, u => Big.BigInt.read(s))

def big_to_nat_small(x: Big.BigInt) -> Nat:
  match x:
    case Big.BigInt{False{}, Con{d0, Nil{}}}:
      U32.to_nat(d0)
    case _:
      0n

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
        Opt.opt_is_some(Big.BigInt, parse_uint_str(p)) ||
        Opt.opt_is_some(AlgDef, Assoc.assoc_lookup(AlgDef, bs, p))
      Ctrl.when(Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>, is_op,
        u => (List.reverse(&2, String, acc_rev), Ast.Seq{Ast.Atom{p}, body}),
        u => peel_macro_params(body, bs, Con{p, acc_rev}))
    case other:
      (List.reverse(&2, String, acc_rev), other)

def unpack_n_par(rem_splits: Nat, e: Ast.Expr) -> List<&2, Ast.Expr>:
  match rem_splits:
    case 0n:
      [e]
    case 1n+p:
      match e:
        case Ast.Par{a, b}:
          Con{a, unpack_n_par(p, b)}
        case other:
          [other]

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

def hq_atom_lit(+s: String, mn: Maybe<&2, Big.BigInt>) -> Maybe<&2, Hq.HQPoly>:
  match mn:
    case Some{n}:
      Some{Hq.hq_const(Rat.Rational.from_bigint(n))}
    case None{}:
      Bool.pick(Maybe<&2, Hq.HQPoly>, String.eq(s, "i"), Some{Hq.HQPoly{Nil{}, Poly.poly_const(Poly.rat_one()), Nil{}, Nil{}}},
      Bool.pick(Maybe<&2, Hq.HQPoly>, String.eq(s, "j"), Some{Hq.HQPoly{Nil{}, Nil{}, Poly.poly_const(Poly.rat_one()), Nil{}}},
      Bool.pick(Maybe<&2, Hq.HQPoly>, String.eq(s, "k"), Some{Hq.HQPoly{Nil{}, Nil{}, Nil{}, Poly.poly_const(Poly.rat_one())}},
      Bool.pick(Maybe<&2, Hq.HQPoly>, String.eq(s, "ω"),
        Some{Hq.HQPoly{Poly.poly_const(Poly.rat_half()), Poly.poly_const(Poly.rat_half()), Poly.poly_const(Poly.rat_half()), Poly.poly_const(Poly.rat_half())}},
        None{}))))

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

def hq_eval.pow_num(qa: Hq.HQPoly, mn: Maybe<&2, Big.BigInt>) -> Result<&2, &2, String, Hq.HQPoly>:
  match mn:
    case None{}:
      Fail{"invalid exponent in algebraic seal"}
    case Some{n}:
      Done{Hq.hq_pow(big_to_nat_small(n), qa)}

def hq_eval.pow(qa: Hq.HQPoly, exp_e: Ast.Expr) -> Result<&2, &2, String, Hq.HQPoly>:
  match exp_e:
    case Ast.Atom{s}:
      hq_eval.pow_num(qa, parse_uint_str(s))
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
      +base = {Hq.HQPoly{Hq.hq_w(qw), Hq.hq_w(qx), Hq.hq_w(qy), Hq.hq_w(qz)} : Hq.HQPoly}
      omega = {Hq.HQPoly{Poly.poly_const(Poly.rat_half()), Poly.poly_const(Poly.rat_half()), Poly.poly_const(Poly.rat_half()), Poly.poly_const(Poly.rat_half())} : Hq.HQPoly}
      HFVal{Bool.pick(Hq.HQPoly, shift_half, Hq.hq_add(base, omega), base)}
    case _:
      HFErr{"malformed 4D tuple in algebraic seal"}

def hq_finish_delta(qs_list: List<&2, Hq.HQPoly>) -> HQFocus:
  match qs_list:
    case Con{+qs, Con{+qk, Con{qv, Nil{}}}}:
      +kc = Hq.hq_conj(qk)
      erased = Hq.hq_sub(qs, Hq.hq_mul(Hq.hq_mul(qs, qk), kc))
      HFVal{Hq.hq_add(erased, Hq.hq_mul(qv, kc))}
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
      hq_start_call(ps, body, unpack_n_par(splits, arg), bs, bs, ks)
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
      hq_start_call(ps, body, unpack_n_par(splits, arg), bs, bs, ks)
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
      (hq_eval.atom_hit(hq_atom_lit(s, parse_uint_str(s)), Assoc.assoc_lookup(AlgDef, bs, s), s), ks)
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

# Extract seal item names from `▸ (⊗ item1 (⊗ item2 ...))`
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

def find_decl_body(ds: List<&2, Ast.Decl>, +nm: String) -> Maybe<&2, Ast.Expr>:
  match ds:
    case Nil{}:
      None{}
    case Con{Ast.Decl{_, +dname, +dbody}, rest}:
      Ctrl.when(Maybe<&2, Ast.Expr>, String.eq(dname, nm), u => Some{dbody}, u => find_decl_body(rest, nm))

def any_item_is_hq_var(items: List<&2, String>, +ds: List<&2, Ast.Decl>) -> Bool:
  match items:
    case Nil{}:
      False{}
    case Con{nm, rest}:
      Ctrl.when(Bool, Opt.opt_any(Ast.Expr, find_decl_body(ds, nm), b => decl_is_hq_var(b)), u => True{}, u => any_item_is_hq_var(rest, ds))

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

def add_rule_opt(mr: Maybe<&2, IdealRule>, rules: List<&2, IdealRule>) -> List<&2, IdealRule>:
  match mr:
    case None{}:
      rules
    case Some{r}:
      Con{r, rules}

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
        Done{AlgEnv{bs, add_rule_opt(extract_rule_from_zero_poly(Hq.hq_w(raw_diff)), rules)}},
        (
          +red = reduce_hq(raw_diff, rules)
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
      +red_diff = reduce_hq(raw_diff, rules)
      ok = Hq.hq_is_real(red_diff) && (poly_is_sos(Hq.hq_w(raw_diff)) || poly_is_sos(Hq.hq_w(red_diff)))
      Bool.pick(Result<&2, &2, String, AlgEnv>, ok,
        Done{AlgEnv{bs, rules}},
        Fail{rel ++ ":" ++ U32.show(ln) ++ ": SOS positivity check `" ++ nm ++ "` failed (not a non-negative sum of squares!)"})

def step_alg_let.eval(
  +rel: String, +ln: U32, +nm: String,
  rq: Result<&2, &2, String, Hq.HQPoly>, env: AlgEnv
) -> Result<&2, &2, String, AlgEnv>:
  match rq:
    case Fail{e}:
      Fail{rel ++ ":" ++ U32.show(ln) ++ " (`" ++ nm ++ "`): " ++ e}
    case Done{q}:
      AlgEnv{bs, rules} = env
      Done{AlgEnv{Con{(nm, ADVal{q}), bs}, rules}}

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

def verify_module_alg_seals.fin(
  r: Result<&2, &2, String, Unit>, items: List<&2, String>
) -> Result<&2, &2, String, List<&2, String>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{_}:
      Done{items}

def verify_module_alg_seals(
  m: Ast.Module, +imported_seals: List<&2, String>
) -> Result<&2, &2, String, List<&2, String>>:
  Ast.Module{+rel, _, +ds} = m
  +alg_items = collect_alg_seal_items(ds, ds)
  Ctrl.when(Result<&2, &2, String, List<&2, String>>, List.is_empty(&2, String, alg_items),
    u => Done{Nil{}},
    u => verify_module_alg_seals.fin(
      verify_alg_decls(ds, Done{AlgEnv{Nil{}, Nil{}}}, rel, alg_items, imported_seals),
      alg_items))
