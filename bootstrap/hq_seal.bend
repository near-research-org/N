# Layer 3 exact rational 4D quaternion (`HQ`) multivariate polynomial & SOS seal verifier.
# Uses BendHub's `bend-kit-bignum` (`BigInt` + `Rational`) with zero floating-point approximations.
import Base
import bend-kit-bignum@0.1.0.0/bigint.bend as Big
import bend-kit-bignum@0.1.0.0/rational.bend as Rat
import ./ast.bend as Ast

type VarPow is Data:
  VarPow{name: String, exp: U32}

type Term is Data:
  Term{vars: List<&2, VarPow>, coeff: Rat.Rational}

type HQPoly is Data:
  HQPoly{w: List<&2, Term>, x: List<&2, Term>, y: List<&2, Term>, z: List<&2, Term>}

type IdealRule is Data:
  IdealRule{vname: String, exp: U32, repl: List<&2, Term>}

type AlgDef is Data:
  ADVal{hq: HQPoly}
  ADMacro{params: List<&2, String>, body: Ast.Expr}

type AlgEnv is Data:
  AlgEnv{binds: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, rules: List<&2, IdealRule>}

def when(-A: Type, c: Bool, t: Unit -> A, e: Unit -> A) -> A:
  match c:
    case True{}:
      t(Unit{})
    case False{}:
      e(Unit{})

def rat_zero() -> Rat.Rational:
  Rat.Rational.from_bigint(Big.BigInt.zero())

def rat_one() -> Rat.Rational:
  Rat.Rational.from_bigint(Big.BigInt.one())

def rat_u32(n: U32) -> Rat.Rational:
  Rat.Rational.from_bigint(Big.BigInt.from_u32(n))

def rat_half() -> Rat.Rational:
  Rat.Rational.norm(Big.BigInt.one(), Big.BigInt.from_u32(2))

def rat_is_pos(r: Rat.Rational) -> Bool:
  Cmp.is_gt(Rat.Rational.cmp(r, rat_zero()))

def poly_const(+r: Rat.Rational) -> List<&2, Term>:
  Bool.pick(List<&2, Term>, Rat.Rational.is_zero(r), Nil{}, [Term{Nil{}, r}])

def poly_var(vname: String) -> List<&2, Term>:
  [Term{[VarPow{vname, 1}], rat_one()}]

def poly_var_sq(vname: String) -> List<&2, Term>:
  [Term{[VarPow{vname, 2}], rat_one()}]

def poly_is_zero(p: List<&2, Term>) -> Bool:
  List.is_empty(&2, Term, p)

def vp_cmp(a: VarPow, b: VarPow) -> Cmp:
  VarPow{+na, +ea} = a
  VarPow{+nb, +eb} = b
  Bool.pick(Cmp, String.eq(na, nb),
    Bool.pick(Cmp, U32.is_eq(ea, eb), EQ{}, Bool.pick(Cmp, U32.is_lt(ea, eb), LT{}, GT{})),
    Bool.pick(Cmp, String.is_le(na, nb), LT{}, GT{}))

def mono_cmp(va: List<&2, VarPow>, vb: List<&2, VarPow>) -> Cmp:
  match va vb:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} Con{_, _}:
      LT{}
    case Con{_, _} Nil{}:
      GT{}
    case Con{+a, at} Con{+b, bt}:
      +c = vp_cmp(a, b)
      when(Cmp, Cmp.is_eq(c), u => mono_cmp(at, bt), u => c)

def mono_mul(va: List<&2, VarPow>, vb: List<&2, VarPow>) -> List<&2, VarPow>:
  match va vb:
    case Nil{} ys:
      ys
    case xs Nil{}:
      xs
    case Con{VarPow{+na, +ea}, +at} Con{VarPow{+nb, +eb}, +bt}:
      when(List<&2, VarPow>, String.eq(na, nb),
        u => Con{VarPow{na, (ea + eb : U32)}, mono_mul(at, bt)},
        u => when(List<&2, VarPow>, String.is_le(na, nb),
          x => Con{VarPow{na, ea}, mono_mul(at, Con{VarPow{nb, eb}, bt})},
          x => Con{VarPow{nb, eb}, mono_mul(Con{VarPow{na, ea}, at}, bt)}))

def poly_neg(p: List<&2, Term>) -> List<&2, Term>:
  match p:
    case Nil{}:
      Nil{}
    case Con{Term{vs, c}, rest}:
      Con{Term{vs, Rat.Rational.neg(c)}, poly_neg(rest)}

def poly_scale(+s: Rat.Rational, p: List<&2, Term>) -> List<&2, Term>:
  match p:
    case Nil{}:
      Nil{}
    case Con{Term{vs, c}, +rest}:
      +nc = Rat.Rational.mul(s, c)
      when(List<&2, Term>, Rat.Rational.is_zero(nc),
        u => poly_scale(s, rest),
        u => Con{Term{vs, nc}, poly_scale(s, rest)})

def poly_add(a: List<&2, Term>, b: List<&2, Term>) -> List<&2, Term>:
  match a b:
    case Nil{} ys:
      ys
    case xs Nil{}:
      xs
    case Con{Term{+va, +ca}, +at} Con{Term{+vb, +cb}, +bt}:
      +c = mono_cmp(va, vb)
      when(List<&2, Term>, Cmp.is_eq(c),
        u => (
          +sc = Rat.Rational.add(ca, cb)
          when(List<&2, Term>, Rat.Rational.is_zero(sc),
            x => poly_add(at, bt),
            x => Con{Term{va, sc}, poly_add(at, bt)})),
        u => when(List<&2, Term>, Cmp.is_lt(c),
          x => Con{Term{va, ca}, poly_add(at, Con{Term{vb, cb}, bt})},
          x => Con{Term{vb, cb}, poly_add(Con{Term{va, ca}, at}, bt)}))

def poly_sub(a: List<&2, Term>, b: List<&2, Term>) -> List<&2, Term>:
  poly_add(a, poly_neg(b))

def poly_mul_term(+va: List<&2, VarPow>, +ca: Rat.Rational, p: List<&2, Term>) -> List<&2, Term>:
  match p:
    case Nil{}:
      Nil{}
    case Con{Term{vb, cb}, +rest}:
      +nc = Rat.Rational.mul(ca, cb)
      when(List<&2, Term>, Rat.Rational.is_zero(nc),
        u => poly_mul_term(va, ca, rest),
        u => poly_add([Term{mono_mul(va, vb), nc}], poly_mul_term(va, ca, rest)))

def poly_mul(a: List<&2, Term>, +b: List<&2, Term>) -> List<&2, Term>:
  match a:
    case Nil{}:
      Nil{}
    case Con{Term{va, ca}, rest}:
      poly_add(poly_mul_term(va, ca, b), poly_mul(rest, b))

def poly_pow(n: Nat, +p: List<&2, Term>) -> List<&2, Term>:
  match n:
    case 0n:
      poly_const(rat_one())
    case 1n+k:
      poly_mul(p, poly_pow(k, p))

def poly_as_const(p: List<&2, Term>) -> Maybe<&2, Rat.Rational>:
  match p:
    case Nil{}:
      Some{rat_zero()}
    case Con{Term{Nil{}, c}, Nil{}}:
      Some{c}
    case _:
      None{}

def hq_zero() -> HQPoly:
  HQPoly{Nil{}, Nil{}, Nil{}, Nil{}}

def hq_real(p: List<&2, Term>) -> HQPoly:
  HQPoly{p, Nil{}, Nil{}, Nil{}}

def hq_const(r: Rat.Rational) -> HQPoly:
  hq_real(poly_const(r))

def hq_is_zero(q: HQPoly) -> Bool:
  HQPoly{w, x, y, z} = q
  poly_is_zero(w) && poly_is_zero(x) && poly_is_zero(y) && poly_is_zero(z)

def hq_is_real(q: HQPoly) -> Bool:
  HQPoly{_, x, y, z} = q
  poly_is_zero(x) && poly_is_zero(y) && poly_is_zero(z)

def hq_w(q: HQPoly) -> List<&2, Term>:
  HQPoly{w, _, _, _} = q
  w

def hq_x(q: HQPoly) -> List<&2, Term>:
  HQPoly{_, x, _, _} = q
  x

def hq_y(q: HQPoly) -> List<&2, Term>:
  HQPoly{_, _, y, _} = q
  y

def hq_z(q: HQPoly) -> List<&2, Term>:
  HQPoly{_, _, _, z} = q
  z

def hq_neg(q: HQPoly) -> HQPoly:
  HQPoly{w, x, y, z} = q
  HQPoly{poly_neg(w), poly_neg(x), poly_neg(y), poly_neg(z)}

def hq_conj(q: HQPoly) -> HQPoly:
  HQPoly{w, x, y, z} = q
  HQPoly{w, poly_neg(x), poly_neg(y), poly_neg(z)}

def hq_add(a: HQPoly, b: HQPoly) -> HQPoly:
  HQPoly{aw, ax, ay, az} = a
  HQPoly{bw, bx, by, bz} = b
  HQPoly{poly_add(aw, bw), poly_add(ax, bx), poly_add(ay, by), poly_add(az, bz)}

def hq_sub(a: HQPoly, b: HQPoly) -> HQPoly:
  hq_add(a, hq_neg(b))

def hq_mul(+a: HQPoly, +b: HQPoly) -> HQPoly:
  +aw = hq_w(a)
  +ax = hq_x(a)
  +ay = hq_y(a)
  +az = hq_z(a)
  +bw = hq_w(b)
  +bx = hq_x(b)
  +by = hq_y(b)
  +bz = hq_z(b)
  nw = poly_sub(poly_sub(poly_sub(poly_mul(aw, bw), poly_mul(ax, bx)), poly_mul(ay, by)), poly_mul(az, bz))
  nx = poly_sub(poly_add(poly_add(poly_mul(aw, bx), poly_mul(ax, bw)), poly_mul(ay, bz)), poly_mul(az, by))
  ny = poly_add(poly_add(poly_sub(poly_mul(aw, by), poly_mul(ax, bz)), poly_mul(ay, bw)), poly_mul(az, bx))
  nz = poly_add(poly_sub(poly_add(poly_mul(aw, bz), poly_mul(ax, by)), poly_mul(ay, bx)), poly_mul(az, bw))
  HQPoly{nw, nx, ny, nz}

def hq_norm_sq(+q: HQPoly) -> HQPoly:
  +w = hq_w(q)
  +x = hq_x(q)
  +y = hq_y(q)
  +z = hq_z(q)
  hq_real(poly_add(poly_add(poly_mul(w, w), poly_mul(x, x)), poly_add(poly_mul(y, y), poly_mul(z, z))))

def hq_pow(n: Nat, +q: HQPoly) -> HQPoly:
  match n:
    case 0n:
      hq_const(rat_one())
    case 1n+k:
      hq_mul(q, hq_pow(k, q))

def hq_scale(+r: Rat.Rational, q: HQPoly) -> HQPoly:
  HQPoly{w, x, y, z} = q
  HQPoly{poly_scale(r, w), poly_scale(r, x), poly_scale(r, y), poly_scale(r, z)}

def hq_div.inv(minv: Maybe<&2, Rat.Rational>, a: HQPoly) -> Result<&2, &2, String, HQPoly>:
  match minv:
    case None{}:
      Fail{"division by zero in algebraic seal"}
    case Some{inv}:
      Done{hq_scale(inv, a)}

def hq_div.den(mden: Maybe<&2, Rat.Rational>, a: HQPoly) -> Result<&2, &2, String, HQPoly>:
  match mden:
    case None{}:
      Fail{"non-constant divisor in algebraic seal"}
    case Some{d}:
      hq_div.inv(Rat.Rational.div(rat_one(), d), a)

def hq_div(a: HQPoly, +b: HQPoly) -> Result<&2, &2, String, HQPoly>:
  Bool.pick(Result<&2, &2, String, HQPoly>, hq_is_real(b),
    hq_div.den(poly_as_const(hq_w(b)), a),
    Fail{"non-real divisor in algebraic seal"})

# Ideal reduction (`v^e -> repl`) for constrained variables and `where_*` equations.
def mono_split_var.tail(
  head: VarPow, sub: Maybe<&2, Sigma<&2, &2, Nat, _ => List<&2, VarPow>>>
) -> Maybe<&2, Sigma<&2, &2, Nat, _ => List<&2, VarPow>>>:
  match sub:
    case None{}:
      None{}
    case Some{(q, rvs)}:
      Some{(q, Con{head, rvs})}

def mono_split_var(
  vs: List<&2, VarPow>, +vname: String, +r_exp: U32
) -> Maybe<&2, Sigma<&2, &2, Nat, _ => List<&2, VarPow>>>:
  match vs:
    case Nil{}:
      None{}
    case Con{VarPow{+n, +e}, +rest}:
      when(Maybe<&2, Sigma<&2, &2, Nat, _ => List<&2, VarPow>>>,
        String.eq(n, vname) && U32.is_ge(e, r_exp),
        u => (
          +q = (e / r_exp : U32)
          +rem = (e % r_exp : U32)
          rem_vs = Bool.pick(List<&2, VarPow>, U32.is_eq(rem, 0), rest, Con{VarPow{n, rem}, rest})
          Some{(U32.to_nat(q), rem_vs)}),
        u => mono_split_var.tail(VarPow{n, e}, mono_split_var(rest, vname, r_exp)))

def apply_rule_term.hit(
  hit: Maybe<&2, Sigma<&2, &2, Nat, _ => List<&2, VarPow>>>, orig_vs: List<&2, VarPow>, c: Rat.Rational, +repl: List<&2, Term>
) -> List<&2, Term>:
  match hit:
    case None{}:
      [Term{orig_vs, c}]
    case Some{(q, rem_vs)}:
      poly_mul([Term{rem_vs, c}], poly_pow(q, repl))

def apply_rule_poly(p: List<&2, Term>, rule: IdealRule) -> List<&2, Term>:
  match p rule:
    case Nil{} _:
      Nil{}
    case Con{Term{+vs, c}, rest} IdealRule{+vn, +rexp, +repl}:
      first = apply_rule_term.hit(mono_split_var(vs, vn, rexp), vs, c, repl)
      poly_add(first, apply_rule_poly(rest, IdealRule{vn, rexp, repl}))

def reduce_poly_once(rules: List<&2, IdealRule>, p: List<&2, Term>) -> List<&2, Term>:
  match rules:
    case Nil{}:
      p
    case Con{r, rest}:
      reduce_poly_once(rest, apply_rule_poly(p, r))

def reduce_poly(passes: Nat, p: List<&2, Term>, +rules: List<&2, IdealRule>) -> List<&2, Term>:
  match passes:
    case 0n:
      p
    case 1n+k:
      reduce_poly(k, reduce_poly_once(rules, p), rules)

def reduce_hq(q: HQPoly, +rules: List<&2, IdealRule>) -> HQPoly:
  HQPoly{w, x, y, z} = q
  HQPoly{reduce_poly(4n, w, rules), reduce_poly(4n, x, rules), reduce_poly(4n, y, rules), reduce_poly(4n, z, rules)}

def find_last_univar(ts: List<&2, Term>, cur: Maybe<&2, Term>) -> Maybe<&2, Term>:
  match ts:
    case Nil{}:
      cur
    case Con{Term{Con{vp, Nil{}}, c}, rest}:
      find_last_univar(rest, Some{Term{[vp], c}})
    case Con{_, rest}:
      find_last_univar(rest, cur)

def extract_rule.scale(minv: Maybe<&2, Rat.Rational>, vn: String, ve: U32, diff: List<&2, Term>) -> Maybe<&2, IdealRule>:
  match minv:
    case None{}:
      None{}
    case Some{neg_inv}:
      Some{IdealRule{vn, ve, poly_scale(neg_inv, diff)}}

def extract_rule.hit(mt: Maybe<&2, Term>, p: List<&2, Term>) -> Maybe<&2, IdealRule>:
  match mt:
    case None{}:
      None{}
    case Some{Term{Con{VarPow{+vn, +ve}, Nil{}}, +c}}:
      rest_poly = poly_sub(p, [Term{[VarPow{vn, ve}], c}])
      extract_rule.scale(Rat.Rational.div(Rat.Rational.neg(rat_one()), c), vn, ve, rest_poly)
    case _:
      None{}

def extract_rule_from_zero_poly(+p: List<&2, Term>) -> Maybe<&2, IdealRule>:
  extract_rule.hit(find_last_univar(p, None{}), p)

def vars_all_even(vs: List<&2, VarPow>) -> Bool:
  match vs:
    case Nil{}:
      True{}
    case Con{VarPow{_, e}, rest}:
      U32.is_eq((e .&. 1 : U32), 0) && vars_all_even(rest)

def poly_is_sos(p: List<&2, Term>) -> Bool:
  match p:
    case Nil{}:
      True{}
    case Con{Term{vs, c}, rest}:
      rat_is_pos(c) && vars_all_even(vs) && poly_is_sos(rest)

def env_lookup_alg(
  bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, +k: String
) -> Maybe<&2, AlgDef>:
  match bs:
    case Nil{}:
      None{}
    case Con{(+bk, +bd), rest}:
      when(Maybe<&2, AlgDef>, String.eq(bk, k), u => Some{bd}, u => env_lookup_alg(rest, k))

def parse_uint_str(+s: String) -> Maybe<&2, Big.BigInt>:
  when(Maybe<&2, Big.BigInt>, String.starts_with(s, "-"), u => None{}, u => Big.BigInt.read(s))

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
        Maybe.is_some(&2, Big.BigInt, parse_uint_str(p)) ||
        Maybe.is_some(&2, AlgDef, env_lookup_alg(bs, p))
      when(Sigma<&2, &2, List<&2, String>, _ => Ast.Expr>, is_op,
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
  ps: List<&2, String>, vs: List<&2, HQPoly>,
  acc: List<&2, Sigma<&2, &2, String, _ => AlgDef>>
) -> Result<&2, &2, String, List<&2, Sigma<&2, &2, String, _ => AlgDef>>>:
  match ps vs:
    case Nil{} Nil{}:
      Done{acc}
    case Con{p, pt} Con{v, vt}:
      bind_alg_vals(pt, vt, Con{(p, ADVal{v}), acc})
    case _ _:
      Fail{"macro arity mismatch in algebraic seal"}

def hq_make_var(+name: String, +sort: String) -> HQPoly:
  Bool.pick(HQPoly, String.eq(sort, "ℋ") || String.eq(sort, "ℍ"),
    HQPoly{poly_var(name ++ ".0"), poly_var(name ++ ".1"), poly_var(name ++ ".2"), poly_var(name ++ ".3")},
    Bool.pick(HQPoly, String.eq(sort, "PureHQ"),
      HQPoly{Nil{}, poly_var(name ++ ".1"), poly_var(name ++ ".2"), poly_var(name ++ ".3")},
      Bool.pick(HQPoly, String.eq(sort, "ℂ"),
        HQPoly{poly_var(name ++ ".0"), poly_var(name ++ ".1"), Nil{}, Nil{}},
        Bool.pick(HQPoly, String.eq(sort, "ℝ"),
          HQPoly{poly_var(name ++ ".0"), Nil{}, Nil{}, Nil{}},
          HQPoly{poly_var_sq(name ++ ".0"), Nil{}, Nil{}, Nil{}}))))

def is_hq_sort_name(+s: String) -> Bool:
  String.eq(s, "ℋ") || String.eq(s, "ℍ") || String.eq(s, "PureHQ") ||
  String.eq(s, "ℂ") || String.eq(s, "ℝ") || String.eq(s, "ℝ≥0")

def hq_atom_lit(+s: String, mn: Maybe<&2, Big.BigInt>) -> Maybe<&2, HQPoly>:
  match mn:
    case Some{n}:
      Some{hq_const(Rat.Rational.from_bigint(n))}
    case None{}:
      Bool.pick(Maybe<&2, HQPoly>, String.eq(s, "i"), Some{HQPoly{Nil{}, poly_const(rat_one()), Nil{}, Nil{}}},
      Bool.pick(Maybe<&2, HQPoly>, String.eq(s, "j"), Some{HQPoly{Nil{}, Nil{}, poly_const(rat_one()), Nil{}}},
      Bool.pick(Maybe<&2, HQPoly>, String.eq(s, "k"), Some{HQPoly{Nil{}, Nil{}, Nil{}, poly_const(rat_one())}},
      Bool.pick(Maybe<&2, HQPoly>, String.eq(s, "ω"),
        Some{HQPoly{poly_const(rat_half()), poly_const(rat_half()), poly_const(rat_half()), poly_const(rat_half())}},
        None{}))))

type HQFocus is Data:
  HFExpr{e: Ast.Expr, bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>}
  HFVal{q: HQPoly}
  HFErr{msg: String}

type HQKont is Data:
  HKOp1{op: String}
  HKBin1{op: String, eb: Ast.Expr, bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>}
  HKBin2{op: String, qa: HQPoly, eb: Ast.Expr}
  HKQuad{shift_half: Bool, rem: List<&2, Ast.Expr>, bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, acc_rev: List<&2, HQPoly>}
  HKDelta{rem: List<&2, Ast.Expr>, bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, acc_rev: List<&2, HQPoly>}
  HKCall{ps: List<&2, String>, body: Ast.Expr, rem: List<&2, Ast.Expr>, arg_bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, call_bs: List<&2, Sigma<&2, &2, String, _ => AlgDef>>, acc_rev: List<&2, HQPoly>}

type HQState is Data:
  HQState{focus: HQFocus, ks: List<&2, HQKont>}

def hq_res_to_focus(r: Result<&2, &2, String, HQPoly>) -> HQFocus:
  match r:
    case Done{q}:
      HFVal{q}
    case Fail{e}:
      HFErr{e}

def hq_eval.pow_num(qa: HQPoly, mn: Maybe<&2, Big.BigInt>) -> Result<&2, &2, String, HQPoly>:
  match mn:
    case None{}:
      Fail{"invalid exponent in algebraic seal"}
    case Some{n}:
      Done{hq_pow(big_to_nat_small(n), qa)}

def hq_eval.pow(qa: HQPoly, exp_e: Ast.Expr) -> Result<&2, &2, String, HQPoly>:
  match exp_e:
    case Ast.Atom{s}:
      hq_eval.pow_num(qa, parse_uint_str(s))
    case _:
      Fail{"non-literal exponent in algebraic seal"}

def hq_apply_op1(+op: String, +q: HQPoly) -> HQFocus:
  when(HQFocus, String.eq(op, "−"), u => HFVal{hq_neg(q)},
  u => when(HQFocus, String.eq(op, "∗"), u => HFVal{hq_conj(q)},
  u => when(HQFocus, String.eq(op, "‖"), u => HFVal{hq_norm_sq(q)},
  u => when(HQFocus, String.eq(op, "ℜ"), u => HFVal{hq_real(hq_w(q))},
  u => when(HQFocus, String.eq(op, "ℑ₁"), u => HFVal{hq_real(hq_x(q))},
  u => when(HQFocus, String.eq(op, "ℑ₂"), u => HFVal{hq_real(hq_y(q))},
  u => when(HQFocus, String.eq(op, "ℑ₃"), u => HFVal{hq_real(hq_z(q))},
  u => HFErr{"unknown unary HQ op " ++ op})))))))

def hq_apply_op2(+op: String, +qa: HQPoly, +qb: HQPoly, +eb: Ast.Expr) -> HQFocus:
  when(HQFocus, String.eq(op, "+"), u => HFVal{hq_add(qa, qb)},
  u => when(HQFocus, String.eq(op, "-"), u => HFVal{hq_sub(qa, qb)},
  u => when(HQFocus, String.eq(op, "*"), u => HFVal{hq_mul(qa, qb)},
  u => when(HQFocus, String.eq(op, "/"), u => hq_res_to_focus(hq_div(qa, qb)),
  u => when(HQFocus, String.eq(op, "^"), u => hq_res_to_focus(hq_eval.pow(qa, eb)),
  u => HFErr{"unknown binary HQ op " ++ op})))))

def hq_finish_quad(+shift_half: Bool, qs: List<&2, HQPoly>) -> HQFocus:
  match qs:
    case Con{qw, Con{qx, Con{qy, Con{qz, Nil{}}}}}:
      +base = {HQPoly{hq_w(qw), hq_w(qx), hq_w(qy), hq_w(qz)} : HQPoly}
      omega = {HQPoly{poly_const(rat_half()), poly_const(rat_half()), poly_const(rat_half()), poly_const(rat_half())} : HQPoly}
      HFVal{Bool.pick(HQPoly, shift_half, hq_add(base, omega), base)}
    case _:
      HFErr{"malformed 4D tuple in algebraic seal"}

def hq_finish_delta(qs_list: List<&2, HQPoly>) -> HQFocus:
  match qs_list:
    case Con{+qs, Con{+qk, Con{qv, Nil{}}}}:
      +kc = hq_conj(qk)
      erased = hq_sub(qs, hq_mul(hq_mul(qs, qk), kc))
      HFVal{hq_add(erased, hq_mul(qv, kc))}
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
  mlit: Maybe<&2, HQPoly>, mad: Maybe<&2, AlgDef>, +s: String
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
      (hq_eval.atom_hit(hq_atom_lit(s, parse_uint_str(s)), env_lookup_alg(bs, s), s), ks)
    case Ast.Par{Ast.Atom{+flag}, Ast.Par{+ew, Ast.Par{+ex, Ast.Par{+ey, +ez}}}}:
      when(Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>,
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
      when(Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>, is_op1,
        u => (HFExpr{arg, bs}, Con{HKOp1{hd}, ks}),
        u => when(Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>, is_op2,
          x => hq_step_bin_arg(hd, arg, bs, ks),
          x => when(Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>, String.eq(hd, "ℋ"),
            y => hq_step_hurwitz_ctor(arg, bs, ks),
            y => when(Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>, String.eq(hd, "Δ"),
              z => hq_step_delta_arg(arg, bs, ks),
              z => hq_step_head_macro(env_lookup_alg(bs, hd), hd, arg, bs, ks)))))
    case Ast.Seq{fn_e, arg}:
      hq_step_inline_lam(peel_macro_params(fn_e, bs, Nil{}), arg, bs, ks)
    case _:
      (HFErr{"unsupported AST form in algebraic seal"}, ks)

def hq_step_kont(
  q: HQPoly, k: HQKont, ks: List<&2, HQKont>
) -> Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>:
  match k:
    case HKOp1{op}:
      (hq_apply_op1(op, q), ks)
    case HKBin1{op, +eb, bs}:
      (HFExpr{eb, bs}, Con{HKBin2{op, q, eb}, ks})
    case HKBin2{op, qa, eb}:
      (hq_apply_op2(op, qa, q, eb), ks)
    case HKQuad{shift_half, Nil{}, _, acc_rev}:
      (hq_finish_quad(shift_half, List.reverse(&2, HQPoly, Con{q, acc_rev})), ks)
    case HKQuad{shift_half, Con{ne, rem}, +bs, acc_rev}:
      (HFExpr{ne, bs}, Con{HKQuad{shift_half, rem, bs, Con{q, acc_rev}}, ks})
    case HKDelta{Nil{}, _, acc_rev}:
      (hq_finish_delta(List.reverse(&2, HQPoly, Con{q, acc_rev})), ks)
    case HKDelta{Con{ne, rem}, +bs, acc_rev}:
      (HFExpr{ne, bs}, Con{HKDelta{rem, bs, Con{q, acc_rev}}, ks})
    case HKCall{ps, body, Nil{}, _, call_bs, acc_rev}:
      (hq_finish_call.bound(body, bind_alg_vals(ps, List.reverse(&2, HQPoly, Con{q, acc_rev}), call_bs)), ks)
    case HKCall{ps, body, Con{ne, rem}, +arg_bs, call_bs, acc_rev}:
      (HFExpr{ne, arg_bs}, Con{HKCall{ps, body, rem, arg_bs, call_bs, Con{q, acc_rev}}, ks})

def hq_wrap_st(p: Sigma<&2, &2, HQFocus, _ => List<&2, HQKont>>) -> HQState:
  (f, ks) = p
  HQState{f, ks}

def hq_cek(
  fuel: Nat, st: HQState
) -> Result<&2, &2, String, HQPoly>:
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
) -> Result<&2, &2, String, HQPoly>:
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

def str_list_has(xs: List<&2, String>, +k: String) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+h, t}:
      when(Bool, String.eq(h, k), u => True{}, u => str_list_has(t, k))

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
      when(Maybe<&2, Ast.Expr>, String.eq(dname, nm), u => Some{dbody}, u => find_decl_body(rest, nm))

def opt_decl_is_hq_var(mb: Maybe<&2, Ast.Expr>) -> Bool:
  match mb:
    case None{}:
      False{}
    case Some{b}:
      decl_is_hq_var(b)

def any_item_is_hq_var(items: List<&2, String>, +ds: List<&2, Ast.Decl>) -> Bool:
  match items:
    case Nil{}:
      False{}
    case Con{nm, rest}:
      when(Bool, opt_decl_is_hq_var(find_decl_body(ds, nm)), u => True{}, u => any_item_is_hq_var(rest, ds))

def collect_alg_seal_items(ds: List<&2, Ast.Decl>, +all_ds: List<&2, Ast.Decl>) -> List<&2, String>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Ast.Decl{_, _, Ast.Seal{inner}}, rest}:
      +items = seal_item_names(inner)
      +more = collect_alg_seal_items(rest, all_ds)
      when(List<&2, String>, any_item_is_hq_var(items, all_ds),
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
  ra: Result<&2, &2, String, HQPoly>, rb: Result<&2, &2, String, HQPoly>,
  +env: AlgEnv
) -> Result<&2, &2, String, AlgEnv>:
  match ra rb:
    case Fail{e} _:
      Fail{rel ++ ":" ++ U32.show(ln) ++ " (`" ++ nm ++ "`): " ++ e}
    case _ Fail{e}:
      Fail{rel ++ ":" ++ U32.show(ln) ++ " (`" ++ nm ++ "`): " ++ e}
    case Done{qa} Done{qb}:
      AlgEnv{+bs, +rules} = env
      +raw_diff = hq_sub(qa, qb)
      Bool.pick(Result<&2, &2, String, AlgEnv>, is_where,
        Done{AlgEnv{bs, add_rule_opt(extract_rule_from_zero_poly(hq_w(raw_diff)), rules)}},
        (
          +red = reduce_hq(raw_diff, rules)
          +iz = hq_is_zero(red)
          Bool.pick(Result<&2, &2, String, AlgEnv>, negated,
            Bool.pick(Result<&2, &2, String, AlgEnv>, Bool.not(iz),
              Done{AlgEnv{bs, rules}},
              Fail{rel ++ ":" ++ U32.show(ln) ++ ": algebraic refutation `" ++ nm ++ "` failed (sides are identically equal!)"}),
            Bool.pick(Result<&2, &2, String, AlgEnv>, iz,
              Done{AlgEnv{bs, rules}},
              Fail{rel ++ ":" ++ U32.show(ln) ++ ": algebraic identity `" ++ nm ++ "` failed (non-zero 4D HQ polynomial residual!)"}))))

def check_ge_claim.eval(
  +rel: String, +ln: U32, +nm: String,
  ra: Result<&2, &2, String, HQPoly>, rb: Result<&2, &2, String, HQPoly>,
  +env: AlgEnv
) -> Result<&2, &2, String, AlgEnv>:
  match ra rb:
    case Fail{e} _:
      Fail{rel ++ ":" ++ U32.show(ln) ++ " (`" ++ nm ++ "`): " ++ e}
    case _ Fail{e}:
      Fail{rel ++ ":" ++ U32.show(ln) ++ " (`" ++ nm ++ "`): " ++ e}
    case Done{qa} Done{qb}:
      AlgEnv{bs, +rules} = env
      +raw_diff = hq_sub(qa, qb)
      +red_diff = reduce_hq(raw_diff, rules)
      ok = hq_is_real(red_diff) && (poly_is_sos(hq_w(raw_diff)) || poly_is_sos(hq_w(red_diff)))
      Bool.pick(Result<&2, &2, String, AlgEnv>, ok,
        Done{AlgEnv{bs, rules}},
        Fail{rel ++ ":" ++ U32.show(ln) ++ ": SOS positivity check `" ++ nm ++ "` failed (not a non-negative sum of squares!)"})

def step_alg_let.eval(
  +rel: String, +ln: U32, +nm: String,
  rq: Result<&2, &2, String, HQPoly>, env: AlgEnv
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
      when(Result<&2, &2, String, AlgEnv>, String.eq(eq_op, "="),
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
      when(Result<&2, &2, String, AlgEnv>, str_list_has(known_seals, sname),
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
      when(Result<&2, &2, String, AlgEnv>, is_hq_sort_name(s),
        u => Done{AlgEnv{Con{(nm, ADVal{hq_make_var(nm, s)}), bs}, rules}},
        u => step_alg_let.eval(rel, ln, nm, hq_eval(Ast.Atom{s}, bs), AlgEnv{bs, rules}))
    case Ast.Par{Ast.Atom{+s}, +constraint}:
      AlgEnv{+bs, +rules} = env
      when(Result<&2, &2, String, AlgEnv>, is_hq_sort_name(s),
        u => step_constrained_var(rel, ln, nm, constraint, AlgEnv{Con{(nm, ADVal{hq_make_var(nm, s)}), bs}, rules}),
        u => step_alg_let.eval(rel, ln, nm, hq_eval(Ast.Par{Ast.Atom{s}, constraint}, bs), AlgEnv{bs, rules}))
    case Ast.Bot{Ast.Seq{Ast.Atom{+op}, Ast.Par{+lhs, +rhs}}}:
      AlgEnv{+bs, +rules} = env
      when(Result<&2, &2, String, AlgEnv>, String.eq(op, "="),
        u => check_eq_claim.eval(rel, ln, nm, False{}, True{}, hq_eval(lhs, bs), hq_eval(rhs, bs), AlgEnv{bs, rules}),
        u => Fail{rel ++ ":" ++ U32.show(ln) ++ ": unsupported negated algebraic claim `" ++ nm ++ "`"})
    case Ast.Seq{Ast.Atom{+op}, +arg}:
      when(Result<&2, &2, String, AlgEnv>, String.eq(op, "="),
        u => step_alg_eq(rel, ln, nm, arg, env),
        u => when(Result<&2, &2, String, AlgEnv>, String.eq(op, "≥"),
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
      next_cur = when(Result<&2, &2, String, AlgEnv>, str_list_has(alg_items, nm),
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
  when(Result<&2, &2, String, List<&2, String>>, List.is_empty(&2, String, alg_items),
    u => Done{Nil{}},
    u => verify_module_alg_seals.fin(
      verify_alg_decls(ds, Done{AlgEnv{Nil{}, Nil{}}}, rel, alg_items, imported_seals),
      alg_items))
