# Sparse ordered rational multivariate polynomials, monomial ideal normal-form reduction, and SOS positivity.
import Base
import ../math/bigint.bend as Big
import ../math/rational.bend as Rat
import ../core/control.bend as Ctrl
import ../core/option.bend as Opt
import ../collections/list.bend as Lst

type VarPow is Data:
  VarPow{name: String, exp: U32}

type Term is Data:
  Term{vars: List<&2, VarPow>, coeff: Rat.Rational}

type IdealRule is Data:
  IdealRule{vname: String, exp: U32, repl: List<&2, Term>}

def rat_zero() -> Rat.Rational:
  Rat.Rational.zero()

def rat_one() -> Rat.Rational:
  Rat.Rational.one()

def rat_u32(n: U32) -> Rat.Rational:
  Rat.Rational.from_u32(n)

def rat_half() -> Rat.Rational:
  Rat.Rational.half()

def rat_is_pos(r: Rat.Rational) -> Bool:
  Rat.Rational.is_pos(r)

def poly_const(+r: Rat.Rational) -> List<&2, Term>:
  Bool.pick(List<&2, Term>, Rat.Rational.is_zero(r), Nil{}, [Term{Nil{}, r}])

def poly_read_const(s: String) -> Maybe<&2, List<&2, Term>>:
  Opt.opt_map(Rat.Rational, List<&2, Term>, Rat.Rational.read(s), r => poly_const(r))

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
      Ctrl.when(Cmp, Cmp.is_eq(c), u => mono_cmp(at, bt), u => c)

def mono_mul(va: List<&2, VarPow>, vb: List<&2, VarPow>) -> List<&2, VarPow>:
  match va vb:
    case Nil{} ys:
      ys
    case xs Nil{}:
      xs
    case Con{VarPow{+na, +ea}, +at} Con{VarPow{+nb, +eb}, +bt}:
      Ctrl.when(List<&2, VarPow>, String.eq(na, nb),
        u => Con{VarPow{na, (ea + eb : U32)}, mono_mul(at, bt)},
        u => Ctrl.when(List<&2, VarPow>, String.is_le(na, nb),
          x => Con{VarPow{na, ea}, mono_mul(at, Con{VarPow{nb, eb}, bt})},
          x => Con{VarPow{nb, eb}, mono_mul(Con{VarPow{na, ea}, at}, bt)}))

def term_neg(t: Term) -> Term:
  Term{vs, c} = t
  Term{vs, Rat.Rational.neg(c)}

def poly_neg(p: List<&2, Term>) -> List<&2, Term>:
  Lst.list_map(~Term, ~Term, ~term_neg, p)

def poly_scale(+s: Rat.Rational, p: List<&2, Term>) -> List<&2, Term>:
  match p:
    case Nil{}:
      Nil{}
    case Con{Term{vs, c}, +rest}:
      +nc = Rat.Rational.mul(s, c)
      Ctrl.when(List<&2, Term>, Rat.Rational.is_zero(nc),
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
      Ctrl.when(List<&2, Term>, Cmp.is_eq(c),
        u => (
          +sc = Rat.Rational.add(ca, cb)
          Ctrl.when(List<&2, Term>, Rat.Rational.is_zero(sc),
            x => poly_add(at, bt),
            x => Con{Term{va, sc}, poly_add(at, bt)})),
        u => Ctrl.when(List<&2, Term>, Cmp.is_lt(c),
          x => Con{Term{va, ca}, poly_add(at, Con{Term{vb, cb}, bt})},
          x => Con{Term{vb, cb}, poly_add(Con{Term{va, ca}, at}, bt)}))

def poly_sub(a: List<&2, Term>, b: List<&2, Term>) -> List<&2, Term>:
  poly_add(a, poly_neg(b))

def poly_eq(a: List<&2, Term>, b: List<&2, Term>) -> Bool:
  poly_is_zero(poly_sub(a, b))

def poly_mul_term(+va: List<&2, VarPow>, +ca: Rat.Rational, p: List<&2, Term>) -> List<&2, Term>:
  match p:
    case Nil{}:
      Nil{}
    case Con{Term{vb, cb}, +rest}:
      +nc = Rat.Rational.mul(ca, cb)
      Ctrl.when(List<&2, Term>, Rat.Rational.is_zero(nc),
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

# ---- Sum-of-Squares (Even-Monomial Non-Negativity) ----
def vp_is_even(vp: VarPow) -> Bool:
  VarPow{_, e} = vp
  U32.is_eq((e .&. 1 : U32), 0)

def vars_all_even(vs: List<&2, VarPow>) -> Bool:
  Lst.list_all(~VarPow, ~vp_is_even, vs)

def term_is_sos(t: Term) -> Bool:
  Term{vs, c} = t
  rat_is_pos(c) && vars_all_even(vs)

def poly_is_sos(p: List<&2, Term>) -> Bool:
  Lst.list_all(~Term, ~term_is_sos, p)

# ---- Univariate Monomial Ideal Normal-Form Reduction (`v^e -> repl`) ----
def mono_split_var.cons(
  head: VarPow, qr: Sigma<&2, &2, Nat, _ => List<&2, VarPow>>
) -> Sigma<&2, &2, Nat, _ => List<&2, VarPow>>:
  (q, rvs) = qr
  (q, Con{head, rvs})

def mono_split_var(
  vs: List<&2, VarPow>, +vname: String, +r_exp: U32
) -> Maybe<&2, Sigma<&2, &2, Nat, _ => List<&2, VarPow>>>:
  match vs:
    case Nil{}:
      None{}
    case Con{VarPow{+n, +e}, +rest}:
      Ctrl.when(Maybe<&2, Sigma<&2, &2, Nat, _ => List<&2, VarPow>>>,
        String.eq(n, vname) && U32.is_ge(e, r_exp),
        u => (
          +q = (e / r_exp : U32)
          +rem = (e % r_exp : U32)
          rem_vs = Bool.pick(List<&2, VarPow>, U32.is_eq(rem, 0), rest, Con{VarPow{n, rem}, rest})
          Some{(U32.to_nat(q), rem_vs)}),
        u => Opt.opt_map(
          Sigma<&2, &2, Nat, _ => List<&2, VarPow>>,
          Sigma<&2, &2, Nat, _ => List<&2, VarPow>>,
          mono_split_var(rest, vname, r_exp),
          qr => mono_split_var.cons(VarPow{n, e}, qr)))

def apply_rule_term.hit(
  hit: Maybe<&2, Sigma<&2, &2, Nat, _ => List<&2, VarPow>>>,
  orig_vs: List<&2, VarPow>, c: Rat.Rational, +repl: List<&2, Term>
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

def find_last_univar(ts: List<&2, Term>, cur: Maybe<&2, Term>) -> Maybe<&2, Term>:
  match ts:
    case Nil{}:
      cur
    case Con{Term{Con{vp, Nil{}}, c}, rest}:
      find_last_univar(rest, Some{Term{[vp], c}})
    case Con{_, rest}:
      find_last_univar(rest, cur)

def extract_rule.hit(mt: Maybe<&2, Term>, p: List<&2, Term>) -> Maybe<&2, IdealRule>:
  match mt:
    case Some{Term{Con{VarPow{+vn, +ve}, Nil{}}, +c}}:
      rest_poly = poly_sub(p, [Term{[VarPow{vn, ve}], c}])
      Opt.opt_map(
        Rat.Rational,
        IdealRule,
        Rat.Rational.div(Rat.Rational.neg(rat_one()), c),
        neg_inv => IdealRule{vn, ve, poly_scale(neg_inv, rest_poly)})
    case _:
      None{}

def extract_rule_from_zero_poly(+p: List<&2, Term>) -> Maybe<&2, IdealRule>:
  extract_rule.hit(find_last_univar(p, None{}), p)
