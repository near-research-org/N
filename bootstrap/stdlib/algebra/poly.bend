# Sparse ordered rational multivariate polynomials over symbolic variable powers.
import Base
import ../math/bigint.bend as Big
import ../math/rational.bend as Rat
import ../core/control.bend as Ctrl

type VarPow is Data:
  VarPow{name: String, exp: U32}

type Term is Data:
  Term{vars: List<&2, VarPow>, coeff: Rat.Rational}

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
