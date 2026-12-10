# Exact 4D quaternion (HQ) polynomials over multivariate rational polynomial components.
import Base
import ../math/rational.bend as Rat
import ./poly.bend as Poly

type HQPoly is Data:
  HQPoly{w: List<&2, Poly.Term>, x: List<&2, Poly.Term>, y: List<&2, Poly.Term>, z: List<&2, Poly.Term>}

def hq_zero() -> HQPoly:
  HQPoly{Nil{}, Nil{}, Nil{}, Nil{}}

def hq_real(p: List<&2, Poly.Term>) -> HQPoly:
  HQPoly{p, Nil{}, Nil{}, Nil{}}

def hq_const(r: Rat.Rational) -> HQPoly:
  hq_real(Poly.poly_const(r))

def hq_is_zero(q: HQPoly) -> Bool:
  HQPoly{w, x, y, z} = q
  Poly.poly_is_zero(w) && Poly.poly_is_zero(x) && Poly.poly_is_zero(y) && Poly.poly_is_zero(z)

def hq_is_real(q: HQPoly) -> Bool:
  HQPoly{_, x, y, z} = q
  Poly.poly_is_zero(x) && Poly.poly_is_zero(y) && Poly.poly_is_zero(z)

def hq_w(q: HQPoly) -> List<&2, Poly.Term>:
  HQPoly{w, _, _, _} = q
  w

def hq_x(q: HQPoly) -> List<&2, Poly.Term>:
  HQPoly{_, x, _, _} = q
  x

def hq_y(q: HQPoly) -> List<&2, Poly.Term>:
  HQPoly{_, _, y, _} = q
  y

def hq_z(q: HQPoly) -> List<&2, Poly.Term>:
  HQPoly{_, _, _, z} = q
  z

def hq_neg(q: HQPoly) -> HQPoly:
  HQPoly{w, x, y, z} = q
  HQPoly{Poly.poly_neg(w), Poly.poly_neg(x), Poly.poly_neg(y), Poly.poly_neg(z)}

def hq_conj(q: HQPoly) -> HQPoly:
  HQPoly{w, x, y, z} = q
  HQPoly{w, Poly.poly_neg(x), Poly.poly_neg(y), Poly.poly_neg(z)}

def hq_add(a: HQPoly, b: HQPoly) -> HQPoly:
  HQPoly{aw, ax, ay, az} = a
  HQPoly{bw, bx, by, bz} = b
  HQPoly{Poly.poly_add(aw, bw), Poly.poly_add(ax, bx), Poly.poly_add(ay, by), Poly.poly_add(az, bz)}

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
  nw = Poly.poly_sub(Poly.poly_sub(Poly.poly_sub(Poly.poly_mul(aw, bw), Poly.poly_mul(ax, bx)), Poly.poly_mul(ay, by)), Poly.poly_mul(az, bz))
  nx = Poly.poly_sub(Poly.poly_add(Poly.poly_add(Poly.poly_mul(aw, bx), Poly.poly_mul(ax, bw)), Poly.poly_mul(ay, bz)), Poly.poly_mul(az, by))
  ny = Poly.poly_add(Poly.poly_add(Poly.poly_sub(Poly.poly_mul(aw, by), Poly.poly_mul(ax, bz)), Poly.poly_mul(ay, bw)), Poly.poly_mul(az, bx))
  nz = Poly.poly_add(Poly.poly_sub(Poly.poly_add(Poly.poly_mul(aw, bz), Poly.poly_mul(ax, by)), Poly.poly_mul(ay, bx)), Poly.poly_mul(az, bw))
  HQPoly{nw, nx, ny, nz}

def hq_norm_sq(+q: HQPoly) -> HQPoly:
  +w = hq_w(q)
  +x = hq_x(q)
  +y = hq_y(q)
  +z = hq_z(q)
  hq_real(Poly.poly_add(Poly.poly_add(Poly.poly_mul(w, w), Poly.poly_mul(x, x)), Poly.poly_add(Poly.poly_mul(y, y), Poly.poly_mul(z, z))))

def hq_pow(n: Nat, +q: HQPoly) -> HQPoly:
  match n:
    case 0n:
      hq_const(Poly.rat_one())
    case 1n+k:
      hq_mul(q, hq_pow(k, q))

def hq_scale(+r: Rat.Rational, q: HQPoly) -> HQPoly:
  HQPoly{w, x, y, z} = q
  HQPoly{Poly.poly_scale(r, w), Poly.poly_scale(r, x), Poly.poly_scale(r, y), Poly.poly_scale(r, z)}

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
      hq_div.inv(Rat.Rational.div(Poly.rat_one(), d), a)

def hq_div(a: HQPoly, +b: HQPoly) -> Result<&2, &2, String, HQPoly>:
  Bool.pick(Result<&2, &2, String, HQPoly>, hq_is_real(b),
    hq_div.den(Poly.poly_as_const(hq_w(b)), a),
    Fail{"non-real divisor in algebraic seal"})
