import Base

# Little-endian binary magnitudes. End is zero. bit() drops a high zero.
# Each admitted magnitude occupies at most 256 bits (eight 32-bit limbs).
type Mag is Data:
  End{}
  Bit{low: Bool, high: Mag}

type Cut is Data:
  Overflow{}
  InvalidDenominator{}
  InexactQuotient{}
  Noncanonical{}
  Nonunit{}
  BadRate{}
  BadIndex{}
  Occupied{}
  Missing{}
  Denied{}
  Stale{}
  BadPayload{}
  BadTree{}

# Rejected scalar expressions carry their first failure to the transaction.
type Rat is Data:
  Frac{sign: Bool, num: Mag, den: Mag}
  Invalid{reason: Cut}

def bit(lo: Bool, hi: Mag) -> Mag:
  match lo hi:
    case False{} End{}: End{}
    case l h: Bit{l,h}

def one_mag() -> Mag:
  Bit{True{},End{}}

def mag_word(fuel: Nat, +w: U32) -> Mag:
  match fuel:
    case 0n: End{}
    case 1n+n:
      bit(U32.is_ne((w .&. 1 : U32),0),mag_word(n,U32.shr(w)))

def mag_valid(fuel: Nat, x: Mag) -> Bool:
  match fuel x:
    case _ End{}: True{}
    case 0n _: False{}
    case 1n+n Bit{False{}, End{}}: False{}
    case 1n+n Bit{_, t}: mag_valid(n,t)

def low_cmp(high: Cmp, x: Bool, y: Bool) -> Cmp:
  match high:
    case EQ{}: Bool.cmp(x,y)
    case other: other

def mag_cmp(x: Mag, y: Mag) -> Cmp:
  match x y:
    case End{} End{}: EQ{}
    case End{} _: LT{}
    case _ End{}: GT{}
    case Bit{a,at} Bit{b,bt}: low_cmp(mag_cmp(at,bt),a,b)

def mag_inc(x: Mag) -> Mag:
  match x:
    case End{}: one_mag()
    case Bit{False{},t}: Bit{True{},t}
    case Bit{True{},t}: Bit{False{},mag_inc(t)}

def carry_inc(c: Bool, x: Mag) -> Mag:
  match c:
    case False{}: x
    case True{}: mag_inc(x)

def adc(x: Mag, y: Mag, +c: Bool) -> Mag:
  match x y:
    case End{} b: carry_inc(c,b)
    case a End{}: carry_inc(c,a)
    case Bit{+a,at} Bit{+b,bt}:
      lo = Bool.xor(Bool.xor(a,b),c)
      next = ((a && b) || (c && (a || b)))
      bit(lo,adc(at,bt,next))

# Borrow chain is only entered with x >= y + incoming borrow.
def mag_dec(x: Mag) -> Mag:
  match x:
    case End{}: End{}
    case Bit{True{},t}: bit(False{},t)
    case Bit{False{},t}: bit(True{},mag_dec(t))

def borrow_dec(c: Bool, x: Mag) -> Mag:
  match c:
    case False{}: x
    case True{}: mag_dec(x)

def sbb(x: Mag, y: Mag, +c: Bool) -> Mag:
  match x y:
    case a End{}: borrow_dec(c,a)
    case End{} _: End{}
    case Bit{+a,at} Bit{+b,bt}:
      low = Bool.xor(Bool.xor(a,b),c)
      next = ((Bool.not(a) && (b || c)) || (b && c))
      bit(low,sbb(at,bt,next))

def mul_bit(lo: Bool, y: Mag, high: Mag) -> Mag:
  match lo:
    case True{}: adc(y,bit(False{},high),False{})
    case False{}: bit(False{},high)

def mag_mul(x: Mag, +y: Mag) -> Mag:
  match x:
    case End{}: End{}
    case Bit{l,t}: mul_bit(l,y,mag_mul(t,y))

def div_digit(c: Cmp, q: Mag, r: Mag, d: Mag) -> Mag & Mag:
  match c:
    case LT{}: (bit(False{},q),r)
    case _: (bit(True{},q),sbb(r,d,False{}))

# Long division visits high bits first. Each quotient digit needs one compare.
def div_append(qr: Mag & Mag, l: Bool, +d: Mag) -> Mag & Mag:
  (q,r) = qr
  +r2 = bit(l,r)
  div_digit(mag_cmp(r2,d),q,r2,d)

def mag_divmod(x: Mag, +d: Mag) -> Mag & Mag:
  match x:
    case End{}: (End{},End{})
    case Bit{l,t}:
      div_append(mag_divmod(t,d),l,d)

def quotient(x: Mag, d: Mag) -> Mag:
  Pair.fst(Mag,Mag,mag_divmod(x,d))

def gcd(fuel: Nat, a: Mag, +b: Mag) -> Maybe<&2,Mag>:
  match fuel b:
    case _ End{}: Some{a}
    case 0n _: None{}
    case 1n+n Bit{l,t}:
      +d = {Bit{l,t} : Mag}
      gcd(n,d,Pair.snd(Mag,Mag,mag_divmod(a,d)))

def rat_zero() -> Rat:
  Frac{False{},End{},one_mag()}

def rat_one() -> Rat:
  Frac{False{},one_mag(),one_mag()}

def admit_size(ok: Bool, s: Bool, n: Mag, d: Mag) -> Rat:
  match ok:
    case False{}: Invalid{Overflow{}}
    case True{}: Frac{s,n,d}

# Exact division has a live certificate at the normalization boundary. The
# quotients proposed by long division must reconstruct both original limbs.
# This checks one scalar primitive independently of any Hamilton identity.
def bit_agreement(-b: Bool,-x: Mag,-y: Mag,tail: Maybe<&2,{x == y : Mag}>) ->
  Maybe<&2,{Bit{b,x} == Bit{b,y} : Mag}>:
  match tail:
    case None{}: None{}
    case Some{h}: Some{Equal.cong(Mag,Mag,m => {Bit{b,m} : Mag},x,y,h)}

def same_mag(a: Mag,b: Mag) -> Maybe<&2,{a == b : Mag}>:
  match a b:
    case End{} End{}: Some{{==}}
    case Bit{False{},x} Bit{False{},y}: bit_agreement(False{},x,y,same_mag(x,y))
    case Bit{True{},x} Bit{True{},y}: bit_agreement(True{},x,y,same_mag(x,y))
    case _ _: None{}

def width(m: Mag) -> Nat:
  match m:
    case End{}: 0n
    case Bit{_,t}: 1n+width(t)

# The reduced storage boundary independently certifies coprimality.
# Every Euclidean step reconstructs its dividend before using the remainder.
def euclid_continue(-a: Mag,-rebuilt: Mag,eq: Maybe<&2,{rebuilt == a : Mag}>,r: Mag,next: Mag -> Bool) -> Bool:
  match eq:
    case None{}: False{}
    case Some{_}: next(r)

def euclid_descent(pair: Mag & Mag,+a: Mag,b: Mag,next: Mag -> Bool) -> Bool:
  (q,+r) = pair
  +rebuilt = adc(mag_mul(q,b),r,False{})
  euclid_continue(a,rebuilt,same_mag(rebuilt,a),r,next)

def is_one_mag(m: Mag) -> Bool:
  match m:
    case Bit{True{},End{}}: True{}
    case _: False{}

def coprime(fuel: Nat,+a: Mag,b: Mag) -> Bool:
  match fuel b:
    case _ End{}: is_one_mag(a)
    case _ Bit{True{},End{}}: True{}
    case 0n _: False{}
    case 1n+n Bit{l,t}:
      +d = {Bit{l,t} : Mag}
      euclid_descent(mag_divmod(a,d),a,d,r => coprime(n,d,r))

def signed_den_ok(s: Bool,n: Mag,d: Mag) -> Bool:
  match s n d:
    case _ _ End{}: False{}
    case True{} End{} _: False{}
    case _ _ _: True{}

def storage_form(+s: Bool,+n: Mag,+d: Mag) -> Bool:
  signed_den_ok(s,n,d) && coprime(2n+Nat.double(width(d)),n,d)

def normalized_size(ok: Bool,s: Bool,n: Mag,d: Mag) -> Rat:
  match ok:
    case True{}: Frac{s,n,d}
    case False{}: Invalid{Noncanonical{}}

def storage_size(fits: Bool,+s: Bool,+n: Mag,+d: Mag) -> Rat:
  match fits:
    case False{}: Invalid{Overflow{}}
    case True{}: normalized_size(storage_form(s,n,d),s,n,d)

def sized(s: Bool,+n: Mag,+d: Mag) -> Rat:
  storage_size(mag_valid(256n,n) && mag_valid(256n,d),s,n,d)

def exact_factors(-n: Mag,-d: Mag,-g: Mag,s: Bool,qn: Mag,qd: Mag,
                  numerator: Maybe<&2,{mag_mul(qn,g) == n : Mag}>,
                  denominator: Maybe<&2,{mag_mul(qd,g) == d : Mag}>) -> Rat:
  match numerator denominator:
    case Some{_} Some{_}: Frac{s,qn,qd}
    case _ _: Invalid{InexactQuotient{}}

def divide_common(g: Maybe<&2,Mag>,s: Bool,+n: Mag,+d: Mag) -> Rat:
  match g:
    case None{}: Invalid{Overflow{}}
    case Some{Bit{True{},End{}}}: Frac{s,n,d}
    case Some{+factor}:
      +qn = quotient(n,factor)
      +qd = quotient(d,factor)
      exact_factors(n,d,factor,s,qn,qd,same_mag(mag_mul(qn,factor),n),same_mag(mag_mul(qd,factor),d))

# Internal scratch grows with the fixed expression, never with stream age.
# A binary product adds bit lengths. A binary sum of fractions adds the
# lengths plus at most one. With 256-bit inputs, one four-term product is
# bounded by 2051 bits per magnitude; the complete delta by 10529 bits
# (beta is one of four admitted rates). GCD scratch is linear in that bound.
def reduce(s: Bool, +n: Mag, +d: Mag) -> Rat:
  match n d:
    case _ End{}: Invalid{InvalidDenominator{}}
    case End{} _: rat_zero()
    case a Bit{True{},End{}}: Frac{s,a,one_mag()}
    case +a +b: divide_common(gcd(2n+Nat.double(width(b)),a,b),s,a,b)

def rat_from_int(s: Bool, w: U32) -> Rat:
  reduce(s,mag_word(32n,w),one_mag())

def wide_eq(a: Rat, b: Rat) -> Bool:
  match a b:
    case Frac{s,n,d} Frac{t,m,e}:
      (Bool.not(Bool.xor(s,t)) && Cmp.is_eq(mag_cmp(n,m))) && Cmp.is_eq(mag_cmp(d,e))
    case _ _: False{}

def checked_rat(ok: Bool, s: Bool, n: Mag, d: Mag) -> Rat:
  match ok:
    case False{}: Invalid{Overflow{}}
    case True{}: reduce(s,n,d)

# Admission for untrusted wire coordinates, including leading-zero rejection.
def canonical_result(+raw: Rat, canonical: Rat) -> Rat:
  match canonical:
    case Invalid{c}: Invalid{c}
    case Frac{+s,+n,+d}:
      +r = {Frac{s,n,d} : Rat}
      Bool.pick(Rat,wide_eq(raw,r),r,Invalid{Noncanonical{}})

def wire_fraction(fits: Bool,+s: Bool,+n: Mag,d: Mag) -> Rat:
  match fits d:
    case False{} _: Invalid{Overflow{}}
    case True{} End{}: Invalid{InvalidDenominator{}}
    case True{} Bit{l,t}:
      +den = {Bit{l,t} : Mag}
      normalized_size(storage_form(s,n,den),s,n,den)

def rat_admit(a: Rat) -> Rat:
  match a:
    case Invalid{c}: Invalid{c}
    case Frac{+s,+n,+d}:
      wire_fraction(mag_valid(256n,n) && mag_valid(256n,d),s,n,d)

def rat_from_parts(s: Bool,+n: Mag,+d: Mag) -> Rat:
  checked_rat(mag_valid(256n,n) && mag_valid(256n,d),s,n,d)

def limit(a: Rat) -> Rat:
  match a:
    case Invalid{c}: Invalid{c}
    case Frac{s,n,d}: sized(s,n,d)

def wide_neg(a: Rat) -> Rat:
  match a:
    case Invalid{c}: Invalid{c}
    case Frac{_,End{},_}: rat_zero()
    case Frac{s,n,d}: Frac{Bool.not(s),n,d}

# A difference (positive - negative) supplies exact integer arithmetic for
# cross-multiplied numerators. Only the reduced signed magnitude is stored.
type Difference<-T: Data> is Data:
  Diff{positive: T,negative: T}

def dplus(~T: Data,~plus: T -> T -> T,a: Difference<T>,b: Difference<T>) -> Difference<T>:
  Diff{p,n} = a
  Diff{q,m} = b
  Diff{plus(p,q),plus(n,m)}

def dneg(~T: Data,a: Difference<T>) -> Difference<T>:
  Diff{p,n} = a
  Diff{n,p}

def dminus(~T: Data,~plus: T -> T -> T,a: Difference<T>,b: Difference<T>) -> Difference<T>:
  dplus(~T,~plus,a,dneg(~T,b))

def dtimes(~T: Data,~plus: T -> T -> T,~times: T -> T -> T,a: Difference<T>,b: Difference<T>) -> Difference<T>:
  Diff{+p,+n} = a
  Diff{+q,+m} = b
  Diff{plus(times(p,q),times(n,m)),plus(times(p,m),times(n,q))}

def mag_plus(a: Mag,b: Mag) -> Mag:
  adc(a,b,False{})

def mag_times(a: Mag,b: Mag) -> Mag:
  mag_mul(a,b)

def mag_difference(negative: Bool,n: Mag) -> Difference<Mag>:
  match negative:
    case False{}: Diff{n,End{}}
    case True{}: Diff{End{},n}

# Store the predecessor of an absolute nonzero difference. Appending a
# pair of low bits to a high difference then needs no unchecked subtraction:
# 2*(h+1) plus -1, 0, +1 has predecessors 2h, 2h+1 and 2h+2.
type Offset is Data:
  Balanced{}
  Above{pred: Mag}
  Below{pred: Mag}

def offset_digit(low: Cmp,pred: Mag) -> Mag:
  match low:
    case LT{}: bit(False{},pred)
    case EQ{}: bit(True{},pred)
    case GT{}: bit(False{},mag_inc(pred))

def differential_digit(a: Bool,+b: Bool,hi: Offset) -> Offset:
  match hi:
    case Balanced{}:
      Bool.pick(Offset,a,Bool.pick(Offset,b,Balanced{},Above{End{}}),Bool.pick(Offset,b,Below{End{}},Balanced{}))
    case Above{p}: Above{offset_digit(Bool.cmp(a,b),p)}
    case Below{p}: Below{offset_digit(Bool.cmp(b,a),p)}

def signed_difference(x: Mag,y: Mag) -> Offset:
  match x y:
    case End{} End{}: Balanced{}
    case End{} Bit{b,t}: differential_digit(False{},b,signed_difference(End{},t))
    case Bit{a,s} End{}: differential_digit(a,False{},signed_difference(s,End{}))
    case Bit{a,s} Bit{b,t}: differential_digit(a,b,signed_difference(s,t))

def offset_fraction(diff: Offset,d: Mag) -> Rat:
  match diff:
    case Balanced{}: reduce(False{},End{},d)
    case Above{p}: reduce(False{},mag_inc(p),d)
    case Below{p}: reduce(True{},mag_inc(p),d)

def fraction(diff: Difference<Mag>,d: Mag) -> Rat:
  Diff{p,n} = diff
  offset_fraction(signed_difference(p,n),d)

def wide_add(a: Rat, b: Rat) -> Rat:
  match a b:
    case Invalid{c} _: Invalid{c}
    case _ Invalid{c}: Invalid{c}
    case Frac{_,End{},_} y: y
    case x Frac{_,End{},_}: x
    case Frac{s,n,+d} Frac{t,m,+e}:
      fraction(dplus(~Mag,~mag_plus,mag_difference(s,mag_mul(n,e)),mag_difference(t,mag_mul(m,d))),mag_mul(d,e))

def wide_sub(a: Rat, b: Rat) -> Rat:
  wide_add(a,wide_neg(b))

def wide_mul(a: Rat, b: Rat) -> Rat:
  match a b:
    case Invalid{c} _: Invalid{c}
    case _ Invalid{c}: Invalid{c}
    case Frac{_,End{},_} _: rat_zero()
    case _ Frac{_,End{},_}: rat_zero()
    case Frac{False{},Bit{True{},End{}},Bit{True{},End{}}} y: y
    case x Frac{False{},Bit{True{},End{}},Bit{True{},End{}}}: x
    case Frac{s,n,d} Frac{t,m,e}:
      fraction(dtimes(~Mag,~mag_plus,~mag_times,mag_difference(s,n),mag_difference(t,m)),mag_mul(d,e))

def wide_div(a: Rat, b: Rat) -> Rat:
  match a b:
    case Invalid{c} _: Invalid{c}
    case _ Invalid{c}: Invalid{c}
    case _ Frac{_,End{},_}: Invalid{InvalidDenominator{}}
    case Frac{s,n,d} Frac{t,m,e}: reduce(Bool.xor(s,t),mag_mul(n,e),mag_mul(d,m))


def rat_neg(a: Rat) -> Rat:
  wide_neg(rat_admit(a))

def rat_eq(a: Rat,b: Rat) -> Bool:
  wide_eq(rat_admit(a),rat_admit(b))

def rat_add(a: Rat,b: Rat) -> Rat:
  limit(wide_add(rat_admit(a),rat_admit(b)))

def rat_sub(a: Rat,b: Rat) -> Rat:
  limit(wide_sub(rat_admit(a),rat_admit(b)))

def rat_mul(a: Rat,b: Rat) -> Rat:
  limit(wide_mul(rat_admit(a),rat_admit(b)))

def rat_div(a: Rat,b: Rat) -> Rat:
  limit(wide_div(rat_admit(a),rat_admit(b)))

def signed_lt(sa: Bool, sb: Bool, c: Cmp) -> Bool:
  match sa sb:
    case True{} False{}: True{}
    case False{} True{}: False{}
    case False{} False{}: Cmp.is_lt(c)
    case True{} True{}: Cmp.is_gt(c)

def wide_lt(a: Rat, b: Rat) -> Bool:
  match a b:
    case Frac{s,n,d} Frac{t,m,e}: signed_lt(s,t,mag_cmp(mag_mul(n,e),mag_mul(m,d)))
    case _ _: False{}

def rat_lt(a: Rat,b: Rat) -> Bool:
  wide_lt(rat_admit(a),rat_admit(b))

def rat_le(+a: Rat, +b: Rat) -> Bool:
  rat_lt(a,b) || rat_eq(a,b)

type HQ is Data:
  HQ{w: Rat, x: Rat, y: Rat, z: Rat}

type F32HQ is Data:
  F32HQ{w: F32, x: F32, y: F32, z: F32}

# Both instantiations use the same signs, coordinate order and parentheses.
def real_part(~T: Data, ~minus: T -> T -> T, ~times: T -> T -> T,
              w: T,x: T,y: T,z: T,a: T,b: T,c: T,d: T) -> T:
  minus(minus(minus(times(w,a),times(x,b)),times(y,c)),times(z,d))

def vector_part(~T: Data, ~plus: T -> T -> T, ~minus: T -> T -> T,
                ~times: T -> T -> T,w: T,x: T,y: T,z: T,a: T,b: T,c: T,d: T) -> T:
  plus(plus(times(w,b),times(x,a)),minus(times(y,d),times(z,c)))

def dot_part(~T: Data, ~plus: T -> T -> T, ~times: T -> T -> T,
             w: T,x: T,y: T,z: T,a: T,b: T,c: T,d: T) -> T:
  plus(plus(plus(times(w,a),times(x,b)),times(y,c)),times(z,d))

# Ordered expression core. Its scalar operations are fixed at compile time.
type Q4<-T: Data> is Data:
  Q4{w: T,x: T,y: T,z: T}

def q4_mul(~T: Data,~plus: T -> T -> T,~minus: T -> T -> T,~times: T -> T -> T,
           q: Q4<T>,p: Q4<T>) -> Q4<T>:
  Q4{+w,+x,+y,+z} = q
  Q4{+a,+b,+c,+d} = p
  Q4{real_part(~T,~minus,~times,w,x,y,z,a,b,c,d),
     vector_part(~T,~plus,~minus,~times,w,x,y,z,a,b,c,d),
     vector_part(~T,~plus,~minus,~times,w,y,z,x,a,c,d,b),
     vector_part(~T,~plus,~minus,~times,w,z,x,y,a,d,b,c)}

def q4_dot(~T: Data,~plus: T -> T -> T,~times: T -> T -> T,q: Q4<T>,p: Q4<T>) -> T:
  Q4{w,x,y,z} = q
  Q4{a,b,c,d} = p
  dot_part(~T,~plus,~times,w,x,y,z,a,b,c,d)

def q4_conj(~T: Data,~neg: T -> T,q: Q4<T>) -> Q4<T>:
  Q4{w,x,y,z} = q
  Q4{w,neg(x),neg(y),neg(z)}

def q4_zip(~T: Data,~op: T -> T -> T,q: Q4<T>,p: Q4<T>) -> Q4<T>:
  Q4{w,x,y,z} = q
  Q4{a,b,c,d} = p
  Q4{op(w,a),op(x,b),op(y,c),op(z,d)}

def q4_scale(~T: Data,~times: T -> T -> T,+b: T,q: Q4<T>) -> Q4<T>:
  Q4{w,x,y,z} = q
  Q4{times(b,w),times(b,x),times(b,y),times(b,z)}

def correction(~V: Data,~S: Data,~plus: V -> V -> V,~times: V -> V -> V,
               ~star: V -> V,~scale_by: S -> V -> V,old: V,k: V,r: V,b: S) -> V:
  plus(old,scale_by(b,times(r,star(k))))

def transport(~V: Data,~times: V -> V -> V,~star: V -> V,+r: V,q: V) -> V:
  times(times(r,q),star(r))

def hq_zero() -> HQ:
  HQ{rat_zero(),rat_zero(),rat_zero(),rat_zero()}

def hq_one() -> HQ:
  HQ{rat_one(),rat_zero(),rat_zero(),rat_zero()}

def hq_eq(q: HQ, p: HQ) -> Bool:
  HQ{w,x,y,z} = q
  HQ{a,b,c,d} = p
  (rat_eq(w,a) && rat_eq(x,b)) && (rat_eq(y,c) && rat_eq(z,d))

def hq_is_zero(q: HQ) -> Bool:
  hq_eq(q,hq_zero())

def hq_admit(q: HQ) -> HQ:
  HQ{w,x,y,z} = q
  HQ{rat_admit(w),rat_admit(x),rat_admit(y),rat_admit(z)}

def failure(q: HQ) -> Maybe<&2,Cut>:
  match q:
    case HQ{Invalid{c},_,_,_}: Some{c}
    case HQ{_,Invalid{c},_,_}: Some{c}
    case HQ{_,_,Invalid{c},_}: Some{c}
    case HQ{_,_,_,Invalid{c}}: Some{c}
    case _: None{}

def coordinates(q: HQ) -> Q4<Rat>:
  HQ{w,x,y,z} = q
  Q4{w,x,y,z}

def from_coordinates(q: Q4<Rat>) -> HQ:
  Q4{w,x,y,z} = q
  HQ{w,x,y,z}

# Give all four coordinates one positive denominator before binding. The
# ordered product itself now runs wholly on exact binary integer differences.
type Homogeneous is Data:
  Numerators{coords: Q4<Difference<Mag>>,denominator: Mag}
  NoCoordinates{reason: Cut}

def lift_coordinates(q: HQ) -> Homogeneous:
  match q:
    case HQ{Invalid{c},_,_,_}: NoCoordinates{c}
    case HQ{_,Invalid{c},_,_}: NoCoordinates{c}
    case HQ{_,_,Invalid{c},_}: NoCoordinates{c}
    case HQ{_,_,_,Invalid{c}}: NoCoordinates{c}
    case HQ{Frac{sa,a,+da},Frac{sb,b,+db},Frac{sc,c,+dc},Frac{sd,d,+dd}}:
      +lo = mag_mul(da,db)
      +hi = mag_mul(dc,dd)
      Numerators{Q4{mag_difference(sa,mag_mul(mag_mul(a,db),hi)),mag_difference(sb,mag_mul(mag_mul(b,da),hi)),
                    mag_difference(sc,mag_mul(mag_mul(c,dd),lo)),mag_difference(sd,mag_mul(mag_mul(d,dc),lo))},mag_mul(lo,hi)}

def integer_plus(a: Difference<Mag>,b: Difference<Mag>) -> Difference<Mag>:
  dplus(~Mag,~mag_plus,a,b)

def integer_minus(a: Difference<Mag>,b: Difference<Mag>) -> Difference<Mag>:
  dminus(~Mag,~mag_plus,a,b)

def integer_times(a: Difference<Mag>,b: Difference<Mag>) -> Difference<Mag>:
  dtimes(~Mag,~mag_plus,~mag_times,a,b)

def integer_product(p: Q4<Difference<Mag>>,q: Q4<Difference<Mag>>) -> Q4<Difference<Mag>>:
  q4_mul(~Difference<Mag>,~integer_plus,~integer_minus,~integer_times,p,q)

def integer_dot(p: Q4<Difference<Mag>>,q: Q4<Difference<Mag>>) -> Difference<Mag>:
  q4_dot(~Difference<Mag>,~integer_plus,~integer_times,p,q)

def integer_star(q: Q4<Difference<Mag>>) -> Q4<Difference<Mag>>:
  q4_conj(~Difference<Mag>,~(v => dneg(~Mag,v)),q)

def integer_sum(a: Q4<Difference<Mag>>,b: Q4<Difference<Mag>>) -> Q4<Difference<Mag>>:
  q4_zip(~Difference<Mag>,~integer_plus,a,b)

def integer_subtract(a: Q4<Difference<Mag>>,b: Q4<Difference<Mag>>) -> Q4<Difference<Mag>>:
  q4_zip(~Difference<Mag>,~integer_minus,a,b)

def integer_residual(s: Q4<Difference<Mag>>,k: Q4<Difference<Mag>>,v: Q4<Difference<Mag>>) -> Q4<Difference<Mag>>:
  integer_subtract(v,integer_product(s,k))

def integer_scale(b: Difference<Mag>,q: Q4<Difference<Mag>>) -> Q4<Difference<Mag>>:
  q4_scale(~Difference<Mag>,~integer_times,b,q)

def integer_frame(r: Q4<Difference<Mag>>,q: Q4<Difference<Mag>>) -> Q4<Difference<Mag>>:
  transport(~Q4<Difference<Mag>>,~integer_product,~integer_star,r,q)

def integer_correction(s: Q4<Difference<Mag>>,k: Q4<Difference<Mag>>,r: Q4<Difference<Mag>>,b: Difference<Mag>) -> Q4<Difference<Mag>>:
  correction(~Q4<Difference<Mag>>,~Difference<Mag>,~integer_sum,~integer_product,~integer_star,~integer_scale,s,k,r,b)

def lower_coordinates(q: Q4<Difference<Mag>>,+d: Mag) -> HQ:
  Q4{w,x,y,z} = q
  HQ{fraction(w,d),fraction(x,d),fraction(y,d),fraction(z,d)}

def failed_hq(+c: Cut) -> HQ:
  HQ{Invalid{c},Invalid{c},Invalid{c},Invalid{c}}

def homogeneous_product(p: Homogeneous,q: Homogeneous) -> HQ:
  match p q:
    case NoCoordinates{c} _: failed_hq(c)
    case _ NoCoordinates{c}: failed_hq(c)
    case Numerators{a,d} Numerators{b,e}: lower_coordinates(integer_product(a,b),mag_mul(d,e))

def homogeneous_dot(p: Homogeneous,q: Homogeneous) -> Rat:
  match p q:
    case NoCoordinates{c} _: Invalid{c}
    case _ NoCoordinates{c}: Invalid{c}
    case Numerators{a,d} Numerators{b,e}: fraction(integer_dot(a,b),mag_mul(d,e))

def work_mul(q: HQ,p: HQ) -> HQ:
  homogeneous_product(lift_coordinates(q),lift_coordinates(p))

def work_dot4(q: HQ,p: HQ) -> Rat:
  homogeneous_dot(lift_coordinates(q),lift_coordinates(p))

def work_add(q: HQ,p: HQ) -> HQ:
  from_coordinates(q4_zip(~Rat,~wide_add,coordinates(q),coordinates(p)))

def work_sub(q: HQ,p: HQ) -> HQ:
  from_coordinates(q4_zip(~Rat,~wide_sub,coordinates(q),coordinates(p)))

def work_conj(q: HQ) -> HQ:
  from_coordinates(q4_conj(~Rat,~wide_neg,coordinates(q)))

def work_scale(b: Rat,q: HQ) -> HQ:
  from_coordinates(q4_scale(~Rat,~wide_mul,b,coordinates(q)))

def finish_hq(q: HQ) -> HQ:
  HQ{w,x,y,z} = q
  HQ{limit(w),limit(x),limit(y),limit(z)}

def mul(q: HQ,p: HQ) -> HQ:
  finish_hq(work_mul(hq_admit(q),hq_admit(p)))

def dot4(q: HQ,p: HQ) -> Rat:
  limit(work_dot4(hq_admit(q),hq_admit(p)))

def norm_sq(q: HQ) -> Rat:
  +value = hq_admit(q)
  limit(work_dot4(value,value))

def add(q: HQ,p: HQ) -> HQ:
  finish_hq(work_add(hq_admit(q),hq_admit(p)))

def sub(q: HQ,p: HQ) -> HQ:
  finish_hq(work_sub(hq_admit(q),hq_admit(p)))

def conj(q: HQ) -> HQ:
  work_conj(hq_admit(q))

def scale(b: Rat,q: HQ) -> HQ:
  finish_hq(work_scale(rat_admit(b),hq_admit(q)))

def f32_coordinates(q: F32HQ) -> Q4<F32>:
  F32HQ{w,x,y,z} = q
  Q4{w,x,y,z}

def f32_from_coordinates(q: Q4<F32>) -> F32HQ:
  Q4{w,x,y,z} = q
  F32HQ{w,x,y,z}

def f32_mul(q: F32HQ,p: F32HQ) -> F32HQ:
  f32_from_coordinates(q4_mul(~F32,~F32.add,~F32.sub,~F32.mul,f32_coordinates(q),f32_coordinates(p)))

def f32_dot4(q: F32HQ,p: F32HQ) -> F32:
  q4_dot(~F32,~F32.add,~F32.mul,f32_coordinates(q),f32_coordinates(p))

def f32_norm_sq(+q: F32HQ) -> F32:
  f32_dot4(q,q)

def f32_add(q: F32HQ,p: F32HQ) -> F32HQ:
  f32_from_coordinates(q4_zip(~F32,~F32.add,f32_coordinates(q),f32_coordinates(p)))

def f32_sub(q: F32HQ,p: F32HQ) -> F32HQ:
  f32_from_coordinates(q4_zip(~F32,~F32.sub,f32_coordinates(q),f32_coordinates(p)))

def f32_conj(q: F32HQ) -> F32HQ:
  f32_from_coordinates(q4_conj(~F32,~F32.neg,f32_coordinates(q)))

def f32_scale(b: F32,q: F32HQ) -> F32HQ:
  f32_from_coordinates(q4_scale(~F32,~F32.mul,b,f32_coordinates(q)))

def read(s: HQ, k: HQ) -> HQ:
  mul(s,k)

def homogeneous_frame(r: Homogeneous,q: Homogeneous) -> HQ:
  match r q:
    case NoCoordinates{c} _: failed_hq(c)
    case _ NoCoordinates{c}: failed_hq(c)
    case Numerators{a,+d} Numerators{b,e}: lower_coordinates(integer_frame(a,b),mag_mul(mag_mul(d,d),e))

def rotate_unit(length: Rat,+r: HQ,q: HQ) -> HQ:
  match length:
    case Invalid{c}: failed_hq(c)
    case Frac{s,n,d}:
      Bool.pick(HQ,wide_eq(Frac{s,n,d},rat_one()),
        finish_hq(homogeneous_frame(lift_coordinates(r),lift_coordinates(q))),failed_hq(Nonunit{}))

def rotate_frame(+r: HQ,q: HQ) -> HQ:
  rotate_unit(norm_sq(r),hq_admit(r),hq_admit(q))

def first_cut(a: Maybe<&2,Cut>,b: Maybe<&2,Cut>) -> Maybe<&2,Cut>:
  match a:
    case None{}: b
    case Some{c}: Some{c}

type FrameProducts is Data:
  FrameProducts{original: HQ, transported: HQ}

def admit_frame_products(c: Maybe<&2,Cut>, original: HQ, transported: HQ) -> Result<&2,&2,Cut,FrameProducts>:
  match c:
    case Some{error}: Fail{error}
    case None{}: Done{FrameProducts{original,transported}}

# Frame admission is joint: both charts and the transport of the result
# must fit before either result is made available to a paired caller.
def paired_mul(+r: HQ,+p: HQ,+q: HQ) -> Result<&2,&2,Cut,FrameProducts>:
  +original = mul(p,q)
  +other = mul(rotate_frame(r,p),rotate_frame(r,q))
  +mapped = rotate_frame(r,original)
  admit_frame_products(first_cut(failure(original),first_cut(failure(other),failure(mapped))),original,other)

type Stereo<-T: Data> is Data:
  Stereo{numerator: Q4<T>,denominator: T}

# Homogeneous stereographic projection of (x,y,z)/h. Keeping h explicit
# makes every numerator an integer polynomial, even for fractional z inputs.
def stereographic(~T: Data,~plus: T -> T -> T,~minus: T -> T -> T,~times: T -> T -> T,
                  zero: T,+h: T,+x: T,+y: T,+z: T) -> Stereo<T>:
  +v = {Q4{zero,x,y,z} : Q4<T>}
  +s = q4_dot(~T,~plus,~times,v,v)
  +square = times(h,h)
  Stereo{Q4{minus(square,s),times(h,plus(x,x)),times(h,plus(y,y)),times(h,plus(z,z))},plus(square,s)}

def integer_stereo(h: Difference<Mag>,x: Difference<Mag>,y: Difference<Mag>,z: Difference<Mag>) -> Stereo<Difference<Mag>>:
  stereographic(~Difference<Mag>,~integer_plus,~integer_minus,~integer_times,Diff{End{},End{}},h,x,y,z)

def stereo_fraction(s: Stereo<Difference<Mag>>) -> HQ:
  match s:
    case Stereo{n,Diff{d,End{}}}: finish_hq(lower_coordinates(n,d))
    case _: failed_hq(InvalidDenominator{})

def unit_homogeneous(z: Homogeneous) -> HQ:
  match z:
    case NoCoordinates{c}: failed_hq(c)
    case Numerators{Q4{_,x,y,z},d}: stereo_fraction(integer_stereo(Diff{d,End{}},x,y,z))

def unit_key_from_z(x: Rat,y: Rat,z: Rat) -> HQ:
  unit_homogeneous(lift_coordinates(HQ{rat_zero(),rat_admit(x),rat_admit(y),rat_admit(z)}))

def ordinal_key(ok: Bool, ordinal: U32) -> Result<&2,&2,Cut,HQ>:
  match ok:
    case False{}: Fail{BadIndex{}}
    case True{}: Done{unit_key_from_z(rat_from_int(False{},ordinal),rat_zero(),rat_zero())}

def neutral_byte_key(+ordinal: U32) -> Result<&2,&2,Cut,HQ>:
  ordinal_key(U32.is_ne(ordinal,0) && U32.is_le(ordinal,256),ordinal)

def rate(den: U32) -> Rat:
  reduce(False{},one_mag(),mag_word(32n,den))

def allowed_rate(+b: Rat) -> Bool:
  (rat_eq(b,rat_one()) || rat_eq(b,rate(2))) || (rat_eq(b,rate(16)) || rat_eq(b,rate(256)))

type CellUpdate is Data:
  Kept{state: HQ}
  Written{state: HQ}
  Refused{state: HQ, reason: Cut}

def updated(u: CellUpdate) -> HQ:
  match u:
    case Kept{s}: s
    case Written{s}: s
    case Refused{s,_}: s

def commit_cell(error: Maybe<&2,Cut>, old: HQ, candidate: HQ) -> CellUpdate:
  match error:
    case None{}: Written{candidate}
    case Some{c}: Refused{old,c}

def equal_mag_found(-p: Mag,-n: Mag,found: Maybe<&2,{p == n : Mag}>) -> Bool:
  match found:
    case None{}: False{}
    case Some{_}: True{}

def difference_zero(x: Difference<Mag>) -> Bool:
  Diff{+p,+n} = x
  equal_mag_found(p,n,same_mag(p,n))

def homogeneous_zero(x: Homogeneous) -> Bool:
  match x:
    case NoCoordinates{_}: False{}
    case Numerators{Q4{w,x,y,z},_}:
      (difference_zero(w) && difference_zero(x)) && (difference_zero(y) && difference_zero(z))

def homogeneous_error(x: Homogeneous) -> Maybe<&2,Cut>:
  match x:
    case NoCoordinates{c}: Some{c}
    case Numerators{_,_}: None{}

# r = V/f - (A/d)*(B/e). The residual is scratch, so its common denominator
# and signed numerators can exceed the storage bound without losing a bit.
def homogeneous_residual(s: Homogeneous,k: Homogeneous,v: Homogeneous) -> Homogeneous:
  match s k v:
    case NoCoordinates{c} _ _: NoCoordinates{c}
    case _ NoCoordinates{c} _: NoCoordinates{c}
    case _ _ NoCoordinates{c}: NoCoordinates{c}
    case Numerators{a,d} Numerators{b,e} Numerators{target,+f}:
      +de = mag_mul(d,e)
      Numerators{integer_residual(integer_scale(Diff{f,End{}},a),b,integer_scale(Diff{de,End{}},target)),mag_mul(de,f)}

# For S=A/d, key=B/e, residual=C/f, beta=t/u, clear denominators once:
# (A*(u*f*e) + (t*d)*(C*conj(B))) / (d*u*f*e).
def staged_correction(s: Homogeneous,k: Homogeneous,r: Homogeneous,b: Rat) -> Homogeneous:
  match s k r b:
    case NoCoordinates{c} _ _ _: NoCoordinates{c}
    case _ NoCoordinates{c} _ _: NoCoordinates{c}
    case _ _ NoCoordinates{c} _: NoCoordinates{c}
    case _ _ _ Invalid{c}: NoCoordinates{c}
    case Numerators{a,+d} Numerators{key,e} Numerators{res,f} Frac{negative,t,u}:
      +common = mag_mul(u,mag_mul(f,e))
      numerator = integer_correction(integer_scale(Diff{common,End{}},a),key,res,mag_difference(negative,mag_mul(t,d)))
      Numerators{numerator,mag_mul(d,common)}

def commit_coordinates(a: Homogeneous) -> HQ:
  match a:
    case NoCoordinates{c}: failed_hq(c)
    case Numerators{n,d}: finish_hq(lower_coordinates(n,d))

def residual_step(error: Maybe<&2,Cut>,zero: Bool,rate_ok: Bool,+old: HQ,s: Homogeneous,k: Homogeneous,r: Homogeneous,b: Rat) -> CellUpdate:
  match error zero rate_ok:
    case Some{c} _ _: Refused{old,c}
    case None{} True{} _: Kept{old}
    case None{} False{} False{}: Refused{old,BadRate{}}
    case None{} False{} True{}:
      +candidate = commit_coordinates(staged_correction(s,k,r,b))
      commit_cell(failure(candidate),old,candidate)

def unit_write(unit: Bool,+old: HQ,k: HQ,v: HQ,+b: Rat) -> CellUpdate:
  match unit:
    case False{}: Refused{old,Nonunit{}}
    case True{}:
      +state = lift_coordinates(hq_admit(old))
      +key = lift_coordinates(k)
      +r = homogeneous_residual(state,key,lift_coordinates(v))
      residual_step(homogeneous_error(r),homogeneous_zero(r),allowed_rate(b),old,state,key,r,b)

def unit_step(length: Rat,old: HQ,k: HQ,v: HQ,b: Rat) -> CellUpdate:
  match length:
    case Invalid{c}: Refused{old,c}
    case Frac{s,n,d}: unit_write(wide_eq(Frac{s,n,d},rat_one()),old,k,v,b)

def delta(s: HQ, k: HQ, v: HQ, beta: Rat, authorized: Bool) -> CellUpdate:
  match authorized:
    case False{}: Kept{s}
    case True{}:
      +key = hq_admit(k)
      unit_step(limit(work_dot4(key,key)),s,key,hq_admit(v),beta)

# Fast tiles are independent proposals. Canonical state changes use delta.
def f32_residual_step(write: Bool, +s: F32HQ, k: F32HQ, r: F32HQ, b: F32) -> F32HQ:
  match write:
    case True{}: correction(~F32HQ,~F32,~f32_add,~f32_mul,~f32_conj,~f32_scale,s,k,r,b)
    case False{}: s

def f32_zero(q: F32HQ) -> Bool:
  F32HQ{w,x,y,z} = q
  (F32.is_eq(w,0.0) && F32.is_eq(x,0.0)) && (F32.is_eq(y,0.0) && F32.is_eq(z,0.0))

def f32_rate_ok(+b: F32) -> Bool:
  (F32.is_eq(b,1.0) || F32.is_eq(b,0.5)) || (F32.is_eq(b,0.0625) || F32.is_eq(b,0.00390625))

def f32_delta(+s: F32HQ, +k: F32HQ, v: F32HQ, +b: F32, authorized: Bool) -> F32HQ:
  match authorized:
    case False{}: s
    case True{}:
      +r = f32_sub(v,f32_mul(s,k))
      f32_residual_step(f32_rate_ok(b) && Bool.not(f32_zero(r)),s,k,r,b)

# A fork owns two disjoint subtrees. A leaf owns its sequence of offers.
type TileOffers is Data:
  Finished{}
  Offer{key: F32HQ,value: F32HQ,rate: F32,authorized: Bool,rest: TileOffers}

type Tiles is Data:
  Lane{state: F32HQ,offers: TileOffers}
  Fork{left: Tiles,right: Tiles}
  DepthCut{original: Tiles}
  OfferLimitCut{original: Tiles}
  NumericTileCut{original: Tiles}

# A lane stages at most eight offers. Bounding each operand by 2^24 also
# leaves headroom for the ordered products and sums in one delta.
def tile_offers_limit() -> Nat:
  8n

def tile_operand(x: F32) -> Bool:
  F32.is_le(F32.abs(x),16777216.0)

def tile_vector(q: F32HQ) -> Bool:
  F32HQ{w,x,y,z} = q
  (tile_operand(w) && tile_operand(x)) && (tile_operand(y) && tile_operand(z))

def tile_continue(ok: Bool, original: Tiles, next: Unit -> Tiles) -> Tiles:
  match ok:
    case False{}: NumericTileCut{original}
    case True{}: next(Unit{})

def tile_candidate(+next: F32HQ, original: Tiles, continue: F32HQ -> Tiles) -> Tiles:
  tile_continue(tile_vector(next),original,u => continue(next))

def tile_loop(fuel: Nat, events: TileOffers, +s: F32HQ, +original: Tiles) -> Tiles:
  match fuel events:
    case _ Finished{}: Lane{s,Finished{}}
    case 0n Offer{_,_,_,_,_}: OfferLimitCut{original}
    case 1n+p Offer{+k,+v,+b,a,rest}:
      tile_continue(tile_vector(k) && tile_vector(v) && f32_rate_ok(b),original,u =>
        tile_candidate(f32_delta(s,k,v,b,a),original,q => tile_loop(p,rest,q,original)))

def tile(+events: TileOffers,+s: F32HQ) -> Tiles:
  +original = {Lane{s,events} : Tiles}
  tile_continue(tile_vector(s),original,u => tile_loop(tile_offers_limit(),events,s,original))

# Depth declares the balanced shape. A mismatched subtree is returned intact
# with a typed diagnostic. Every evaluated leaf uses only the flat offer loop.
def tile_step_tree(+depth: Nat,t: Tiles) -> Tiles:
  match depth t:
    case 0n Lane{s,events}: tile(events,s)
    case 1n+d Fork{l,r}:
      left right = tile_step_tree(d,l) tile_step_tree(d,r)
      Fork{left,right}
    case _ tree: DepthCut{tree}

# Six little-endian index bits select one of 64 slots. Empty subtrees take a
# single node. A released leaf retains its generation to prevent ABA.
type Path is Data:
  Here{}
  Lo{tail: Path}
  Hi{tail: Path}

def port_bit(high: Bool, p: Path) -> Path:
  match high:
    case True{}: Hi{p}
    case False{}: Lo{p}

def path_bits(n: Nat, +index: U32) -> Path:
  match n:
    case 0n: Here{}
    case 1n+d: port_bit(U32.is_ne((index .&. 1 : U32),0),path_bits(d,U32.shr(index)))

type Pool<-A: Data> is Data:
  Unused{}
  Tip{value: A}
  Branch{left: Pool<A>,right: Pool<A>}

def lower(~A: Data,pool: Pool<A>) -> Pool<A>:
  match pool:
    case Branch{l,_}: l
    case _: Unused{}

def upper(~A: Data,pool: Pool<A>) -> Pool<A>:
  match pool:
    case Branch{_,r}: r
    case _: Unused{}

def entry(~A: Data,pool: Pool<A>) -> Maybe<&2,A>:
  match pool:
    case Tip{v}: Some{v}
    case _: None{}

def lookup(~A: Data,path: Path,pool: Pool<A>) -> Maybe<&2,A>:
  match path:
    case Here{}: entry(~A,pool)
    case Lo{p}: lookup(~A,p,lower(~A,pool))
    case Hi{p}: lookup(~A,p,upper(~A,pool))

def put(~A: Data,path: Path,+pool: Pool<A>,value: A) -> Pool<A>:
  match path:
    case Here{}: Tip{value}
    case Lo{p}: Branch{put(~A,p,lower(~A,pool),value),upper(~A,pool)}
    case Hi{p}: Branch{lower(~A,pool),put(~A,p,upper(~A,pool),value)}

# Slot kind is fixed by its address, so deserialized capabilities cannot
# change kind or claim a ninth protected lane.
type SlotKind is Data:
  Protected{}
  AmbientSlot{}

def slot_kind(index: U32) -> SlotKind:
  Bool.pick(SlotKind,U32.is_lt(index,8),Protected{},AmbientSlot{})

def is_protected(kind: SlotKind) -> Bool:
  match kind:
    case Protected{}: True{}
    case AmbientSlot{}: False{}

type Capability is Data:
  Cap{index: U32,owner: U32,generation: U32}

type Lanes is Data:
  NoLanes{}
  DataLane{cell: HQ,rest: Lanes}

type Slot is Data:
  Vacant{generation: U32}
  Resident{owner: U32,generation: U32,length: U32,key: HQ,lanes: Lanes}

type Ambient is Data:
  Rates{immediate: HQ,half: HQ,sixteenth: HQ,slow: HQ}

def idle_rates() -> Ambient:
  Rates{hq_zero(),hq_zero(),hq_zero(),hq_zero()}

type HQBank is Data:
  Bank{roles: Pool<Ambient>,slots: Pool<Slot>,route: RouteTree}

def empty_bank() -> HQBank:
  Bank{Unused{},Unused{},Leaf{NoPorts{}}}

def slot_at(p: Path, bank: HQBank) -> Maybe<&2,Slot>:
  Bank{roles,slots,_} = bank
  lookup(~Slot,p,slots)

# Internal publication records are formed after capability and numeric checks.
# All commits, including ambient writes, pass through this transition.
type Publication is Data:
  Install{path: Path,slot: Slot}
  SetRates{path: Path,rates: Ambient}

def publish(e: Publication,bank: HQBank) -> HQBank:
  match e bank:
    case Install{p,s} Bank{roles,slots,t}: Bank{roles,put(~Slot,p,slots,s),t}
    case SetRates{p,r} Bank{roles,slots,t}: Bank{put(~Ambient,p,roles,r),slots,t}

def publish_all(events: List<&2,Publication>,bank: HQBank) -> HQBank:
  match events:
    case Nil{}: bank
    case Con{e,rest}: publish_all(rest,publish(e,bank))

def set_slot(p: Path,bank: HQBank,s: Slot) -> HQBank:
  publish(Install{p,s},bank)

def ambient_at(p: Path, roles: Pool<Ambient>) -> Ambient:
  Maybe.default(&2,Ambient,lookup(~Ambient,p,roles),idle_rates())

type RateReport is Data:
  Regular{update: CellUpdate}
  PrecisionRebase{requested_rate: Rat, refused: CellUpdate, beta_one: CellUpdate}

type AmbientReport is Data:
  Changes{fast: CellUpdate,half: CellUpdate,sixteenth: CellUpdate,slow: CellUpdate}
  RateChanges{fast: CellUpdate,half: RateReport,sixteenth: RateReport,slow: RateReport}

def bounded_norm(length: Rat,old: HQ,out: CellUpdate) -> CellUpdate:
  match length:
    case Invalid{c}: Refused{old,c}
    case _: out

def bounded_update(+out: CellUpdate,old: HQ) -> CellUpdate:
  match out:
    case Written{q}: bounded_norm(norm_sq(q),old,out)
    case _: out

def offer_rebase(out: CellUpdate, authorized: Bool,+old: HQ,k: HQ,v: HQ,b: Rat) -> RateReport:
  match out authorized:
    case Refused{prior,Overflow{}} True{}:
      PrecisionRebase{b,Refused{prior,Overflow{}},bounded_update(delta(old,k,v,rat_one(),True{}),old)}
    case result _: Regular{result}

def advance_rate(+old: HQ,+k: HQ,+v: HQ,+b: Rat,+authorized: Bool) -> RateReport:
  checked = bounded_update(delta(old,k,v,b,authorized),old)
  offer_rebase(checked,authorized,old,k,v,b)

def effective(r: RateReport) -> CellUpdate:
  match r:
    case Regular{u}: u
    case PrecisionRebase{_,_,u}: u

def advance_rates(rates: Ambient,+key: HQ,+value: HQ,+allowed: Bool) -> AmbientReport:
  Rates{a,b,c,d} = rates
  RateChanges{delta(a,key,value,rat_one(),allowed),advance_rate(b,key,value,rate(2),allowed),
              advance_rate(c,key,value,rate(16),allowed),advance_rate(d,key,value,rate(256),allowed)}

def rate_states(r: AmbientReport) -> Ambient:
  match r:
    case Changes{a,b,c,d}: Rates{updated(a),updated(b),updated(c),updated(d)}
    case RateChanges{a,b,c,d}: Rates{updated(a),updated(effective(b)),updated(effective(c)),updated(effective(d))}

def did_write(u: CellUpdate) -> Bool:
  match u:
    case Written{_}: True{}
    case _: False{}

def some_write(r: AmbientReport) -> Bool:
  match r:
    case Changes{a,b,c,d}: (did_write(a) || did_write(b)) || (did_write(c) || did_write(d))
    case RateChanges{a,b,c,d}: (did_write(a) || did_write(effective(b))) || (did_write(effective(c)) || did_write(effective(d)))

def ambient_commit(changed: Bool,p: Path,bank: HQBank,+r: AmbientReport)
  -> HQBank & Result<&2,&2,Cut,AmbientReport>:
  match changed:
    case False{}: (bank,Done{r})
    case True{}: (publish(SetRates{p,rate_states(r)},bank),Done{r})

def ambient_port(ok: Bool, +p: Path, bank: HQBank, k: HQ, v: HQ, auth: Bool)
  -> HQBank & Result<&2,&2,Cut,AmbientReport>:
  match ok bank:
    case False{} b: (b,Fail{BadIndex{}})
    case True{} Bank{+roles,slots,t}:
      +r = advance_rates(ambient_at(p,roles),k,v,auth)
      ambient_commit(some_write(r),p,Bank{roles,slots,t},r)

def update_ambient(bank: HQBank, +role: U32, k: HQ, v: HQ, auth: Bool)
  -> HQBank & Result<&2,&2,Cut,AmbientReport>:
  ambient_port(U32.is_lt(role,64),path_bits(6n,role),bank,k,v,auth)

type AmbientOffer is Data:
  AmbientOffer{role: U32,key: HQ,value: HQ,authorized: Bool}

def observe_ambient(events: List<&2,AmbientOffer>,bank: HQBank) -> HQBank:
  match events:
    case Nil{}: bank
    case Con{AmbientOffer{role,k,v,auth},rest}:
      observe_ambient(rest,Pair.fst(HQBank,Result<&2,&2,Cut,AmbientReport>,update_ambient(bank,role,k,v,auth)))

# Input bytes are transient. Pack little-endian into four words and discard
# the input on commit. Only length, unit key and bound HQ states survive.
type Pack is Data:
  Packed{length: U32,lanes: Lanes}

def prepend_cell(write: CellUpdate, rest: Result<&2,&2,Cut,Pack>) -> Result<&2,&2,Cut,Pack>:
  match write rest:
    case Refused{_,c} _: Fail{c}
    case _ Fail{c}: Fail{c}
    case u Done{Packed{n,tail}}: Done{Packed{n,DataLane{updated(u),tail}}}

# Byte offset 0..15 and length 0..1024 are private loop invariants.
def lane_from_words(a: U32,b: U32,c: U32,d: U32) -> HQ:
  HQ{rat_from_int(False{},a),rat_from_int(False{},b),rat_from_int(False{},c),rat_from_int(False{},d)}

type Words is Data:
  Words{a: U32,b: U32,c: U32,d: U32}

def pack_word(selector: U32, word: U32, acc: Words) -> Words:
  match selector acc:
    case 0 Words{a,b,c,d}: Words{(a .|. word : U32),b,c,d}
    case 1 Words{a,b,c,d}: Words{a,(b .|. word : U32),c,d}
    case 2 Words{a,b,c,d}: Words{a,b,(c .|. word : U32),d}
    case _ Words{a,b,c,d}: Words{a,b,c,(d .|. word : U32)}

def push_byte(+offset: U32, byte: U32, acc: Words) -> Words:
  shift = U32.to_nat(((offset .&. 3) * 8 : U32))
  pack_word(U32.shrn(offset,2n),U32.shln(byte,shift),acc)

def bind_words(w: Words,k: HQ) -> CellUpdate:
  Words{a,b,c,d} = w
  delta(hq_zero(),k,lane_from_words(a,b,c,d),rat_one(),True{})

def finish_pack(partial: Bool,w: Words,k: HQ,n: U32) -> Result<&2,&2,Cut,Pack>:
  match partial:
    case False{}: Done{Packed{n,NoLanes{}}}
    case True{}: prepend_cell(bind_words(w,k),Done{Packed{n,NoLanes{}}})

# Match fuel before input so oversize streams stop after one excess byte.
def pack_loop(fuel: Nat, bytes: List<&2,U32>, +k: HQ, +n: U32, +offset: U32, acc: Words,
              valid: Bool, full: Bool) -> Result<&2,&2,Cut,Pack>:
  match fuel bytes valid full:
    case _ _ False{} _: Fail{BadPayload{}}
    case _ Nil{} True{} _: finish_pack(U32.is_ne(offset,0),acc,k,n)
    case 0n _ True{} _: Fail{BadPayload{}}
    case 1n+f Con{+h,t} True{} True{}:
      prepend_cell(bind_words(push_byte(offset,h,acc),k),
        pack_loop(f,t,k,U32.inc(n),0,Words{0,0,0,0},U32.is_le(h,255),False{}))
    case 1n+f Con{+h,t} True{} False{}:
      pack_loop(f,t,k,U32.inc(n),U32.inc(offset),push_byte(offset,h,acc),U32.is_le(h,255),U32.is_eq(offset,14))

def stage_payload(length: Rat, bytes: List<&2,U32>, k: HQ) -> Result<&2,&2,Cut,Pack>:
  match length:
    case Invalid{c}: Fail{c}
    case Frac{False{},Bit{True{},End{}},Bit{True{},End{}}}:
      pack_loop(1024n,bytes,k,0,0,Words{0,0,0,0},True{},False{})
    case _: Fail{Nonunit{}}

def publish_payload(staged: Result<&2,&2,Cut,Pack>,bank: HQBank,index: U32,owner: U32,gen: U32,k: HQ)
  -> HQBank & Result<&2,&2,Cut,Capability>:
  match staged:
    case Fail{c}: (bank,Fail{c})
    case Done{Packed{n,ls}}:
      +i = index
      +o = owner
      +g = gen
      (set_slot(path_bits(6n,i),bank,Resident{o,g,n,k,ls}),Done{Cap{i,o,g}})

def next_generation(exhausted: Bool,bank: HQBank,index: U32,owner: U32,gen: U32,k: HQ,bytes: List<&2,U32>)
  -> HQBank & Result<&2,&2,Cut,Capability>:
  match exhausted:
    case True{}: (bank,Fail{Overflow{}})
    case False{}:
      +key = hq_admit(k)
      publish_payload(stage_payload(norm_sq(key),bytes,key),bank,index,owner,U32.inc(gen),key)

def begin_write(valid_gen: Bool,bank: HQBank,index: U32,owner: U32,+gen: U32,k: HQ,bytes: List<&2,U32>)
  -> HQBank & Result<&2,&2,Cut,Capability>:
  match valid_gen:
    case False{}: (bank,Fail{Stale{}})
    case True{}: next_generation(U32.is_eq(gen,4294967295),bank,index,owner,gen,k,bytes)

def vacant_write(slot: Maybe<&2,Slot>, bank: HQBank,index: U32,owner: U32,+gen: U32,k: HQ,bytes: List<&2,U32>)
  -> HQBank & Result<&2,&2,Cut,Capability>:
  match slot:
    case None{}: begin_write(U32.is_zero(gen),bank,index,owner,gen,k,bytes)
    case Some{Vacant{g}}: begin_write(U32.is_eq(g,gen),bank,index,owner,gen,k,bytes)
    case Some{Resident{_,_,_,_,_}}: (bank,Fail{Occupied{}})

def bind_port(ok: Bool, auth: Bool, +bank: HQBank, +index: U32, owner: U32, gen: U32, k: HQ, bytes: List<&2,U32>)
  -> HQBank & Result<&2,&2,Cut,Capability>:
  match ok auth:
    case False{} _: (bank,Fail{BadIndex{}})
    case True{} False{}: (bank,Fail{Denied{}})
    case True{} True{}: vacant_write(slot_at(path_bits(6n,index),bank),bank,index,owner,gen,k,bytes)

def bind_slot(bank: HQBank,cap: Capability,k: HQ,bytes: List<&2,U32>,auth: Bool)
  -> HQBank & Result<&2,&2,Cut,Capability>:
  Cap{+index,owner,gen} = cap
  bind_port(is_protected(slot_kind(index)),auth,bank,index,owner,gen,k,bytes)

def match_owner(owner_ok: Bool, gen_ok: Bool, s: Slot) -> Result<&2,&2,Cut,Slot>:
  match owner_ok gen_ok:
    case False{} _: Fail{Denied{}}
    case True{} False{}: Fail{Stale{}}
    case True{} True{}: Done{s}

def authorize_slot(slot: Maybe<&2,Slot>,owner: U32,gen: U32) -> Result<&2,&2,Cut,Slot>:
  match slot:
    case None{}: Fail{Missing{}}
    case Some{Vacant{_}}: Fail{Stale{}}
    case Some{Resident{+o,+g,n,k,ls}}: match_owner(U32.is_eq(o,owner),U32.is_eq(g,gen),Resident{o,g,n,k,ls})

def access_port(ok: Bool,auth: Bool,bank: HQBank,index: U32,owner: U32,gen: U32) -> Result<&2,&2,Cut,Slot>:
  match ok auth:
    case False{} _: Fail{BadIndex{}}
    case True{} False{}: Fail{Denied{}}
    case True{} True{}: authorize_slot(slot_at(path_bits(6n,index),bank),owner,gen)

def access(bank: HQBank,cap: Capability,auth: Bool) -> Result<&2,&2,Cut,Slot>:
  Cap{+i,o,g} = cap
  access_port(is_protected(slot_kind(i)),auth,bank,i,o,g)

def release_result(found: Result<&2,&2,Cut,Slot>,bank: HQBank,cap: Capability)
  -> HQBank & Result<&2,&2,Cut,Capability>:
  match found cap:
    case Fail{c} _: (bank,Fail{c})
    case Done{Vacant{_}} _: (bank,Fail{Missing{}})
    case Done{Resident{_,_,_,_,_}} Cap{+i,o,+g}:
      +next = U32.max(g,U32.inc(g))
      (set_slot(path_bits(6n,i),bank,Vacant{next}),Done{Cap{i,o,next}})

def release_slot(+bank: HQBank,+cap: Capability,auth: Bool) -> HQBank & Result<&2,&2,Cut,Capability>:
  release_result(access(bank,cap,auth),bank,cap)

def protected_write(found: Result<&2,&2,Cut,Slot>,bank: HQBank,cap: Capability,k: HQ,bytes: List<&2,U32>)
  -> HQBank & Result<&2,&2,Cut,Capability>:
  match found cap:
    case Fail{c} _: (bank,Fail{c})
    case Done{Vacant{_}} _: (bank,Fail{Missing{}})
    case Done{Resident{_,_,_,_,_}} Cap{i,o,+g}:
      next_generation(U32.is_eq(g,4294967295),bank,i,o,g,k,bytes)

def rebind_protected(+bank: HQBank,cap: Capability,k: HQ,bytes: List<&2,U32>,auth: Bool)
  -> HQBank & Result<&2,&2,Cut,Capability>:
  Cap{+i,+o,+g} = cap
  protected_write(access_port(is_protected(slot_kind(i)),auth,bank,i,o,g),bank,Cap{i,o,g},k,bytes)

def read_checked(err: Maybe<&2,Cut>, q: HQ) -> Result<&2,&2,Cut,HQ>:
  match err:
    case Some{c}: Fail{c}
    case None{}: Done{q}

def lane_read(ls: Lanes,+lane: U32,k: HQ) -> Result<&2,&2,Cut,HQ>:
  match ls lane:
    case NoLanes{} _: Fail{BadIndex{}}
    case DataLane{s,_} 0:
      +q = read(s,k)
      read_checked(failure(q),q)
    case DataLane{_,t} i: lane_read(t,(i - 1 : U32),k)

def read_resident(found: Result<&2,&2,Cut,Slot>,lane: U32) -> Result<&2,&2,Cut,HQ>:
  match found:
    case Fail{c}: Fail{c}
    case Done{Vacant{_}}: Fail{Missing{}}
    case Done{Resident{_,_,_,k,ls}}: lane_read(ls,lane,k)

def read_slot(bank: HQBank,cap: Capability,lane: U32) -> Result<&2,&2,Cut,HQ>:
  read_resident(access(bank,cap,True{}),lane)

# The readout belongs to one scoring call. Persistent slots hold neither decoded
# bytes nor a cached query result. An audit can substitute zero_readout() at
# this boundary without changing the transactions or their capabilities.
type HQReadout is Data:
  Readout{predictions: Ambient,residuals: Ambient,active: HQ}

def zero_readout() -> HQReadout:
  Readout{idle_rates(),idle_rates(),hq_zero()}

def project_rates(rates: Ambient, +query: HQ) -> Ambient:
  Rates{a,b,c,d} = rates
  Rates{read(a,query),read(b,query),read(c,query),read(d,query)}

def residual_rates(pred: Ambient,+value: HQ) -> Ambient:
  Rates{a,b,c,d} = pred
  Rates{sub(value,a),sub(value,b),sub(value,c),sub(value,d)}

def readout_active(found: Result<&2,&2,Cut,HQ>,pred: Ambient,res: Ambient) -> Result<&2,&2,Cut,HQReadout>:
  match found:
    case Done{q}: Done{Readout{pred,res,q}}
    case Fail{c}: Fail{c}

def protected_readout(cap: Maybe<&2,Capability>,bank: HQBank,lane: U32) -> Result<&2,&2,Cut,HQ>:
  match cap:
    case None{}: Done{hq_zero()}
    case Some{Cap{+i,o,g}}: read_resident(access_port(is_protected(slot_kind(i)),True{},bank,i,o,g),lane)

def make_readout(ok: Bool,bank: HQBank,p: Path,k: HQ,v: HQ,cap: Maybe<&2,Capability>,lane: U32)
  -> Result<&2,&2,Cut,HQReadout>:
  match ok bank:
    case False{} _: Fail{BadIndex{}}
    case True{} Bank{+roles,slots,t}:
      +pred = project_rates(ambient_at(p,roles),k)
      readout_active(protected_readout(cap,Bank{roles,slots,t},lane),pred,residual_rates(pred,v))

type Features is Data:
  Features{prediction_energy: HQ,residual_energy: HQ,prediction_residual: HQ,
           prediction_active: HQ,residual_active: HQ,active_energy: Rat}

def energies(rates: Ambient) -> HQ:
  Rates{a,b,c,d} = rates
  HQ{norm_sq(a),norm_sq(b),norm_sq(c),norm_sq(d)}

def correlations(p: Ambient,r: Ambient) -> HQ:
  Rates{a,b,c,d} = p
  Rates{w,x,y,z} = r
  HQ{dot4(a,w),dot4(b,x),dot4(c,y),dot4(d,z)}

def active_dots(p: Ambient,+q: HQ) -> HQ:
  Rates{a,b,c,d} = p
  HQ{dot4(a,q),dot4(b,q),dot4(c,q),dot4(d,q)}

def readout_features(obs: HQReadout) -> Features:
  Readout{+p,+r,+q} = obs
  Features{energies(p),energies(r),correlations(p,r),active_dots(p,q),active_dots(r,q),norm_sq(q)}

def scalar_cut(a: Rat) -> Maybe<&2,Cut>:
  match a:
    case Invalid{c}: Some{c}
    case _: None{}

def feature_cut(f: Features) -> Maybe<&2,Cut>:
  Features{a,b,c,d,e,x} = f
  first_cut(first_cut(failure(a),failure(b)),first_cut(first_cut(failure(c),failure(d)),
    first_cut(failure(e),scalar_cut(x))))

def checked_features(c: Maybe<&2,Cut>,f: Features) -> Result<&2,&2,Cut,Features>:
  match c:
    case None{}: Done{f}
    case Some{err}: Fail{err}

# Precision failures are local to a weighted coordinate. Other faults retain
# their admission semantics even on a tree path with a zero coefficient.
def feature_fault(a: Rat) -> Maybe<&2,Cut>:
  match a:
    case Invalid{Overflow{}}: None{}
    case Invalid{c}: Some{c}
    case _: None{}

def group_fault(q: HQ) -> Maybe<&2,Cut>:
  HQ{a,b,c,d} = q
  first_cut(first_cut(feature_fault(a),feature_fault(b)),first_cut(feature_fault(c),feature_fault(d)))

def readout_fault(f: Features) -> Maybe<&2,Cut>:
  Features{a,b,c,d,e,x} = f
  first_cut(first_cut(group_fault(a),group_fault(b)),first_cut(first_cut(group_fault(c),group_fault(d)),
    first_cut(group_fault(e),feature_fault(x))))

def feature_result(obs: Result<&2,&2,Cut,HQReadout>) -> Result<&2,&2,Cut,Features>:
  match obs:
    case Done{o}:
      +f = readout_features(o)
      checked_features(readout_fault(f),f)
    case Fail{c}: Fail{c}

def route_features(bank: HQBank,+role: U32,k: HQ,v: HQ,cap: Maybe<&2,Capability>,lane: U32)
  -> Result<&2,&2,Cut,Features>:
  feature_result(make_readout(U32.is_lt(role,64),bank,path_bits(6n,role),k,v,cap,lane))

type FeatureGroup is Data:
  PredictionEnergy{}
  ResidualEnergy{}
  SurpriseDot{}
  PredictionBinding{}
  ResidualBinding{}
  BindingEnergy{}

def feature_vector(g: FeatureGroup,f: Features) -> HQ:
  match g f:
    case PredictionEnergy{} Features{p,_,_,_,_,_}: p
    case ResidualEnergy{} Features{_,r,_,_,_,_}: r
    case SurpriseDot{} Features{_,_,s,_,_,_}: s
    case PredictionBinding{} Features{_,_,_,p,_,_}: p
    case ResidualBinding{} Features{_,_,_,_,r,_}: r
    case BindingEnergy{} Features{_,_,_,_,_,a}: HQ{a,rat_zero(),rat_zero(),rat_zero()}

type Ports is Data:
  NoPorts{}
  OnePort{a: U32}
  TwoPorts{a: U32,b: U32}
  ThreePorts{a: U32,b: U32,c: U32}
  FourPorts{a: U32,b: U32,c: U32,d: U32}

def ports_valid(p: Ports) -> Bool:
  match p:
    case NoPorts{}: True{}
    case OnePort{a}: U32.is_lt(a,64)
    case TwoPorts{+a,+b}: (U32.is_lt(a,64) && U32.is_lt(b,64)) && U32.is_ne(a,b)
    case ThreePorts{+a,+b,+c}:
      ((U32.is_lt(a,64) && U32.is_lt(b,64)) && U32.is_lt(c,64)) &&
        ((U32.is_ne(a,b) && U32.is_ne(a,c)) && U32.is_ne(b,c))
    case FourPorts{+a,+b,+c,+d}:
      (((U32.is_lt(a,64) && U32.is_lt(b,64)) && U32.is_lt(c,64)) && U32.is_lt(d,64)) &&
        (((U32.is_ne(a,b) && U32.is_ne(a,c)) && U32.is_ne(a,d)) &&
         ((U32.is_ne(b,c) && U32.is_ne(b,d)) && U32.is_ne(c,d)))

# Thresholds and shortlist are data supplied by circuit admission. Equality
# follows the upper port. There are no byte, stage or source-name predicates.
type RouteTree is Data:
  Leaf{ports: Ports}
  Test{group: FeatureGroup,weights: HQ,threshold: Rat,below: RouteTree,above: RouteTree}

def valid_rat(r: Rat) -> Bool:
  match r:
    case Invalid{_}: False{}
    case _: True{}

def valid_vector(q: HQ) -> Bool:
  HQ{w,x,y,z} = q
  (valid_rat(w) && valid_rat(x)) && (valid_rat(y) && valid_rat(z))

def tree_valid(+fuel: Nat,t: RouteTree) -> Bool:
  match fuel t:
    case _ Leaf{p}: ports_valid(p)
    case 0n _: False{}
    case 1n+n Test{_,w,h,l,r}:
      (valid_vector(hq_admit(w)) && valid_rat(rat_admit(h))) && (tree_valid(n,l) && tree_valid(n,r))

def branch_test(score: Rat,threshold: Rat) -> Result<&2,&2,Cut,Bool>:
  match score threshold:
    case Invalid{c} _: Fail{c}
    case _ Invalid{c}: Fail{c}
    case a b: Done{rat_lt(a,b)}

def checked_ports(ok: Bool,p: Ports) -> Result<&2,&2,Cut,Ports>:
  match ok:
    case True{}: Done{p}
    case False{}: Fail{BadTree{}}

# An unavailable coordinate only cuts a test whose coefficient uses it.
def project_feature(x: Rat, weight: Rat) -> Rat:
  Bool.pick(Rat,rat_eq(weight,rat_zero()),rat_zero(),x)

def feature_dot(f: HQ,+w: HQ) -> Rat:
  HQ{a,b,c,d} = f
  HQ{i,j,k,l} = w
  dot4(HQ{project_feature(a,i),project_feature(b,j),project_feature(c,k),project_feature(d,l)},w)

def route_walk(fuel: Nat,t: RouteTree,+f: Features,port: Result<&2,&2,Cut,Bool>) -> Result<&2,&2,Cut,Ports>:
  match fuel t port:
    case _ _ Fail{c}: Fail{c}
    case _ Leaf{+p} _: checked_ports(ports_valid(p),p)
    case 0n _ _: Fail{BadTree{}}
    case 1n+n Test{g,w,h,l,r} Done{_}:
      +test = branch_test(feature_dot(feature_vector(g,f),w),rat_admit(h))
      selected = Bool.pick(RouteTree,Result.default(&2,&2,Cut,Bool,test,False{}),l,r)
      route_walk(n,selected,f,test)

def route_validated(valid: Bool,t: RouteTree,f: Features) -> Result<&2,&2,Cut,Ports>:
  match valid:
    case False{}: Fail{BadTree{}}
    case True{}: route_walk(6n,t,f,Done{True{}})

def eligible(+t: RouteTree,f: Features) -> Result<&2,&2,Cut,Ports>:
  route_validated(tree_valid(6n,t),t,f)

# Circuit synthesis owns fitting and billing. Admission here checks the entire
# candidate once, including inaccessible branches, before switching the root.
def tree_install(ok: Bool,bank: HQBank,t: RouteTree) -> HQBank & Result<&2,&2,Cut,Unit>:
  match ok bank:
    case False{} old: (old,Fail{BadTree{}})
    case True{} Bank{roles,slots,_}: (Bank{roles,slots,t},Done{Unit{}})

def install_route_tree(bank: HQBank,+t: RouteTree) -> HQBank & Result<&2,&2,Cut,Unit>:
  tree_install(tree_valid(6n,t),bank,t)

def score_features(t: RouteTree,fs: Result<&2,&2,Cut,Features>) -> Result<&2,&2,Cut,Ports>:
  match fs:
    case Fail{c}: Fail{c}
    case Done{f}: route_walk(6n,t,f,Done{True{}})

def route(bank: HQBank,role: U32,k: HQ,v: HQ,cap: Maybe<&2,Capability>,lane: U32) -> Result<&2,&2,Cut,Ports>:
  Bank{roles,slots,+t} = bank
  score_features(t,route_features(Bank{roles,slots,t},role,k,v,cap,lane))

# Byte queries preserve the unpadded payload length and decode only their lane.
def mag_u32(m: Mag) -> U32:
  match m:
    case End{}: 0
    case Bit{lo,t}: (U32.shl(mag_u32(t)) .|. Bool.to_u32(lo) : U32)

def byte_word(ok: Bool,w: Mag,shift: Nat) -> Result<&2,&2,Cut,U32>:
  match ok:
    case False{}: Fail{BadPayload{}}
    case True{}: Done{(U32.shrn(mag_u32(w),shift) .&. 255 : U32)}

def byte_coord(q: Rat,shift: Nat) -> Result<&2,&2,Cut,U32>:
  match q:
    case Invalid{c}: Fail{c}
    case Frac{False{},+w,Bit{True{},End{}}}: byte_word(mag_valid(32n,w),w,shift)
    case _: Fail{BadPayload{}}

def select_word(index: U32,q: HQ) -> Rat:
  match index q:
    case 0 HQ{w,_,_,_}: w
    case 1 HQ{_,x,_,_}: x
    case 2 HQ{_,_,y,_}: y
    case _ HQ{_,_,_,z}: z

def decode_byte(q: Result<&2,&2,Cut,HQ>,+offset: U32) -> Result<&2,&2,Cut,U32>:
  match q:
    case Fail{c}: Fail{c}
    case Done{v}:
      shift = U32.to_nat(((offset .&. 3) * 8 : U32))
      byte_coord(select_word((U32.shrn(offset,2n) .&. 3 : U32),v),shift)

def byte_in_range(ok: Bool,ls: Lanes,k: HQ,+offset: U32) -> Result<&2,&2,Cut,U32>:
  match ok:
    case False{}: Fail{BadIndex{}}
    case True{}: decode_byte(lane_read(ls,U32.shrn(offset,4n),k),offset)

def resident_byte(s: Result<&2,&2,Cut,Slot>,+offset: U32) -> Result<&2,&2,Cut,U32>:
  match s:
    case Fail{c}: Fail{c}
    case Done{Vacant{_}}: Fail{Missing{}}
    case Done{Resident{_,_,n,k,ls}}: byte_in_range(U32.is_lt(offset,n),ls,k,offset)

def read_byte(bank: HQBank,cap: Capability,offset: U32) -> Result<&2,&2,Cut,U32>:
  resident_byte(access(bank,cap,True{}),offset)

def frame_operand(original: Bool,pair: Result<&2,&2,Cut,FrameProducts>) -> HQ:
  match pair:
    case Fail{c}: failed_hq(c)
    case Done{FrameProducts{p,q}}: Bool.pick(HQ,original,p,q)

def mul_in_frame(frame: HQ,left: HQ,right: HQ) -> HQ:
  frame_operand(True{},paired_mul(frame,left,right))

def rotated_mul(frame: HQ,left: HQ,right: HQ) -> HQ:
  frame_operand(False{},paired_mul(frame,left,right))
