import Base
import bend-lawful-stdlib@0.1.0.0/src/nat.bend as NatLaw
import bend-lawful-stdlib@0.1.0.0/src/sorted.bend as Sorted

# ==============================================================================
# 1. Canonical Signed Integers & Exact Euclidean GCD
# ==============================================================================

type SInt is Data:
  Pos{n: Nat}
  NegS{n: Nat}

def Math.gcd_go(fuel: Nat, a: Nat, b: Nat) -> Nat:
  match fuel b:
    case 0n _:
      a
    case 1n+f 0n:
      a
    case 1n+f 1n+(+bp):
      Math.gcd_go(f, 1n+bp, Nat.mod(a, 1n+bp))

def Math.gcd(a: Nat, +b: Nat) -> Nat:
  Math.gcd_go(b, a, b)

def Math.gcd_pair(g: Nat, n: Nat) -> Nat:
  match g n:
    case 0n x:
      x
    case x 0n:
      x
    case 1n+gp 1n+np:
      Math.gcd(1n+gp, 1n+np)

def Math.nz_div(g: Nat) -> Nat:
  match g:
    case 0n:
      1n
    case 1n+gp:
      1n+gp

def Maybe.alt(-A: Data, a: Maybe<&2, A>, b: Maybe<&2, A>) -> Maybe<&2, A>:
  match a:
    case Some{v}:
      Some{v}
    case None{}:
      b

def SInt.neg_nat(n: Nat) -> SInt:
  match n:
    case 0n:
      Pos{0n}
    case 1n+p:
      NegS{p}

def SInt.abs_nat(x: SInt) -> Nat:
  match x:
    case Pos{n}:
      n
    case NegS{n}:
      1n+n

def SInt.is_zero(x: SInt) -> Bool:
  match x:
    case Pos{n}:
      Nat.is_eq(n, 0n)
    case NegS{_}:
      False{}

def SInt.is_pos(x: SInt) -> Bool:
  match x:
    case Pos{1n+_}:
      True{}
    case _:
      False{}

def SInt.is_neg(x: SInt) -> Bool:
  match x:
    case NegS{_}:
      True{}
    case _:
      False{}

def SInt.is_eq(a: SInt, b: SInt) -> Bool:
  match a b:
    case Pos{x} Pos{y}:
      Nat.is_eq(x, y)
    case NegS{x} NegS{y}:
      Nat.is_eq(x, y)
    case _ _:
      False{}

def SInt.neg(x: SInt) -> SInt:
  match x:
    case Pos{n}:
      SInt.neg_nat(n)
    case NegS{n}:
      Pos{1n+n}

def SInt.diff_nat(a: Nat, b: Nat) -> SInt:
  match a b:
    case 0n 0n:
      Pos{0n}
    case 0n 1n+bp:
      NegS{bp}
    case 1n+ap 0n:
      Pos{1n+ap}
    case 1n+ap 1n+bp:
      SInt.diff_nat(ap, bp)

def SInt.add(a: SInt, b: SInt) -> SInt:
  match a b:
    case Pos{x} Pos{y}:
      Pos{Nat.add(x, y)}
    case NegS{x} NegS{y}:
      NegS{1n+Nat.add(x, y)}
    case Pos{x} NegS{y}:
      SInt.diff_nat(x, 1n+y)
    case NegS{x} Pos{y}:
      SInt.diff_nat(y, 1n+x)

def SInt.sub(a: SInt, b: SInt) -> SInt:
  SInt.add(a, SInt.neg(b))

def SInt.mul(a: SInt, b: SInt) -> SInt:
  match a b:
    case Pos{x} Pos{y}:
      Pos{Nat.mul(x, y)}
    case NegS{x} NegS{y}:
      Pos{Nat.mul(1n+x, 1n+y)}
    case Pos{x} NegS{y}:
      SInt.neg_nat(Nat.mul(x, 1n+y))
    case NegS{x} Pos{y}:
      SInt.neg_nat(Nat.mul(1n+x, y))

def SInt.div_nat(x: SInt, +g: Nat) -> SInt:
  match x:
    case Pos{n}:
      Pos{Nat.div(n, g)}
    case NegS{n}:
      SInt.neg_nat(Nat.div(1n+n, g))

def SInt.show(x: SInt) -> String:
  match x:
    case Pos{n}:
      Nat.show(n)
    case NegS{n}:
      "-" ++ Nat.show(1n+n)

# ==============================================================================
# 2. Primality Gate
# ==============================================================================

def Prime.no_div(rem: Nat, +n: Nat, +d: Nat) -> Bool:
  match rem:
    case 0n:
      True{}
    case 1n+r:
      Nat.is_ne(Nat.mod(n, d), 0n) && Prime.no_div(r, n, 1n+d)

def Prime.check(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      match p:
        case 0n:
          False{}
        case 1n+(+q):
          Prime.no_div(q, 2n+q, 2n)

# ==============================================================================
# 3. Discrete Law of N (Spins, Directions, Births, Tallies, Isomorphism Run)
# ==============================================================================

type Spin is Data:
  Up{}
  Down{}
  Still{}

def Spin.mul(a: Spin, b: Spin) -> Spin:
  match a:
    case Up{}:
      b
    case Down{}:
      match b:
        case Up{}:
          Down{}
        case Down{}:
          Up{}
        case Still{}:
          Still{}
    case Still{}:
      Still{}

def Spin.to_sint(s: Spin) -> SInt:
  match s:
    case Up{}:
      Pos{1n}
    case Down{}:
      NegS{0n}
    case Still{}:
      Pos{0n}

type Dir is Data:
  Q0{}
  Q1{}
  Q2{}
  Q3{}

def Dir.turn(d: Dir) -> Dir:
  match d:
    case Q0{}:
      Q1{}
    case Q1{}:
      Q2{}
    case Q2{}:
      Q3{}
    case Q3{}:
      Q0{}

def Dir.opp(d: Dir) -> Dir:
  match d:
    case Q0{}:
      Q2{}
    case Q1{}:
      Q3{}
    case Q2{}:
      Q0{}
    case Q3{}:
      Q1{}

type Ball is Data:
  B{dir: Dir, arrow: Spin}

type Isomorph is Data:
  I{time: Nat, spin: Spin, force: SInt, balls: List<&2, Ball>}

type Run is Data:
  BigBang{}
  Tick{before: Run, now: Isomorph}

def Births.home(bs: List<&2, Nat>, +n: Nat) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{b, rest}:
      Nat.is_eq(Nat.mod(n, b), 0n) || Births.home(rest, n)

def Births.next(+n: Nat, +bs: List<&2, Nat>) -> List<&2, Nat>:
  Bool.pick(List<&2, Nat>, Births.home(bs, n), bs, List.append(&2, Nat, bs, [n]))

def Births(t: Nat) -> List<&2, Nat>:
  match t:
    case 0n:
      Nil{}
    case 1n+p:
      match p:
        case 0n:
          Nil{}
        case 1n+(+q):
          Births.next(2n+q, Births(1n+q))

def Local(+t: Nat, +b: Nat) -> Spin:
  Bool.pick(Spin, Nat.is_eq(Nat.mod(t, b), 0n),
    Bool.pick(Spin, Nat.is_eq(Nat.mod(Nat.div(t, b), b), 0n), Still{}, Down{}),
    Up{})

def Spin.of(bs: List<&2, Nat>, +t: Nat) -> Spin:
  match bs:
    case Nil{}:
      Up{}
    case Con{b, rest}:
      Spin.mul(Local(t, b), Spin.of(rest, t))

def Spin.at(+t: Nat) -> Spin:
  Spin.of(Births(t), t)

def Balls.of(bs: List<&2, Nat>, +t: Nat, +d: Dir) -> List<&2, Ball>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      B{d, Local(t, b)} <> Balls.of(rest, t, Dir.turn(d))

def Balls.at(+t: Nat) -> List<&2, Ball>:
  B{Q0{}, Up{}} <> Balls.of(Births(t), t, Q1{})

def Balls.sign(bs: List<&2, Ball>) -> Spin:
  match bs:
    case Nil{}:
      Up{}
    case Con{B{_, a}, rest}:
      Spin.mul(a, Balls.sign(rest))

def Tally(n: Nat, +bs: List<&2, Nat>) -> SInt:
  match n:
    case 0n:
      Pos{0n}
    case 1n+(+p):
      SInt.add(Tally(p, bs), Spin.to_sint(Spin.of(bs, 1n+p)))

def Force.at(t: Nat) -> SInt:
  match t:
    case 0n:
      Pos{0n}
    case 1n+(+p):
      SInt.add(Force.at(p), Spin.to_sint(Spin.at(1n+p)))

def Run.len(r: Run) -> Nat:
  match r:
    case BigBang{}:
      0n
    case Tick{before, _}:
      1n+Run.len(before)

def Run.force(r: Run) -> SInt:
  match r:
    case BigBang{}:
      Pos{0n}
    case Tick{_, I{_, _, f, _}}:
      f

def Run.next(+r: Run) -> Isomorph:
  +t = {1n+Run.len(r) : Nat}
  +s = {Spin.at(t) : Spin}
  I{t, s, SInt.add(Run.force(r), Spin.to_sint(s)), Balls.at(t)}

def Run.at(t: Nat) -> Run:
  match t:
    case 0n:
      BigBang{}
    case 1n+p:
      +b = {Run.at(p) : Run}
      Tick{b, Run.next(b)}

def Iso(r: Run) -> Type:
  match r:
    case BigBang{}:
      Unit
    case Tick{+before, now}:
      Iso(before) & {now == Run.next(before) : Isomorph}

# ==============================================================================
# 4. Confirmed FTN Syntax Tree (`↑`/`↓`, Sequential Chains, Scoped Blocks)
# ==============================================================================

type PVar is Data:
  PV_P{}
  PV_Q{}
  PV_R{}

type SVar is Data:
  SV_T{}
  SV_U{}
  SV_V{}
  SV_X{}
  SV_Y{}
  SV_A{}
  SV_B{}
  SV_C{}

def PVar.id(v: PVar) -> Nat:
  match v:
    case PV_P{}:
      0n
    case PV_Q{}:
      1n
    case PV_R{}:
      2n

def SVar.id(v: SVar) -> Nat:
  match v:
    case SV_T{}:
      3n
    case SV_U{}:
      4n
    case SV_V{}:
      5n
    case SV_X{}:
      6n
    case SV_Y{}:
      7n
    case SV_A{}:
      8n
    case SV_B{}:
      9n
    case SV_C{}:
      10n

type Base is Data:
  EpsB{}
  PrimeLitB{p: Nat}
  PrimeVarB{v: PVar}

def Base.same_tag(a: Base, b: Base) -> Bool:
  match a b:
    case EpsB{} EpsB{}:
      True{}
    case PrimeLitB{x} PrimeLitB{y}:
      Nat.is_eq(x, y)
    case PrimeVarB{x} PrimeVarB{y}:
      Nat.is_eq(PVar.id(x), PVar.id(y))
    case _ _:
      False{}

type Arrow is Data:
  UpA{}
  DownA{}

def Arrow.flip(a: Arrow) -> Arrow:
  match a:
    case UpA{}:
      DownA{}
    case DownA{}:
      UpA{}

type AmtAtom is Data:
  NumAmt{n: Nat}
  PrimeAmt{v: PVar}
  VarAmt{v: SVar}

type Denom is Data:
  NatDen{d: Nat}
  PrimeDen{v: PVar}

type TurnArg is Data:
  BareTau{}
  AtomTau{x: AmtAtom}
  FracTau{x: AmtAtom, d: Denom}

type Power is Data:
  Pow{base: Base, arrow: Arrow, arg: TurnArg}

def Power.base_of(p: Power) -> Base:
  match p:
    case Pow{b, _, _}:
      b

type EqStmt is Data:
  EqS{lhs: List<&2, Power>, rhs: List<&2, Power>}

# ==============================================================================
# 5. Canonical Multivariate Polynomials & Reduced Rational Forms
# ==============================================================================

type Mono is Data:
  M{coef: SInt, vars: List<&2, Nat>}

def Vars.insert(xs: List<&2, Nat>, +v: Nat) -> List<&2, Nat>:
  Sorted.insert(~Nat, ~NatLaw.ord(), v, xs)

def Vars.merge(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  Sorted.sort(~Nat, ~NatLaw.ord(), List.append(&2, Nat, xs, ys))

def Vars.cmp_pick(c: Cmp, rec: Cmp) -> Cmp:
  match c:
    case LT{}:
      LT{}
    case GT{}:
      GT{}
    case EQ{}:
      rec

def Vars.cmp(xs: List<&2, Nat>, ys: List<&2, Nat>) -> Cmp:
  match xs ys:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} Con{_, _}:
      LT{}
    case Con{_, _} Nil{}:
      GT{}
    case Con{+x, xt} Con{+y, yt}:
      Vars.cmp_pick(Nat.cmp(x, y), Vars.cmp(xt, yt))

def Vars.is_eq(xs: List<&2, Nat>, ys: List<&2, Nat>) -> Bool:
  Cmp.is_eq(Vars.cmp(xs, ys))

def Vars.contains(xs: List<&2, Nat>, +target: Nat) -> Bool:
  List.contains(~Nat, ~Nat.is_eq, xs, target)

def Vars.remove_if_present(xs: List<&2, Nat>, +target: Nat) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+h, +t}:
      Bool.pick(List<&2, Nat>, Nat.is_eq(h, target), t, h <> Vars.remove_if_present(t, target))

def Vars.diff_list(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match ys:
    case Nil{}:
      xs
    case Con{y, rest}:
      Vars.remove_if_present(Vars.diff_list(xs, rest), y)

def Vars.remove_one(vs: List<&2, Nat>, +target: Nat) -> Maybe<&2, List<&2, Nat>>:
  match vs:
    case Nil{}:
      None{}
    case Con{+h, +t}:
      Bool.pick(Maybe<&2, List<&2, Nat>>, Nat.is_eq(h, target),
        Some{t},
        Maybe.map(&2, List<&2, Nat>, List<&2, Nat>, rest => h <> rest, Vars.remove_one(t, target)))

def Vars.split_pvars_step(+v: Nat, res: List<&2, Nat> & List<&2, Nat>) -> List<&2, Nat> & List<&2, Nat>:
  (+pv, +sv) = res
  Bool.pick(List<&2, Nat> & List<&2, Nat>, Nat.is_lt(v, 3n), (v <> pv, sv), (pv, v <> sv))

def Vars.split_pvars(vs: List<&2, Nat>) -> List<&2, Nat> & List<&2, Nat>:
  match vs:
    case Nil{}:
      (Nil{}, Nil{})
    case Con{v, rest}:
      Vars.split_pvars_step(v, Vars.split_pvars(rest))

def Mono.neg(m: Mono) -> Mono:
  match m:
    case M{c, vs}:
      M{SInt.neg(c), vs}

def Mono.mul(a: Mono, b: Mono) -> Mono:
  match a b:
    case M{c1, v1} M{c2, v2}:
      M{SInt.mul(c1, c2), Vars.merge(v1, v2)}

def Poly.const(+c: SInt) -> List<&2, Mono>:
  Bool.pick(List<&2, Mono>, SInt.is_zero(c), Nil{}, [M{c, Nil{}}])

def Poly.var(v: Nat) -> List<&2, Mono>:
  [M{Pos{1n}, [v]}]

def Poly.is_zero(p: List<&2, Mono>) -> Bool:
  List.is_empty(&2, Mono, p)

def Poly.neg(p: List<&2, Mono>) -> List<&2, Mono>:
  List.foldr(~&2, ~Mono, ~List<&2, Mono>, ~(m => acc => Mono.neg(m) <> acc), p, Nil{})

def Poly.insert_pick(cmp: Cmp, m: Mono, h: Mono, +rest: List<&2, Mono>, rec: List<&2, Mono>) -> List<&2, Mono>:
  match cmp m h:
    case LT{} mv hv:
      mv <> (hv <> rest)
    case GT{} _ hv:
      hv <> rec
    case EQ{} M{mc, mvs} M{hc, _}:
      +sc = {SInt.add(mc, hc) : SInt}
      Bool.pick(List<&2, Mono>, SInt.is_zero(sc), rest, M{sc, mvs} <> rest)

def Poly.insert_go(p: List<&2, Mono>, +m: Mono) -> List<&2, Mono>:
  match p m:
    case Nil{} mv:
      [mv]
    case Con{M{+hc, +hvs}, +rest} M{+mc, +mvs}:
      Poly.insert_pick(Vars.cmp(mvs, hvs), M{mc, mvs}, M{hc, hvs}, rest, Poly.insert_go(rest, M{mc, mvs}))

def Poly.insert_mono(+p: List<&2, Mono>, m: Mono) -> List<&2, Mono>:
  match m:
    case M{+mc, +mvs}:
      Bool.pick(List<&2, Mono>, SInt.is_zero(mc), p, Poly.insert_go(p, M{mc, mvs}))

def Poly.add(a: List<&2, Mono>, b: List<&2, Mono>) -> List<&2, Mono>:
  match a:
    case Nil{}:
      b
    case Con{m, rest}:
      Poly.insert_mono(Poly.add(rest, b), m)

def Poly.sub(a: List<&2, Mono>, b: List<&2, Mono>) -> List<&2, Mono>:
  Poly.add(a, Poly.neg(b))

def Poly.scale_mono(p: List<&2, Mono>, +m: Mono) -> List<&2, Mono>:
  match p:
    case Nil{}:
      Nil{}
    case Con{hm, rest}:
      Poly.insert_mono(Poly.scale_mono(rest, m), Mono.mul(m, hm))

def Poly.mul(a: List<&2, Mono>, +b: List<&2, Mono>) -> List<&2, Mono>:
  match a:
    case Nil{}:
      Nil{}
    case Con{m, rest}:
      Poly.add(Poly.scale_mono(b, m), Poly.mul(rest, b))

def Poly.is_eq(a: List<&2, Mono>, b: List<&2, Mono>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{M{c1, v1}, r1} Con{M{c2, v2}, r2}:
      SInt.is_eq(c1, c2) && Vars.is_eq(v1, v2) && Poly.is_eq(r1, r2)
    case _ _:
      False{}

def Poly.is_all_pos_go(p: List<&2, Mono>) -> Bool:
  match p:
    case Nil{}:
      True{}
    case Con{M{c, _}, rest}:
      SInt.is_pos(c) && Poly.is_all_pos_go(rest)

def Poly.is_all_pos(p: List<&2, Mono>) -> Bool:
  match p:
    case Nil{}:
      False{}
    case Con{M{c, _}, rest}:
      SInt.is_pos(c) && Poly.is_all_pos_go(rest)

def Poly.is_all_neg_go(p: List<&2, Mono>) -> Bool:
  match p:
    case Nil{}:
      True{}
    case Con{M{c, _}, rest}:
      SInt.is_neg(c) && Poly.is_all_neg_go(rest)

def Poly.is_all_neg(p: List<&2, Mono>) -> Bool:
  match p:
    case Nil{}:
      False{}
    case Con{M{c, _}, rest}:
      SInt.is_neg(c) && Poly.is_all_neg_go(rest)

def Poly.gcd_nat(p: List<&2, Mono>) -> Nat:
  match p:
    case Nil{}:
      0n
    case Con{M{c, _}, rest}:
      Math.gcd_pair(SInt.abs_nat(c), Poly.gcd_nat(rest))

def Poly.div_nat(p: List<&2, Mono>, +g: Nat) -> List<&2, Mono>:
  match p:
    case Nil{}:
      Nil{}
    case Con{M{c, vs}, rest}:
      Poly.insert_mono(Poly.div_nat(rest, g), M{SInt.div_nat(c, g), vs})

def Poly.has_var_any(p: List<&2, Mono>, +v: Nat) -> Bool:
  match p:
    case Nil{}:
      False{}
    case Con{M{_, vs}, rest}:
      Vars.contains(vs, v) || Poly.has_var_any(rest, v)

def Poly.has_var_every_go(p: List<&2, Mono>, +v: Nat) -> Bool:
  match p:
    case Nil{}:
      True{}
    case Con{M{_, vs}, rest}:
      Vars.contains(vs, v) && Poly.has_var_every_go(rest, v)

def Poly.has_var_every(p: List<&2, Mono>, +v: Nat) -> Bool:
  match p:
    case Nil{}:
      False{}
    case Con{M{_, vs}, rest}:
      Vars.contains(vs, v) && Poly.has_var_every_go(rest, v)

def Poly.div_var_every(p: List<&2, Mono>, +v: Nat) -> List<&2, Mono>:
  match p:
    case Nil{}:
      Nil{}
    case Con{M{c, vs}, rest}:
      Poly.insert_mono(Poly.div_var_every(rest, v), M{c, Vars.remove_if_present(vs, v)})

type RatPoly is Data:
  RP{num: List<&2, Mono>, den_nat: Nat, den_pvars: List<&2, Nat>}

def RatPoly.num_of(rp: RatPoly) -> List<&2, Mono>:
  match rp:
    case RP{n, _, _}:
      n

def RatPoly.cancel_pvars_step(+pv: Nat, res: List<&2, Mono> & List<&2, Nat>) -> List<&2, Mono> & List<&2, Nat>:
  (+n2, +dp2) = res
  Bool.pick(List<&2, Mono> & List<&2, Nat>,
    Poly.has_var_every(n2, pv),
    (Poly.div_var_every(n2, pv), dp2),
    (n2, pv <> dp2))

def RatPoly.cancel_pvars(n: List<&2, Mono>, dp: List<&2, Nat>) -> List<&2, Mono> & List<&2, Nat>:
  match dp:
    case Nil{}:
      (n, Nil{})
    case Con{pv, rest}:
      RatPoly.cancel_pvars_step(pv, RatPoly.cancel_pvars(n, rest))

def RatPoly.norm_cancelled(+dn: Nat, res: List<&2, Mono> & List<&2, Nat>) -> RatPoly:
  (+n2, dp2) = res
  +g = {Math.nz_div(Math.gcd_pair(Poly.gcd_nat(n2), dn)) : Nat}
  RP{Poly.div_nat(n2, g), Nat.div(dn, g), dp2}

def RatPoly.norm(rp: RatPoly) -> RatPoly:
  match rp:
    case RP{Nil{}, _, _}:
      RP{Nil{}, 1n, Nil{}}
    case RP{Con{m, rest}, dn, dp}:
      RatPoly.norm_cancelled(dn, RatPoly.cancel_pvars(Con{m, rest}, dp))

def RatPoly.neg(rp: RatPoly) -> RatPoly:
  match rp:
    case RP{n, dn, dp}:
      RP{Poly.neg(n), dn, dp}

def RatPoly.add(a: RatPoly, b: RatPoly) -> RatPoly:
  match a b:
    case RP{na, +dna, +dpa} RP{nb, +dnb, +dpb}:
      +g = {Math.nz_div(Math.gcd_pair(dna, dnb)) : Nat}
      +ma = {Nat.div(dnb, g) : Nat}
      +mb = {Nat.div(dna, g) : Nat}
      +extra_a = {Vars.diff_list(dpb, dpa) : List<&2, Nat>}
      +extra_b = {Vars.diff_list(dpa, dpb) : List<&2, Nat>}
      +num = {Poly.add(Poly.scale_mono(na, M{Pos{ma}, extra_a}), Poly.scale_mono(nb, M{Pos{mb}, extra_b})) : List<&2, Mono>}
      RatPoly.norm(RP{num, Nat.mul(dna, ma), Vars.merge(dpa, extra_a)})

def AmtAtom.to_poly(x: AmtAtom) -> List<&2, Mono>:
  match x:
    case NumAmt{n}:
      Poly.const(Pos{n})
    case PrimeAmt{v}:
      Poly.var(PVar.id(v))
    case VarAmt{v}:
      Poly.var(SVar.id(v))

def TurnArg.to_rat(arg: TurnArg) -> RatPoly:
  match arg:
    case BareTau{}:
      RP{Poly.const(Pos{1n}), 1n, Nil{}}
    case AtomTau{x}:
      RP{AmtAtom.to_poly(x), 1n, Nil{}}
    case FracTau{x, NatDen{d}}:
      RatPoly.norm(RP{AmtAtom.to_poly(x), d, Nil{}})
    case FracTau{x, PrimeDen{v}}:
      RatPoly.norm(RP{AmtAtom.to_poly(x), 1n, [PVar.id(v)]})

def Arrow.apply_rat(arr: Arrow, rp: RatPoly) -> RatPoly:
  match arr:
    case UpA{}:
      rp
    case DownA{}:
      RatPoly.neg(rp)

def Base.apply_rat(b: Base, rp: RatPoly) -> RatPoly:
  match b rp:
    case EpsB{} r:
      r
    case PrimeLitB{p} RP{n, dn, dp}:
      RatPoly.norm(RP{Poly.scale_mono(n, M{Pos{p}, Nil{}}), dn, dp})
    case PrimeVarB{v} RP{n, dn, dp}:
      RatPoly.norm(RP{Poly.scale_mono(n, M{Pos{1n}, [PVar.id(v)]}), dn, dp})

def Power.to_rat(p: Power) -> RatPoly:
  match p:
    case Pow{b, arr, arg}:
      Base.apply_rat(b, Arrow.apply_rat(arr, TurnArg.to_rat(arg)))

def Chain.to_rat(ps: List<&2, Power>) -> RatPoly:
  match ps:
    case Nil{}:
      RP{Nil{}, 1n, Nil{}}
    case Con{p, rest}:
      RatPoly.add(Power.to_rat(p), Chain.to_rat(rest))

def EqStmt.diff_rat(s: EqStmt) -> RatPoly:
  match s:
    case EqS{lhs, rhs}:
      RatPoly.add(Chain.to_rat(lhs), RatPoly.neg(Chain.to_rat(rhs)))

def EqStmt.num_poly(s: EqStmt) -> List<&2, Mono>:
  RatPoly.num_of(EqStmt.diff_rat(s))

def EqStmt.check_single(s: EqStmt) -> Bool:
  Poly.is_zero(EqStmt.num_poly(s))

def Power.dist_eq(a: Power, b: Power) -> Bool:
  EqStmt.check_single(EqS{[a], [b]})

# ==============================================================================
# 6. Exact Premise Satisfiability Over PrimeBase & Positive ForwardAmount
#    (Gauss-Jordan RREF + Fast Witness + Exact Fourier-Motzkin Elimination)
# ==============================================================================

def Polys.has_var(ps: List<&2, List<&2, Mono>>, +v: Nat) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{p, rest}:
      Poly.has_var_any(p, v) || Polys.has_var(rest, v)

def Polys.filter_vars(cands: List<&2, Nat>, +ps: List<&2, List<&2, Mono>>) -> List<&2, Nat>:
  match cands:
    case Nil{}:
      Nil{}
    case Con{+v, rest}:
      +rec = {Polys.filter_vars(rest, ps) : List<&2, Nat>}
      Bool.pick(List<&2, Nat>, Polys.has_var(ps, v), v <> rec, rec)

def NatList.add_unique(+xs: List<&2, Nat>, +n: Nat) -> List<&2, Nat>:
  Bool.pick(List<&2, Nat>, List.contains(~Nat, ~Nat.is_eq, xs, n), xs, List.append(&2, Nat, xs, [n]))

def Prime.add_upto(k: Nat, +acc: List<&2, Nat>) -> List<&2, Nat>:
  match k:
    case 0n:
      acc
    case 1n+(+kp):
      +rec = {Prime.add_upto(kp, acc) : List<&2, Nat>}
      Bool.pick(List<&2, Nat>, Prime.check(1n+kp), NatList.add_unique(rec, 1n+kp), rec)

type FactorState is Data:
  FS{n: Nat, d: Nat, acc: List<&2, Nat>}

def Prime.factors_step(+n: Nat, +d: Nat, +acc: List<&2, Nat>) -> FactorState:
  +stop = {Nat.is_lt(n, 2n) || Nat.is_gt(Nat.mul(d, d), n) : Bool}
  +div_ok = {Nat.is_ge(n, 2n) && Nat.is_le(Nat.mul(d, d), n) && Nat.is_eq(Nat.mod(n, d), 0n) : Bool}
  Bool.pick(FactorState,
    stop,
    FS{1n, d, Bool.pick(List<&2, Nat>, Prime.check(n), NatList.add_unique(acc, n), acc)},
    Bool.pick(FactorState,
      div_ok,
      FS{Nat.div(n, d), d, Bool.pick(List<&2, Nat>, Prime.check(d), NatList.add_unique(acc, d), acc)},
      FS{n, 1n+d, acc}))

def Prime.factors_unpack(fuel: Nat, st: FactorState) -> List<&2, Nat>:
  match fuel st:
    case 0n FS{+n, _, +acc}:
      Bool.pick(List<&2, Nat>, Prime.check(n), NatList.add_unique(acc, n), acc)
    case 1n+f FS{n, d, acc}:
      Prime.factors_unpack(f, Prime.factors_step(n, d, acc))

def Prime.cands_from_const_if(gt7: Bool, +a0: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match gt7:
    case False{}:
      acc
    case True{}:
      Prime.factors_unpack(64n, FS{a0, 2n, Prime.add_upto(Nat.min(a0, 47n), acc)})

def Prime.cand_from_poly(p: List<&2, Mono>, +acc: List<&2, Nat>) -> List<&2, Nat>:
  match p:
    case Con{M{+c0, Nil{}}, Con{M{+c1, Con{+pv, Nil{}}}, Nil{}}}:
      +opp = {SInt.is_neg(SInt.mul(c0, c1)) : Bool}
      +a0 = {SInt.abs_nat(c0) : Nat}
      +a1 = {Math.nz_div(SInt.abs_nat(c1)) : Nat}
      +q = {Nat.div(a0, a1) : Nat}
      +acc1 = {Bool.pick(List<&2, Nat>,
        Nat.is_lt(pv, 3n) && opp && Nat.is_eq(Nat.mod(a0, a1), 0n) && Prime.check(q),
        NatList.add_unique(acc, q),
        acc) : List<&2, Nat>}
      Prime.cands_from_const_if(Nat.is_gt(a0, 7n), a0, acc1)
    case Con{M{+c0, Nil{}}, _}:
      +a0 = {SInt.abs_nat(c0) : Nat}
      Prime.cands_from_const_if(Nat.is_gt(a0, 7n), a0, acc)
    case _:
      acc

def Prime.extract_cands(ps: List<&2, List<&2, Mono>>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match ps:
    case Nil{}:
      acc
    case Con{p, rest}:
      Prime.extract_cands(rest, Prime.cand_from_poly(p, acc))

type PTriple is Data:
  PT{vp: Nat, vq: Nat, vr: Nat}

def PTriple.build_r(+vp: Nat, +vq: Nat, rs: List<&2, Nat>) -> List<&2, PTriple>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{vr, rest}:
      PT{vp, vq, vr} <> PTriple.build_r(vp, vq, rest)

def PTriple.build_qr(+vp: Nat, qs: List<&2, Nat>, +rs: List<&2, Nat>) -> List<&2, PTriple>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{vq, rest}:
      List.append(&2, PTriple, PTriple.build_r(vp, vq, rs), PTriple.build_qr(vp, rest, rs))

def PTriple.build_all(ps: List<&2, Nat>, +qs: List<&2, Nat>, +rs: List<&2, Nat>) -> List<&2, PTriple>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{vp, rest}:
      List.append(&2, PTriple, PTriple.build_qr(vp, qs, rs), PTriple.build_all(rest, qs, rs))

def Eval.pvar_val(v: Nat, vp: Nat, vq: Nat, vr: Nat) -> Nat:
  match v:
    case 0n:
      vp
    case 1n+m:
      match m:
        case 0n:
          vq
        case _:
          vr

def Eval.mono_primes_step(+v: Nat, +vp: Nat, +vq: Nat, +vr: Nat, res: Nat & Maybe<&2, Nat>) -> Nat & Maybe<&2, Nat>:
  (+prod, +msv) = res
  Bool.pick(Nat & Maybe<&2, Nat>,
    Nat.is_lt(v, 3n),
    (Nat.mul(Eval.pvar_val(v, vp, vq, vr), prod), msv),
    (prod, Some{v}))

def Eval.mono_primes(vs: List<&2, Nat>, +vp: Nat, +vq: Nat, +vr: Nat) -> Nat & Maybe<&2, Nat>:
  match vs:
    case Nil{}:
      (1n, None{})
    case Con{v, rest}:
      Eval.mono_primes_step(v, vp, vq, vr, Eval.mono_primes(rest, vp, vq, vr))

def SIntList.zeros(k: Nat) -> List<&2, SInt>:
  match k:
    case 0n:
      Nil{}
    case 1n+kp:
      Pos{0n} <> SIntList.zeros(kp)

def SIntList.unit(k: Nat, idx: Nat) -> List<&2, SInt>:
  match k:
    case 0n:
      Nil{}
    case 1n+kp:
      match idx:
        case 0n:
          Pos{1n} <> SIntList.zeros(kp)
        case 1n+ip:
          Pos{0n} <> SIntList.unit(kp, ip)

def SIntList.get(xs: List<&2, SInt>, idx: Nat) -> SInt:
  match xs idx:
    case Nil{} _:
      Pos{0n}
    case Con{h, _} 0n:
      h
    case Con{_, t} 1n+ip:
      SIntList.get(t, ip)

def SIntList.add_at(xs: List<&2, SInt>, svs: List<&2, Nat>, +sv: Nat, +delta: SInt) -> List<&2, SInt>:
  match xs svs:
    case Nil{} _:
      Nil{}
    case xs2 Nil{}:
      xs2
    case Con{+c, +ct} Con{v, vt}:
      Bool.pick(List<&2, SInt>,
        Nat.is_eq(v, sv),
        SInt.add(c, delta) <> ct,
        c <> SIntList.add_at(ct, vt, sv, delta))

def SIntList.gcd_nat(xs: List<&2, SInt>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      Math.gcd_pair(SInt.abs_nat(x), SIntList.gcd_nat(rest))

def SIntList.div_nat(xs: List<&2, SInt>, +g: Nat) -> List<&2, SInt>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      SInt.div_nat(x, g) <> SIntList.div_nat(rest, g)

def SIntList.neg(xs: List<&2, SInt>) -> List<&2, SInt>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      SInt.neg(x) <> SIntList.neg(rest)

def SIntList.comb(xs: List<&2, SInt>, ys: List<&2, SInt>, +mx: SInt, +my: SInt) -> List<&2, SInt>:
  match xs ys:
    case Con{x, xt} Con{y, yt}:
      SInt.sub(SInt.mul(mx, x), SInt.mul(my, y)) <> SIntList.comb(xt, yt, mx, my)
    case _ _:
      Nil{}

def SIntList.lin_pos(xs: List<&2, SInt>, ys: List<&2, SInt>, +mx: SInt, +my: SInt) -> List<&2, SInt>:
  match xs ys:
    case Con{x, xt} Con{y, yt}:
      SInt.add(SInt.mul(mx, x), SInt.mul(my, y)) <> SIntList.lin_pos(xt, yt, mx, my)
    case _ _:
      Nil{}

def SIntList.is_eq(xs: List<&2, SInt>, ys: List<&2, SInt>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{x, xt} Con{y, yt}:
      SInt.is_eq(x, y) && SIntList.is_eq(xt, yt)
    case _ _:
      False{}

type LinVec is Data:
  LV{coeffs: List<&2, SInt>, cval: SInt}

def LinVec.norm(lv: LinVec) -> LinVec:
  match lv:
    case LV{+cs, +c0}:
      +g = {Math.nz_div(Math.gcd_pair(SInt.abs_nat(c0), SIntList.gcd_nat(cs))) : Nat}
      LV{SIntList.div_nat(cs, g), SInt.div_nat(c0, g)}

def LinVec.neg(lv: LinVec) -> LinVec:
  match lv:
    case LV{cs, c0}:
      LV{SIntList.neg(cs), SInt.neg(c0)}

def Eval.poly_to_linvec_add(c: SInt, pm: Nat & Maybe<&2, Nat>, +svs: List<&2, Nat>, cs: List<&2, SInt>, c0: SInt) -> List<&2, SInt> & SInt:
  match pm:
    case (pfac, None{}):
      (cs, SInt.add(c0, SInt.mul(c, Pos{pfac})))
    case (pfac, Some{sv}):
      (SIntList.add_at(cs, svs, sv, SInt.mul(c, Pos{pfac})), c0)

def Eval.poly_to_linvec_go(p: List<&2, Mono>, +svs: List<&2, Nat>, +vp: Nat, +vq: Nat, +vr: Nat, acc: List<&2, SInt> & SInt) -> LinVec:
  match p acc:
    case Nil{} Tuple{cs, c0}:
      LinVec.norm(LV{cs, c0})
    case Con{M{c, vs}, rest} Tuple{cs, c0}:
      Eval.poly_to_linvec_go(rest, svs, vp, vq, vr, Eval.poly_to_linvec_add(c, Eval.mono_primes(vs, vp, vq, vr), svs, cs, c0))

def Eval.poly_to_linvec(p: List<&2, Mono>, +svs: List<&2, Nat>, +vp: Nat, +vq: Nat, +vr: Nat) -> LinVec:
  Eval.poly_to_linvec_go(p, svs, vp, vq, vr, (SIntList.zeros(List.length(&2, Nat, svs)), Pos{0n}))

def Eval.polys_to_linvecs(ps: List<&2, List<&2, Mono>>, +svs: List<&2, Nat>, +vp: Nat, +vq: Nat, +vr: Nat) -> List<&2, LinVec>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Eval.poly_to_linvec(p, svs, vp, vq, vr) <> Eval.polys_to_linvecs(rest, svs, vp, vq, vr)

type PivRow is Data:
  PR{col: Nat, vec: LinVec}

def LinVec.orient_col(lv: LinVec, +col: Nat) -> LinVec:
  match lv:
    case LV{+cs, +c0}:
      Bool.pick(LinVec, SInt.is_neg(SIntList.get(cs, col)), LinVec.neg(LV{cs, c0}), LV{cs, c0})

type PivSplit is Data:
  PS{piv: LinVec, rest: List<&2, LinVec>}

def PivSplit.prepend(lv: LinVec, ps: PivSplit) -> PivSplit:
  match ps:
    case PS{p, r}:
      PS{p, lv <> r}

def RREF.pick_pivot_if(is_z: Bool, +cs: List<&2, SInt>, +c0: SInt, +rest: List<&2, LinVec>, +col: Nat, rec: Maybe<&2, PivSplit>) -> Maybe<&2, PivSplit>:
  match is_z:
    case False{}:
      Some{PS{LinVec.orient_col(LV{cs, c0}, col), rest}}
    case True{}:
      Maybe.map(&2, PivSplit, PivSplit,
        ps => PivSplit.prepend(LV{cs, c0}, ps),
        rec)

def RREF.pick_pivot(rows: List<&2, LinVec>, +col: Nat) -> Maybe<&2, PivSplit>:
  match rows:
    case Nil{}:
      None{}
    case Con{LV{+cs, +c0}, +rest}:
      RREF.pick_pivot_if(SInt.is_zero(SIntList.get(cs, col)), cs, c0, rest, col, RREF.pick_pivot(rest, col))

def LinVec.elim_with_if(is_z: Bool, tcs: List<&2, SInt>, tc0: SInt, pcs: List<&2, SInt>, pc0: SInt, +tc: SInt, +pc: SInt) -> LinVec:
  match is_z:
    case True{}:
      LV{tcs, tc0}
    case False{}:
      +g = {Math.nz_div(Math.gcd_pair(SInt.abs_nat(pc), SInt.abs_nat(tc))) : Nat}
      +mp = {SInt.div_nat(pc, g) : SInt}
      +mt = {SInt.div_nat(tc, g) : SInt}
      LinVec.norm(LV{SIntList.comb(tcs, pcs, mp, mt), SInt.sub(SInt.mul(mp, tc0), SInt.mul(mt, pc0))})

def LinVec.elim_with(target: LinVec, piv: LinVec, +col: Nat) -> LinVec:
  match target piv:
    case LV{+tcs, tc0} LV{+pcs, pc0}:
      +tc = {SIntList.get(tcs, col) : SInt}
      LinVec.elim_with_if(SInt.is_zero(tc), tcs, tc0, pcs, pc0, tc, SIntList.get(pcs, col))

def RREF.elim_rows(rows: List<&2, LinVec>, +piv: LinVec, +col: Nat) -> List<&2, LinVec>:
  match rows:
    case Nil{}:
      Nil{}
    case Con{r, rest}:
      LinVec.elim_with(r, piv, col) <> RREF.elim_rows(rest, piv, col)

def RREF.elim_pivs(pivs: List<&2, PivRow>, +piv: LinVec, +col: Nat) -> List<&2, PivRow>:
  match pivs:
    case Nil{}:
      Nil{}
    case Con{PR{pcol, pvec}, rest}:
      PR{pcol, LinVec.elim_with(pvec, piv, col)} <> RREF.elim_pivs(rest, piv, col)

type RREFState is Data:
  RS{unused: List<&2, LinVec>, pivs: List<&2, PivRow>, free_cols: List<&2, Nat>}

def RREF.step_mpiv(+col: Nat, unused: List<&2, LinVec>, pivs: List<&2, PivRow>, free_cols: List<&2, Nat>, mpiv: Maybe<&2, PivSplit>) -> RREFState:
  match mpiv:
    case None{}:
      RS{unused, pivs, List.append(&2, Nat, free_cols, [col])}
    case Some{PS{+piv, rest_unused}}:
      RS{RREF.elim_rows(rest_unused, piv, col), PR{col, piv} <> RREF.elim_pivs(pivs, piv, col), free_cols}

def RREF.step_col(+col: Nat, st: RREFState) -> RREFState:
  match st:
    case RS{+unused, pivs, free_cols}:
      RREF.step_mpiv(col, unused, pivs, free_cols, RREF.pick_pivot(unused, col))

def RREF.run(rem_cols: Nat, +col: Nat, st: RREFState) -> RREFState:
  match rem_cols:
    case 0n:
      st
    case 1n+rc:
      RREF.run(rc, 1n+col, RREF.step_col(col, st))

def RREF.unused_consistent(rows: List<&2, LinVec>) -> Bool:
  match rows:
    case Nil{}:
      True{}
    case Con{LV{_, c0}, rest}:
      SInt.is_zero(c0) && RREF.unused_consistent(rest)

def PivRow.sum_free_ones(cs: List<&2, SInt>, +idx: Nat, +pcol: Nat) -> SInt:
  match cs:
    case Nil{}:
      Pos{0n}
    case Con{c, rest}:
      +term = {Bool.pick(SInt, Nat.is_eq(idx, pcol), Pos{0n}, SInt.neg(c)) : SInt}
      SInt.add(term, PivRow.sum_free_ones(rest, 1n+idx, pcol))

def PivRow.fast_pos_all(pivs: List<&2, PivRow>) -> Bool:
  match pivs:
    case Nil{}:
      True{}
    case Con{PR{pcol, LV{cs, c0}}, rest}:
      SInt.is_pos(SInt.add(SInt.neg(c0), PivRow.sum_free_ones(cs, 0n, pcol))) && PivRow.fast_pos_all(rest)

type Ineq is Data:
  IQ{coeffs: List<&2, SInt>, cval: SInt}

def Ineq.norm(iq: Ineq) -> Ineq:
  match iq:
    case IQ{+cs, +c0}:
      +g = {Math.nz_div(Math.gcd_pair(SInt.abs_nat(c0), SIntList.gcd_nat(cs))) : Nat}
      IQ{SIntList.div_nat(cs, g), SInt.div_nat(c0, g)}

def Ineq.is_eq(a: Ineq, b: Ineq) -> Bool:
  match a b:
    case IQ{cs1, c1} IQ{cs2, c2}:
      SInt.is_eq(c1, c2) && SIntList.is_eq(cs1, cs2)

def Ineq.insert_unique(xs: List<&2, Ineq>, +iq: Ineq) -> List<&2, Ineq>:
  match xs:
    case Nil{}:
      [iq]
    case Con{+h, +rest}:
      Bool.pick(List<&2, Ineq>, Ineq.is_eq(h, iq), h <> rest, h <> Ineq.insert_unique(rest, iq))

def PivRow.neg_proj_free(+cs: List<&2, SInt>, free_cols: List<&2, Nat>) -> List<&2, SInt>:
  match free_cols:
    case Nil{}:
      Nil{}
    case Con{fc, rest}:
      SInt.neg(SIntList.get(cs, fc)) <> PivRow.neg_proj_free(cs, rest)

def FM.free_pos_ineqs(rem: Nat, +total: Nat, +idx: Nat) -> List<&2, Ineq>:
  match rem:
    case 0n:
      Nil{}
    case 1n+r:
      IQ{SIntList.unit(total, idx), Pos{0n}} <> FM.free_pos_ineqs(r, total, 1n+idx)

def FM.piv_ineqs(pivs: List<&2, PivRow>, +free_cols: List<&2, Nat>) -> List<&2, Ineq>:
  match pivs:
    case Nil{}:
      Nil{}
    case Con{PR{_, LV{cs, c0}}, rest}:
      Ineq.norm(IQ{PivRow.neg_proj_free(cs, free_cols), SInt.neg(c0)}) <> FM.piv_ineqs(rest, free_cols)

type HalfIneq is Data:
  HI{mag: Nat, tail: List<&2, SInt>, cval: SInt}

def FM.partition_nil(c0: SInt, res: List<&2, HalfIneq> & (List<&2, HalfIneq> & List<&2, Ineq>)) -> List<&2, HalfIneq> & (List<&2, HalfIneq> & List<&2, Ineq>):
  (ps, (ns, zs)) = res
  (ps, (ns, Ineq.insert_unique(zs, IQ{Nil{}, c0})))

def FM.partition_con(h: SInt, tl: List<&2, SInt>, c0: SInt, res: List<&2, HalfIneq> & (List<&2, HalfIneq> & List<&2, Ineq>)) -> List<&2, HalfIneq> & (List<&2, HalfIneq> & List<&2, Ineq>):
  match h res:
    case Pos{0n} Tuple{ps, Tuple{ns, zs}}:
      (ps, (ns, Ineq.insert_unique(zs, Ineq.norm(IQ{tl, c0}))))
    case Pos{1n+hp} Tuple{ps, Tuple{ns, zs}}:
      (HI{1n+hp, tl, c0} <> ps, (ns, zs))
    case NegS{hn} Tuple{ps, Tuple{ns, zs}}:
      (ps, (HI{1n+hn, tl, c0} <> ns, zs))

def FM.partition(iqs: List<&2, Ineq>) -> List<&2, HalfIneq> & (List<&2, HalfIneq> & List<&2, Ineq>):
  match iqs:
    case Nil{}:
      (Nil{}, (Nil{}, Nil{}))
    case Con{IQ{Nil{}, c0}, rest}:
      FM.partition_nil(c0, FM.partition(rest))
    case Con{IQ{Con{h, tl}, c0}, rest}:
      FM.partition_con(h, tl, c0, FM.partition(rest))

def FM.pair_one(+ap: Nat, +atl: List<&2, SInt>, +ac0: SInt, ns: List<&2, HalfIneq>, acc: List<&2, Ineq>) -> List<&2, Ineq>:
  match ns:
    case Nil{}:
      acc
    case Con{HI{+bn, btl, bc0}, rest}:
      +g = {Math.nz_div(Math.gcd_pair(ap, bn)) : Nat}
      +ma = {Pos{Nat.div(bn, g)} : SInt}
      +mb = {Pos{Nat.div(ap, g)} : SInt}
      +comb = {Ineq.norm(IQ{SIntList.lin_pos(atl, btl, ma, mb), SInt.add(SInt.mul(ma, ac0), SInt.mul(mb, bc0))}) : Ineq}
      FM.pair_one(ap, atl, ac0, rest, Ineq.insert_unique(acc, comb))

def FM.pair_all(ps: List<&2, HalfIneq>, +ns: List<&2, HalfIneq>, acc: List<&2, Ineq>) -> List<&2, Ineq>:
  match ps:
    case Nil{}:
      acc
    case Con{HI{ap, atl, ac0}, rest}:
      FM.pair_all(rest, ns, FM.pair_one(ap, atl, ac0, ns, acc))

def FM.consts_pos(iqs: List<&2, Ineq>) -> Bool:
  match iqs:
    case Nil{}:
      True{}
    case Con{IQ{_, c0}, rest}:
      SInt.is_pos(c0) && FM.consts_pos(rest)

def FM.step_part(res: List<&2, HalfIneq> & (List<&2, HalfIneq> & List<&2, Ineq>)) -> List<&2, Ineq>:
  (ps, (ns, zs)) = res
  FM.pair_all(ps, ns, zs)

def FM.elim(rem_vars: Nat, iqs: List<&2, Ineq>) -> Bool:
  match rem_vars:
    case 0n:
      FM.consts_pos(iqs)
    case 1n+rv:
      FM.elim(rv, FM.step_part(FM.partition(iqs)))

def Sat.solve_fast(fast_ok: Bool, pivs: List<&2, PivRow>, +free_cols: List<&2, Nat>) -> Bool:
  match fast_ok:
    case True{}:
      True{}
    case False{}:
      +nf = {List.length(&2, Nat, free_cols) : Nat}
      FM.elim(nf, List.append(&2, Ineq, FM.free_pos_ineqs(nf, nf, 0n), FM.piv_ineqs(pivs, free_cols)))

def Sat.solve_cons(cons_ok: Bool, +pivs: List<&2, PivRow>, free_cols: List<&2, Nat>) -> Bool:
  match cons_ok:
    case False{}:
      False{}
    case True{}:
      Sat.solve_fast(PivRow.fast_pos_all(pivs), pivs, free_cols)

def Sat.solve_rref(st: RREFState) -> Bool:
  match st:
    case RS{unused, pivs, free_cols}:
      Sat.solve_cons(RREF.unused_consistent(unused), pivs, free_cols)

def Sat.solve_linvecs(k: Nat, rows: List<&2, LinVec>) -> Bool:
  Sat.solve_rref(RREF.run(k, 0n, RS{rows, Nil{}, Nil{}}))

def Sat.at_triple_k(k: Nat, rows: List<&2, LinVec>) -> Bool:
  match k:
    case 0n:
      RREF.unused_consistent(rows)
    case 1n+kp:
      Sat.solve_linvecs(1n+kp, rows)

def Sat.at_triple(+ps: List<&2, List<&2, Mono>>, +svs: List<&2, Nat>, tr: PTriple) -> Bool:
  match tr:
    case PT{vp, vq, vr}:
      Sat.at_triple_k(List.length(&2, Nat, svs), Eval.polys_to_linvecs(ps, svs, vp, vq, vr))

def Sat.any_triple(trs: List<&2, PTriple>, +ps: List<&2, List<&2, Mono>>, +svs: List<&2, Nat>) -> Bool:
  match trs:
    case Nil{}:
      False{}
    case Con{tr, rest}:
      Sat.at_triple(ps, svs, tr) || Sat.any_triple(rest, ps, svs)

def Sat.check_premises(+ps: List<&2, List<&2, Mono>>) -> Bool:
  +svs = {Polys.filter_vars([3n, 4n, 5n, 6n, 7n, 8n, 9n, 10n], ps) : List<&2, Nat>}
  +cands = {Prime.extract_cands(ps, [2n, 3n, 5n, 7n]) : List<&2, Nat>}
  +p_list = {Bool.pick(List<&2, Nat>, Polys.has_var(ps, 0n), cands, [2n]) : List<&2, Nat>}
  +q_list = {Bool.pick(List<&2, Nat>, Polys.has_var(ps, 1n), cands, [3n]) : List<&2, Nat>}
  +r_list = {Bool.pick(List<&2, Nat>, Polys.has_var(ps, 2n), cands, [5n]) : List<&2, Nat>}
  Sat.any_triple(PT{2n, 3n, 5n} <> PTriple.build_all(p_list, q_list, r_list), ps, svs)

# ==============================================================================
# 7. Algebraic Entailment Solver & Verified Certificate Generator
# ==============================================================================

type Cert is Data:
  Cert{w: List<&2, Mono>, mults: List<&2, List<&2, Mono>>}

def Polys.zeros(m: Nat) -> List<&2, List<&2, Mono>>:
  match m:
    case 0n:
      Nil{}
    case 1n+mp:
      Nil{} <> Polys.zeros(mp)

def Polys.unit(m: Nat, idx: Nat) -> List<&2, List<&2, Mono>>:
  match m:
    case 0n:
      Nil{}
    case 1n+mp:
      match idx:
        case 0n:
          Poly.const(Pos{1n}) <> Polys.zeros(mp)
        case 1n+ip:
          Nil{} <> Polys.unit(mp, ip)

def Polys.neg(xs: List<&2, List<&2, Mono>>) -> List<&2, List<&2, Mono>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Poly.neg(p) <> Polys.neg(rest)

def Polys.gcd_nat(xs: List<&2, List<&2, Mono>>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{p, rest}:
      Math.gcd_pair(Poly.gcd_nat(p), Polys.gcd_nat(rest))

def Polys.div_nat(xs: List<&2, List<&2, Mono>>, +g: Nat) -> List<&2, List<&2, Mono>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Poly.div_nat(p, g) <> Polys.div_nat(rest, g)

def Polys.comb_sub(xs: List<&2, List<&2, Mono>>, ys: List<&2, List<&2, Mono>>, +mx: List<&2, Mono>, +my: List<&2, Mono>) -> List<&2, List<&2, Mono>>:
  match xs ys:
    case Con{x, xt} Con{y, yt}:
      Poly.sub(Poly.mul(mx, x), Poly.mul(my, y)) <> Polys.comb_sub(xt, yt, mx, my)
    case _ _:
      Nil{}

def Polys.comb_add(xs: List<&2, List<&2, Mono>>, ys: List<&2, List<&2, Mono>>, +mx: List<&2, Mono>, +my: List<&2, Mono>) -> List<&2, List<&2, Mono>>:
  match xs ys:
    case Con{x, xt} Con{y, yt}:
      Poly.add(Poly.mul(mx, x), Poly.mul(my, y)) <> Polys.comb_add(xt, yt, mx, my)
    case _ _:
      Nil{}

def Cert.eval_comb(ns: List<&2, List<&2, Mono>>, ps: List<&2, List<&2, Mono>>) -> List<&2, Mono>:
  match ns ps:
    case Con{n, nt} Con{p, pt}:
      Poly.add(Poly.mul(n, p), Cert.eval_comb(nt, pt))
    case _ _:
      Nil{}

def Cert.verify(+w: List<&2, Mono>, q: List<&2, Mono>, ns: List<&2, List<&2, Mono>>, ps: List<&2, List<&2, Mono>>) -> Bool:
  Poly.is_all_pos(w) && Poly.is_eq(Poly.mul(w, q), Cert.eval_comb(ns, ps))

type AlgRow is Data:
  AR{poly: List<&2, Mono>, combs: List<&2, List<&2, Mono>>}

type GoalState is Data:
  GS{w: List<&2, Mono>, rem: List<&2, Mono>, mults: List<&2, List<&2, Mono>>}

def AlgRow.norm(r: AlgRow) -> AlgRow:
  match r:
    case AR{+p, +cs}:
      +g = {Math.nz_div(Math.gcd_pair(Poly.gcd_nat(p), Polys.gcd_nat(cs))) : Nat}
      AR{Poly.div_nat(p, g), Polys.div_nat(cs, g)}

def AlgRow.neg(r: AlgRow) -> AlgRow:
  match r:
    case AR{p, cs}:
      AR{Poly.neg(p), Polys.neg(cs)}

def GoalState.norm(gs: GoalState) -> GoalState:
  match gs:
    case GS{+w, +rem, +ms}:
      +g1 = {Math.gcd_pair(Poly.gcd_nat(w), Poly.gcd_nat(rem)) : Nat}
      +g = {Math.nz_div(Math.gcd_pair(g1, Polys.gcd_nat(ms))) : Nat}
      GS{Poly.div_nat(w, g), Poly.div_nat(rem, g), Polys.div_nat(ms, g)}

def Polys.has_var_every_or_zero(xs: List<&2, List<&2, Mono>>, +v: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+p, rest}:
      (Poly.is_zero(p) || Poly.has_var_every(p, v)) && Polys.has_var_every_or_zero(rest, v)

def Polys.div_var_or_zero(xs: List<&2, List<&2, Mono>>, +v: Nat) -> List<&2, List<&2, Mono>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      Bool.pick(List<&2, Mono>, Poly.is_zero(p), Nil{}, Poly.div_var_every(p, v)) <> Polys.div_var_or_zero(rest, v)

def Cert.cancel_vars_step(+v: Nat, res: List<&2, Mono> & List<&2, List<&2, Mono>>) -> List<&2, Mono> & List<&2, List<&2, Mono>>:
  (+w2, +ms2) = res
  Bool.pick(List<&2, Mono> & List<&2, List<&2, Mono>>,
    Poly.has_var_every(w2, v) && Polys.has_var_every_or_zero(ms2, v),
    (Poly.div_var_every(w2, v), Polys.div_var_or_zero(ms2, v)),
    (w2, ms2))

def Cert.cancel_vars(vs: List<&2, Nat>, w: List<&2, Mono>, ms: List<&2, List<&2, Mono>>) -> List<&2, Mono> & List<&2, List<&2, Mono>>:
  match vs:
    case Nil{}:
      (w, ms)
    case Con{v, rest}:
      Cert.cancel_vars_step(v, Cert.cancel_vars(rest, w, ms))

def Cert.finalize_step(res: List<&2, Mono> & List<&2, List<&2, Mono>>) -> Cert:
  (+w1, +ms1) = res
  +g = {Math.nz_div(Math.gcd_pair(Poly.gcd_nat(w1), Polys.gcd_nat(ms1))) : Nat}
  +w2 = {Poly.div_nat(w1, g) : List<&2, Mono>}
  +ms2 = {Polys.div_nat(ms1, g) : List<&2, List<&2, Mono>>}
  Bool.pick(Cert, Poly.is_all_neg(w2), Cert{Poly.neg(w2), Polys.neg(ms2)}, Cert{w2, ms2})

def Cert.finalize(w: List<&2, Mono>, ms: List<&2, List<&2, Mono>>) -> Cert:
  Cert.finalize_step(Cert.cancel_vars([0n, 1n, 2n, 3n, 4n, 5n, 6n, 7n, 8n, 9n, 10n], w, ms))

def AlgRow.init_go(ps: List<&2, List<&2, Mono>>, +m: Nat, +idx: Nat) -> List<&2, AlgRow>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      AlgRow.norm(AR{p, Polys.unit(m, idx)}) <> AlgRow.init_go(rest, m, 1n+idx)

def Poly.coeff_of_var_step(c: SInt, tail_c: List<&2, Mono>, rem_opt: Maybe<&2, List<&2, Nat>>) -> List<&2, Mono>:
  match rem_opt:
    case None{}:
      tail_c
    case Some{vs_rem}:
      Poly.insert_mono(tail_c, M{c, vs_rem})

def Poly.coeff_of_var(p: List<&2, Mono>, +sv: Nat) -> List<&2, Mono>:
  match p:
    case Nil{}:
      Nil{}
    case Con{M{c, vs}, rest}:
      Poly.coeff_of_var_step(c, Poly.coeff_of_var(rest, sv), Vars.remove_one(vs, sv))

def Poly.piv_tier_nz(is_z: Bool, +c: List<&2, Mono>) -> Nat:
  match is_z:
    case True{}:
      0n
    case False{}:
      Bool.pick(Nat,
        Poly.is_all_pos(c) || Poly.is_all_neg(c),
        Bool.pick(Nat, Nat.is_eq(List.length(&2, Mono, c), 1n), 3n, 2n),
        1n)

def Poly.piv_tier(+c: List<&2, Mono>) -> Nat:
  Poly.piv_tier_nz(Poly.is_zero(c), c)

type OrientedRow is Data:
  OR{row: AlgRow, coeff: List<&2, Mono>}

type AlgPivSplit is Data:
  APS{piv: AlgRow, coeff: List<&2, Mono>, rest: List<&2, AlgRow>}

def AlgPivSplit.prepend(r: AlgRow, aps: AlgPivSplit) -> AlgPivSplit:
  match aps:
    case APS{p, c, rest}:
      APS{p, c, r <> rest}

def AlgRow.orient_coeff(+r: AlgRow, +c: List<&2, Mono>) -> OrientedRow:
  Bool.pick(OrientedRow, Poly.is_all_neg(c), OR{AlgRow.neg(r), Poly.neg(c)}, OR{r, c})

def AlgPivSplit.from_oriented(ori: OrientedRow, rest: List<&2, AlgRow>) -> AlgPivSplit:
  match ori:
    case OR{p, c}:
      APS{p, c, rest}

def Entail.pick_var_piv_if(hit: Bool, +r: AlgRow, c: List<&2, Mono>, rest: List<&2, AlgRow>, rec: Maybe<&2, AlgPivSplit>) -> Maybe<&2, AlgPivSplit>:
  match hit:
    case True{}:
      Some{AlgPivSplit.from_oriented(AlgRow.orient_coeff(r, c), rest)}
    case False{}:
      Maybe.map(&2, AlgPivSplit, AlgPivSplit,
        aps => AlgPivSplit.prepend(r, aps),
        rec)

def Entail.pick_var_piv(rows: List<&2, AlgRow>, +sv: Nat, +target_tier: Nat) -> Maybe<&2, AlgPivSplit>:
  match rows:
    case Nil{}:
      None{}
    case Con{AR{+rp, +rcs}, +rest}:
      +c = {Poly.coeff_of_var(rp, sv) : List<&2, Mono>}
      Entail.pick_var_piv_if(Nat.is_eq(Poly.piv_tier(c), target_tier), AR{rp, rcs}, c, rest, Entail.pick_var_piv(rest, sv, target_tier))

def Entail.best_var_piv(+rows: List<&2, AlgRow>, +sv: Nat) -> Maybe<&2, AlgPivSplit>:
  Maybe.alt(AlgPivSplit,
    Entail.pick_var_piv(rows, sv, 3n),
    Maybe.alt(AlgPivSplit,
      Entail.pick_var_piv(rows, sv, 2n),
      Entail.pick_var_piv(rows, sv, 1n)))

def Entail.elim_one_row_if(is_z: Bool, tp: List<&2, Mono>, tcs: List<&2, List<&2, Mono>>, piv: AlgRow, +piv_c: List<&2, Mono>, +tc: List<&2, Mono>) -> AlgRow:
  match is_z piv:
    case True{} _:
      AR{tp, tcs}
    case False{} AR{pp, pcs}:
      AlgRow.norm(AR{Poly.sub(Poly.mul(piv_c, tp), Poly.mul(tc, pp)), Polys.comb_sub(tcs, pcs, piv_c, tc)})

def Entail.elim_var_rows(rows: List<&2, AlgRow>, +piv: AlgRow, +piv_c: List<&2, Mono>, +sv: Nat) -> List<&2, AlgRow>:
  match rows:
    case Nil{}:
      Nil{}
    case Con{AR{+tp, tcs}, rest}:
      +tc = {Poly.coeff_of_var(tp, sv) : List<&2, Mono>}
      Entail.elim_one_row_if(Poly.is_zero(tc), tp, tcs, piv, piv_c, tc) <> Entail.elim_var_rows(rest, piv, piv_c, sv)

def Entail.elim_goal_if(is_z: Bool, w: List<&2, Mono>, rem: List<&2, Mono>, ms: List<&2, List<&2, Mono>>, piv: AlgRow, +piv_c: List<&2, Mono>, +qc: List<&2, Mono>) -> GoalState:
  match is_z piv:
    case True{} _:
      GS{w, rem, ms}
    case False{} AR{pp, pcs}:
      GoalState.norm(GS{Poly.mul(piv_c, w), Poly.sub(Poly.mul(piv_c, rem), Poly.mul(qc, pp)), Polys.comb_add(ms, pcs, piv_c, qc)})

def Entail.elim_var_goal(gs: GoalState, piv: AlgRow, +piv_c: List<&2, Mono>, +sv: Nat) -> GoalState:
  match gs:
    case GS{w, +rem, ms}:
      +qc = {Poly.coeff_of_var(rem, sv) : List<&2, Mono>}
      Entail.elim_goal_if(Poly.is_zero(qc), w, rem, ms, piv, piv_c, qc)

type ElimState is Data:
  ES{rows: List<&2, AlgRow>, gs: GoalState}

def Entail.step_svar_mpiv(+sv: Nat, rows: List<&2, AlgRow>, gs: GoalState, mpiv: Maybe<&2, AlgPivSplit>) -> ElimState:
  match mpiv:
    case None{}:
      ES{rows, gs}
    case Some{APS{+piv, +piv_c, other_rows}}:
      ES{Entail.elim_var_rows(other_rows, piv, piv_c, sv), Entail.elim_var_goal(gs, piv, piv_c, sv)}

def Entail.step_svar(+sv: Nat, st: ElimState) -> ElimState:
  match st:
    case ES{+rows, gs}:
      Entail.step_svar_mpiv(sv, rows, gs, Entail.best_var_piv(rows, sv))

def Entail.elim_svars(svs: List<&2, Nat>, st: ElimState) -> ElimState:
  match svs:
    case Nil{}:
      st
    case Con{sv, rest}:
      Entail.elim_svars(rest, Entail.step_svar(sv, st))

# Residual degree-reduction on pure-prime equations (e.g. `p↑τ = 2↑τ`)
def Vars.count_eq(vs: List<&2, Nat>, +target: Nat) -> Nat:
  match vs:
    case Nil{}:
      0n
    case Con{v, rest}:
      Nat.add(Bool.pick(Nat, Nat.is_eq(v, target), 1n, 0n), Vars.count_eq(rest, target))

def Vars.remove_k(k: Nat, vs: List<&2, Nat>, +target: Nat) -> List<&2, Nat>:
  match k:
    case 0n:
      vs
    case 1n+kp:
      Vars.remove_k(kp, Vars.remove_if_present(vs, target), target)

def Poly.max_deg(p: List<&2, Mono>, +pv: Nat) -> Nat:
  match p:
    case Nil{}:
      0n
    case Con{M{_, vs}, rest}:
      Nat.max(Vars.count_eq(vs, pv), Poly.max_deg(rest, pv))

def Poly.lead_coeff_deg(p: List<&2, Mono>, +pv: Nat, +deg: Nat) -> List<&2, Mono>:
  match p:
    case Nil{}:
      Nil{}
    case Con{M{c, +vs}, rest}:
      +tail_c = {Poly.lead_coeff_deg(rest, pv, deg) : List<&2, Mono>}
      Bool.pick(List<&2, Mono>,
        Nat.is_eq(Vars.count_eq(vs, pv), deg),
        Poly.insert_mono(tail_c, M{c, Vars.remove_k(deg, vs, pv)}),
        tail_c)

def Mono.pow_var(+v: Nat, d: Nat) -> List<&2, Nat>:
  match d:
    case 0n:
      Nil{}
    case 1n+dp:
      v <> Mono.pow_var(v, dp)

def Entail.pseudo_div_step_if(do_step: Bool, w: List<&2, Mono>, +rem: List<&2, Mono>, ms: List<&2, List<&2, Mono>>, piv: AlgRow, +pv: Nat, +pdeg: Nat, +plc: List<&2, Mono>, +rdeg: Nat) -> GoalState:
  match do_step piv:
    case False{} _:
      GS{w, rem, ms}
    case True{} AR{pp, pcs}:
      +rlc = {Poly.lead_coeff_deg(rem, pv, rdeg) : List<&2, Mono>}
      +shift = {Poly.scale_mono(rlc, M{Pos{1n}, Mono.pow_var(pv, Nat.sub(rdeg, pdeg))}) : List<&2, Mono>}
      GoalState.norm(GS{Poly.mul(plc, w), Poly.sub(Poly.mul(plc, rem), Poly.mul(shift, pp)), Polys.comb_add(ms, pcs, plc, shift)})

def Entail.pseudo_div_step(gs: GoalState, piv: AlgRow, +pv: Nat, +pdeg: Nat, +plc: List<&2, Mono>) -> GoalState:
  match gs:
    case GS{w, +rem, ms}:
      +rdeg = {Poly.max_deg(rem, pv) : Nat}
      +ok = {Nat.is_ge(rdeg, pdeg) && Nat.is_gt(pdeg, 0n) && Bool.not(Poly.is_zero(rem)) : Bool}
      Entail.pseudo_div_step_if(ok, w, rem, ms, piv, pv, pdeg, plc, rdeg)

def Entail.pseudo_div_goal(fuel: Nat, gs: GoalState, +piv: AlgRow, +pv: Nat, +pdeg: Nat, +plc: List<&2, Mono>) -> GoalState:
  match fuel:
    case 0n:
      gs
    case 1n+f:
      Entail.pseudo_div_goal(f, Entail.pseudo_div_step(gs, piv, pv, pdeg, plc), piv, pv, pdeg, plc)

def Entail.reduce_one_oriented(gs: GoalState, +pv: Nat, +pdeg: Nat, ori: OrientedRow) -> GoalState:
  match ori:
    case OR{piv, plc}:
      Entail.pseudo_div_goal(6n, gs, piv, pv, pdeg, plc)

def Entail.reduce_one_if(has_deg: Bool, r: AlgRow, rp: List<&2, Mono>, gs: GoalState, +pv: Nat, +pdeg: Nat) -> GoalState:
  match has_deg:
    case False{}:
      gs
    case True{}:
      Entail.reduce_one_oriented(gs, pv, pdeg, AlgRow.orient_coeff(r, Poly.lead_coeff_deg(rp, pv, pdeg)))

def Entail.reduce_by_rem_rows(rows: List<&2, AlgRow>, gs: GoalState, +pv: Nat) -> GoalState:
  match rows:
    case Nil{}:
      gs
    case Con{AR{+rp, rcs}, rest}:
      +pdeg = {Poly.max_deg(rp, pv) : Nat}
      Entail.reduce_by_rem_rows(rest, Entail.reduce_one_if(Nat.is_gt(pdeg, 0n), AR{rp, rcs}, rp, gs, pv, pdeg), pv)

def Entail.reduce_pvars(pvs: List<&2, Nat>, +rows: List<&2, AlgRow>, gs: GoalState) -> GoalState:
  match pvs:
    case Nil{}:
      gs
    case Con{pv, rest}:
      Entail.reduce_pvars(rest, rows, Entail.reduce_by_rem_rows(rows, gs, pv))

# Dual elimination on prime-variable monomials over Z[s_1, ..., s_k]
def PMonoList.add_unique(xs: List<&2, List<&2, Nat>>, +pm: List<&2, Nat>) -> List<&2, List<&2, Nat>>:
  match xs:
    case Nil{}:
      [pm]
    case Con{+h, +rest}:
      Bool.pick(List<&2, List<&2, Nat>>, Vars.is_eq(h, pm), h <> rest, h <> PMonoList.add_unique(rest, pm))

def Poly.add_pmono_from_split(+acc: List<&2, List<&2, Nat>>, sp: List<&2, Nat> & List<&2, Nat>) -> List<&2, List<&2, Nat>>:
  (+pm, _) = sp
  Bool.pick(List<&2, List<&2, Nat>>, List.is_empty(&2, Nat, pm), acc, PMonoList.add_unique(acc, pm))

def Poly.collect_pmonos(p: List<&2, Mono>, acc: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match p:
    case Nil{}:
      acc
    case Con{M{_, vs}, rest}:
      Poly.collect_pmonos(rest, Poly.add_pmono_from_split(acc, Vars.split_pvars(vs)))

def Polys.collect_pmonos(ps: List<&2, List<&2, Mono>>, acc: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match ps:
    case Nil{}:
      acc
    case Con{p, rest}:
      Polys.collect_pmonos(rest, Poly.collect_pmonos(p, acc))

def Poly.coeff_of_pmono_step(c: SInt, +tail_c: List<&2, Mono>, +target_pm: List<&2, Nat>, sp: List<&2, Nat> & List<&2, Nat>) -> List<&2, Mono>:
  (pm, sv) = sp
  Bool.pick(List<&2, Mono>, Vars.is_eq(pm, target_pm), Poly.insert_mono(tail_c, M{c, sv}), tail_c)

def Poly.coeff_of_pmono(p: List<&2, Mono>, +target_pm: List<&2, Nat>) -> List<&2, Mono>:
  match p:
    case Nil{}:
      Nil{}
    case Con{M{c, vs}, rest}:
      Poly.coeff_of_pmono_step(c, Poly.coeff_of_pmono(rest, target_pm), target_pm, Vars.split_pvars(vs))

def Entail.pick_pmono_piv_if(hit: Bool, +r: AlgRow, c: List<&2, Mono>, rest: List<&2, AlgRow>, rec: Maybe<&2, AlgPivSplit>) -> Maybe<&2, AlgPivSplit>:
  match hit:
    case True{}:
      Some{AlgPivSplit.from_oriented(AlgRow.orient_coeff(r, c), rest)}
    case False{}:
      Maybe.map(&2, AlgPivSplit, AlgPivSplit,
        aps => AlgPivSplit.prepend(r, aps),
        rec)

def Entail.pick_pmono_piv(rows: List<&2, AlgRow>, +pm: List<&2, Nat>, +target_tier: Nat) -> Maybe<&2, AlgPivSplit>:
  match rows:
    case Nil{}:
      None{}
    case Con{AR{+rp, +rcs}, +rest}:
      +c = {Poly.coeff_of_pmono(rp, pm) : List<&2, Mono>}
      Entail.pick_pmono_piv_if(Nat.is_eq(Poly.piv_tier(c), target_tier), AR{rp, rcs}, c, rest, Entail.pick_pmono_piv(rest, pm, target_tier))

def Entail.best_pmono_piv(+rows: List<&2, AlgRow>, +pm: List<&2, Nat>) -> Maybe<&2, AlgPivSplit>:
  Maybe.alt(AlgPivSplit,
    Entail.pick_pmono_piv(rows, pm, 3n),
    Maybe.alt(AlgPivSplit,
      Entail.pick_pmono_piv(rows, pm, 2n),
      Entail.pick_pmono_piv(rows, pm, 1n)))

def Entail.elim_pmono_rows(rows: List<&2, AlgRow>, +piv: AlgRow, +piv_c: List<&2, Mono>, +pm: List<&2, Nat>) -> List<&2, AlgRow>:
  match rows:
    case Nil{}:
      Nil{}
    case Con{AR{+tp, tcs}, rest}:
      +tc = {Poly.coeff_of_pmono(tp, pm) : List<&2, Mono>}
      Entail.elim_one_row_if(Poly.is_zero(tc), tp, tcs, piv, piv_c, tc) <> Entail.elim_pmono_rows(rest, piv, piv_c, pm)

def Entail.elim_pmono_goal(gs: GoalState, piv: AlgRow, +piv_c: List<&2, Mono>, +pm: List<&2, Nat>) -> GoalState:
  match gs:
    case GS{w, +rem, ms}:
      +qc = {Poly.coeff_of_pmono(rem, pm) : List<&2, Mono>}
      Entail.elim_goal_if(Poly.is_zero(qc), w, rem, ms, piv, piv_c, qc)

def Entail.step_pmono_mpiv(+pm: List<&2, Nat>, rows: List<&2, AlgRow>, gs: GoalState, mpiv: Maybe<&2, AlgPivSplit>) -> ElimState:
  match mpiv:
    case None{}:
      ES{rows, gs}
    case Some{APS{+piv, +piv_c, other_rows}}:
      ES{Entail.elim_pmono_rows(other_rows, piv, piv_c, pm), Entail.elim_pmono_goal(gs, piv, piv_c, pm)}

def Entail.step_pmono(+pm: List<&2, Nat>, st: ElimState) -> ElimState:
  match st:
    case ES{+rows, gs}:
      Entail.step_pmono_mpiv(pm, rows, gs, Entail.best_pmono_piv(rows, pm))

def AlgRow.polys(rows: List<&2, AlgRow>) -> List<&2, List<&2, Mono>>:
  match rows:
    case Nil{}:
      Nil{}
    case Con{AR{p, _}, rest}:
      p <> AlgRow.polys(rest)

def Entail.elim_pmonos_st(pms: List<&2, List<&2, Nat>>, st: ElimState) -> ElimState:
  match pms:
    case Nil{}:
      st
    case Con{pm, rest}:
      Entail.elim_pmonos_st(rest, Entail.step_pmono(pm, st))

def Cert.validate(c: Cert, q: List<&2, Mono>, ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Cert>:
  match c:
    case Cert{+w, +ms}:
      Bool.pick(Maybe<&2, Cert>, Cert.verify(w, q, ms, ps), Some{Cert{w, ms}}, None{})

def Entail.finish_gs(gs: GoalState, q: List<&2, Mono>, ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Cert>:
  match gs:
    case GS{w2, rem2, ms2}:
      Bool.pick(Maybe<&2, Cert>, Poly.is_zero(rem2), Cert.validate(Cert.finalize(w2, ms2), q, ps), None{})

def Entail.finish_st(st: ElimState, q: List<&2, Mono>, ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Cert>:
  match st:
    case ES{_, gs}:
      Entail.finish_gs(gs, q, ps)

def Entail.pass1_after_pmonos(st: ElimState, q: List<&2, Mono>, ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Cert>:
  match st:
    case ES{rem_rows, gs1}:
      Entail.finish_gs(Entail.reduce_pvars([0n, 1n, 2n], rem_rows, gs1), q, ps)

def Entail.pass1_after_svars(st: ElimState, q: List<&2, Mono>, ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Cert>:
  match st:
    case ES{+rem_rows, GS{w1, +rem1, ms1}}:
      +pms = {Polys.collect_pmonos(AlgRow.polys(rem_rows), Poly.collect_pmonos(rem1, Nil{})) : List<&2, List<&2, Nat>>}
      Entail.pass1_after_pmonos(Entail.elim_pmonos_st(pms, ES{rem_rows, GS{w1, rem1, ms1}}), q, ps)

def Entail.solve_pass1(+ps: List<&2, List<&2, Mono>>, +q: List<&2, Mono>, +m: Nat) -> Maybe<&2, Cert>:
  Entail.pass1_after_svars(
    Entail.elim_svars([3n, 4n, 5n, 6n, 7n, 8n, 9n, 10n], ES{AlgRow.init_go(ps, m, 0n), GS{Poly.const(Pos{1n}), q, Polys.zeros(m)}}),
    q, ps)

def Entail.solve_pass2(+ps: List<&2, List<&2, Mono>>, +q: List<&2, Mono>, +m: Nat) -> Maybe<&2, Cert>:
  +pms = {Polys.collect_pmonos(ps, Poly.collect_pmonos(q, Nil{})) : List<&2, List<&2, Nat>>}
  +st1 = {Entail.elim_pmonos_st(pms, ES{AlgRow.init_go(ps, m, 0n), GS{Poly.const(Pos{1n}), q, Polys.zeros(m)}}) : ElimState}
  Entail.finish_st(Entail.elim_svars([3n, 4n, 5n, 6n, 7n, 8n, 9n, 10n], st1), q, ps)

def Entail.solve_pass3(+ps: List<&2, List<&2, Mono>>, +q: List<&2, Mono>, +m: Nat) -> Maybe<&2, Cert>:
  +pms = {List.append(&2, List<&2, Nat>, Polys.collect_pmonos(ps, Poly.collect_pmonos(q, Nil{})), [Nil{}]) : List<&2, List<&2, Nat>>}
  Entail.finish_st(Entail.elim_pmonos_st(pms, ES{AlgRow.init_go(ps, m, 0n), GS{Poly.const(Pos{1n}), q, Polys.zeros(m)}}), q, ps)

def Entail.solve_if_zero(is_z: Bool, +ps: List<&2, List<&2, Mono>>, +q: List<&2, Mono>, +m: Nat) -> Maybe<&2, Cert>:
  match is_z:
    case True{}:
      Some{Cert{Poly.const(Pos{1n}), Polys.zeros(m)}}
    case False{}:
      Maybe.alt(Cert, Entail.solve_pass1(ps, q, m), Maybe.alt(Cert, Entail.solve_pass2(ps, q, m), Entail.solve_pass3(ps, q, m)))

def Entail.solve(+ps: List<&2, List<&2, Mono>>, +q: List<&2, Mono>) -> Maybe<&2, Cert>:
  Entail.solve_if_zero(Poly.is_zero(q), ps, q, List.length(&2, List<&2, Mono>, ps))

# ==============================================================================
# 8. Block-Level Semantic Gate (1-Line Laws & Multi-Line Scoped Systems)
# ==============================================================================

type CheckedBlock is Data:
  SingleOK{line_no: Nat, eq: EqStmt}
  MultiOK{start_line: Nat, end_line: Nat, premises: List<&2, EqStmt>, concl: EqStmt, cert: Cert}

def EqStmts.num_polys(es: List<&2, EqStmt>) -> List<&2, List<&2, Mono>>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      EqStmt.num_poly(e) <> EqStmts.num_polys(rest)

def Block.check_multi_if(sat_ok: Bool, start_ln: Nat, end_ln: Nat, premises: List<&2, EqStmt>, concl: EqStmt, ps: List<&2, List<&2, Mono>>, q: List<&2, Mono>) -> Maybe<&2, CheckedBlock>:
  match sat_ok:
    case False{}:
      None{}
    case True{}:
      Maybe.map(&2, Cert, CheckedBlock, c => MultiOK{start_ln, end_ln, premises, concl, c}, Entail.solve(ps, q))

def Block.check_multi(start_ln: Nat, end_ln: Nat, +premises: List<&2, EqStmt>, +concl: EqStmt) -> Maybe<&2, CheckedBlock>:
  +ps = {EqStmts.num_polys(premises) : List<&2, List<&2, Mono>>}
  +q = {EqStmt.num_poly(concl) : List<&2, Mono>}
  Block.check_multi_if(Sat.check_premises(ps), start_ln, end_ln, premises, concl, ps, q)
