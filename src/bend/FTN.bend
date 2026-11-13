import Base
import bend-lawful-stdlib@0.1.0.0/src/nat.bend as NatLaw
import bend-lawful-stdlib@0.1.0.0/src/sorted.bend as Sorted

# ==============================================================================
# 1. Canonical Signed Integers, Exact GCD, Integer Powers & Square Roots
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

def Math.pow_nat(exp: Nat, +base: Nat) -> Nat:
  match exp:
    case 0n:
      1n
    case 1n+ep:
      Nat.mul(base, Math.pow_nat(ep, base))

def Math.isqrt_bsearch(fuel: Nat, +n: Nat, +lo: Nat, +hi: Nat) -> Nat:
  match fuel:
    case 0n:
      lo
    case 1n+f:
      +stop = {Nat.is_le(hi, Nat.add(lo, 1n)) : Bool}
      +mid = {Nat.div(Nat.add(lo, hi), 2n) : Nat}
      +le_mid = {Nat.is_le(mid, Nat.div(n, Math.nz_div(mid))) : Bool}
      +next_lo = {Bool.pick(Nat, stop, lo, Bool.pick(Nat, le_mid, mid, lo)) : Nat}
      +next_hi = {Bool.pick(Nat, stop, hi, Bool.pick(Nat, le_mid, hi, mid)) : Nat}
      Math.isqrt_bsearch(f, n, next_lo, next_hi)

def Math.isqrt_if(lt2: Bool, +n: Nat) -> Nat:
  match lt2:
    case True{}:
      n
    case False{}:
      Math.isqrt_bsearch(64n, n, 1n, Nat.add(Nat.div(n, 2n), 2n))

def Math.isqrt(+n: Nat) -> Nat:
  Math.isqrt_if(Nat.is_lt(n, 2n), n)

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
# 2. Discrete Law of N (Spins, Directions, Births, Tallies, Isomorphism Run)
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
# 3. Coordinate-Free 3D + Time Spin-Force AST (Eps = 0, Mints >= 1, Axes {0,1,2})
# ==============================================================================

type Atom is Data:
  Eps{}
  Mint{id: Nat}

def Atom.is_valid(a: Atom) -> Bool:
  match a:
    case Eps{}:
      True{}
    case Mint{0n}:
      False{}
    case Mint{1n+_}:
      True{}

def Atom.same_tag(a: Atom, b: Atom) -> Bool:
  match a b:
    case Eps{} Eps{}:
      True{}
    case Mint{x} Mint{y}:
      Nat.is_eq(x, y)
    case _ _:
      False{}

type Axis is Data:
  Ax0{}
  Ax1{}
  Ax2{}

def Axis.is_eq(a: Axis, b: Axis) -> Bool:
  match a b:
    case Ax0{} Ax0{}:
      True{}
    case Ax1{} Ax1{}:
      True{}
    case Ax2{} Ax2{}:
      True{}
    case _ _:
      False{}

type Cross3D is Data:
  CrossStill{}
  CrossPos{axis: Axis}
  CrossNeg{axis: Axis}

def Cross3D.is_eq(a: Cross3D, b: Cross3D) -> Bool:
  match a b:
    case CrossStill{} CrossStill{}:
      True{}
    case CrossPos{x} CrossPos{y}:
      Axis.is_eq(x, y)
    case CrossNeg{x} CrossNeg{y}:
      Axis.is_eq(x, y)
    case _ _:
      False{}

def Cross3D.flip(c: Cross3D) -> Cross3D:
  match c:
    case CrossStill{}:
      CrossStill{}
    case CrossPos{ax}:
      CrossNeg{ax}
    case CrossNeg{ax}:
      CrossPos{ax}

def Axis.cross(a: Axis, b: Axis) -> Cross3D:
  match a b:
    case Ax0{} Ax0{}:
      CrossStill{}
    case Ax1{} Ax1{}:
      CrossStill{}
    case Ax2{} Ax2{}:
      CrossStill{}
    case Ax1{} Ax2{}:
      CrossPos{Ax0{}}
    case Ax2{} Ax1{}:
      CrossNeg{Ax0{}}
    case Ax2{} Ax0{}:
      CrossPos{Ax1{}}
    case Ax0{} Ax2{}:
      CrossNeg{Ax1{}}
    case Ax0{} Ax1{}:
      CrossPos{Ax2{}}
    case Ax1{} Ax0{}:
      CrossNeg{Ax2{}}

type Step3D is Data:
  Step3D{ax1: Axis, ax2: Axis, lhs: Atom, rhs: Atom}

def Step3D.is_valid(s: Step3D) -> Bool:
  match s:
    case Step3D{_, _, lhs, rhs}:
      Atom.is_valid(lhs) && Atom.is_valid(rhs)

def Step3D.ax1_of(s: Step3D) -> Axis:
  match s:
    case Step3D{ax1, _, _, _}:
      ax1

def Step3D.ax2_of(s: Step3D) -> Axis:
  match s:
    case Step3D{_, ax2, _, _}:
      ax2

def Step3D.cross_of(s: Step3D) -> Cross3D:
  match s:
    case Step3D{ax1, ax2, _, _}:
      Axis.cross(ax1, ax2)

def Step3D.lhs_of(s: Step3D) -> Atom:
  match s:
    case Step3D{_, _, lhs, _}:
      lhs

def Step3D.rhs_of(s: Step3D) -> Atom:
  match s:
    case Step3D{_, _, _, rhs}:
      rhs

type TickIso is Data:
  TickIso{lhs: List<&2, Step3D>, rhs: List<&2, Step3D>}

type Run3D is Data:
  Run3D{ticks: List<&2, TickIso>}

def Chain3D.is_valid_go(ss: List<&2, Step3D>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{s, rest}:
      Step3D.is_valid(s) && Chain3D.is_valid_go(rest)

def Chain3D.is_valid(ss: List<&2, Step3D>) -> Bool:
  match ss:
    case Nil{}:
      False{}
    case Con{s, rest}:
      Step3D.is_valid(s) && Chain3D.is_valid_go(rest)

def TickIso.is_valid(t: TickIso) -> Bool:
  match t:
    case TickIso{lhs, rhs}:
      Chain3D.is_valid(lhs) && Chain3D.is_valid(rhs)

def Ticks.is_valid_go(ts: List<&2, TickIso>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      TickIso.is_valid(t) && Ticks.is_valid_go(rest)

def Run3D.is_valid(r: Run3D) -> Bool:
  match r:
    case Run3D{Nil{}}:
      False{}
    case Run3D{Con{t, rest}}:
      TickIso.is_valid(t) && Ticks.is_valid_go(rest)

def MintList.contains(ms: List<&2, Nat>, +target: Nat) -> Bool:
  match ms:
    case Nil{}:
      False{}
    case Con{m, rest}:
      Nat.is_eq(m, target) || MintList.contains(rest, target)

def MintList.add_unique_if(present: Bool, ms: List<&2, Nat>, id: Nat) -> List<&2, Nat>:
  match present:
    case True{}:
      ms
    case False{}:
      List.append(&2, Nat, ms, [id])

def MintList.add_unique(+ms: List<&2, Nat>, +id: Nat) -> List<&2, Nat>:
  MintList.add_unique_if(MintList.contains(ms, id), ms, id)

def MintList.index_pick(eq: Bool, idx: Nat, rec: Nat) -> Nat:
  match eq:
    case True{}:
      idx
    case False{}:
      rec

def MintList.index_go(ms: List<&2, Nat>, +target: Nat, +idx: Nat) -> Nat:
  match ms:
    case Nil{}:
      idx
    case Con{+m, rest}:
      MintList.index_pick(Nat.is_eq(m, target), idx, MintList.index_go(rest, target, 1n+idx))

def Atom.collect_mints(a: Atom, acc: List<&2, Nat>) -> List<&2, Nat>:
  match a:
    case Eps{}:
      acc
    case Mint{id}:
      MintList.add_unique(acc, id)

def Step3D.collect_mints(s: Step3D, acc: List<&2, Nat>) -> List<&2, Nat>:
  match s:
    case Step3D{_, _, lhs, rhs}:
      Atom.collect_mints(rhs, Atom.collect_mints(lhs, acc))

def Chain3D.collect_mints(ss: List<&2, Step3D>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match ss:
    case Nil{}:
      acc
    case Con{s, rest}:
      Chain3D.collect_mints(rest, Step3D.collect_mints(s, acc))

def TickIso.collect_mints(t: TickIso, acc: List<&2, Nat>) -> List<&2, Nat>:
  match t:
    case TickIso{lhs, rhs}:
      Chain3D.collect_mints(rhs, Chain3D.collect_mints(lhs, acc))

def Ticks.collect_mints(ts: List<&2, TickIso>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match ts:
    case Nil{}:
      acc
    case Con{t, rest}:
      Ticks.collect_mints(rest, TickIso.collect_mints(t, acc))

# ==============================================================================
# 4. Canonical Multivariate Polynomials in Z[mints] (Denominator-Free)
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

def Vars.remove_one(vs: List<&2, Nat>, +target: Nat) -> Maybe<&2, List<&2, Nat>>:
  match vs:
    case Nil{}:
      None{}
    case Con{+h, +t}:
      Bool.pick(Maybe<&2, List<&2, Nat>>, Nat.is_eq(h, target),
        Some{t},
        Maybe.map(&2, List<&2, Nat>, List<&2, Nat>, rest => h <> rest, Vars.remove_one(t, target)))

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

def Mono.neg(m: Mono) -> Mono:
  match m:
    case M{c, vs}:
      M{SInt.neg(c), vs}

def Mono.mul(a: Mono, b: Mono) -> Mono:
  match a b:
    case M{c1, v1} M{c2, v2}:
      M{SInt.mul(c1, c2), Vars.merge(v1, v2)}

def Mono.pow_var(d: Nat, +v: Nat) -> List<&2, Nat>:
  match d:
    case 0n:
      Nil{}
    case 1n+dp:
      v <> Mono.pow_var(dp, v)

def Poly.const(+c: SInt) -> List<&2, Mono>:
  Bool.pick(List<&2, Mono>, SInt.is_zero(c), Nil{}, [M{c, Nil{}}])

def Poly.var(v: Nat) -> List<&2, Mono>:
  [M{Pos{1n}, [v]}]

def Poly.is_zero(p: List<&2, Mono>) -> Bool:
  List.is_empty(&2, Mono, p)

def Poly.neg(p: List<&2, Mono>) -> List<&2, Mono>:
  match p:
    case Nil{}:
      Nil{}
    case Con{m, rest}:
      Mono.neg(m) <> Poly.neg(rest)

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

def Poly.pow_nat(d: Nat, +p: List<&2, Mono>) -> List<&2, Mono>:
  match d:
    case 0n:
      Poly.const(Pos{1n})
    case 1n+dp:
      Poly.mul(p, Poly.pow_nat(dp, p))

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

def Poly.prim(+p: List<&2, Mono>) -> List<&2, Mono>:
  +g = {Math.nz_div(Poly.gcd_nat(p)) : Nat}
  Poly.div_nat(p, g)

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

def Poly.total_deg(p: List<&2, Mono>) -> Nat:
  match p:
    case Nil{}:
      0n
    case Con{M{_, vs}, rest}:
      Nat.max(List.length(&2, Nat, vs), Poly.total_deg(rest))

def Poly.max_deg(p: List<&2, Mono>, +v: Nat) -> Nat:
  match p:
    case Nil{}:
      0n
    case Con{M{_, vs}, rest}:
      Nat.max(Vars.count_eq(vs, v), Poly.max_deg(rest, v))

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

def Atom.to_poly(a: Atom, +env: List<&2, Nat>) -> List<&2, Mono>:
  match a:
    case Eps{}:
      Poly.const(Pos{1n})
    case Mint{id}:
      Poly.var(MintList.index_go(env, id, 0n))

def Step3D.to_poly_cross(c: Cross3D, prod: List<&2, Mono>) -> List<&2, Mono>:
  match c:
    case CrossStill{}:
      Nil{}
    case CrossPos{_}:
      prod
    case CrossNeg{_}:
      Poly.neg(prod)

def Step3D.to_poly(s: Step3D, +env: List<&2, Nat>) -> List<&2, Mono>:
  match s:
    case Step3D{ax1, ax2, lhs, rhs}:
      Step3D.to_poly_cross(Axis.cross(ax1, ax2), Poly.mul(Atom.to_poly(lhs, env), Atom.to_poly(rhs, env)))

# ==============================================================================
# 5. Positive Satisfiability Solver Over (0, inf)^k
#    (Shared-Var Factoring + RREF/Fourier-Motzkin + Univariate/Convexity + Subst)
# ==============================================================================

def Nat.range_go(rem: Nat, +cur: Nat) -> List<&2, Nat>:
  match rem:
    case 0n:
      Nil{}
    case 1n+r:
      cur <> Nat.range_go(r, 1n+cur)

def NatList.add_unique(+xs: List<&2, Nat>, +n: Nat) -> List<&2, Nat>:
  Bool.pick(List<&2, Nat>, List.contains(~Nat, ~Nat.is_eq, xs, n), xs, List.append(&2, Nat, xs, [n]))

def NatList.remove_val(xs: List<&2, Nat>, +target: Nat) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+h, rest}:
      +rec = {NatList.remove_val(rest, target) : List<&2, Nat>}
      Bool.pick(List<&2, Nat>, Nat.is_eq(h, target), rec, h <> rec)

def Mono.collect_vars(vs: List<&2, Nat>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match vs:
    case Nil{}:
      acc
    case Con{v, rest}:
      Mono.collect_vars(rest, NatList.add_unique(acc, v))

def Poly.collect_vars(p: List<&2, Mono>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match p:
    case Nil{}:
      acc
    case Con{M{_, vs}, rest}:
      Poly.collect_vars(rest, Mono.collect_vars(vs, acc))

def Poly.strip_vars_pass(vs: List<&2, Nat>, +p: List<&2, Mono>) -> List<&2, Mono>:
  match vs:
    case Nil{}:
      p
    case Con{+v, rest}:
      +p2 = {Bool.pick(List<&2, Mono>, Poly.has_var_every(p, v), Poly.div_var_every(p, v), p) : List<&2, Mono>}
      Poly.strip_vars_pass(rest, p2)

def Poly.strip_vars_fuel(fuel: Nat, +vs: List<&2, Nat>, p: List<&2, Mono>) -> List<&2, Mono>:
  match fuel:
    case 0n:
      p
    case 1n+f:
      Poly.strip_vars_fuel(f, vs, Poly.strip_vars_pass(vs, p))

def Polys.norm_pos(ps: List<&2, List<&2, Mono>>, +vs: List<&2, Nat>) -> List<&2, List<&2, Mono>>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      +p1 = {Poly.prim(Poly.strip_vars_fuel(3n, vs, p)) : List<&2, Mono>}
      +rec = {Polys.norm_pos(rest, vs) : List<&2, List<&2, Mono>>}
      Bool.pick(List<&2, List<&2, Mono>>, Poly.is_zero(p1), rec, p1 <> rec)

def Polys.has_sign_contradiction(ps: List<&2, List<&2, Mono>>) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{+p, rest}:
      Poly.is_all_pos(p) || Poly.is_all_neg(p) || Polys.has_sign_contradiction(rest)

def Polys.all_linear(ps: List<&2, List<&2, Mono>>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{p, rest}:
      Nat.is_le(Poly.total_deg(p), 1n) && Polys.all_linear(rest)

def Polys.count_containing(ps: List<&2, List<&2, Mono>>, +v: Nat) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{p, rest}:
      Nat.add(Bool.pick(Nat, Poly.has_var_any(p, v), 1n, 0n), Polys.count_containing(rest, v))

# Exact rational substitution `v = p_num / q_den` (`p_num >= 1, q_den >= 1`)
def Poly.subst_rat_go(p: List<&2, Mono>, +v: Nat, +p_num: Nat, +q_den: Nat, +max_d: Nat) -> List<&2, Mono>:
  match p:
    case Nil{}:
      Nil{}
    case Con{M{c, +vs}, rest}:
      +r = {Vars.count_eq(vs, v) : Nat}
      +vs_rem = {Vars.remove_k(r, vs, v) : List<&2, Nat>}
      +scale = {Nat.mul(Math.pow_nat(r, p_num), Math.pow_nat(Nat.sub(max_d, r), q_den)) : Nat}
      Poly.insert_mono(Poly.subst_rat_go(rest, v, p_num, q_den, max_d), M{SInt.mul(c, Pos{scale}), vs_rem})

def Poly.subst_rat(+p: List<&2, Mono>, +v: Nat, +p_num: Nat, +q_den: Nat) -> List<&2, Mono>:
  +d = {Poly.max_deg(p, v) : Nat}
  Bool.pick(List<&2, Mono>, Nat.is_eq(d, 0n), p, Poly.subst_rat_go(p, v, p_num, q_den, d))

def Polys.subst_rat(ps: List<&2, List<&2, Mono>>, +v: Nat, +p_num: Nat, +q_den: Nat) -> List<&2, List<&2, Mono>>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Poly.subst_rat(p, v, p_num, q_den) <> Polys.subst_rat(rest, v, p_num, q_den)

# Exact polynomial substitution `c_nat * v = rhs_poly` (`c_nat >= 1`)
def Poly.subst_lin_go(p: List<&2, Mono>, +v: Nat, +c_nat: Nat, +rhs: List<&2, Mono>, +max_d: Nat) -> List<&2, Mono>:
  match p:
    case Nil{}:
      Nil{}
    case Con{M{c, +vs}, rest}:
      +r = {Vars.count_eq(vs, v) : Nat}
      +vs_rem = {Vars.remove_k(r, vs, v) : List<&2, Nat>}
      +c_scale = {Math.pow_nat(Nat.sub(max_d, r), c_nat) : Nat}
      +term = {Poly.scale_mono(Poly.pow_nat(r, rhs), M{SInt.mul(c, Pos{c_scale}), vs_rem}) : List<&2, Mono>}
      Poly.add(term, Poly.subst_lin_go(rest, v, c_nat, rhs, max_d))

def Poly.subst_lin(+p: List<&2, Mono>, +v: Nat, +c_nat: Nat, +rhs: List<&2, Mono>) -> List<&2, Mono>:
  +d = {Poly.max_deg(p, v) : Nat}
  Bool.pick(List<&2, Mono>, Nat.is_eq(d, 0n), p, Poly.subst_lin_go(p, v, c_nat, rhs, d))

# Linear RREF + Fast Positive Witness + Exact Fourier-Motzkin Decision Procedure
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

def Poly.to_linvec_go(p: List<&2, Mono>, +vars: List<&2, Nat>, cs: List<&2, SInt>, c0: SInt) -> LinVec:
  match p:
    case Nil{}:
      LinVec.norm(LV{cs, c0})
    case Con{M{c, Nil{}}, rest}:
      Poly.to_linvec_go(rest, vars, cs, SInt.add(c0, c))
    case Con{M{c, Con{v, _}}, rest}:
      Poly.to_linvec_go(rest, vars, SIntList.add_at(cs, vars, v, c), c0)

def Poly.to_linvec(p: List<&2, Mono>, +vars: List<&2, Nat>) -> LinVec:
  Poly.to_linvec_go(p, vars, SIntList.zeros(List.length(&2, Nat, vars)), Pos{0n})

def Polys.to_linvecs(ps: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>) -> List<&2, LinVec>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Poly.to_linvec(p, vars) <> Polys.to_linvecs(rest, vars)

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
      Maybe.map(&2, PivSplit, PivSplit, ps => PivSplit.prepend(LV{cs, c0}, ps), rec)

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

def Sat.solve_linear_k(k: Nat, rows: List<&2, LinVec>) -> Bool:
  match k:
    case 0n:
      RREF.unused_consistent(rows)
    case 1n+kp:
      Sat.solve_rref(RREF.run(1n+kp, 0n, RS{rows, Nil{}, Nil{}}))

def Sat.solve_linear(ps: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>) -> Bool:
  Sat.solve_linear_k(List.length(&2, Nat, vars), Polys.to_linvecs(ps, vars))

# Exact Ordered Quadratic Ring Z[sqrt(d)] (for non-square d > 0) + RREF + Fourier-Motzkin
type QExt is Data:
  QE{a: SInt, b: SInt}

def QExt.zero() -> QExt:
  QE{Pos{0n}, Pos{0n}}

def QExt.from_sint(a: SInt) -> QExt:
  QE{a, Pos{0n}}

def QExt.is_zero(x: QExt) -> Bool:
  match x:
    case QE{a, b}:
      SInt.is_zero(a) && SInt.is_zero(b)

def QExt.is_eq(x: QExt, y: QExt) -> Bool:
  match x y:
    case QE{a1, b1} QE{a2, b2}:
      SInt.is_eq(a1, a2) && SInt.is_eq(b1, b2)

def QExt.neg(x: QExt) -> QExt:
  match x:
    case QE{a, b}:
      QE{SInt.neg(a), SInt.neg(b)}

def QExt.add(x: QExt, y: QExt) -> QExt:
  match x y:
    case QE{a1, b1} QE{a2, b2}:
      QE{SInt.add(a1, a2), SInt.add(b1, b2)}

def QExt.sub(x: QExt, y: QExt) -> QExt:
  QExt.add(x, QExt.neg(y))

def QExt.mul(x: QExt, y: QExt, +d: Nat) -> QExt:
  match x y:
    case QE{+a1, +b1} QE{+a2, +b2}:
      QE{
        SInt.add(SInt.mul(a1, a2), SInt.mul(Pos{d}, SInt.mul(b1, b2))),
        SInt.add(SInt.mul(a1, b2), SInt.mul(b1, a2))}

def QExt.pow_nat(exp: Nat, +base: QExt, +d: Nat) -> QExt:
  match exp:
    case 0n:
      QE{Pos{1n}, Pos{0n}}
    case 1n+ep:
      QExt.mul(base, QExt.pow_nat(ep, base, d), d)

def QExt.gcd_nat(x: QExt) -> Nat:
  match x:
    case QE{a, b}:
      Math.gcd_pair(SInt.abs_nat(a), SInt.abs_nat(b))

def QExt.div_nat(x: QExt, +g: Nat) -> QExt:
  match x:
    case QE{a, b}:
      QE{SInt.div_nat(a, g), SInt.div_nat(b, g)}

def QExt.is_pos(x: QExt, +d: Nat) -> Bool:
  match x:
    case QE{+a, +b}:
      +g = {Math.nz_div(Math.gcd_pair(SInt.abs_nat(a), SInt.abs_nat(b))) : Nat}
      +ra = {Nat.div(SInt.abs_nat(a), g) : Nat}
      +rb = {Nat.div(SInt.abs_nat(b), g) : Nat}
      +aa = {Nat.mul(ra, ra) : Nat}
      +dbb = {Nat.mul(d, Nat.mul(rb, rb)) : Nat}
      +easy_pos = {(SInt.is_pos(a) && Bool.not(SInt.is_neg(b))) || (SInt.is_zero(a) && SInt.is_pos(b)) : Bool}
      +pos_neg = {SInt.is_pos(a) && SInt.is_neg(b) && Nat.is_gt(aa, dbb) : Bool}
      +neg_pos = {SInt.is_neg(a) && SInt.is_pos(b) && Nat.is_gt(dbb, aa) : Bool}
      easy_pos || pos_neg || neg_pos

def QExt.is_neg(x: QExt, +d: Nat) -> Bool:
  QExt.is_pos(QExt.neg(x), d)

def QExtList.zeros(k: Nat) -> List<&2, QExt>:
  match k:
    case 0n:
      Nil{}
    case 1n+kp:
      QExt.zero() <> QExtList.zeros(kp)

def QExtList.unit(k: Nat, idx: Nat) -> List<&2, QExt>:
  match k:
    case 0n:
      Nil{}
    case 1n+kp:
      match idx:
        case 0n:
          QE{Pos{1n}, Pos{0n}} <> QExtList.zeros(kp)
        case 1n+ip:
          QExt.zero() <> QExtList.unit(kp, ip)

def QExtList.get(xs: List<&2, QExt>, idx: Nat) -> QExt:
  match xs idx:
    case Nil{} _:
      QExt.zero()
    case Con{h, _} 0n:
      h
    case Con{_, t} 1n+ip:
      QExtList.get(t, ip)

def QExtList.add_at(xs: List<&2, QExt>, svs: List<&2, Nat>, +sv: Nat, +delta: QExt) -> List<&2, QExt>:
  match xs svs:
    case Nil{} _:
      Nil{}
    case xs2 Nil{}:
      xs2
    case Con{+c, +ct} Con{v, vt}:
      Bool.pick(List<&2, QExt>,
        Nat.is_eq(v, sv),
        QExt.add(c, delta) <> ct,
        c <> QExtList.add_at(ct, vt, sv, delta))

def QExtList.gcd_nat(xs: List<&2, QExt>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      Math.gcd_pair(QExt.gcd_nat(x), QExtList.gcd_nat(rest))

def QExtList.div_nat(xs: List<&2, QExt>, +g: Nat) -> List<&2, QExt>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      QExt.div_nat(x, g) <> QExtList.div_nat(rest, g)

def QExtList.neg(xs: List<&2, QExt>) -> List<&2, QExt>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      QExt.neg(x) <> QExtList.neg(rest)

def QExtList.comb(xs: List<&2, QExt>, ys: List<&2, QExt>, +mx: QExt, +my: QExt, +d: Nat) -> List<&2, QExt>:
  match xs ys:
    case Con{x, xt} Con{y, yt}:
      QExt.sub(QExt.mul(mx, x, d), QExt.mul(my, y, d)) <> QExtList.comb(xt, yt, mx, my, d)
    case _ _:
      Nil{}

def QExtList.lin_pos(xs: List<&2, QExt>, ys: List<&2, QExt>, +mx: QExt, +my: QExt, +d: Nat) -> List<&2, QExt>:
  match xs ys:
    case Con{x, xt} Con{y, yt}:
      QExt.add(QExt.mul(mx, x, d), QExt.mul(my, y, d)) <> QExtList.lin_pos(xt, yt, mx, my, d)
    case _ _:
      Nil{}

def QExtList.is_eq(xs: List<&2, QExt>, ys: List<&2, QExt>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{x, xt} Con{y, yt}:
      QExt.is_eq(x, y) && QExtList.is_eq(xt, yt)
    case _ _:
      False{}

type QLinVec is Data:
  QLV{coeffs: List<&2, QExt>, cval: QExt}

def QLinVec.norm(lv: QLinVec) -> QLinVec:
  match lv:
    case QLV{+cs, +c0}:
      +g = {Math.nz_div(Math.gcd_pair(QExt.gcd_nat(c0), QExtList.gcd_nat(cs))) : Nat}
      QLV{QExtList.div_nat(cs, g), QExt.div_nat(c0, g)}

def QLinVec.neg(lv: QLinVec) -> QLinVec:
  match lv:
    case QLV{cs, c0}:
      QLV{QExtList.neg(cs), QExt.neg(c0)}

def NatList.head_or_zero(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, _}:
      h

def Poly.is_linear_after_var(p: List<&2, Mono>, +v: Nat) -> Bool:
  match p:
    case Nil{}:
      True{}
    case Con{M{_, +vs}, rest}:
      +rem_len = {Nat.sub(List.length(&2, Nat, vs), Vars.count_eq(vs, v)) : Nat}
      Nat.is_le(rem_len, 1n) && Poly.is_linear_after_var(rest, v)

def Polys.all_linear_after_var(ps: List<&2, List<&2, Mono>>, +v: Nat) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{p, rest}:
      Poly.is_linear_after_var(p, v) && Polys.all_linear_after_var(rest, v)

def Poly.to_qlinvec_go(p: List<&2, Mono>, +vars: List<&2, Nat>, +v: Nat, +num_qe: QExt, +den2: Nat, +d: Nat, +max_k: Nat, +cs: List<&2, QExt>, +c0: QExt) -> QLinVec:
  match p:
    case Nil{}:
      QLinVec.norm(QLV{cs, c0})
    case Con{M{c, +vs}, rest}:
      +k = {Vars.count_eq(vs, v) : Nat}
      +rem_vs = {Vars.remove_k(k, vs, v) : List<&2, Nat>}
      +den_pow = {Math.pow_nat(Nat.sub(max_k, k), den2) : Nat}
      +term = {QExt.mul(QExt.from_sint(SInt.mul(c, Pos{den_pow})), QExt.pow_nat(k, num_qe, d), d) : QExt}
      +is_const = {List.is_empty(&2, Nat, rem_vs) : Bool}
      +cs2 = {Bool.pick(List<&2, QExt>, is_const, cs, QExtList.add_at(cs, vars, NatList.head_or_zero(rem_vs), term)) : List<&2, QExt>}
      +c02 = {Bool.pick(QExt, is_const, QExt.add(c0, term), c0) : QExt}
      Poly.to_qlinvec_go(rest, vars, v, num_qe, den2, d, max_k, cs2, c02)

def Poly.to_qlinvec(+p: List<&2, Mono>, +vars: List<&2, Nat>, +v: Nat, +num_qe: QExt, +den2: Nat, +d: Nat) -> QLinVec:
  +max_k = {Poly.max_deg(p, v) : Nat}
  Poly.to_qlinvec_go(p, vars, v, num_qe, den2, d, max_k, QExtList.zeros(List.length(&2, Nat, vars)), QExt.zero())

def Polys.to_qlinvecs(ps: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>, +v: Nat, +num_qe: QExt, +den2: Nat, +d: Nat) -> List<&2, QLinVec>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Poly.to_qlinvec(p, vars, v, num_qe, den2, d) <> Polys.to_qlinvecs(rest, vars, v, num_qe, den2, d)

type QPivRow is Data:
  QPR{col: Nat, vec: QLinVec}

def QLinVec.orient_col(lv: QLinVec, +col: Nat, +d: Nat) -> QLinVec:
  match lv:
    case QLV{+cs, +c0}:
      Bool.pick(QLinVec, QExt.is_neg(QExtList.get(cs, col), d), QLinVec.neg(QLV{cs, c0}), QLV{cs, c0})

type QPivSplit is Data:
  QPS{piv: QLinVec, rest: List<&2, QLinVec>}

def QPivSplit.prepend(lv: QLinVec, ps: QPivSplit) -> QPivSplit:
  match ps:
    case QPS{p, r}:
      QPS{p, lv <> r}

def QRREF.pick_pivot_if(is_z: Bool, +cs: List<&2, QExt>, +c0: QExt, +rest: List<&2, QLinVec>, +col: Nat, +d: Nat, rec: Maybe<&2, QPivSplit>) -> Maybe<&2, QPivSplit>:
  match is_z:
    case False{}:
      Some{QPS{QLinVec.orient_col(QLV{cs, c0}, col, d), rest}}
    case True{}:
      Maybe.map(&2, QPivSplit, QPivSplit, ps => QPivSplit.prepend(QLV{cs, c0}, ps), rec)

def QRREF.pick_pivot(rows: List<&2, QLinVec>, +col: Nat, +d: Nat) -> Maybe<&2, QPivSplit>:
  match rows:
    case Nil{}:
      None{}
    case Con{QLV{+cs, +c0}, +rest}:
      QRREF.pick_pivot_if(QExt.is_zero(QExtList.get(cs, col)), cs, c0, rest, col, d, QRREF.pick_pivot(rest, col, d))

def QLinVec.elim_with_if(is_z: Bool, tcs: List<&2, QExt>, tc0: QExt, pcs: List<&2, QExt>, pc0: QExt, +tc: QExt, +pc: QExt, +d: Nat) -> QLinVec:
  match is_z:
    case True{}:
      QLV{tcs, tc0}
    case False{}:
      +g = {Math.nz_div(Math.gcd_pair(QExt.gcd_nat(pc), QExt.gcd_nat(tc))) : Nat}
      +mp = {QExt.div_nat(pc, g) : QExt}
      +mt = {QExt.div_nat(tc, g) : QExt}
      QLinVec.norm(QLV{QExtList.comb(tcs, pcs, mp, mt, d), QExt.sub(QExt.mul(mp, tc0, d), QExt.mul(mt, pc0, d))})

def QLinVec.elim_with(target: QLinVec, piv: QLinVec, +col: Nat, +d: Nat) -> QLinVec:
  match target piv:
    case QLV{+tcs, tc0} QLV{+pcs, pc0}:
      +tc = {QExtList.get(tcs, col) : QExt}
      QLinVec.elim_with_if(QExt.is_zero(tc), tcs, tc0, pcs, pc0, tc, QExtList.get(pcs, col), d)

def QRREF.elim_rows(rows: List<&2, QLinVec>, +piv: QLinVec, +col: Nat, +d: Nat) -> List<&2, QLinVec>:
  match rows:
    case Nil{}:
      Nil{}
    case Con{r, rest}:
      QLinVec.elim_with(r, piv, col, d) <> QRREF.elim_rows(rest, piv, col, d)

def QRREF.elim_pivs(pivs: List<&2, QPivRow>, +piv: QLinVec, +col: Nat, +d: Nat) -> List<&2, QPivRow>:
  match pivs:
    case Nil{}:
      Nil{}
    case Con{QPR{pcol, pvec}, rest}:
      QPR{pcol, QLinVec.elim_with(pvec, piv, col, d)} <> QRREF.elim_pivs(rest, piv, col, d)

type QRREFState is Data:
  QRS{unused: List<&2, QLinVec>, pivs: List<&2, QPivRow>, free_cols: List<&2, Nat>}

def QRREF.step_mpiv(+col: Nat, +d: Nat, unused: List<&2, QLinVec>, pivs: List<&2, QPivRow>, free_cols: List<&2, Nat>, mpiv: Maybe<&2, QPivSplit>) -> QRREFState:
  match mpiv:
    case None{}:
      QRS{unused, pivs, List.append(&2, Nat, free_cols, [col])}
    case Some{QPS{+piv, rest_unused}}:
      QRS{QRREF.elim_rows(rest_unused, piv, col, d), QPR{col, piv} <> QRREF.elim_pivs(pivs, piv, col, d), free_cols}

def QRREF.step_col(+col: Nat, +d: Nat, st: QRREFState) -> QRREFState:
  match st:
    case QRS{+unused, pivs, free_cols}:
      QRREF.step_mpiv(col, d, unused, pivs, free_cols, QRREF.pick_pivot(unused, col, d))

def QRREF.run(rem_cols: Nat, +col: Nat, +d: Nat, st: QRREFState) -> QRREFState:
  match rem_cols:
    case 0n:
      st
    case 1n+rc:
      QRREF.run(rc, 1n+col, d, QRREF.step_col(col, d, st))

def QRREF.unused_consistent(rows: List<&2, QLinVec>) -> Bool:
  match rows:
    case Nil{}:
      True{}
    case Con{QLV{_, c0}, rest}:
      QExt.is_zero(c0) && QRREF.unused_consistent(rest)

def QPivRow.sum_free_ones(cs: List<&2, QExt>, +idx: Nat, +pcol: Nat) -> QExt:
  match cs:
    case Nil{}:
      QExt.zero()
    case Con{c, rest}:
      +term = {Bool.pick(QExt, Nat.is_eq(idx, pcol), QExt.zero(), QExt.neg(c)) : QExt}
      QExt.add(term, QPivRow.sum_free_ones(rest, 1n+idx, pcol))

def QPivRow.fast_pos_all(pivs: List<&2, QPivRow>, +d: Nat) -> Bool:
  match pivs:
    case Nil{}:
      True{}
    case Con{QPR{pcol, QLV{cs, c0}}, rest}:
      QExt.is_pos(QExt.add(QExt.neg(c0), QPivRow.sum_free_ones(cs, 0n, pcol)), d) && QPivRow.fast_pos_all(rest, d)

type QIneq is Data:
  QIQ{coeffs: List<&2, QExt>, cval: QExt}

def QIneq.norm(iq: QIneq) -> QIneq:
  match iq:
    case QIQ{+cs, +c0}:
      +g = {Math.nz_div(Math.gcd_pair(QExt.gcd_nat(c0), QExtList.gcd_nat(cs))) : Nat}
      QIQ{QExtList.div_nat(cs, g), QExt.div_nat(c0, g)}

def QIneq.is_eq(a: QIneq, b: QIneq) -> Bool:
  match a b:
    case QIQ{cs1, c1} QIQ{cs2, c2}:
      QExt.is_eq(c1, c2) && QExtList.is_eq(cs1, cs2)

def QIneq.insert_unique(xs: List<&2, QIneq>, +iq: QIneq) -> List<&2, QIneq>:
  match xs:
    case Nil{}:
      [iq]
    case Con{+h, +rest}:
      Bool.pick(List<&2, QIneq>, QIneq.is_eq(h, iq), h <> rest, h <> QIneq.insert_unique(rest, iq))

def QPivRow.neg_proj_free(+cs: List<&2, QExt>, free_cols: List<&2, Nat>) -> List<&2, QExt>:
  match free_cols:
    case Nil{}:
      Nil{}
    case Con{fc, rest}:
      QExt.neg(QExtList.get(cs, fc)) <> QPivRow.neg_proj_free(cs, rest)

def QFM.free_pos_ineqs(rem: Nat, +total: Nat, +idx: Nat) -> List<&2, QIneq>:
  match rem:
    case 0n:
      Nil{}
    case 1n+r:
      QIQ{QExtList.unit(total, idx), QExt.zero()} <> QFM.free_pos_ineqs(r, total, 1n+idx)

def QFM.piv_ineqs(pivs: List<&2, QPivRow>, +free_cols: List<&2, Nat>) -> List<&2, QIneq>:
  match pivs:
    case Nil{}:
      Nil{}
    case Con{QPR{_, QLV{cs, c0}}, rest}:
      QIneq.norm(QIQ{QPivRow.neg_proj_free(cs, free_cols), QExt.neg(c0)}) <> QFM.piv_ineqs(rest, free_cols)

type QHalfIneq is Data:
  QHI{mag: QExt, tail: List<&2, QExt>, cval: QExt}

def QFM.partition_nil(c0: QExt, res: List<&2, QHalfIneq> & (List<&2, QHalfIneq> & List<&2, QIneq>)) -> List<&2, QHalfIneq> & (List<&2, QHalfIneq> & List<&2, QIneq>):
  (ps, (ns, zs)) = res
  (ps, (ns, QIneq.insert_unique(zs, QIQ{Nil{}, c0})))

def QFM.partition_con(is_z: Bool, is_p: Bool, +h: QExt, tl: List<&2, QExt>, c0: QExt, res: List<&2, QHalfIneq> & (List<&2, QHalfIneq> & List<&2, QIneq>)) -> List<&2, QHalfIneq> & (List<&2, QHalfIneq> & List<&2, QIneq>):
  match is_z is_p res:
    case True{} _ Tuple{ps, Tuple{ns, zs}}:
      (ps, (ns, QIneq.insert_unique(zs, QIneq.norm(QIQ{tl, c0}))))
    case False{} True{} Tuple{ps, Tuple{ns, zs}}:
      (QHI{h, tl, c0} <> ps, (ns, zs))
    case False{} False{} Tuple{ps, Tuple{ns, zs}}:
      (ps, (QHI{QExt.neg(h), tl, c0} <> ns, zs))

def QFM.partition(iqs: List<&2, QIneq>, +d: Nat) -> List<&2, QHalfIneq> & (List<&2, QHalfIneq> & List<&2, QIneq>):
  match iqs:
    case Nil{}:
      (Nil{}, (Nil{}, Nil{}))
    case Con{QIQ{Nil{}, c0}, rest}:
      QFM.partition_nil(c0, QFM.partition(rest, d))
    case Con{QIQ{Con{+h, tl}, c0}, rest}:
      QFM.partition_con(QExt.is_zero(h), QExt.is_pos(h, d), h, tl, c0, QFM.partition(rest, d))

def QFM.pair_one(+ap: QExt, +atl: List<&2, QExt>, +ac0: QExt, +d: Nat, ns: List<&2, QHalfIneq>, acc: List<&2, QIneq>) -> List<&2, QIneq>:
  match ns:
    case Nil{}:
      acc
    case Con{QHI{+bn, btl, bc0}, rest}:
      +g = {Math.nz_div(Math.gcd_pair(QExt.gcd_nat(ap), QExt.gcd_nat(bn))) : Nat}
      +ma = {QExt.div_nat(bn, g) : QExt}
      +mb = {QExt.div_nat(ap, g) : QExt}
      +comb = {QIneq.norm(QIQ{QExtList.lin_pos(atl, btl, ma, mb, d), QExt.add(QExt.mul(ma, ac0, d), QExt.mul(mb, bc0, d))}) : QIneq}
      QFM.pair_one(ap, atl, ac0, d, rest, QIneq.insert_unique(acc, comb))

def QFM.pair_all(ps: List<&2, QHalfIneq>, +ns: List<&2, QHalfIneq>, +d: Nat, acc: List<&2, QIneq>) -> List<&2, QIneq>:
  match ps:
    case Nil{}:
      acc
    case Con{QHI{ap, atl, ac0}, rest}:
      QFM.pair_all(rest, ns, d, QFM.pair_one(ap, atl, ac0, d, ns, acc))

def QFM.consts_pos(iqs: List<&2, QIneq>, +d: Nat) -> Bool:
  match iqs:
    case Nil{}:
      True{}
    case Con{QIQ{_, c0}, rest}:
      QExt.is_pos(c0, d) && QFM.consts_pos(rest, d)

def QFM.step_part(+d: Nat, res: List<&2, QHalfIneq> & (List<&2, QHalfIneq> & List<&2, QIneq>)) -> List<&2, QIneq>:
  (ps, (ns, zs)) = res
  QFM.pair_all(ps, ns, d, zs)

def QFM.elim(rem_vars: Nat, +d: Nat, iqs: List<&2, QIneq>) -> Bool:
  match rem_vars:
    case 0n:
      QFM.consts_pos(iqs, d)
    case 1n+rv:
      QFM.elim(rv, d, QFM.step_part(d, QFM.partition(iqs, d)))

def Sat.solve_qfast(fast_ok: Bool, pivs: List<&2, QPivRow>, +free_cols: List<&2, Nat>, +d: Nat) -> Bool:
  match fast_ok:
    case True{}:
      True{}
    case False{}:
      +nf = {List.length(&2, Nat, free_cols) : Nat}
      QFM.elim(nf, d, List.append(&2, QIneq, QFM.free_pos_ineqs(nf, nf, 0n), QFM.piv_ineqs(pivs, free_cols)))

def Sat.solve_qcons(cons_ok: Bool, +pivs: List<&2, QPivRow>, free_cols: List<&2, Nat>, +d: Nat) -> Bool:
  match cons_ok:
    case False{}:
      False{}
    case True{}:
      Sat.solve_qfast(QPivRow.fast_pos_all(pivs, d), pivs, free_cols, d)

def Sat.solve_qrref(st: QRREFState, +d: Nat) -> Bool:
  match st:
    case QRS{unused, pivs, free_cols}:
      Sat.solve_qcons(QRREF.unused_consistent(unused), pivs, free_cols, d)

def Sat.solve_qlinear_k(k: Nat, rows: List<&2, QLinVec>, +d: Nat) -> Bool:
  match k:
    case 0n:
      QRREF.unused_consistent(rows)
    case 1n+kp:
      Sat.solve_qrref(QRREF.run(1n+kp, 0n, d, QRS{rows, Nil{}, Nil{}}), d)

def Sat.check_qext_roots(roots: List<&2, QExt>, +v: Nat, +den2: Nat, +d: Nat, +all_others: List<&2, List<&2, Mono>>, +rem_vars: List<&2, Nat>) -> Bool:
  match roots:
    case Nil{}:
      False{}
    case Con{+num_qe, rest}:
      +ok = {QExt.is_pos(num_qe, d) && Sat.solve_qlinear_k(List.length(&2, Nat, rem_vars), Polys.to_qlinvecs(all_others, rem_vars, v, num_qe, den2, d), d) : Bool}
      ok || Sat.check_qext_roots(rest, v, den2, d, all_others, rem_vars)

# Nonlinear structural reductions for Sat.solve
def Poly.univar_coeff(p: List<&2, Mono>, +v: Nat, +deg: Nat) -> SInt:
  match p:
    case Nil{}:
      Pos{0n}
    case Con{M{c, vs}, rest}:
      +tail_c = {Poly.univar_coeff(rest, v, deg) : SInt}
      Bool.pick(SInt, Nat.is_eq(Vars.count_eq(vs, v), deg), SInt.add(c, tail_c), tail_c)

type RatPair is Data:
  RPair{num: Nat, den: Nat}

def RatPair.make(+n: Nat, +d: Nat) -> RatPair:
  +g = {Math.nz_div(Math.gcd_pair(n, d)) : Nat}
  RPair{Nat.div(n, g), Nat.div(d, g)}

def RatPair.from_sint(+n: SInt, +d: Nat) -> List<&2, RatPair>:
  Bool.pick(List<&2, RatPair>, SInt.is_pos(n), [RatPair.make(SInt.abs_nat(n), d)], Nil{})

def Poly.without_var(p: List<&2, Mono>, +v: Nat) -> List<&2, Mono>:
  Poly.lead_coeff_deg(p, v, 0n)

def Poly.is_pure_power_in_var(p: List<&2, Mono>, +v: Nat, +d: Nat) -> Bool:
  match p:
    case Nil{}:
      True{}
    case Con{M{_, vs}, rest}:
      +cnt = {Vars.count_eq(vs, v) : Nat}
      (Nat.is_eq(cnt, d) || Nat.is_eq(cnt, 0n)) && Poly.is_pure_power_in_var(rest, v, d)

def Poly.is_sign_def_isolated(+p: List<&2, Mono>, +v: Nat) -> Bool:
  +d = {Poly.max_deg(p, v) : Nat}
  +pure = {Nat.is_gt(d, 0n) && Poly.is_pure_power_in_var(p, v, d) : Bool}
  +a = {Poly.lead_coeff_deg(p, v, d) : List<&2, Mono>}
  +b = {Poly.without_var(p, v) : List<&2, Mono>}
  pure && ((Poly.is_all_pos(a) && Poly.is_all_neg(b)) || (Poly.is_all_neg(a) && Poly.is_all_pos(b)))

def Polys.drop_var(ps: List<&2, List<&2, Mono>>, +v: Nat) -> List<&2, List<&2, Mono>>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      +rec = {Polys.drop_var(rest, v) : List<&2, List<&2, Mono>>}
      Bool.pick(List<&2, List<&2, Mono>>, Poly.has_var_any(p, v), rec, p <> rec)

def Polys.find_poly_with_var(ps: List<&2, List<&2, Mono>>, +v: Nat) -> Maybe<&2, List<&2, Mono>>:
  match ps:
    case Nil{}:
      None{}
    case Con{+p, rest}:
      Bool.pick(Maybe<&2, List<&2, Mono>>, Poly.has_var_any(p, v), Some{p}, Polys.find_poly_with_var(rest, v))

def Sat.find_isolated_check(mp: Maybe<&2, List<&2, Mono>>, +v: Nat) -> Maybe<&2, Nat>:
  match mp:
    case None{}:
      None{}
    case Some{p}:
      Bool.pick(Maybe<&2, Nat>, Poly.is_sign_def_isolated(p, v), Some{v}, None{})

def Sat.find_isolated_var(vs: List<&2, Nat>, +all_ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Nat>:
  match vs:
    case Nil{}:
      None{}
    case Con{+v, rest}:
      +cnt1 = {Nat.is_eq(Polys.count_containing(all_ps, v), 1n) : Bool}
      +here = {Bool.pick(Maybe<&2, Nat>, cnt1, Sat.find_isolated_check(Polys.find_poly_with_var(all_ps, v), v), None{}) : Maybe<&2, Nat>}
      Maybe.alt(Nat, here, Sat.find_isolated_var(rest, all_ps))

# Sign-definite monomial substitution: `(c_nat * a_vars) * v = neg_b` with `neg_b` all-positive
def Polys.max_deg_var(ps: List<&2, List<&2, Mono>>, +v: Nat) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{p, rest}:
      Nat.max(Poly.max_deg(p, v), Polys.max_deg_var(rest, v))

def Poly.subst_monom_go(p: List<&2, Mono>, +v: Nat, +a_poly: List<&2, Mono>, +neg_b: List<&2, Mono>, +max_d: Nat) -> List<&2, Mono>:
  match p:
    case Nil{}:
      Nil{}
    case Con{M{c, +vs}, rest}:
      +r = {Vars.count_eq(vs, v) : Nat}
      +vs_rem = {Vars.remove_k(r, vs, v) : List<&2, Nat>}
      +base_m = {Poly.mul(Poly.pow_nat(Nat.sub(max_d, r), a_poly), Poly.pow_nat(r, neg_b)) : List<&2, Mono>}
      +term = {Poly.scale_mono(base_m, M{c, vs_rem}) : List<&2, Mono>}
      Poly.add(term, Poly.subst_monom_go(rest, v, a_poly, neg_b, max_d))

def Poly.subst_monom(+p: List<&2, Mono>, +v: Nat, +a_poly: List<&2, Mono>, +neg_b: List<&2, Mono>) -> List<&2, Mono>:
  +d = {Poly.max_deg(p, v) : Nat}
  Bool.pick(List<&2, Mono>, Nat.is_eq(d, 0n), p, Poly.subst_monom_go(p, v, a_poly, neg_b, d))

def Polys.subst_monom_list(ps: List<&2, List<&2, Mono>>, +v: Nat, +a_poly: List<&2, Mono>, +neg_b: List<&2, Mono>) -> List<&2, List<&2, Mono>>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Poly.subst_monom(p, v, a_poly, neg_b) <> Polys.subst_monom_list(rest, v, a_poly, neg_b)

type MonomSubstHit is Data:
  MSH{var_id: Nat, a_poly: List<&2, Mono>, neg_b: List<&2, Mono>, others: List<&2, List<&2, Mono>>}

type MonomVarCand is Data:
  MVC{var_id: Nat, a_poly: List<&2, Mono>, neg_b: List<&2, Mono>}

def Poly.check_monom_cand(a_raw: List<&2, Mono>, +p: List<&2, Mono>, +v: Nat, +all_others: List<&2, List<&2, Mono>>) -> Maybe<&2, MonomVarCand>:
  match a_raw:
    case Con{M{+ca, +avs}, Nil{}}:
      +ori_p = {Bool.pick(List<&2, Mono>, SInt.is_neg(ca), Poly.neg(p), p) : List<&2, Mono>}
      +b = {Poly.without_var(ori_p, v) : List<&2, Mono>}
      +neg_b = {Poly.neg(b) : List<&2, Mono>}
      +ok = {Nat.is_eq(Poly.max_deg(p, v), 1n) && Nat.is_le(List.length(&2, Nat, avs), 1n) && Poly.is_all_pos(neg_b) && Nat.is_le(Poly.total_deg(neg_b), 2n) && Nat.is_le(List.length(&2, Mono, neg_b), 3n) && Nat.is_gt(Polys.count_containing(all_others, v), 0n) && Nat.is_le(Polys.max_deg_var(all_others, v), 2n) : Bool}
      Bool.pick(Maybe<&2, MonomVarCand>, ok, Some{MVC{v, [M{Pos{SInt.abs_nat(ca)}, avs}], neg_b}}, None{})
    case _:
      None{}

def Poly.pick_monom_var(vs: List<&2, Nat>, +p: List<&2, Mono>, +all_others: List<&2, List<&2, Mono>>) -> Maybe<&2, MonomVarCand>:
  match vs:
    case Nil{}:
      None{}
    case Con{+v, rest}:
      Maybe.alt(MonomVarCand,
        Poly.check_monom_cand(Poly.coeff_of_var(p, v), p, v, all_others),
        Poly.pick_monom_var(rest, p, all_others))

def Sat.mk_msh(mvc: MonomVarCand, others: List<&2, List<&2, Mono>>) -> MonomSubstHit:
  match mvc:
    case MVC{v, a_poly, neg_b}:
      MSH{v, a_poly, neg_b, others}

def Polys.WithoutIdx(ps: List<&2, List<&2, Mono>>, +skip: Nat, +cur: Nat) -> List<&2, List<&2, Mono>>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      +rec = {Polys.WithoutIdx(rest, skip, 1n+cur) : List<&2, List<&2, Mono>>}
      Bool.pick(List<&2, List<&2, Mono>>, Nat.is_eq(skip, cur), rec, p <> rec)

def Sat.find_monom_subst_go(ps: List<&2, List<&2, Mono>>, +all_ps: List<&2, List<&2, Mono>>, +def_lin: List<&2, List<&2, Mono>>, +idx: Nat) -> Maybe<&2, MonomSubstHit>:
  match ps:
    case Nil{}:
      None{}
    case Con{+p, rest}:
      +others = {Polys.WithoutIdx(all_ps, idx, 0n) : List<&2, List<&2, Mono>>}
      +all_others = {List.append(&2, List<&2, Mono>, others, def_lin) : List<&2, List<&2, Mono>>}
      +hit = {Poly.pick_monom_var(Poly.collect_vars(p, Nil{}), p, all_others) : Maybe<&2, MonomVarCand>}
      Maybe.alt(MonomSubstHit,
        Maybe.map(&2, MonomVarCand, MonomSubstHit, mvc => Sat.mk_msh(mvc, others), hit),
        Sat.find_monom_subst_go(rest, all_ps, def_lin, 1n+idx))

type LinSubstHit is Data:
  LSH{var_id: Nat, c_nat: Nat, rhs: List<&2, Mono>, lin_poly: List<&2, Mono>, others: List<&2, List<&2, Mono>>}

type SharedLinVar is Data:
  SLV{var_id: Nat, c_nat: Nat, rhs: List<&2, Mono>}

def Poly.pick_shared_lin_var(vs: List<&2, Nat>, +p: List<&2, Mono>, +others: List<&2, List<&2, Mono>>) -> Maybe<&2, SharedLinVar>:
  match vs:
    case Nil{}:
      None{}
    case Con{+v, rest}:
      +in_others = {Nat.is_gt(Polys.count_containing(others, v), 0n) : Bool}
      +cv_poly = {Poly.coeff_of_var(p, v) : List<&2, Mono>}
      +c_sint = {Poly.univar_coeff(p, v, 1n) : SInt}
      +is_const_c = {Nat.is_eq(Poly.max_deg(p, v), 1n) && Nat.is_eq(Poly.total_deg(cv_poly), 0n) && Bool.not(SInt.is_zero(c_sint)) : Bool}
      +oriented_p = {Bool.pick(List<&2, Mono>, SInt.is_neg(c_sint), Poly.neg(p), p) : List<&2, Mono>}
      +rhs = {Poly.neg(Poly.without_var(oriented_p, v)) : List<&2, Mono>}
      Bool.pick(Maybe<&2, SharedLinVar>,
        in_others && is_const_c,
        Some{SLV{v, SInt.abs_nat(c_sint), rhs}},
        Poly.pick_shared_lin_var(rest, p, others))

def Sat.mk_lsh(slv: SharedLinVar, p: List<&2, Mono>, others: List<&2, List<&2, Mono>>) -> LinSubstHit:
  match slv:
    case SLV{v, cn, rhs}:
      LSH{v, cn, rhs, p, others}

def Sat.find_lin_subst_go(ps: List<&2, List<&2, Mono>>, +all_ps: List<&2, List<&2, Mono>>, +idx: Nat) -> Maybe<&2, LinSubstHit>:
  match ps:
    case Nil{}:
      None{}
    case Con{+p, rest}:
      +is_lin = {Nat.is_eq(Poly.total_deg(p), 1n) : Bool}
      +others = {Polys.WithoutIdx(all_ps, idx, 0n) : List<&2, List<&2, Mono>>}
      +hit = {Bool.pick(Maybe<&2, SharedLinVar>, is_lin, Poly.pick_shared_lin_var(Poly.collect_vars(p, Nil{}), p, others), None{}) : Maybe<&2, SharedLinVar>}
      Maybe.alt(LinSubstHit,
        Maybe.map(&2, SharedLinVar, LinSubstHit, slv => Sat.mk_lsh(slv, p, others), hit),
        Sat.find_lin_subst_go(rest, all_ps, 1n+idx))

def Polys.subst_lin_list(ps: List<&2, List<&2, Mono>>, +v: Nat, +c_nat: Nat, +rhs: List<&2, Mono>) -> List<&2, List<&2, Mono>>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Poly.subst_lin(p, v, c_nat, rhs) <> Polys.subst_lin_list(rest, v, c_nat, rhs)

type UnivarHit is Data:
  UH{var_id: Nat, poly: List<&2, Mono>, others: List<&2, List<&2, Mono>>}

def Sat.find_univar_deg1_go(ps: List<&2, List<&2, Mono>>, +all_ps: List<&2, List<&2, Mono>>, +idx: Nat) -> Maybe<&2, UnivarHit>:
  match ps:
    case Nil{}:
      None{}
    case Con{+p, rest}:
      +pvs = {Poly.collect_vars(p, Nil{}) : List<&2, Nat>}
      +is_u1 = {Nat.is_eq(List.length(&2, Nat, pvs), 1n) && Nat.is_eq(Poly.total_deg(p), 1n) : Bool}
      Bool.pick(Maybe<&2, UnivarHit>,
        is_u1,
        Some{UH{NatList.head_or_zero(pvs), p, Polys.WithoutIdx(all_ps, idx, 0n)}},
        Sat.find_univar_deg1_go(rest, all_ps, 1n+idx))

def Poly.is_sq_quad(+up: List<&2, Mono>, +v: Nat) -> Bool:
  +raw_c2 = {Poly.univar_coeff(up, v, 2n) : SInt}
  +ori = {Bool.pick(List<&2, Mono>, SInt.is_neg(raw_c2), Poly.neg(up), up) : List<&2, Mono>}
  +c2 = {Poly.univar_coeff(ori, v, 2n) : SInt}
  +c1 = {Poly.univar_coeff(ori, v, 1n) : SInt}
  +c0 = {Poly.univar_coeff(ori, v, 0n) : SInt}
  +disc = {SInt.sub(SInt.mul(c1, c1), SInt.mul(Pos{4n}, SInt.mul(c2, c0))) : SInt}
  +d = {SInt.abs_nat(disc) : Nat}
  +s = {Math.isqrt(d) : Nat}
  Bool.not(SInt.is_neg(disc)) && Nat.is_eq(Nat.mul(s, s), d)

def Sat.find_ready_univar_go(ps: List<&2, List<&2, Mono>>, +all_ps: List<&2, List<&2, Mono>>, +def_lin: List<&2, List<&2, Mono>>, +idx: Nat) -> Maybe<&2, UnivarHit>:
  match ps:
    case Nil{}:
      None{}
    case Con{+p, rest}:
      +pvs = {Poly.collect_vars(p, Nil{}) : List<&2, Nat>}
      +v = {NatList.head_or_zero(pvs) : Nat}
      +deg = {Poly.max_deg(p, v) : Nat}
      +others = {Polys.WithoutIdx(all_ps, idx, 0n) : List<&2, List<&2, Mono>>}
      +all_others = {List.append(&2, List<&2, Mono>, others, def_lin) : List<&2, List<&2, Mono>>}
      +v_absent = {Nat.is_eq(Polys.count_containing(all_others, v), 0n) : Bool}
      +cd = {Poly.univar_coeff(p, v, deg) : SInt}
      +c0 = {Poly.univar_coeff(p, v, 0n) : SInt}
      +ivt_pos = {(SInt.is_pos(cd) && SInt.is_neg(c0)) || (SInt.is_neg(cd) && SInt.is_pos(c0)) : Bool}
      +ready_d2 = {Nat.is_eq(deg, 2n) && (Poly.is_sq_quad(p, v) || v_absent || Polys.all_linear_after_var(all_others, v)) : Bool}
      +ready_hi = {Nat.is_ge(deg, 3n) && v_absent && ivt_pos : Bool}
      +ok = {Nat.is_eq(List.length(&2, Nat, pvs), 1n) && (Nat.is_eq(deg, 1n) || ready_d2 || ready_hi) : Bool}
      Bool.pick(Maybe<&2, UnivarHit>,
        ok,
        Some{UH{v, p, others}},
        Sat.find_ready_univar_go(rest, all_ps, def_lin, 1n+idx))

def Poly.first_nonlin_var(p: List<&2, Mono>) -> Maybe<&2, Nat>:
  match p:
    case Nil{}:
      None{}
    case Con{M{_, Con{v1, Con{_, _}}}, _}:
      Some{v1}
    case Con{_, rest}:
      Poly.first_nonlin_var(rest)

def Polys.first_multivar_nonlin(ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Nat>:
  match ps:
    case Nil{}:
      None{}
    case Con{+p, rest}:
      +multi = {Nat.is_gt(List.length(&2, Nat, Poly.collect_vars(p, Nil{})), 1n) : Bool}
      +here = {Bool.pick(Maybe<&2, Nat>, multi, Poly.first_nonlin_var(p), None{}) : Maybe<&2, Nat>}
      Maybe.alt(Nat, here, Polys.first_multivar_nonlin(rest))

def Polys.first_nonlin_var(ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Nat>:
  match ps:
    case Nil{}:
      None{}
    case Con{p, rest}:
      Maybe.alt(Nat, Poly.first_nonlin_var(p), Polys.first_nonlin_var(rest))

def Sat.trial_rats() -> List<&2, RatPair>:
  [
    RPair{1n, 1n}, RPair{2n, 1n}, RPair{1n, 2n}, RPair{3n, 5n}, RPair{4n, 5n},
    RPair{3n, 1n}, RPair{1n, 3n}, RPair{2n, 3n}, RPair{3n, 2n}, RPair{4n, 1n},
    RPair{1n, 4n}, RPair{5n, 1n}
  ]

# Single-recursion worklist solver (zero mutual recursion, lazy rational branching)
type SatTask is Data:
  ST{ps: List<&2, List<&2, Mono>>, def_lin: List<&2, List<&2, Mono>>, vars: List<&2, Nat>}
  STSubst{var_id: Nat, num: Nat, den: Nat, ps: List<&2, List<&2, Mono>>, def_lin: List<&2, List<&2, Mono>>, vars: List<&2, Nat>}

type SatStep is Data:
  SatYes{}
  SatNo{}
  SatSub{tasks: List<&2, SatTask>}

def Sat.tasks_for_rats(cands: List<&2, RatPair>, +ps: List<&2, List<&2, Mono>>, +def_lin: List<&2, List<&2, Mono>>, +v: Nat, +rem_vars: List<&2, Nat>) -> List<&2, SatTask>:
  match cands:
    case Nil{}:
      Nil{}
    case Con{RPair{pn, qd}, rest}:
      STSubst{v, pn, qd, ps, def_lin, rem_vars} <> Sat.tasks_for_rats(rest, ps, def_lin, v, rem_vars)

def Sat.step_quad_irrat(v_in_rest: Bool, +c1: SInt, +den2: Nat, +d: Nat, +v: Nat, +others: List<&2, List<&2, Mono>>, +def_lin: List<&2, List<&2, Mono>>, +rem_vars: List<&2, Nat>) -> SatStep:
  match v_in_rest:
    case False{}:
      SatSub{[ST{others, def_lin, rem_vars}]}
    case True{}:
      +roots = {[QE{SInt.neg(c1), Pos{1n}}, QE{SInt.neg(c1), NegS{0n}}] : List<&2, QExt>}
      +all_others = {List.append(&2, List<&2, Mono>, others, def_lin) : List<&2, List<&2, Mono>>}
      Bool.pick(SatStep, Sat.check_qext_roots(roots, v, den2, d, all_others, rem_vars), SatYes{}, SatNo{})

def Sat.step_quad_pos(has_pos: Bool, is_sq: Bool, +v: Nat, +c1: SInt, +den2: Nat, +disc_abs: Nat, +s: Nat, +others: List<&2, List<&2, Mono>>, +ps: List<&2, List<&2, Mono>>, +def_lin: List<&2, List<&2, Mono>>, +rem_vars: List<&2, Nat>) -> SatStep:
  match has_pos:
    case False{}:
      SatNo{}
    case True{}:
      match is_sq:
        case True{}:
          +exact_roots = {List.append(&2, RatPair,
            RatPair.from_sint(SInt.add(SInt.neg(c1), Pos{s}), den2),
            RatPair.from_sint(SInt.sub(SInt.neg(c1), Pos{s}), den2)) : List<&2, RatPair>}
          SatSub{Sat.tasks_for_rats(exact_roots, ps, def_lin, v, rem_vars)}
        case False{}:
          +all_others = {List.append(&2, List<&2, Mono>, others, def_lin) : List<&2, List<&2, Mono>>}
          Sat.step_quad_irrat(Nat.is_gt(Polys.count_containing(all_others, v), 0n), c1, den2, disc_abs, v, others, def_lin, rem_vars)

def Sat.step_quad(+v: Nat, +up: List<&2, Mono>, others: List<&2, List<&2, Mono>>, ps: List<&2, List<&2, Mono>>, def_lin: List<&2, List<&2, Mono>>, rem_vars: List<&2, Nat>) -> SatStep:
  +raw_c2 = {Poly.univar_coeff(up, v, 2n) : SInt}
  +ori = {Bool.pick(List<&2, Mono>, SInt.is_neg(raw_c2), Poly.neg(up), up) : List<&2, Mono>}
  +c2 = {Poly.univar_coeff(ori, v, 2n) : SInt}
  +c1 = {Poly.univar_coeff(ori, v, 1n) : SInt}
  +c0 = {Poly.univar_coeff(ori, v, 0n) : SInt}
  +disc = {SInt.sub(SInt.mul(c1, c1), SInt.mul(Pos{4n}, SInt.mul(c2, c0))) : SInt}
  +has_pos_real = {Bool.not(SInt.is_neg(disc)) && (SInt.is_neg(c0) || (SInt.is_pos(c0) && SInt.is_neg(c1))) : Bool}
  +disc_abs = {SInt.abs_nat(disc) : Nat}
  +s = {Math.isqrt(disc_abs) : Nat}
  +is_sq = {Nat.is_eq(Nat.mul(s, s), disc_abs) : Bool}
  +den2 = {Nat.mul(2n, Math.nz_div(SInt.abs_nat(c2))) : Nat}
  Sat.step_quad_pos(has_pos_real, is_sq, v, c1, den2, disc_abs, s, others, ps, def_lin, rem_vars)

def Sat.step_univar_deg(is_d1: Bool, is_d2: Bool, +deg: Nat, +v: Nat, +up: List<&2, Mono>, +others: List<&2, List<&2, Mono>>, +ps: List<&2, List<&2, Mono>>, +def_lin: List<&2, List<&2, Mono>>, +rem_vars: List<&2, Nat>) -> SatStep:
  match is_d1:
    case True{}:
      +c1 = {Poly.univar_coeff(up, v, 1n) : SInt}
      +c0 = {Poly.univar_coeff(up, v, 0n) : SInt}
      +has_pos1 = {(SInt.is_pos(c1) && SInt.is_neg(c0)) || (SInt.is_neg(c1) && SInt.is_pos(c0)) : Bool}
      Bool.pick(SatStep,
        has_pos1,
        SatSub{[STSubst{v, SInt.abs_nat(c0), Math.nz_div(SInt.abs_nat(c1)), others, def_lin, rem_vars}]},
        SatNo{})
    case False{}:
      match is_d2:
        case True{}:
          Sat.step_quad(v, up, others, ps, def_lin, rem_vars)
        case False{}:
          +cd = {Poly.univar_coeff(up, v, deg) : SInt}
          +c0 = {Poly.univar_coeff(up, v, 0n) : SInt}
          +ivt_pos = {(SInt.is_pos(cd) && SInt.is_neg(c0)) || (SInt.is_neg(cd) && SInt.is_pos(c0)) : Bool}
          Bool.pick(SatStep, ivt_pos, SatSub{[ST{others, def_lin, rem_vars}]}, SatNo{})

def Sat.step_univar(uh: UnivarHit, ps: List<&2, List<&2, Mono>>, def_lin: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>) -> SatStep:
  match uh:
    case UH{+v, +up, others}:
      +deg = {Poly.max_deg(up, v) : Nat}
      Sat.step_univar_deg(Nat.is_eq(deg, 1n), Nat.is_eq(deg, 2n), deg, v, up, others, ps, def_lin, NatList.remove_val(vars, v))

def Sat.step_branch_var(mv: Maybe<&2, Nat>, +ps: List<&2, List<&2, Mono>>, +def_lin: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>) -> SatStep:
  match mv:
    case None{}:
      SatNo{}
    case Some{+v}:
      SatSub{Sat.tasks_for_rats(Sat.trial_rats(), ps, def_lin, v, NatList.remove_val(vars, v))}

def Sat.step_after_ready_univar(mu: Maybe<&2, UnivarHit>, +ps: List<&2, List<&2, Mono>>, +def_lin: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>) -> SatStep:
  match mu:
    case Some{uh}:
      Sat.step_univar(uh, ps, def_lin, vars)
    case None{}:
      Sat.step_branch_var(Maybe.alt(Nat, Polys.first_multivar_nonlin(ps), Polys.first_nonlin_var(ps)), ps, def_lin, vars)

def Sat.step_after_linsubst(ml: Maybe<&2, LinSubstHit>, +ps: List<&2, List<&2, Mono>>, +def_lin: List<&2, List<&2, Mono>>, vars: List<&2, Nat>) -> SatStep:
  match ml:
    case Some{LSH{+v, +cn, +rhs, lp, others}}:
      SatSub{[ST{Polys.subst_lin_list(others, v, cn, rhs), lp <> Polys.subst_lin_list(def_lin, v, cn, rhs), vars}]}
    case None{}:
      Sat.step_after_ready_univar(Sat.find_ready_univar_go(ps, ps, def_lin, 0n), ps, def_lin, vars)

def Sat.step_after_monom(mm: Maybe<&2, MonomSubstHit>, +ps: List<&2, List<&2, Mono>>, +def_lin: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>) -> SatStep:
  match mm:
    case Some{MSH{+v, +a_poly, +neg_b, others}}:
      +sub_others = {Polys.subst_monom_list(others, v, a_poly, neg_b) : List<&2, List<&2, Mono>>}
      +sub_dl = {Polys.subst_monom_list(def_lin, v, a_poly, neg_b) : List<&2, List<&2, Mono>>}
      SatSub{[ST{List.append(&2, List<&2, Mono>, sub_others, sub_dl), Nil{}, NatList.remove_val(vars, v)}]}
    case None{}:
      Sat.step_after_linsubst(Sat.find_lin_subst_go(ps, ps, 0n), ps, def_lin, vars)

def Sat.step_after_isolated(mi: Maybe<&2, Nat>, +ps: List<&2, List<&2, Mono>>, +def_lin: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>) -> SatStep:
  match mi:
    case Some{+v}:
      SatSub{[ST{Polys.drop_var(ps, v), Polys.drop_var(def_lin, v), NatList.remove_val(vars, v)}]}
    case None{}:
      Sat.step_after_monom(Sat.find_monom_subst_go(ps, ps, def_lin, 0n), ps, def_lin, vars)

def Sat.step_after_u1(mu1: Maybe<&2, UnivarHit>, +ps: List<&2, List<&2, Mono>>, +def_lin: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>) -> SatStep:
  match mu1:
    case Some{uh}:
      Sat.step_univar(uh, ps, def_lin, vars)
    case None{}:
      +all_ps = {List.append(&2, List<&2, Mono>, ps, def_lin) : List<&2, List<&2, Mono>>}
      Sat.step_after_isolated(Sat.find_isolated_var(vars, all_ps), ps, def_lin, vars)

def Sat.step_normed_lin(all_lin: Bool, +ps: List<&2, List<&2, Mono>>, +def_lin: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>) -> SatStep:
  match all_lin:
    case True{}:
      Bool.pick(SatStep, Sat.solve_linear(List.append(&2, List<&2, Mono>, ps, def_lin), vars), SatYes{}, SatNo{})
    case False{}:
      Sat.step_after_u1(Sat.find_univar_deg1_go(ps, ps, 0n), ps, def_lin, vars)

def Sat.step_task(+ps: List<&2, List<&2, Mono>>, +def_lin: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>) -> SatStep:
  +bad = {Polys.has_sign_contradiction(ps) || Polys.has_sign_contradiction(def_lin) : Bool}
  Bool.pick(SatStep, bad, SatNo{}, Sat.step_normed_lin(Polys.all_linear(ps), ps, def_lin, vars))

def SatStep.is_yes(step: SatStep) -> Bool:
  match step:
    case SatYes{}:
      True{}
    case _:
      False{}

def SatStep.next_stack(step: SatStep, rest: List<&2, SatTask>) -> List<&2, SatTask>:
  match step:
    case SatSub{sub}:
      List.append(&2, SatTask, sub, rest)
    case _:
      rest

def Sat.solve_work(fuel: Nat, found: Bool, stack: List<&2, SatTask>) -> Bool:
  match fuel found stack:
    case _ True{} _:
      True{}
    case 0n False{} _:
      False{}
    case 1n+f False{} Nil{}:
      False{}
    case 1n+f False{} Con{ST{ps, def_lin, +vars}, rest}:
      +step = {Sat.step_task(Polys.norm_pos(ps, vars), Polys.norm_pos(def_lin, vars), vars) : SatStep}
      Sat.solve_work(f, SatStep.is_yes(step), SatStep.next_stack(step, rest))
    case 1n+f False{} Con{STSubst{+v, +pn, +qd, ps, def_lin, +vars}, rest}:
      +ps2 = {Polys.norm_pos(Polys.subst_rat(ps, v, pn, qd), vars) : List<&2, List<&2, Mono>>}
      +dl2 = {Polys.norm_pos(Polys.subst_rat(def_lin, v, pn, qd), vars) : List<&2, List<&2, Mono>>}
      +step = {Sat.step_task(ps2, dl2, vars) : SatStep}
      Sat.solve_work(f, SatStep.is_yes(step), SatStep.next_stack(step, rest))

def Sat.check_premises(+ps: List<&2, List<&2, Mono>>, +num_vars: Nat) -> Bool:
  Sat.solve_work(256n, False{}, [ST{ps, Nil{}, Nat.range_go(num_vars, 0n)}])

# ==============================================================================
# 6. Algebraic Entailment Solver & Verified Certificate Generator
#    (Generalized Variable Elimination + Bounded-Monomial Exact RREF)
# ==============================================================================

type Cert is Data:
  Cert{w: List<&2, Mono>, mults: List<&2, List<&2, Mono>>}

def Polys.zeros(m: Nat) -> List<&2, List<&2, Mono>>:
  match m:
    case 0n:
      Nil{}
    case 1n+mp:
      Nil{} <> Polys.zeros(mp)

def Polys.single_mono(m: Nat, idx: Nat, +mono: Mono) -> List<&2, List<&2, Mono>>:
  match m:
    case 0n:
      Nil{}
    case 1n+mp:
      match idx:
        case 0n:
          Poly.insert_mono(Nil{}, mono) <> Polys.zeros(mp)
        case 1n+ip:
          Nil{} <> Polys.single_mono(mp, ip, mono)

def Polys.unit(m: Nat, idx: Nat) -> List<&2, List<&2, Mono>>:
  Polys.single_mono(m, idx, M{Pos{1n}, Nil{}})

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

def Cert.cancel_vars_pair(vs: List<&2, Nat>, res: List<&2, Mono> & List<&2, List<&2, Mono>>) -> List<&2, Mono> & List<&2, List<&2, Mono>>:
  (w, ms) = res
  Cert.cancel_vars(vs, w, ms)

def Cert.cancel_vars_fuel(fuel: Nat, +vs: List<&2, Nat>, res: List<&2, Mono> & List<&2, List<&2, Mono>>) -> List<&2, Mono> & List<&2, List<&2, Mono>>:
  match fuel:
    case 0n:
      res
    case 1n+f:
      Cert.cancel_vars_fuel(f, vs, Cert.cancel_vars_pair(vs, res))

def Cert.finalize(vars: List<&2, Nat>, w: List<&2, Mono>, ms: List<&2, List<&2, Mono>>) -> Cert:
  Cert.finalize_step(Cert.cancel_vars_fuel(6n, vars, (w, ms)))

def Cert.validate(c: Cert, q: List<&2, Mono>, ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Cert>:
  match c:
    case Cert{+w, +ms}:
      Bool.pick(Maybe<&2, Cert>, Cert.verify(w, q, ms, ps), Some{Cert{w, ms}}, None{})

def Cert.valid_option(mc: Maybe<&2, Cert>, +q: List<&2, Mono>, +ps: List<&2, List<&2, Mono>>) -> Bool:
  match mc:
    case None{}:
      True{}
    case Some{Cert{w, ms}}:
      Cert.verify(w, q, ms, ps)

# Generalized Algebraic Row: `rw * rp = sum(rcs_i * P_i)` with `is_all_pos(rw)`
type GARow is Data:
  GAR{rw: List<&2, Mono>, rp: List<&2, Mono>, rcs: List<&2, List<&2, Mono>>}

# Goal State: `w * C = rem + sum(ms_i * P_i)` with `is_all_pos(w)`
type GoalState is Data:
  GS{w: List<&2, Mono>, rem: List<&2, Mono>, mults: List<&2, List<&2, Mono>>}

def GARow.factor_rp_vars(vs: List<&2, Nat>, +rw: List<&2, Mono>, +rp: List<&2, Mono>) -> List<&2, Mono> & List<&2, Mono>:
  match vs:
    case Nil{}:
      (rw, rp)
    case Con{+v, rest}:
      +hit = {Poly.has_var_every(rp, v) : Bool}
      +rw2 = {Bool.pick(List<&2, Mono>, hit, Poly.mul(rw, Poly.var(v)), rw) : List<&2, Mono>}
      +rp2 = {Bool.pick(List<&2, Mono>, hit, Poly.div_var_every(rp, v), rp) : List<&2, Mono>}
      GARow.factor_rp_vars(rest, rw2, rp2)

def GARow.factor_rp_pair(vs: List<&2, Nat>, pair: List<&2, Mono> & List<&2, Mono>) -> List<&2, Mono> & List<&2, Mono>:
  (rw, rp) = pair
  GARow.factor_rp_vars(vs, rw, rp)

def GARow.factor_rp_fuel(fuel: Nat, +vs: List<&2, Nat>, pair: List<&2, Mono> & List<&2, Mono>) -> List<&2, Mono> & List<&2, Mono>:
  match fuel:
    case 0n:
      pair
    case 1n+f:
      GARow.factor_rp_fuel(f, vs, GARow.factor_rp_pair(vs, pair))

def GARow.norm_cancelled(+rp1: List<&2, Mono>, cancelled: List<&2, Mono> & List<&2, List<&2, Mono>>) -> GARow:
  (+rw2, +rcs2) = cancelled
  +gp = {Math.nz_div(Math.gcd_pair(Poly.gcd_nat(rp1), Polys.gcd_nat(rcs2))) : Nat}
  +rp3 = {Poly.div_nat(rp1, gp) : List<&2, Mono>}
  +rcs3 = {Polys.div_nat(rcs2, gp) : List<&2, List<&2, Mono>>}
  +gw = {Math.nz_div(Math.gcd_pair(Poly.gcd_nat(rw2), Polys.gcd_nat(rcs3))) : Nat}
  GAR{Poly.div_nat(rw2, gw), rp3, Polys.div_nat(rcs3, gw)}

def GARow.norm_finish(+vars: List<&2, Nat>, factored: List<&2, Mono> & List<&2, Mono>, rcs: List<&2, List<&2, Mono>>) -> GARow:
  (rw1, rp1) = factored
  GARow.norm_cancelled(rp1, Cert.cancel_vars_fuel(4n, vars, (rw1, rcs)))

def GARow.norm(+vars: List<&2, Nat>, r: GARow) -> GARow:
  match r:
    case GAR{rw, +rp, +rcs}:
      +m = {List.length(&2, List<&2, Mono>, rcs) : Nat}
      Bool.pick(GARow,
        Poly.is_zero(rp),
        GAR{Poly.const(Pos{1n}), Nil{}, Polys.zeros(m)},
        GARow.norm_finish(vars, GARow.factor_rp_fuel(4n, vars, (rw, rp)), rcs))

def GARow.neg(r: GARow) -> GARow:
  match r:
    case GAR{rw, rp, rcs}:
      GAR{rw, Poly.neg(rp), Polys.neg(rcs)}

def GoalState.cancel_vars(vs: List<&2, Nat>, +w: List<&2, Mono>, +rem: List<&2, Mono>, +ms: List<&2, List<&2, Mono>>) -> GoalState:
  match vs:
    case Nil{}:
      GS{w, rem, ms}
    case Con{+v, rest}:
      +ok = {Poly.has_var_every(w, v) && (Poly.is_zero(rem) || Poly.has_var_every(rem, v)) && Polys.has_var_every_or_zero(ms, v) : Bool}
      +w2 = {Bool.pick(List<&2, Mono>, ok, Poly.div_var_every(w, v), w) : List<&2, Mono>}
      +rem2 = {Bool.pick(List<&2, Mono>, ok && Bool.not(Poly.is_zero(rem)), Poly.div_var_every(rem, v), rem) : List<&2, Mono>}
      +ms2 = {Bool.pick(List<&2, List<&2, Mono>>, ok, Polys.div_var_or_zero(ms, v), ms) : List<&2, List<&2, Mono>>}
      GoalState.cancel_vars(rest, w2, rem2, ms2)

def GoalState.cancel_vars_one(vs: List<&2, Nat>, gs: GoalState) -> GoalState:
  match gs:
    case GS{w, rem, ms}:
      GoalState.cancel_vars(vs, w, rem, ms)

def GoalState.cancel_vars_fuel(fuel: Nat, +vs: List<&2, Nat>, gs: GoalState) -> GoalState:
  match fuel:
    case 0n:
      gs
    case 1n+f:
      GoalState.cancel_vars_fuel(f, vs, GoalState.cancel_vars_one(vs, gs))

def GoalState.norm_gcd(gs: GoalState) -> GoalState:
  match gs:
    case GS{+w, +rem, +ms}:
      +g1 = {Math.gcd_pair(Poly.gcd_nat(w), Poly.gcd_nat(rem)) : Nat}
      +g = {Math.nz_div(Math.gcd_pair(g1, Polys.gcd_nat(ms))) : Nat}
      GS{Poly.div_nat(w, g), Poly.div_nat(rem, g), Polys.div_nat(ms, g)}

def GoalState.norm(+vars: List<&2, Nat>, gs: GoalState) -> GoalState:
  GoalState.norm_gcd(GoalState.cancel_vars_fuel(4n, vars, gs))

def GARow.init_go(ps: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>, +m: Nat, +idx: Nat) -> List<&2, GARow>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      GARow.norm(vars, GAR{Poly.const(Pos{1n}), p, Polys.unit(m, idx)}) <> GARow.init_go(rest, vars, m, 1n+idx)

def Poly.piv_tier(+rp: List<&2, Mono>, +c: List<&2, Mono>, +v: Nat) -> Nat:
  +deg_ok = {Nat.is_eq(Poly.max_deg(rp, v), 1n) && Bool.not(Poly.is_zero(c)) : Bool}
  +sign_def = {Poly.is_all_pos(c) || Poly.is_all_neg(c) : Bool}
  +const_c = {Nat.is_eq(Poly.total_deg(c), 0n) : Bool}
  +one_mono = {Nat.is_eq(List.length(&2, Mono, c), 1n) : Bool}
  +lin_row = {Nat.is_le(Poly.total_deg(rp), 1n) : Bool}
  Bool.pick(Nat,
    Bool.not(deg_ok),
    0n,
    Bool.pick(Nat,
      sign_def && lin_row,
      5n,
      Bool.pick(Nat,
        sign_def && const_c,
        4n,
        Bool.pick(Nat,
          sign_def && one_mono,
          3n,
          Bool.pick(Nat, sign_def, 2n, 1n)))))

type OrientedGAR is Data:
  OGAR{row: GARow, coeff: List<&2, Mono>}

type GARPivSplit is Data:
  GAPS{piv: GARow, coeff: List<&2, Mono>, rest: List<&2, GARow>}

def GARPivSplit.prepend(r: GARow, aps: GARPivSplit) -> GARPivSplit:
  match aps:
    case GAPS{p, c, rest}:
      GAPS{p, c, r <> rest}

def GARow.orient_coeff(+r: GARow, +c: List<&2, Mono>) -> OrientedGAR:
  Bool.pick(OrientedGAR, Poly.is_all_neg(c), OGAR{GARow.neg(r), Poly.neg(c)}, OGAR{r, c})

def GARPivSplit.from_oriented(ori: OrientedGAR, rest: List<&2, GARow>) -> GARPivSplit:
  match ori:
    case OGAR{p, c}:
      GAPS{p, c, rest}

def Entail.pick_var_piv_if(hit: Bool, +r: GARow, c: List<&2, Mono>, rest: List<&2, GARow>, rec: Maybe<&2, GARPivSplit>) -> Maybe<&2, GARPivSplit>:
  match hit:
    case True{}:
      Some{GARPivSplit.from_oriented(GARow.orient_coeff(r, c), rest)}
    case False{}:
      Maybe.map(&2, GARPivSplit, GARPivSplit, aps => GARPivSplit.prepend(r, aps), rec)

def Entail.pick_var_piv(rows: List<&2, GARow>, +v: Nat, +target_tier: Nat) -> Maybe<&2, GARPivSplit>:
  match rows:
    case Nil{}:
      None{}
    case Con{GAR{+rw, +rp, +rcs}, +rest}:
      +c = {Poly.coeff_of_var(rp, v) : List<&2, Mono>}
      +t = {Poly.piv_tier(rp, c, v) : Nat}
      Entail.pick_var_piv_if(Nat.is_eq(t, target_tier), GAR{rw, rp, rcs}, c, rest, Entail.pick_var_piv(rest, v, target_tier))

def Entail.best_var_piv_tiers(tiers: List<&2, Nat>, acc: Maybe<&2, GARPivSplit>, +rows: List<&2, GARow>, +v: Nat) -> Maybe<&2, GARPivSplit>:
  match tiers acc:
    case _ Some{hit}:
      Some{hit}
    case Nil{} None{}:
      None{}
    case Con{t, rest} None{}:
      Entail.best_var_piv_tiers(rest, Entail.pick_var_piv(rows, v, t), rows, v)

def Entail.best_var_piv(+rows: List<&2, GARow>, +v: Nat) -> Maybe<&2, GARPivSplit>:
  Entail.best_var_piv_tiers([5n, 4n, 3n, 2n, 1n], None{}, rows, v)

type GlobalPivHit is Data:
  GPH{var_id: Nat, split: GARPivSplit}

def Entail.pick_global_var(vs: List<&2, Nat>, acc: Maybe<&2, GlobalPivHit>, +rows: List<&2, GARow>, +tier: Nat) -> Maybe<&2, GlobalPivHit>:
  match vs acc:
    case _ Some{hit}:
      Some{hit}
    case Nil{} None{}:
      None{}
    case Con{+v, rest} None{}:
      +here = {Maybe.map(&2, GARPivSplit, GlobalPivHit, s => GPH{v, s}, Entail.pick_var_piv(rows, v, tier)) : Maybe<&2, GlobalPivHit>}
      Entail.pick_global_var(rest, here, rows, tier)

def Entail.best_global_piv_tiers(tiers: List<&2, Nat>, acc: Maybe<&2, GlobalPivHit>, +vs: List<&2, Nat>, +rows: List<&2, GARow>) -> Maybe<&2, GlobalPivHit>:
  match tiers acc:
    case _ Some{hit}:
      Some{hit}
    case Nil{} None{}:
      None{}
    case Con{t, rest} None{}:
      Entail.best_global_piv_tiers(rest, Entail.pick_global_var(vs, None{}, rows, t), vs, rows)

def Entail.pseudo_div_row_if(ok: Bool, +vars: List<&2, Nat>, +tw: List<&2, Mono>, +tp: List<&2, Mono>, tcs: List<&2, List<&2, Mono>>, +pw: List<&2, Mono>, +pp: List<&2, Mono>, +pcs: List<&2, List<&2, Mono>>, +pv: Nat, +pdeg: Nat, +plc: List<&2, Mono>, +tdeg: Nat) -> GARow:
  match ok:
    case False{}:
      GAR{tw, tp, tcs}
    case True{}:
      +tlc = {Poly.lead_coeff_deg(tp, pv, tdeg) : List<&2, Mono>}
      +shift = {Poly.scale_mono(tlc, M{Pos{1n}, Mono.pow_var(Nat.sub(tdeg, pdeg), pv)}) : List<&2, Mono>}
      GARow.norm(vars, GAR{
        Poly.mul(tw, pw),
        Poly.sub(Poly.mul(plc, tp), Poly.mul(shift, pp)),
        Polys.comb_sub(tcs, pcs, Poly.mul(pw, plc), Poly.mul(tw, shift))})

def Entail.pseudo_div_row_step(+vars: List<&2, Nat>, tr: GARow, piv: GARow, +pv: Nat, +pdeg: Nat, +plc: List<&2, Mono>) -> GARow:
  match tr piv:
    case GAR{tw, +tp, tcs} GAR{pw, pp, pcs}:
      +tdeg = {Poly.max_deg(tp, pv) : Nat}
      +ok = {Nat.is_ge(tdeg, pdeg) && Nat.is_gt(pdeg, 0n) && Bool.not(Poly.is_zero(tp)) : Bool}
      Entail.pseudo_div_row_if(ok, vars, tw, tp, tcs, pw, pp, pcs, pv, pdeg, plc, tdeg)

def Entail.pseudo_div_row_fuel(fuel: Nat, +vars: List<&2, Nat>, tr: GARow, +piv: GARow, +pv: Nat, +pdeg: Nat, +plc: List<&2, Mono>) -> GARow:
  match fuel:
    case 0n:
      tr
    case 1n+f:
      Entail.pseudo_div_row_fuel(f, vars, Entail.pseudo_div_row_step(vars, tr, piv, pv, pdeg, plc), piv, pv, pdeg, plc)

def Entail.elim_var_rows(rows: List<&2, GARow>, +vars: List<&2, Nat>, +piv: GARow, +piv_c: List<&2, Mono>, +v: Nat) -> List<&2, GARow>:
  match rows:
    case Nil{}:
      Nil{}
    case Con{r, rest}:
      Entail.pseudo_div_row_fuel(3n, vars, r, piv, v, 1n, piv_c) <> Entail.elim_var_rows(rest, vars, piv, piv_c, v)

def Entail.pseudo_div_goal_if(ok: Bool, +vars: List<&2, Nat>, w: List<&2, Mono>, +rem: List<&2, Mono>, ms: List<&2, List<&2, Mono>>, +pw: List<&2, Mono>, +pp: List<&2, Mono>, +pcs: List<&2, List<&2, Mono>>, +pv: Nat, +pdeg: Nat, +plc: List<&2, Mono>, +rdeg: Nat) -> GoalState:
  match ok:
    case False{}:
      GS{w, rem, ms}
    case True{}:
      +rlc = {Poly.lead_coeff_deg(rem, pv, rdeg) : List<&2, Mono>}
      +shift = {Poly.scale_mono(rlc, M{Pos{1n}, Mono.pow_var(Nat.sub(rdeg, pdeg), pv)}) : List<&2, Mono>}
      +pw_plc = {Poly.mul(pw, plc) : List<&2, Mono>}
      GoalState.norm(vars, GS{
        Poly.mul(w, pw_plc),
        Poly.mul(pw, Poly.sub(Poly.mul(plc, rem), Poly.mul(shift, pp))),
        Polys.comb_add(ms, pcs, pw_plc, shift)})

def Entail.pseudo_div_goal_step(+vars: List<&2, Nat>, gs: GoalState, piv: GARow, +pv: Nat, +pdeg: Nat, +plc: List<&2, Mono>) -> GoalState:
  match gs piv:
    case GS{w, +rem, ms} GAR{pw, pp, pcs}:
      +rdeg = {Poly.max_deg(rem, pv) : Nat}
      +ok = {Poly.is_all_pos(plc) && Nat.is_ge(rdeg, pdeg) && Nat.is_gt(pdeg, 0n) && Bool.not(Poly.is_zero(rem)) : Bool}
      Entail.pseudo_div_goal_if(ok, vars, w, rem, ms, pw, pp, pcs, pv, pdeg, plc, rdeg)

def Entail.pseudo_div_goal_fuel(fuel: Nat, +vars: List<&2, Nat>, gs: GoalState, +piv: GARow, +pv: Nat, +pdeg: Nat, +plc: List<&2, Mono>) -> GoalState:
  match fuel:
    case 0n:
      gs
    case 1n+f:
      Entail.pseudo_div_goal_fuel(f, vars, Entail.pseudo_div_goal_step(vars, gs, piv, pv, pdeg, plc), piv, pv, pdeg, plc)

type ElimState is Data:
  ES{rows: List<&2, GARow>, gs: GoalState}

def Entail.step_var_mpiv(+v: Nat, +vars: List<&2, Nat>, rows: List<&2, GARow>, gs: GoalState, mpiv: Maybe<&2, GARPivSplit>) -> ElimState:
  match mpiv:
    case None{}:
      ES{rows, gs}
    case Some{GAPS{+piv, +piv_c, other_rows}}:
      +next_rows = {Entail.elim_var_rows(other_rows, vars, piv, piv_c, v) : List<&2, GARow>}
      +kept_rows = {Bool.pick(List<&2, GARow>, Poly.is_all_pos(piv_c), next_rows, List.append(&2, GARow, next_rows, [piv])) : List<&2, GARow>}
      ES{kept_rows, Entail.pseudo_div_goal_fuel(4n, vars, gs, piv, v, 1n, piv_c)}

def Entail.step_var(+v: Nat, +vars: List<&2, Nat>, st: ElimState) -> ElimState:
  match st:
    case ES{+rows, gs}:
      Entail.step_var_mpiv(v, vars, rows, gs, Entail.best_var_piv(rows, v))

def Entail.elim_vars_pass(vs: List<&2, Nat>, +all_vars: List<&2, Nat>, st: ElimState) -> ElimState:
  match vs:
    case Nil{}:
      st
    case Con{v, rest}:
      Entail.elim_vars_pass(rest, all_vars, Entail.step_var(v, all_vars, st))

def Entail.elim_vars_rounds(rounds: Nat, +order: List<&2, Nat>, +all_vars: List<&2, Nat>, st: ElimState) -> ElimState:
  match rounds:
    case 0n:
      st
    case 1n+r:
      Entail.elim_vars_rounds(r, order, all_vars, Entail.elim_vars_pass(order, all_vars, st))

def Entail.reduce_by_row_oriented(+vars: List<&2, Nat>, gs: GoalState, +pv: Nat, +pdeg: Nat, ori: OrientedGAR) -> GoalState:
  match ori:
    case OGAR{piv, plc}:
      Entail.pseudo_div_goal_fuel(6n, vars, gs, piv, pv, pdeg, plc)

def Entail.reduce_by_rem_row_if(gt0: Bool, +vars: List<&2, Nat>, gs: GoalState, +pv: Nat, +pdeg: Nat, +rw: List<&2, Mono>, +rp: List<&2, Mono>, +rcs: List<&2, List<&2, Mono>>) -> GoalState:
  match gt0:
    case False{}:
      gs
    case True{}:
      Entail.reduce_by_row_oriented(vars, gs, pv, pdeg, GARow.orient_coeff(GAR{rw, rp, rcs}, Poly.lead_coeff_deg(rp, pv, pdeg)))

def Entail.reduce_by_rem_rows(rows: List<&2, GARow>, +vars: List<&2, Nat>, gs: GoalState, +pv: Nat) -> GoalState:
  match rows:
    case Nil{}:
      gs
    case Con{GAR{rw, +rp, rcs}, rest}:
      +pdeg = {Poly.max_deg(rp, pv) : Nat}
      Entail.reduce_by_rem_rows(rest, vars, Entail.reduce_by_rem_row_if(Nat.is_gt(pdeg, 0n), vars, gs, pv, pdeg, rw, rp, rcs), pv)

def Entail.reduce_all_vars(vs: List<&2, Nat>, +all_vars: List<&2, Nat>, +rows: List<&2, GARow>, gs: GoalState) -> GoalState:
  match vs:
    case Nil{}:
      gs
    case Con{v, rest}:
      Entail.reduce_all_vars(rest, all_vars, rows, Entail.reduce_by_rem_rows(rows, all_vars, gs, v))

# Positive-quotient cofactor check: when `k_rem * rp == quot * rem2` with `Poly.is_all_pos(quot)`
type QuotState is Data:
  QS{k_rem: List<&2, Mono>, quot: List<&2, Mono>, r_left: List<&2, Mono>}

def Entail.quot_step_if(ok: Bool, +k_rem: List<&2, Mono>, +quot: List<&2, Mono>, +r_left: List<&2, Mono>, +rem2: List<&2, Mono>, +v: Nat, +d_rem: Nat, +lc_rem: List<&2, Mono>, +d_cur: Nat) -> QuotState:
  match ok:
    case False{}:
      QS{k_rem, quot, r_left}
    case True{}:
      +lc_cur = {Poly.lead_coeff_deg(r_left, v, d_cur) : List<&2, Mono>}
      +shift = {Poly.scale_mono(lc_cur, M{Pos{1n}, Mono.pow_var(Nat.sub(d_cur, d_rem), v)}) : List<&2, Mono>}
      QS{
        Poly.mul(k_rem, lc_rem),
        Poly.add(Poly.mul(quot, lc_rem), shift),
        Poly.sub(Poly.mul(lc_rem, r_left), Poly.mul(shift, rem2))}

def Entail.quot_step(qs: QuotState, +rem2: List<&2, Mono>, +v: Nat, +d_rem: Nat, +lc_rem: List<&2, Mono>) -> QuotState:
  match qs:
    case QS{k_rem, quot, +r_left}:
      +d_cur = {Poly.max_deg(r_left, v) : Nat}
      +ok = {Bool.not(Poly.is_zero(r_left)) && Nat.is_ge(d_cur, d_rem) && Nat.is_gt(d_rem, 0n) : Bool}
      Entail.quot_step_if(ok, k_rem, quot, r_left, rem2, v, d_rem, lc_rem, d_cur)

def Entail.quot_fuel(fuel: Nat, qs: QuotState, +rem2: List<&2, Mono>, +v: Nat, +d_rem: Nat, +lc_rem: List<&2, Mono>) -> QuotState:
  match fuel:
    case 0n:
      qs
    case 1n+f:
      Entail.quot_fuel(f, Entail.quot_step(qs, rem2, v, d_rem, lc_rem), rem2, v, d_rem, lc_rem)

def Entail.check_quot_state(qs: QuotState, +rw: List<&2, Mono>, +rcs: List<&2, List<&2, Mono>>, +w2: List<&2, Mono>, +ms2: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>, +q: List<&2, Mono>, +ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Cert>:
  match qs:
    case QS{+k_raw, +quot_raw, r_left}:
      +neg_q = {Poly.is_all_neg(quot_raw) : Bool}
      +quot = {Bool.pick(List<&2, Mono>, neg_q, Poly.neg(quot_raw), quot_raw) : List<&2, Mono>}
      +k_rem = {Bool.pick(List<&2, Mono>, neg_q, Poly.neg(k_raw), k_raw) : List<&2, Mono>}
      +ok = {Poly.is_zero(r_left) && Poly.is_all_pos(quot) : Bool}
      +rw_q = {Poly.mul(rw, quot) : List<&2, Mono>}
      Bool.pick(Maybe<&2, Cert>,
        ok,
        Cert.validate(Cert.finalize(vars, Poly.mul(rw_q, w2), Polys.comb_add(ms2, rcs, rw_q, k_rem)), q, ps),
        None{})

def Entail.try_factor_vars(vs: List<&2, Nat>, acc: Maybe<&2, Cert>, +rw: List<&2, Mono>, +rp: List<&2, Mono>, +rcs: List<&2, List<&2, Mono>>, +w2: List<&2, Mono>, +rem2: List<&2, Mono>, +ms2: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>, +q: List<&2, Mono>, +ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Cert>:
  match vs acc:
    case _ Some{c}:
      Some{c}
    case Nil{} None{}:
      None{}
    case Con{+v, rest} None{}:
      +d_rem = {Poly.max_deg(rem2, v) : Nat}
      +lc_rem = {Poly.lead_coeff_deg(rem2, v, d_rem) : List<&2, Mono>}
      +try_v = {Nat.is_gt(d_rem, 0n) && Bool.not(Poly.is_zero(rp)) && Nat.is_ge(Poly.max_deg(rp, v), d_rem) : Bool}
      +hit = {Bool.pick(Maybe<&2, Cert>,
        try_v,
        Entail.check_quot_state(Entail.quot_fuel(5n, QS{Poly.const(Pos{1n}), Nil{}, rp}, rem2, v, d_rem, lc_rem), rw, rcs, w2, ms2, vars, q, ps),
        None{}) : Maybe<&2, Cert>}
      Entail.try_factor_vars(rest, hit, rw, rp, rcs, w2, rem2, ms2, vars, q, ps)

def Entail.try_factor_rows(rows: List<&2, GARow>, acc: Maybe<&2, Cert>, +w2: List<&2, Mono>, +rem2: List<&2, Mono>, +ms2: List<&2, List<&2, Mono>>, +vars: List<&2, Nat>, +q: List<&2, Mono>, +ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Cert>:
  match rows acc:
    case _ Some{c}:
      Some{c}
    case Nil{} None{}:
      None{}
    case Con{GAR{rw, rp, rcs}, rest} None{}:
      +hit = {Entail.try_factor_vars(vars, None{}, rw, rp, rcs, w2, rem2, ms2, vars, q, ps) : Maybe<&2, Cert>}
      Entail.try_factor_rows(rest, hit, w2, rem2, ms2, vars, q, ps)

def Entail.finish_gs_if(is_z: Bool, +rem_rows: List<&2, GARow>, +vars: List<&2, Nat>, +w2: List<&2, Mono>, +rem2: List<&2, Mono>, +ms2: List<&2, List<&2, Mono>>, +q: List<&2, Mono>, +ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Cert>:
  match is_z:
    case False{}:
      Entail.try_factor_rows(rem_rows, None{}, w2, rem2, ms2, vars, q, ps)
    case True{}:
      Cert.validate(Cert.finalize(vars, w2, ms2), q, ps)

def Entail.finish_gs(+rem_rows: List<&2, GARow>, +vars: List<&2, Nat>, gs: GoalState, +q: List<&2, Mono>, +ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Cert>:
  match gs:
    case GS{w2, +rem2, ms2}:
      Entail.finish_gs_if(Poly.is_zero(rem2), rem_rows, vars, w2, rem2, ms2, q, ps)

def Entail.finish_st(+vars: List<&2, Nat>, st: ElimState, q: List<&2, Mono>, ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Cert>:
  match st:
    case ES{+rem_rows, gs1}:
      Entail.finish_gs(rem_rows, vars, Entail.reduce_all_vars(vars, vars, rem_rows, gs1), q, ps)

def Entail.solve_order(+order: List<&2, Nat>, +vars: List<&2, Nat>, +ps: List<&2, List<&2, Mono>>, +q: List<&2, Mono>, +m: Nat) -> Maybe<&2, Cert>:
  +init_st = {ES{GARow.init_go(ps, vars, m, 0n), GS{Poly.const(Pos{1n}), q, Polys.zeros(m)}} : ElimState}
  Entail.finish_st(vars, Entail.elim_vars_rounds(3n, order, vars, init_st), q, ps)

def Entail.step_greedy_hit(+vars: List<&2, Nat>, rows: List<&2, GARow>, gs: GoalState, mhit: Maybe<&2, GlobalPivHit>) -> Bool & ElimState:
  match mhit:
    case None{}:
      (True{}, ES{rows, gs})
    case Some{GPH{v, split}}:
      (False{}, Entail.step_var_mpiv(v, vars, rows, gs, Some{split}))

def Entail.elim_greedy_fuel(fuel: Nat, +vars: List<&2, Nat>, res: Bool & ElimState) -> ElimState:
  match fuel res:
    case _ Tuple{True{}, s}:
      s
    case 0n Tuple{False{}, s}:
      s
    case 1n+f Tuple{False{}, ES{+rows, gs}}:
      Entail.elim_greedy_fuel(f, vars, Entail.step_greedy_hit(vars, rows, gs, Entail.best_global_piv_tiers([5n, 4n, 3n, 2n, 1n], None{}, vars, rows)))

def Entail.solve_greedy(+vars: List<&2, Nat>, +ps: List<&2, List<&2, Mono>>, +q: List<&2, Mono>, +m: Nat) -> Maybe<&2, Cert>:
  +init_st = {ES{GARow.init_go(ps, vars, m, 0n), GS{Poly.const(Pos{1n}), q, Polys.zeros(m)}} : ElimState}
  +budget = {Nat.add(Nat.mul(2n, List.length(&2, Nat, vars)), 2n) : Nat}
  Entail.finish_st(vars, Entail.elim_greedy_fuel(budget, vars, (False{}, init_st)), q, ps)

# Pass 3: Bounded-Monomial Sparse Polynomial RREF over Q
type BasisRow is Data:
  BR{lead_vars: List<&2, Nat>, lead_nat: Nat, poly: List<&2, Mono>, combs: List<&2, List<&2, Mono>>}

def Poly.coeff_of_exact_vars(p: List<&2, Mono>, +target_vs: List<&2, Nat>) -> SInt:
  match p:
    case Nil{}:
      Pos{0n}
    case Con{M{c, vs}, rest}:
      Bool.pick(SInt, Vars.is_eq(vs, target_vs), c, Poly.coeff_of_exact_vars(rest, target_vs))

def BasisRow.norm_pair(+p: List<&2, Mono>, +cs: List<&2, List<&2, Mono>>) -> List<&2, Mono> & List<&2, List<&2, Mono>>:
  +g = {Math.nz_div(Math.gcd_pair(Poly.gcd_nat(p), Polys.gcd_nat(cs))) : Nat}
  (Poly.div_nat(p, g), Polys.div_nat(cs, g))

def BasisRow.reduce_step_if(is_z: Bool, +lnat: Nat, +tc: SInt, p0: List<&2, Mono>, cs: List<&2, List<&2, Mono>>, +bp: List<&2, Mono>, +bcs: List<&2, List<&2, Mono>>) -> List<&2, Mono> & List<&2, List<&2, Mono>>:
  match is_z:
    case True{}:
      (p0, cs)
    case False{}:
      +g = {Math.nz_div(Math.gcd_pair(lnat, SInt.abs_nat(tc))) : Nat}
      +mb = {Poly.const(Pos{Nat.div(lnat, g)}) : List<&2, Mono>}
      +mt = {Poly.const(SInt.div_nat(tc, g)) : List<&2, Mono>}
      BasisRow.norm_pair(Poly.sub(Poly.mul(mb, p0), Poly.mul(mt, bp)), Polys.comb_sub(cs, bcs, mb, mt))

def BasisRow.reduce_against(basis: List<&2, BasisRow>, cur: List<&2, Mono> & List<&2, List<&2, Mono>>) -> List<&2, Mono> & List<&2, List<&2, Mono>>:
  match basis:
    case Nil{}:
      cur
    case Con{BR{+lvs, +lnat, bp, bcs}, rest}:
      (+p0, cs) = cur
      +tc = {Poly.coeff_of_exact_vars(p0, lvs) : SInt}
      BasisRow.reduce_against(rest, BasisRow.reduce_step_if(SInt.is_zero(tc), lnat, tc, p0, cs, bp, bcs))

def BasisRow.make_from_nonempty(p: List<&2, Mono>, +cs: List<&2, List<&2, Mono>>) -> Maybe<&2, BasisRow>:
  match p:
    case Nil{}:
      None{}
    case Con{M{+c, +vs}, +rest}:
      +ori_p = {Bool.pick(List<&2, Mono>, SInt.is_neg(c), Poly.neg(Con{M{c, vs}, rest}), Con{M{c, vs}, rest}) : List<&2, Mono>}
      +ori_cs = {Bool.pick(List<&2, List<&2, Mono>>, SInt.is_neg(c), Polys.neg(cs), cs) : List<&2, List<&2, Mono>>}
      Some{BR{vs, SInt.abs_nat(c), ori_p, ori_cs}}

def BasisRow.make_from_pair(pair: List<&2, Mono> & List<&2, List<&2, Mono>>) -> Maybe<&2, BasisRow>:
  (rp, rcs) = pair
  BasisRow.make_from_nonempty(rp, rcs)

def BasisRow.mk_back_reduced(+lvs: List<&2, Nat>, pair: List<&2, Mono> & List<&2, List<&2, Mono>>) -> BasisRow:
  (+bp2, bcs2) = pair
  +lc2 = {SInt.abs_nat(Poly.coeff_of_exact_vars(bp2, lvs)) : Nat}
  BR{lvs, lc2, bp2, bcs2}

def BasisRow.back_reduce_list(basis: List<&2, BasisRow>, +piv: BasisRow) -> List<&2, BasisRow>:
  match basis:
    case Nil{}:
      Nil{}
    case Con{BR{+lvs, _, bp, bcs}, rest}:
      BasisRow.mk_back_reduced(lvs, BasisRow.reduce_against([piv], (bp, bcs))) <> BasisRow.back_reduce_list(rest, piv)

def BasisRow.insert_reduced(mbr: Maybe<&2, BasisRow>, basis: List<&2, BasisRow>) -> List<&2, BasisRow>:
  match mbr:
    case None{}:
      basis
    case Some{+piv}:
      List.append(&2, BasisRow, BasisRow.back_reduce_list(basis, piv), [piv])

type ShiftRow is Data:
  SR{poly: List<&2, Mono>, combs: List<&2, List<&2, Mono>>}

def BasisRow.build_all(shifts: List<&2, ShiftRow>, +basis: List<&2, BasisRow>) -> List<&2, BasisRow>:
  match shifts:
    case Nil{}:
      basis
    case Con{SR{sp, scs}, rest}:
      BasisRow.build_all(rest, BasisRow.insert_reduced(BasisRow.make_from_pair(BasisRow.reduce_against(basis, (sp, scs))), basis))

def ShiftMonos.deg1(vs: List<&2, Nat>) -> List<&2, List<&2, Nat>>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, rest}:
      [v] <> ShiftMonos.deg1(rest)

def ShiftMonos.deg2_with(+v1: Nat, vs: List<&2, Nat>) -> List<&2, List<&2, Nat>>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v2, rest}:
      [v1, v2] <> ShiftMonos.deg2_with(v1, rest)

def ShiftMonos.deg2(vs: List<&2, Nat>) -> List<&2, List<&2, Nat>>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{+v, +rest}:
      List.append(&2, List<&2, Nat>, ShiftMonos.deg2_with(v, Con{v, rest}), ShiftMonos.deg2(rest))

def ShiftRows.for_premise(smonos: List<&2, List<&2, Nat>>, +p: List<&2, Mono>, +m: Nat, +idx: Nat) -> List<&2, ShiftRow>:
  match smonos:
    case Nil{}:
      Nil{}
    case Con{+sm, rest}:
      SR{Poly.scale_mono(p, M{Pos{1n}, sm}), Polys.single_mono(m, idx, M{Pos{1n}, sm})} <> ShiftRows.for_premise(rest, p, m, idx)

def ShiftRows.build_all(ps: List<&2, List<&2, Mono>>, +smonos: List<&2, List<&2, Nat>>, +m: Nat, +idx: Nat) -> List<&2, ShiftRow>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      List.append(&2, ShiftRow,
        ShiftRows.for_premise(smonos, p, m, idx),
        ShiftRows.build_all(rest, smonos, m, 1n+idx))

def CandD.single_vars(vs: List<&2, Nat>) -> List<&2, List<&2, Mono>>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, rest}:
      Poly.var(v) <> CandD.single_vars(rest)

def CandD.pair_sums_with(+v1: Nat, vs: List<&2, Nat>) -> List<&2, List<&2, Mono>>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v2, rest}:
      Poly.add(Poly.var(v1), Poly.var(v2)) <> CandD.pair_sums_with(v1, rest)

def CandD.pair_sums(vs: List<&2, Nat>) -> List<&2, List<&2, Mono>>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{+v1, +rest}:
      List.append(&2, List<&2, Mono>, CandD.pair_sums_with(v1, rest), CandD.pair_sums(rest))

def CandD.triple_sums_with2(+v1: Nat, +v2: Nat, vs: List<&2, Nat>) -> List<&2, List<&2, Mono>>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v3, rest}:
      Poly.add(Poly.var(v1), Poly.add(Poly.var(v2), Poly.var(v3))) <> CandD.triple_sums_with2(v1, v2, rest)

def CandD.triple_sums_with1(+v1: Nat, vs: List<&2, Nat>) -> List<&2, List<&2, Mono>>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{+v2, +rest}:
      List.append(&2, List<&2, Mono>, CandD.triple_sums_with2(v1, v2, rest), CandD.triple_sums_with1(v1, rest))

def CandD.triple_sums(vs: List<&2, Nat>) -> List<&2, List<&2, Mono>>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{+v1, +rest}:
      List.append(&2, List<&2, Mono>, CandD.triple_sums_with1(v1, rest), CandD.triple_sums(rest))

def CandD.sum_all(vs: List<&2, Nat>) -> List<&2, Mono>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, rest}:
      Poly.add(Poly.var(v), CandD.sum_all(rest))

def CandD.pair_prods(monos2: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Mono>>:
  match monos2:
    case Nil{}:
      Nil{}
    case Con{vs, rest}:
      [M{Pos{1n}, vs}] <> CandD.pair_prods(rest)

def BasisRow.reduce_goal_if(is_z: Bool, k_nat: Nat, r0: List<&2, Mono>, ms: List<&2, List<&2, Mono>>, +lnat: Nat, +tc: SInt, +bp: List<&2, Mono>, +bcs: List<&2, List<&2, Mono>>) -> Nat & (List<&2, Mono> & List<&2, List<&2, Mono>>):
  match is_z:
    case True{}:
      (k_nat, (r0, ms))
    case False{}:
      +g = {Math.nz_div(Math.gcd_pair(lnat, SInt.abs_nat(tc))) : Nat}
      +mb_nat = {Nat.div(lnat, g) : Nat}
      +mb = {Poly.const(Pos{mb_nat}) : List<&2, Mono>}
      +mt = {Poly.const(SInt.div_nat(tc, g)) : List<&2, Mono>}
      +k1 = {Nat.mul(k_nat, mb_nat) : Nat}
      +r1 = {Poly.sub(Poly.mul(mb, r0), Poly.mul(mt, bp)) : List<&2, Mono>}
      +m1 = {Polys.comb_add(ms, bcs, mb, mt) : List<&2, List<&2, Mono>>}
      +g2 = {Math.nz_div(Math.gcd_pair(k1, Math.gcd_pair(Poly.gcd_nat(r1), Polys.gcd_nat(m1)))) : Nat}
      (Nat.div(k1, g2), (Poly.div_nat(r1, g2), Polys.div_nat(m1, g2)))

def BasisRow.reduce_goal(basis: List<&2, BasisRow>, cur: Nat & (List<&2, Mono> & List<&2, List<&2, Mono>>)) -> Nat & (List<&2, Mono> & List<&2, List<&2, Mono>>):
  match basis:
    case Nil{}:
      cur
    case Con{BR{+lvs, +lnat, bp, bcs}, rest}:
      (k_nat, pair) = cur
      (+r0, ms) = pair
      +tc = {Poly.coeff_of_exact_vars(r0, lvs) : SInt}
      BasisRow.reduce_goal(rest, BasisRow.reduce_goal_if(SInt.is_zero(tc), k_nat, r0, ms, lnat, tc, bp, bcs))

def Entail.check_reduced_goal_if(is_z: Bool, +k_nat: Nat, +ms: List<&2, List<&2, Mono>>, +d_poly: List<&2, Mono>, +vars: List<&2, Nat>, +q: List<&2, Mono>, +ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Cert>:
  match is_z:
    case False{}:
      None{}
    case True{}:
      Cert.validate(Cert.finalize(vars, Poly.scale_mono(d_poly, M{Pos{k_nat}, Nil{}}), ms), q, ps)

def Entail.check_reduced_goal(res: Nat & (List<&2, Mono> & List<&2, List<&2, Mono>>), +d_poly: List<&2, Mono>, +vars: List<&2, Nat>, +q: List<&2, Mono>, +ps: List<&2, List<&2, Mono>>) -> Maybe<&2, Cert>:
  (k_nat, pair) = res
  (rem, ms) = pair
  Entail.check_reduced_goal_if(Poly.is_zero(rem), k_nat, ms, d_poly, vars, q, ps)

def Entail.try_cand_Ds(cands: List<&2, List<&2, Mono>>, acc: Maybe<&2, Cert>, +vars: List<&2, Nat>, +basis: List<&2, BasisRow>, +ps: List<&2, List<&2, Mono>>, +q: List<&2, Mono>, +m: Nat) -> Maybe<&2, Cert>:
  match cands acc:
    case _ Some{c}:
      Some{c}
    case Nil{} None{}:
      None{}
    case Con{+d_poly, rest} None{}:
      +hit = {Entail.check_reduced_goal(BasisRow.reduce_goal(basis, (1n, (Poly.mul(d_poly, q), Polys.zeros(m)))), d_poly, vars, q, ps) : Maybe<&2, Cert>}
      Entail.try_cand_Ds(rest, hit, vars, basis, ps, q, m)

def Entail.solve_monomial_rref(+vars: List<&2, Nat>, +ps: List<&2, List<&2, Mono>>, +q: List<&2, Mono>, +m: Nat) -> Maybe<&2, Cert>:
  +nv = {List.length(&2, Nat, vars) : Nat}
  +d1 = {ShiftMonos.deg1(vars) : List<&2, List<&2, Nat>>}
  +d2 = {Bool.pick(List<&2, List<&2, Nat>>, Nat.is_le(nv, 10n), ShiftMonos.deg2(vars), Nil{}) : List<&2, List<&2, Nat>>}
  +smonos = {Nil{} <> List.append(&2, List<&2, Nat>, d1, d2) : List<&2, List<&2, Nat>>}
  +basis = {BasisRow.build_all(ShiftRows.build_all(ps, smonos, m, 0n), Nil{}) : List<&2, BasisRow>}
  +triples = {Bool.pick(List<&2, List<&2, Mono>>, Nat.is_le(nv, 7n), CandD.triple_sums(vars), Nil{}) : List<&2, List<&2, Mono>>}
  +sum_v = {Bool.pick(List<&2, List<&2, Mono>>, Nat.is_ge(nv, 3n), [CandD.sum_all(vars)], Nil{}) : List<&2, List<&2, Mono>>}
  +extra_cands = {List.append(&2, List<&2, Mono>, triples, sum_v) : List<&2, List<&2, Mono>>}
  +cands = {Poly.const(Pos{1n}) <> List.append(&2, List<&2, Mono>,
    CandD.single_vars(vars),
    List.append(&2, List<&2, Mono>, CandD.pair_sums(vars), List.append(&2, List<&2, Mono>, CandD.pair_prods(d2), extra_cands))) : List<&2, List<&2, Mono>>}
  Entail.try_cand_Ds(cands, None{}, vars, basis, ps, q, m)

def Entail.or_monomial_rref(m3: Maybe<&2, Cert>, +vars: List<&2, Nat>, +ps: List<&2, List<&2, Mono>>, +q: List<&2, Mono>, +m: Nat) -> Maybe<&2, Cert>:
  match m3:
    case Some{c}:
      Some{c}
    case None{}:
      Entail.solve_monomial_rref(vars, ps, q, m)

def Entail.or_greedy_order(m2: Maybe<&2, Cert>, +vars: List<&2, Nat>, +ps: List<&2, List<&2, Mono>>, +q: List<&2, Mono>, +m: Nat) -> Maybe<&2, Cert>:
  match m2:
    case Some{c}:
      Some{c}
    case None{}:
      Entail.or_monomial_rref(Entail.solve_greedy(vars, ps, q, m), vars, ps, q, m)

def Entail.or_reverse_order(m1: Maybe<&2, Cert>, +vars: List<&2, Nat>, +ps: List<&2, List<&2, Mono>>, +q: List<&2, Mono>, +m: Nat) -> Maybe<&2, Cert>:
  match m1:
    case Some{c}:
      Some{c}
    case None{}:
      Entail.or_greedy_order(Entail.solve_order(List.reverse(&2, Nat, vars), vars, ps, q, m), vars, ps, q, m)

def Entail.solve_if_zero(is_z: Bool, +vars: List<&2, Nat>, +ps: List<&2, List<&2, Mono>>, +q: List<&2, Mono>, +m: Nat) -> Maybe<&2, Cert>:
  match is_z:
    case True{}:
      Some{Cert{Poly.const(Pos{1n}), Polys.zeros(m)}}
    case False{}:
      Entail.or_reverse_order(Entail.solve_order(vars, vars, ps, q, m), vars, ps, q, m)

def Entail.solve(+ps: List<&2, List<&2, Mono>>, +q: List<&2, Mono>, +num_vars: Nat) -> Maybe<&2, Cert>:
  +vars = {Nat.range_go(num_vars, 0n) : List<&2, Nat>}
  Entail.solve_if_zero(Poly.is_zero(q), vars, ps, q, List.length(&2, List<&2, Mono>, ps))

# ==============================================================================
# 7. Non-Commutative 3D + Time Spin-Force Gate & Proof Certificate Trace
# ==============================================================================

type Seg3D is Data:
  Seg3D{axis: Axis, poly: List<&2, Mono>}

type SegTraceStep is Data:
  STStill{step: Step3D}
  STPush{step: Step3D, axis: Axis, w_poly: List<&2, Mono>}
  STMerge{step: Step3D, axis: Axis, u_poly: List<&2, Mono>, sum_poly: List<&2, Mono>}
  STCancelRing{step: Step3D, axis: Axis, u_poly: List<&2, Mono>}
  STCancelCert{step: Step3D, axis: Axis, u_poly: List<&2, Mono>, sum_poly: List<&2, Mono>, cert: Cert}

type ChainRed is Data:
  ChainRed{segs: List<&2, Seg3D>, trace: List<&2, SegTraceStep>}

def ChainRed.segs_of(cr: ChainRed) -> List<&2, Seg3D>:
  match cr:
    case ChainRed{segs, _}:
      segs

def ChainRed.push_same_ring(is_z: Bool, +s: Step3D, +ax: Axis, +u_poly: List<&2, Mono>, +sum_poly: List<&2, Mono>, tail: List<&2, Seg3D>, trace: List<&2, SegTraceStep>) -> ChainRed:
  match is_z:
    case True{}:
      ChainRed{tail, STCancelRing{s, ax, u_poly} <> trace}
    case False{}:
      ChainRed{Seg3D{ax, sum_poly} <> tail, STMerge{s, ax, u_poly, sum_poly} <> trace}

def ChainRed.push_axis_ring(same_ax: Bool, +s: Step3D, +s_ax: Axis, +w_poly: List<&2, Mono>, +h_ax: Axis, +u_poly: List<&2, Mono>, tail: List<&2, Seg3D>, trace: List<&2, SegTraceStep>) -> ChainRed:
  match same_ax:
    case False{}:
      ChainRed{Seg3D{s_ax, w_poly} <> (Seg3D{h_ax, u_poly} <> tail), STPush{s, s_ax, w_poly} <> trace}
    case True{}:
      +sum_poly = {Poly.add(w_poly, u_poly) : List<&2, Mono>}
      ChainRed.push_same_ring(Poly.is_zero(sum_poly), s, s_ax, u_poly, sum_poly, tail, trace)

def ChainRed.push_nonstill_ring(+s_ax: Axis, +s: Step3D, +env: List<&2, Nat>, cr: ChainRed) -> ChainRed:
  match cr:
    case ChainRed{Nil{}, trace}:
      +w_poly = {Step3D.to_poly(s, env) : List<&2, Mono>}
      ChainRed{[Seg3D{s_ax, w_poly}], STPush{s, s_ax, w_poly} <> trace}
    case ChainRed{Con{Seg3D{+h_ax, +u_poly}, tail}, trace}:
      +w_poly = {Step3D.to_poly(s, env) : List<&2, Mono>}
      ChainRed.push_axis_ring(Axis.is_eq(s_ax, h_ax), s, s_ax, w_poly, h_ax, u_poly, tail, trace)

def ChainRed.push_cross_ring(c: Cross3D, +s: Step3D, +env: List<&2, Nat>, cr: ChainRed) -> ChainRed:
  match c cr:
    case CrossStill{} ChainRed{segs, trace}:
      ChainRed{segs, STStill{s} <> trace}
    case CrossPos{s_ax} cr2:
      ChainRed.push_nonstill_ring(s_ax, s, env, cr2)
    case CrossNeg{s_ax} cr2:
      ChainRed.push_nonstill_ring(s_ax, s, env, cr2)

def ChainRed.push_step_ring(+s: Step3D, +env: List<&2, Nat>, cr: ChainRed) -> ChainRed:
  ChainRed.push_cross_ring(Step3D.cross_of(s), s, env, cr)

def Chain3D.reduce_ring(ss: List<&2, Step3D>, +env: List<&2, Nat>) -> ChainRed:
  match ss:
    case Nil{}:
      ChainRed{Nil{}, Nil{}}
    case Con{s, rest}:
      ChainRed.push_step_ring(s, env, Chain3D.reduce_ring(rest, env))

def ChainRed.push_same_cert(mc: Maybe<&2, Cert>, +s: Step3D, +ax: Axis, +u_poly: List<&2, Mono>, +sum_poly: List<&2, Mono>, tail: List<&2, Seg3D>, trace: List<&2, SegTraceStep>) -> ChainRed:
  match mc:
    case Some{cert}:
      ChainRed{tail, STCancelCert{s, ax, u_poly, sum_poly, cert} <> trace}
    case None{}:
      ChainRed{Seg3D{ax, sum_poly} <> tail, STMerge{s, ax, u_poly, sum_poly} <> trace}

def ChainRed.push_same_entail(is_z: Bool, +s: Step3D, +ax: Axis, +u_poly: List<&2, Mono>, +sum_poly: List<&2, Mono>, tail: List<&2, Seg3D>, trace: List<&2, SegTraceStep>, +ps: List<&2, List<&2, Mono>>, +nv: Nat) -> ChainRed:
  match is_z:
    case True{}:
      ChainRed{tail, STCancelRing{s, ax, u_poly} <> trace}
    case False{}:
      ChainRed.push_same_cert(Entail.solve(ps, sum_poly, nv), s, ax, u_poly, sum_poly, tail, trace)

def ChainRed.push_axis_entail(same_ax: Bool, +s: Step3D, +s_ax: Axis, +w_poly: List<&2, Mono>, +h_ax: Axis, +u_poly: List<&2, Mono>, tail: List<&2, Seg3D>, trace: List<&2, SegTraceStep>, +ps: List<&2, List<&2, Mono>>, +nv: Nat) -> ChainRed:
  match same_ax:
    case False{}:
      ChainRed{Seg3D{s_ax, w_poly} <> (Seg3D{h_ax, u_poly} <> tail), STPush{s, s_ax, w_poly} <> trace}
    case True{}:
      +sum_poly = {Poly.add(w_poly, u_poly) : List<&2, Mono>}
      ChainRed.push_same_entail(Poly.is_zero(sum_poly), s, s_ax, u_poly, sum_poly, tail, trace, ps, nv)

def ChainRed.push_nonstill_entail(+s_ax: Axis, +s: Step3D, +env: List<&2, Nat>, +ps: List<&2, List<&2, Mono>>, +nv: Nat, cr: ChainRed) -> ChainRed:
  match cr:
    case ChainRed{Nil{}, trace}:
      +w_poly = {Step3D.to_poly(s, env) : List<&2, Mono>}
      ChainRed{[Seg3D{s_ax, w_poly}], STPush{s, s_ax, w_poly} <> trace}
    case ChainRed{Con{Seg3D{+h_ax, +u_poly}, tail}, trace}:
      +w_poly = {Step3D.to_poly(s, env) : List<&2, Mono>}
      ChainRed.push_axis_entail(Axis.is_eq(s_ax, h_ax), s, s_ax, w_poly, h_ax, u_poly, tail, trace, ps, nv)

def ChainRed.push_cross_entail(c: Cross3D, +s: Step3D, +env: List<&2, Nat>, +ps: List<&2, List<&2, Mono>>, +nv: Nat, cr: ChainRed) -> ChainRed:
  match c cr:
    case CrossStill{} ChainRed{segs, trace}:
      ChainRed{segs, STStill{s} <> trace}
    case CrossPos{s_ax} cr2:
      ChainRed.push_nonstill_entail(s_ax, s, env, ps, nv, cr2)
    case CrossNeg{s_ax} cr2:
      ChainRed.push_nonstill_entail(s_ax, s, env, ps, nv, cr2)

def ChainRed.push_step_entail(+s: Step3D, +env: List<&2, Nat>, +ps: List<&2, List<&2, Mono>>, +nv: Nat, cr: ChainRed) -> ChainRed:
  ChainRed.push_cross_entail(Step3D.cross_of(s), s, env, ps, nv, cr)

def Chain3D.reduce_entail(ss: List<&2, Step3D>, +env: List<&2, Nat>, +ps: List<&2, List<&2, Mono>>, +nv: Nat) -> ChainRed:
  match ss:
    case Nil{}:
      ChainRed{Nil{}, Nil{}}
    case Con{s, rest}:
      ChainRed.push_step_entail(s, env, ps, nv, Chain3D.reduce_entail(rest, env, ps, nv))

def Segs.is_eq_exact(xs: List<&2, Seg3D>, ys: List<&2, Seg3D>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{Seg3D{ax1, p1}, r1} Con{Seg3D{ax2, p2}, r2}:
      Axis.is_eq(ax1, ax2) && Poly.is_eq(p1, p2) && Segs.is_eq_exact(r1, r2)
    case _ _:
      False{}

type Poly3 is Data:
  P3{x: List<&2, Mono>, y: List<&2, Mono>, z: List<&2, Mono>}

def Poly3.proj(ax: Axis, p: Poly3) -> List<&2, Mono>:
  match ax p:
    case Ax0{} P3{x, _, _}:
      x
    case Ax1{} P3{_, y, _}:
      y
    case Ax2{} P3{_, _, z}:
      z

def Seg3D.step_poly3(seg: Seg3D, p: Poly3) -> Poly3:
  match seg p:
    case Seg3D{Ax0{}, w} P3{x, +y, +z}:
      +one_yz = {Poly.add(Poly.const(Pos{1n}), Poly.add(y, z)) : List<&2, Mono>}
      P3{Poly.add(x, Poly.mul(w, one_yz)), y, z}
    case Seg3D{Ax1{}, w} P3{+x, y, +z}:
      +one_xz = {Poly.add(Poly.const(Pos{1n}), Poly.add(x, z)) : List<&2, Mono>}
      P3{x, Poly.add(y, Poly.mul(w, one_xz)), z}
    case Seg3D{Ax2{}, w} P3{+x, +y, z}:
      +one_xy = {Poly.add(Poly.const(Pos{1n}), Poly.add(x, y)) : List<&2, Mono>}
      P3{x, y, Poly.add(z, Poly.mul(w, one_xy))}

def Segs.eval_poly3(segs: List<&2, Seg3D>, p: Poly3) -> Poly3:
  match segs:
    case Nil{}:
      p
    case Con{seg, rest}:
      Segs.eval_poly3(rest, Seg3D.step_poly3(seg, p))

def Pt4.to_poly3(pt_id: Nat) -> Poly3:
  match pt_id:
    case 0n:
      P3{Nil{}, Nil{}, Nil{}}
    case 1n:
      P3{Poly.const(Pos{1n}), Nil{}, Nil{}}
    case 2n:
      P3{Nil{}, Poly.const(Pos{1n}), Nil{}}
    case _:
      P3{Nil{}, Nil{}, Poly.const(Pos{1n})}

type PremEq is Data:
  PEqSingleLeft{prem_idx: Nat, axis: Axis, l_poly: List<&2, Mono>, poly: List<&2, Mono>}
  PEqSingleRight{prem_idx: Nat, axis: Axis, r_poly: List<&2, Mono>, poly: List<&2, Mono>}
  PEqSingleSame{prem_idx: Nat, axis: Axis, l_poly: List<&2, Mono>, r_poly: List<&2, Mono>, poly: List<&2, Mono>}
  PEqPoint{prem_idx: Nat, pt_id: Nat, axis: Axis, l_segs: List<&2, Seg3D>, r_segs: List<&2, Seg3D>, poly: List<&2, Mono>}

def PremEq.poly_of(pe: PremEq) -> List<&2, Mono>:
  match pe:
    case PEqSingleLeft{_, _, _, p}:
      p
    case PEqSingleRight{_, _, _, p}:
      p
    case PEqSingleSame{_, _, _, _, p}:
      p
    case PEqPoint{_, _, _, _, _, p}:
      p

def PremEqs.polys(pes: List<&2, PremEq>) -> List<&2, List<&2, Mono>>:
  match pes:
    case Nil{}:
      Nil{}
    case Con{pe, rest}:
      PremEq.poly_of(pe) <> PremEqs.polys(rest)

def PremEqs.contains_poly(pes: List<&2, PremEq>, +target: List<&2, Mono>) -> Bool:
  match pes:
    case Nil{}:
      False{}
    case Con{pe, rest}:
      Poly.is_eq(PremEq.poly_of(pe), target) || PremEqs.contains_poly(rest, target)

def PremEqs.add_if_new(keep: Bool, pe: PremEq, acc: List<&2, PremEq>) -> List<&2, PremEq>:
  match keep:
    case False{}:
      acc
    case True{}:
      List.append(&2, PremEq, acc, [pe])

def PremEq.extract_axes(axes: List<&2, Axis>, +prem_idx: Nat, +pt_id: Nat, +lp3: Poly3, +rp3: Poly3, +lsegs: List<&2, Seg3D>, +rsegs: List<&2, Seg3D>, +acc: List<&2, PremEq>) -> List<&2, PremEq>:
  match axes:
    case Nil{}:
      acc
    case Con{+ax, rest}:
      +diff = {Poly.sub(Poly3.proj(ax, lp3), Poly3.proj(ax, rp3)) : List<&2, Mono>}
      +keep = {Bool.not(Poly.is_zero(diff)) && Bool.not(PremEqs.contains_poly(acc, diff)) : Bool}
      +acc2 = {PremEqs.add_if_new(keep, PEqPoint{prem_idx, pt_id, ax, lsegs, rsegs, diff}, acc) : List<&2, PremEq>}
      PremEq.extract_axes(rest, prem_idx, pt_id, lp3, rp3, lsegs, rsegs, acc2)

def PremEq.extract_pts(pts: List<&2, Nat>, +prem_idx: Nat, +lsegs: List<&2, Seg3D>, +rsegs: List<&2, Seg3D>, acc: List<&2, PremEq>) -> List<&2, PremEq>:
  match pts:
    case Nil{}:
      acc
    case Con{+pt_id, rest}:
      +lp3 = {Segs.eval_poly3(lsegs, Pt4.to_poly3(pt_id)) : Poly3}
      +rp3 = {Segs.eval_poly3(rsegs, Pt4.to_poly3(pt_id)) : Poly3}
      +acc2 = {PremEq.extract_axes([Ax0{}, Ax1{}, Ax2{}], prem_idx, pt_id, lp3, rp3, lsegs, rsegs, acc) : List<&2, PremEq>}
      PremEq.extract_pts(rest, prem_idx, lsegs, rsegs, acc2)

def PremEq.extract_single_same(same_ax: Bool, +prem_idx: Nat, +lax: Axis, +lp: List<&2, Mono>, +rax: Axis, +rp: List<&2, Mono>, +acc: List<&2, PremEq>) -> List<&2, PremEq>:
  match same_ax:
    case False{}:
      PremEq.extract_pts([0n, 1n, 2n, 3n], prem_idx, [Seg3D{lax, lp}], [Seg3D{rax, rp}], acc)
    case True{}:
      +diff = {Poly.sub(lp, rp) : List<&2, Mono>}
      +keep = {Bool.not(Poly.is_zero(diff)) && Bool.not(PremEqs.contains_poly(acc, diff)) : Bool}
      PremEqs.add_if_new(keep, PEqSingleSame{prem_idx, lax, lp, rp, diff}, acc)

def PremEq.extract_one(+prem_idx: Nat, lsegs: List<&2, Seg3D>, rsegs: List<&2, Seg3D>, +acc: List<&2, PremEq>) -> List<&2, PremEq>:
  match lsegs rsegs:
    case Nil{} Nil{}:
      acc
    case Con{Seg3D{+ax, +lp}, Nil{}} Nil{}:
      +keep = {Bool.not(Poly.is_zero(lp)) && Bool.not(PremEqs.contains_poly(acc, lp)) : Bool}
      PremEqs.add_if_new(keep, PEqSingleLeft{prem_idx, ax, lp, lp}, acc)
    case Nil{} Con{Seg3D{+ax, +rp}, Nil{}}:
      +nrp = {Poly.neg(rp) : List<&2, Mono>}
      +keep = {Bool.not(Poly.is_zero(nrp)) && Bool.not(PremEqs.contains_poly(acc, nrp)) : Bool}
      PremEqs.add_if_new(keep, PEqSingleRight{prem_idx, ax, rp, nrp}, acc)
    case Con{Seg3D{+lax, lp}, Nil{}} Con{Seg3D{+rax, rp}, Nil{}}:
      PremEq.extract_single_same(Axis.is_eq(lax, rax), prem_idx, lax, lp, rax, rp, acc)
    case ls rs:
      PremEq.extract_pts([0n, 1n, 2n, 3n], prem_idx, ls, rs, acc)

type PremRed is Data:
  PremRed{lhs_red: ChainRed, rhs_red: ChainRed}

def Premises.reduce_prepend(lred: ChainRed, rred: ChainRed, r: List<&2, PremRed> & List<&2, PremEq>) -> List<&2, PremRed> & List<&2, PremEq>:
  (tail_reds, final_eqs) = r
  (PremRed{lred, rred} <> tail_reds, final_eqs)

def Premises.reduce_all(prems: List<&2, TickIso>, +env: List<&2, Nat>, +prem_idx: Nat, acc_eqs: List<&2, PremEq>) -> List<&2, PremRed> & List<&2, PremEq>:
  match prems:
    case Nil{}:
      (Nil{}, acc_eqs)
    case Con{TickIso{plhs, prhs}, rest}:
      +lred = {Chain3D.reduce_ring(plhs, env) : ChainRed}
      +rred = {Chain3D.reduce_ring(prhs, env) : ChainRed}
      +eqs2 = {PremEq.extract_one(prem_idx, ChainRed.segs_of(lred), ChainRed.segs_of(rred), acc_eqs) : List<&2, PremEq>}
      Premises.reduce_prepend(lred, rred, Premises.reduce_all(rest, env, 1n+prem_idx, eqs2))

type SegMatchCert is Data:
  SegMatchCert{axis: Axis, l_poly: List<&2, Mono>, r_poly: List<&2, Mono>, diff_poly: List<&2, Mono>, cert: Cert}

def Segs.match_combine(ax: Axis, lp: List<&2, Mono>, rp: List<&2, Mono>, diff: List<&2, Mono>, mc: Maybe<&2, Cert>, rest: List<&2, SegMatchCert>) -> Maybe<&2, List<&2, SegMatchCert>>:
  match mc:
    case None{}:
      None{}
    case Some{cert}:
      Some{SegMatchCert{ax, lp, rp, diff, cert} <> rest}

def Segs.match_step(same_ax: Bool, +ax: Axis, +lp: List<&2, Mono>, +rp: List<&2, Mono>, +ps: List<&2, List<&2, Mono>>, +nv: Nat, mtail: Maybe<&2, List<&2, SegMatchCert>>) -> Maybe<&2, List<&2, SegMatchCert>>:
  match same_ax mtail:
    case True{} Some{rest}:
      +diff = {Poly.sub(lp, rp) : List<&2, Mono>}
      Segs.match_combine(ax, lp, rp, diff, Entail.solve(ps, diff, nv), rest)
    case _ _:
      None{}

def Segs.match_entail(lsegs: List<&2, Seg3D>, rsegs: List<&2, Seg3D>, +ps: List<&2, List<&2, Mono>>, +nv: Nat) -> Maybe<&2, List<&2, SegMatchCert>>:
  match lsegs rsegs:
    case Nil{} Nil{}:
      Some{Nil{}}
    case Con{Seg3D{+lax, lp}, ltail} Con{Seg3D{+rax, rp}, rtail}:
      Segs.match_step(Axis.is_eq(lax, rax), lax, lp, rp, ps, nv, Segs.match_entail(ltail, rtail, ps, nv))
    case _ _:
      None{}

type CheckedRun is Data:
  SingleRunOK{run_no: Nat, env: List<&2, Nat>, tick: TickIso, lhs_red: ChainRed, rhs_red: ChainRed}
  MultiRunOK{
    run_no: Nat,
    env: List<&2, Nat>,
    premises: List<&2, TickIso>,
    prem_reds: List<&2, PremRed>,
    prem_eqs: List<&2, PremEq>,
    concl: TickIso,
    clhs_red: ChainRed,
    crhs_red: ChainRed,
    seg_certs: List<&2, SegMatchCert>
  }

def Run3D.check_single_if(ok: Bool, run_no: Nat, env: List<&2, Nat>, tick: TickIso, lred: ChainRed, rred: ChainRed) -> Maybe<&2, CheckedRun>:
  match ok:
    case False{}:
      None{}
    case True{}:
      Some{SingleRunOK{run_no, env, tick, lred, rred}}

def Run3D.check_single_run(run_no: Nat, +tick: TickIso) -> Maybe<&2, CheckedRun>:
  match tick:
    case TickIso{+lhs, +rhs}:
      +env = {TickIso.collect_mints(TickIso{lhs, rhs}, Nil{}) : List<&2, Nat>}
      +lred = {Chain3D.reduce_ring(lhs, env) : ChainRed}
      +rred = {Chain3D.reduce_ring(rhs, env) : ChainRed}
      +ok = {Segs.is_eq_exact(ChainRed.segs_of(lred), ChainRed.segs_of(rred)) : Bool}
      Run3D.check_single_if(ok, run_no, env, TickIso{lhs, rhs}, lred, rred)

def Ticks.split_prepend(cur: TickIso, r: List<&2, TickIso> & TickIso) -> List<&2, TickIso> & TickIso:
  (ps, last) = r
  (cur <> ps, last)

def Ticks.split_last(rest: List<&2, TickIso>, cur: TickIso) -> List<&2, TickIso> & TickIso:
  match rest:
    case Nil{}:
      (Nil{}, cur)
    case Con{next, r2}:
      Ticks.split_prepend(cur, Ticks.split_last(r2, next))

def Run3D.wrap_multi(run_no: Nat, env: List<&2, Nat>, premises: List<&2, TickIso>, prem_reds: List<&2, PremRed>, prem_eqs: List<&2, PremEq>, concl: TickIso, clhs_red: ChainRed, crhs_red: ChainRed, mscs: Maybe<&2, List<&2, SegMatchCert>>) -> Maybe<&2, CheckedRun>:
  match mscs:
    case None{}:
      None{}
    case Some{scs}:
      Some{MultiRunOK{run_no, env, premises, prem_reds, prem_eqs, concl, clhs_red, crhs_red, scs}}

def Run3D.check_multi_sat(sat_ok: Bool, run_no: Nat, +env: List<&2, Nat>, premises: List<&2, TickIso>, prem_reds: List<&2, PremRed>, prem_eqs: List<&2, PremEq>, concl: TickIso, +ps: List<&2, List<&2, Mono>>, +nv: Nat) -> Maybe<&2, CheckedRun>:
  match sat_ok concl:
    case False{} _:
      None{}
    case True{} TickIso{+clhs, +crhs}:
      +clhs_red = {Chain3D.reduce_entail(clhs, env, ps, nv) : ChainRed}
      +crhs_red = {Chain3D.reduce_entail(crhs, env, ps, nv) : ChainRed}
      Run3D.wrap_multi(run_no, env, premises, prem_reds, prem_eqs, TickIso{clhs, crhs}, clhs_red, crhs_red,
        Segs.match_entail(ChainRed.segs_of(clhs_red), ChainRed.segs_of(crhs_red), ps, nv))

def Run3D.check_multi_fin(run_no: Nat, +env: List<&2, Nat>, +nv: Nat, premises: List<&2, TickIso>, concl: TickIso, r: List<&2, PremRed> & List<&2, PremEq>) -> Maybe<&2, CheckedRun>:
  (prem_reds, +prem_eqs) = r
  +ps = {PremEqs.polys(prem_eqs) : List<&2, List<&2, Mono>>}
  Run3D.check_multi_sat(Sat.check_premises(ps, nv), run_no, env, premises, prem_reds, prem_eqs, concl, ps, nv)

def Run3D.check_multi_run(run_no: Nat, +all_ticks: List<&2, TickIso>, +premises: List<&2, TickIso>, concl: TickIso) -> Maybe<&2, CheckedRun>:
  +env = {Ticks.collect_mints(all_ticks, Nil{}) : List<&2, Nat>}
  +nv = {List.length(&2, Nat, env) : Nat}
  Run3D.check_multi_fin(run_no, env, nv, premises, concl, Premises.reduce_all(premises, env, 1n, Nil{}))

def Run3D.check_split_fin(run_no: Nat, all_ticks: List<&2, TickIso>, r: List<&2, TickIso> & TickIso) -> Maybe<&2, CheckedRun>:
  (premises, concl) = r
  Run3D.check_multi_run(run_no, all_ticks, premises, concl)

def Run3D.check_valid(valid: Bool, run_no: Nat, ticks: List<&2, TickIso>) -> Maybe<&2, CheckedRun>:
  match valid ticks:
    case False{} _:
      None{}
    case True{} Nil{}:
      None{}
    case True{} Con{t1, Nil{}}:
      Run3D.check_single_run(run_no, t1)
    case True{} Con{+t1, Con{+t2, +rest}}:
      Run3D.check_split_fin(run_no, Con{t1, Con{t2, rest}}, Ticks.split_last(Con{t2, rest}, t1))

def Run3D.check(run_no: Nat, +r: Run3D) -> Maybe<&2, CheckedRun>:
  match r:
    case Run3D{+ticks}:
      Run3D.check_valid(Run3D.is_valid(Run3D{ticks}), run_no, ticks)

def TickIso.check_single(t: TickIso) -> Bool:
  Maybe.is_some(&2, CheckedRun, Run3D.check(1n, Run3D{[t]}))

def Step3D.dist_eq(a: Step3D, b: Step3D) -> Bool:
  TickIso.check_single(TickIso{[a], [b]})
