import Base
import ../adder/binary.bend as B
import ../math/positive.bend as N
import ../math/weyl_word.bend as Y
import ./branch_sum.bend as S
import ./inverses.bend as U
import ./jet_chain.bend as J
import ./lattice.bend as A
import ./weyl_field.bend as G
import ./weyl_matrix.bend as F

def energy(p: B.Bits,d: Nat,v: S.Vector) -> Nat: G.energy(p,d,G.Plain{v})
def check(+p: B.Bits,+op: Y.Product,v: S.Vector,w: S.Vector) -> Bool:
  G.check(p,op,G.Plain{v},G.Plain{w},G.order(op),N.value(p),[],[])

def shape(+p: B.Bits,+op: Y.Product,+v: S.Vector,+w: S.Vector) -> Bool:
  +d = Nat.mul(N.repeat(N.value(p),F.rank(op)),B.value(p))
  Nat.is_eq(J.width(v),d) && Nat.is_eq(J.width(w),d)
def valid(+p: B.Bits,+op: Y.Product,+v: S.Vector,+w: S.Vector) -> Bool:
  shape(p,op,v,w) && check(p,op,v,w)

def invariant(+p: B.Bits,+op: Y.Product,+v: S.Vector,+w: S.Vector,h: {valid(p,op,v,w) == True{} : Bool}) ->
  {energy(p,F.rank(op),w) == energy(p,F.rank(op),v) : Nat}:
  U.both(shape(p,op,v,w),check(p,op,v,w),h,{energy(p,F.rank(op),w) == energy(p,F.rank(op),v) : Nat},
    ok => checked => G.certified(p,op,G.Plain{v},G.Plain{w},checked))

def apply(+p: B.Bits,ms: Y.Moves,v: S.Vector) -> S.Vector: J.apply(F.product(p,ms),v)
def verify(+p: B.Bits,+ms: Y.Moves,+v: S.Vector) -> Bool:
  valid(p,Y.collect(ms),v,apply(p,ms,v))
def exact(+p: B.Bits,+ms: Y.Moves,+v: S.Vector,h: {verify(p,ms,v) == True{} : Bool}) ->
  {energy(p,F.rank(Y.collect(ms)),apply(p,ms,v)) == energy(p,F.rank(Y.collect(ms)),v) : Nat}:
  invariant(p,Y.collect(ms),v,apply(p,ms,v),h)

# Words act in list order. Within each word the rightmost move acts first.
def Words() -> Data: List<&2,Y.Moves>
def run(+p: B.Bits,ws: Words,v: S.Vector) -> S.Vector:
  match ws:
    case Nil{}: v
    case ms <> rest: run(p,rest,apply(p,ms,v))
def accepts(+p: B.Bits,+d: Nat,ws: Words,+v: S.Vector) -> Bool:
  match ws:
    case Nil{}: True{}
    case +ms <> rest:
      +op = Y.collect(ms)
      +w = apply(p,ms,v)
      Nat.is_eq(F.rank(op),d) && (valid(p,op,v,w) && accepts(p,d,rest,w))
def chain(+p: B.Bits,+d: Nat,+ws: Words,+v: S.Vector,h: {accepts(p,d,ws,v) == True{} : Bool}) ->
  {energy(p,d,run(p,ws,v)) == energy(p,d,v) : Nat}:
  match ws:
    case Nil{}: {==}
    case +ms <> +rest:
      +op = Y.collect(ms)
      +w = apply(p,ms,v)
      +l = energy(p,d,run(p,rest,w))
      +r = energy(p,d,v)
      U.both(Nat.is_eq(F.rank(op),d),valid(p,op,v,w) && accepts(p,d,rest,w),h,{l == r : Nat},eq => ok =>
        U.both(valid(p,op,v,w),accepts(p,d,rest,w),ok,{l == r : Nat},one => more =>
          %Equal.sym(Nat,l,energy(p,d,w),chain(p,d,rest,w,more)) : {_ == r : Nat}
          %A.equal(F.rank(op),d,eq) : {energy(p,_,w) == energy(p,_,v) : Nat}
          invariant(p,op,v,w,one)))
