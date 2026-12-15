import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/products.bend as A
import ./branch_sum.bend as S
import ./inverses.bend as U
import ./jet_chain.bend as J
import ./phase_chain.bend as H
import ./weyl_energy.bend as W

# A translated input can have its own modulus and rank. The later
# matrix steps bring all terms into a common output space.
type Path is Data:
  From{w: B.Bits,p: B.Bits,d: Nat,v: S.Vector,words: W.Words,steps: J.Steps}
def Paths() -> Data: List<&2,Path>
def paths(xs: Paths) -> J.Paths:
  match xs:
    case Nil{}: []
    case From{w,p,_,v,ws,ks} <> tail: J.PathAt{w,W.run(p,ws,v),ks} <> paths(tail)
def translated(xs: Paths) -> Bool:
  match xs:
    case Nil{}: True{}
    case From{_,p,d,v,ws,_} <> tail: H.valid(p,d,ws,v) && translated(tail)
def check(n: Nat,+xs: Paths) -> Bool: translated(xs) && J.check(n,paths(xs))

# The budget can be calculated before applying any of the words.
def weight(xs: Paths) -> Nat:
  match xs:
    case Nil{}: 0n
    case From{w,_,_,_,_,_} <> tail: Nat.add(B.value(w),weight(tail))
def total(xs: Paths) -> Nat:
  match xs:
    case Nil{}: 0n
    case From{w,p,d,v,_,ks} <> tail:
      Nat.add(Nat.mul(B.value(w),Nat.mul(J.gain(ks),H.cost(p,d,v))),total(tail))
def budget(+xs: Paths) -> Nat: Nat.mul(weight(xs),total(xs))
def energy(n: Nat,xs: Paths) -> Nat: S.energy(n,J.terms(paths(xs)))

def counts(+xs: Paths) -> {J.weight(paths(xs)) == weight(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case From{+w,+p,+d,+v,+ws,+ks} <> +tail:
      %counts(tail) : {J.weight(paths(From{w,p,d,v,ws,ks} <> tail)) == Nat.add(B.value(w),_) : Nat}
      {==}

def charge(+xs: Paths,h: {translated(xs) == True{} : Bool}) -> M.Le(J.total(paths(xs)),total(xs)):
  match xs:
    case Nil{}: {==}
    case From{+w,+p,+d,+v,+ws,+ks} <> +tail:
      +a = J.energy(W.run(p,ws,v))
      +b = H.cost(p,d,v)
      +g = J.gain(ks)
      +k = B.value(w)
      +u = Nat.mul(k,Nat.mul(g,a))
      +t = Nat.mul(k,Nat.mul(g,b))
      U.both(H.valid(p,d,ws,v),translated(tail),h,M.Le(Nat.add(u,J.total(paths(tail))),Nat.add(t,total(tail))),
        one => more =>
          M.sum(u,t,J.total(paths(tail)),total(tail),
            A.left(k,Nat.mul(g,a),Nat.mul(g,b),A.left(g,a,b,H.bound(p,d,ws,v,one))),charge(tail,more)))

def cover(+xs: Paths,h: {translated(xs) == True{} : Bool}) -> M.Le(J.budget(paths(xs)),budget(xs)):
  %counts(xs) : M.Le(J.budget(paths(xs)),Nat.mul(_,total(xs)))
  A.left(J.weight(paths(xs)),J.total(paths(xs)),total(xs),charge(xs,h))

def bound(+n: Nat,+xs: Paths,h: {check(n,xs) == True{} : Bool}) ->
  M.Le(energy(n,xs),budget(xs)):
  +ys = paths(xs)
  U.both(translated(xs),J.check(n,ys),h,M.Le(energy(n,xs),budget(xs)),ok => suffix =>
    M.trans(energy(n,xs),J.budget(ys),budget(xs),J.bound(n,ys,J.certify(n,ys,suffix)),cover(xs,ok)))

def sharpen(+n: Nat,+xs: Paths,+u: Nat,h: {check(n,xs) == True{} : Bool},
            fee: M.Le(budget(xs),Nat.add(J.spread(n,paths(xs)),u))) ->
  M.Le(energy(n,xs),u):
  +ys = paths(xs)
  U.both(translated(xs),J.check(n,ys),h,M.Le(energy(n,xs),u),ok => suffix =>
    J.sharpen(n,ys,u,J.certify(n,ys,suffix),
      M.trans(J.budget(ys),budget(xs),Nat.add(J.spread(n,ys),u),cover(xs,ok),fee)))
