import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/positive.bend as N
import ../math/power_laws.bend as W
import ../math/products.bend as A
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./combine.bend as C
import ./fixed_sum.bend as F
import ./inverses.bend as U
import ./jet_chain.bend as J
import ./lattice.bend as V
import ./plan_size.bend as Z

# Every verified point has positive multiplicity, so its share
# of the common denominator is at most the denominator.
def share(+d: Nat,+x: C.Point,h: {C.verified(d,x) == True{} : Bool}) ->
  M.Le(B.value(C.weight(d,x)),d):
  match x:
    case C.At{_,0n,_}: M.zero(d)
    case C.At{_,1n+p,_}:
      +a = B.value(F.weight(d,p))
      %V.equal(Nat.mul(a,1n+p),d,h) : M.Le(a,_)
      %Equal.sym(Nat,Nat.mul(a,1n+p),Nat.add(a,Nat.mul(a,p)),P.mul_succ(a,p)) : M.Le(a,_)
      M.append(a,Nat.mul(a,p))

def layer(+d: Nat,+xs: C.Points,h: {C.exact(d,xs) == True{} : Bool}) ->
  M.Le(Z.items(d,xs),Nat.mul(List.length(&2,C.Point,xs),d)):
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +n = Nat.mul(List.length(&2,C.Point,tail),d)
      U.both(C.verified(d,x),C.exact(d,tail),h,M.Le(Z.items(d,x <> tail),Nat.add(d,n)),one => more =>
        M.sum(B.value(C.weight(d,x)),d,Z.items(d,tail),n,share(d,x,one),layer(d,tail,more)))

def bound(+ls: C.Plan,h: {C.valid(ls) == True{} : Bool}) ->
  M.Le(Z.mass(ls),Nat.mul(Z.count(ls),C.product(ls))):
  match ls:
    case Nil{}: {==}
    case C.Cut{+d,+xs} <> +rest:
      +n = List.length(&2,C.Point,xs)
      +m = Z.count(rest)
      +p = C.product(rest)
      +a = Z.items(d,xs)
      +b = Z.mass(rest)
      %W.regroup(n,d,m,p) : M.Le(Nat.mul(a,b),_)
      U.both(C.exact(d,xs),C.valid(rest),h,M.Le(Nat.mul(a,b),Nat.mul(Nat.mul(n,d),Nat.mul(m,p))),
        one => more => M.product(a,Nat.mul(n,d),b,Nat.mul(m,p),layer(d,xs,one),bound(rest,more)))

def small(+cap: Nat,ls: C.Plan) -> Bool:
  match ls:
    case Nil{}: True{}
    case C.Cut{_,xs} <> rest: Nat.is_le(List.length(&2,C.Point,xs),cap) && small(cap,rest)

def depth(ls: C.Plan) -> Nat: List.length(&2,C.Layer,ls)

def size(+cap: Nat,+ls: C.Plan,h: {small(cap,ls) == True{} : Bool}) ->
  M.Le(Z.count(ls),N.repeat(cap,depth(ls))):
  match ls:
    case Nil{}: {==}
    case C.Cut{_,+xs} <> +rest:
      +n = List.length(&2,C.Point,xs)
      +m = Z.count(rest)
      +p = N.repeat(cap,depth(rest))
      U.both(Nat.is_le(n,cap),small(cap,rest),h,M.Le(Nat.mul(n,m),Nat.mul(cap,p)),one => more =>
        M.product(n,cap,m,p,one,size(cap,rest,more)))

def uniform(~f: C.Points -> S.Vector,+ls: C.Plan,+cap: Nat,
            ok: {C.valid(ls) == True{} : Bool},fits: {small(cap,ls) == True{} : Bool}) ->
  M.Le(J.weight(T.paths(C.flat(~f,ls))),Nat.mul(N.repeat(cap,depth(ls)),C.product(ls))):
  +n = Z.count(ls)
  +m = N.repeat(cap,depth(ls))
  +p = C.product(ls)
  %Equal.sym(Nat,J.weight(T.paths(C.flat(~f,ls))),Z.mass(ls),Z.total(~f,ls)) : M.Le(_,Nat.mul(m,p))
  M.trans(Z.mass(ls),Nat.mul(n,p),Nat.mul(m,p),bound(ls,ok),A.right(n,m,p,size(cap,ls,fits)))
