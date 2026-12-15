import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/positive.bend as A
import ../math/products.bend as P
import ../math/profile.bend as L
import ../math/units.bend as U
import ./cut.bend as K
import ./inverses.bend as I
import ./lattice.bend as V
import ./reindex.bend as R

# All inverse representatives send the point to itself.
def Fixed(~back: Nat -> Nat -> Nat,+t: Nat,r: Nat) -> Type:
  match r:
    case 0n: {0n == 0n : Nat}
    case 1n++j: ({back(j,t) == t : Nat} & Fixed(~back,t,j))

def hits(included: Bool,r: Nat) -> Nat:
  match included:
    case True{}: r
    case False{}: 0n
def step(+b: Bool,+j: Nat,+ys: R.Labels,h: {K.size(ys) == hits(b,j) : Nat}) ->
  {K.size(K.keep(b,j,ys)) == hits(b,1n+j) : Nat}:
  match b:
    case True{}: Equal.cong(Nat,Nat,x => 1n+x,K.size(ys),j,h)
    case False{}: h
def empty(+b: Bool) -> {0n == hits(b,0n) : Nat}:
  match b:
    case True{}: {==}
    case False{}: {==}

def count(~back: Nat -> Nat -> Nat,+t: Nat,+r: Nat,+xs: R.Labels,h: Fixed(~back,t,r)) ->
  {K.count(~back,K.At{r,xs},t) == hits(R.has(t,xs),r) : Nat}:
  match r:
    case 0n: empty(R.has(t,xs))
    case 1n++j:
      (one,rest) = h
      +ys = K.select(~back,xs,t,j)
      %Equal.sym(Nat,back(j,t),t,one) :
        {K.size(K.keep(R.has(_,xs),j,ys)) == hits(R.has(t,xs),1n+j) : Nat}
      step(R.has(t,xs),j,ys,count(~back,t,j,xs,rest))

# Inclusion forces divisibility by the full number of representatives.
# Omission forces zero mass. Neither can clear a power of a base
# invertible modulo that number.
def reject(-T: Type,+b: Bool,+q: Nat,+e: Nat,+r: Nat,+w: Nat,unit: U.Invertible(q,2n+r),
           pos: M.Le(1n,A.repeat(q,e)),eq: {Nat.mul(w,hits(b,2n+r)) == A.repeat(q,e) : Nat}) -> T:
  match b:
    case False{}:
      M.impossible(T,
        %P.zero(w) : M.Le(1n,_)
        %Equal.sym(Nat,Nat.mul(w,0n),A.repeat(q,e),eq) : M.Le(1n,_)
        pos)
    case True{}:
      U.exclude(T,A.repeat(q,e),w,r,L.power(q,e,2n+r,unit),Equal.sym(Nat,Nat.mul(w,2n+r),A.repeat(q,e),eq))

def obstruction(~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,-T: Type,
                +t: Nat,+r: Nat,+xs: R.Labels,+q: Nat,+e: Nat,
                fixed: Fixed(~back,t,2n+r),unit: U.Invertible(q,2n+r),
                ok: {K.check(~back,~shift,K.At{2n+r,xs},A.repeat(q,e),t) == True{} : Bool}) -> T:
  +c: K.Cut = K.At{2n+r,xs}
  +d = A.repeat(q,e)
  +m = K.count(~back,c,t)
  +w = B.value(K.weight(d,m))
  +p = Nat.is_eq(Nat.mul(w,m),d)
  +v = K.valid(~back,~shift,c,t,K.hits(~back,c,t))
  I.both(Nat.is_le(1n,d),p && v,ok,T,pos => pair =>
    I.both(p,v,pair,T,eq => rest =>
      reject(T,R.has(t,xs),q,e,r,w,unit,pos,
        %count(~back,t,2n+r,xs,fixed) : {Nat.mul(w,_) == d : Nat}
        V.equal(Nat.mul(w,m),d,eq))))

def denied(+b: Bool,h: {b == True{} : Bool} -> {False{} == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Equal.sym(Bool,False{},True{},h({==}))

def blocked(~back: Nat -> Nat -> Nat,~shift: Nat -> Nat -> Nat,
            +t: Nat,+r: Nat,+xs: R.Labels,+q: Nat,+e: Nat,fixed: Fixed(~back,t,2n+r),unit: U.Invertible(q,2n+r)) ->
  {K.check(~back,~shift,K.At{2n+r,xs},A.repeat(q,e),t) == False{} : Bool}:
  denied(K.check(~back,~shift,K.At{2n+r,xs},A.repeat(q,e),t),
    ok => obstruction(~back,~shift,{False{} == True{} : Bool},t,r,xs,q,e,fixed,unit,ok))

def fail(+a: Bool,+b: Bool,h: {b == False{} : Bool}) -> {(a && b) == False{} : Bool}:
  match a:
    case True{}: h
    case False{}: {==}
