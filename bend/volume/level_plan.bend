import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/positive.bend as N
import ../math/power_laws.bend as W
import ../math/products.bend as A
import ../math/radix.bend as X
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./combine.bend as C
import ./inverses.bend as U
import ./jet_chain.bend as J
import ./level_image.bend as I
import ./level_rank.bend as L
import ./plan_bound.bend as H
import ./plan_size.bend as Z

# The outermost layer has the largest index. Count the entries
# of the actual matrices before replacing all ranks by a common one.
def cells(+r: Nat,+t: Nat,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n++j: Nat.add(L.square(L.rank(r,t,j)),cells(r,t,j))

def check(~matrix: Nat -> Nat -> X.Digits,+p: B.Bits,+r: Nat,+t: Nat,ls: C.Plan) -> Bool:
  match ls:
    case Nil{}: True{}
    case C.Cut{_,xs} <> +rest:
      +j = H.depth(rest)
      I.check(~matrix,p,j,L.rank(r,t,j),xs) && check(~matrix,p,r,t,rest)

def count(~matrix: Nat -> Nat -> X.Digits,+g: B.Bits,+f: Nat,+r: Nat,+t: Nat,+ls: C.Plan,
          h: {check(~matrix,N.power(g,f),r,t,ls) == True{} : Bool}) ->
  M.Le(Z.count(ls),N.repeat(N.value(N.power(g,f)),cells(r,t,H.depth(ls)))):
  match ls:
    case Nil{}: {==}
    case C.Cut{_,+xs} <> +rest:
      +p = N.power(g,f)
      +q = N.value(p)
      +j = H.depth(rest)
      +n = L.rank(r,t,j)
      +e = cells(r,t,j)
      +b = N.repeat(q,e)
      +k = List.length(&2,C.Point,xs)
      +l = Nat.mul(k,Z.count(rest))
      %Equal.sym(Nat,N.repeat(q,Nat.add(L.square(n),e)),Nat.mul(N.repeat(q,L.square(n)),b),
        W.add(q,L.square(n),e)) : M.Le(l,_)
      %Equal.sym(Nat,N.repeat(q,L.square(n)),L.cap(g,f,n),L.rewrite(g,f,n)) : M.Le(l,Nat.mul(_,b))
      U.both(I.check(~matrix,p,j,n,xs),check(~matrix,p,r,t,rest),h,M.Le(l,Nat.mul(L.cap(g,f,n),b)),
        one => tail => M.product(k,L.cap(g,f,n),Z.count(rest),b,
          I.index(~matrix,g,f,j,n,xs,one),count(~matrix,g,f,r,t,rest,tail)))

def area(+r: Nat,+t: Nat,+n: Nat,+m: Nat,h: M.Le(n,m)) ->
  M.Le(cells(r,t,n),Nat.mul(n,L.square(L.last(r,t,m)))):
  match n:
    case 0n: {==}
    case 1n+j:
      +x = L.rank(r,t,j)
      +y = L.last(r,t,m)
      +z = L.square(y)
      M.twice(Nat.is_le(j,m),M.trans(j,1n+j,m,M.more(j,j,M.same(j)),h),
        M.Le(cells(r,t,1n+j),Nat.mul(1n+j,z)),a => b =>
          M.sum(L.square(x),z,cells(r,t,j),Nat.mul(j,z),
            M.twice(Nat.is_le(x,y),L.ceiling(r,t,j,m,a),M.Le(L.square(x),z),
              s => u => M.product(x,y,x,y,s,u)),
            area(r,t,j,m,b)))

def ceiling(+g: B.Bits,+f: Nat,+r: Nat,+t: Nat,+n: Nat,+m: Nat,h: M.Le(n,m)) ->
  M.Le(N.repeat(N.value(N.power(g,f)),cells(r,t,n)),N.repeat(L.cap(g,f,L.last(r,t,m)),n)):
  +p = N.power(g,f)
  +q = N.value(p)
  +e = cells(r,t,n)
  +y = L.last(r,t,m)
  +z = L.square(y)
  %L.rewrite(g,f,y) : M.Le(N.repeat(q,e),N.repeat(_,n))
  %Equal.sym(Nat,N.repeat(N.repeat(q,z),n),N.repeat(q,Nat.mul(n,z)),W.iterate(q,z,n)) :
    M.Le(N.repeat(q,e),_)
  L.power(p,e,Nat.mul(n,z),area(r,t,n,m,h))

def price(~leaf: C.Points -> S.Vector,+ls: C.Plan,+a: Nat,
          ok: {C.valid(ls) == True{} : Bool},bound: M.Le(Z.count(ls),a)) ->
  M.Le(J.weight(T.paths(C.flat(~leaf,ls))),Nat.mul(a,C.product(ls))):
  +b = C.product(ls)
  %Equal.sym(Nat,J.weight(T.paths(C.flat(~leaf,ls))),Z.mass(ls),Z.total(~leaf,ls)) : M.Le(_,Nat.mul(a,b))
  M.trans(Z.mass(ls),Nat.mul(Z.count(ls),b),Nat.mul(a,b),H.bound(ls,ok),A.right(Z.count(ls),a,b,bound))

def sharp(~leaf: C.Points -> S.Vector,~matrix: Nat -> Nat -> X.Digits,
          +g: B.Bits,+f: Nat,+r: Nat,+t: Nat,+ls: C.Plan,
          ok: {C.valid(ls) == True{} : Bool},
          h: {check(~matrix,N.power(g,f),r,t,ls) == True{} : Bool}) ->
  M.Le(J.weight(T.paths(C.flat(~leaf,ls))),
    Nat.mul(N.repeat(N.value(N.power(g,f)),cells(r,t,H.depth(ls))),C.product(ls))):
  price(~leaf,ls,N.repeat(N.value(N.power(g,f)),cells(r,t,H.depth(ls))),ok,count(~matrix,g,f,r,t,ls,h))

def uniform(~leaf: C.Points -> S.Vector,~matrix: Nat -> Nat -> X.Digits,
            +g: B.Bits,+f: Nat,+r: Nat,+t: Nat,+m: Nat,+ls: C.Plan,
            ok: {C.valid(ls) == True{} : Bool},
            h: {check(~matrix,N.power(g,f),r,t,ls) == True{} : Bool},steps: M.Le(H.depth(ls),m)) ->
  M.Le(J.weight(T.paths(C.flat(~leaf,ls))),
    Nat.mul(N.repeat(L.cap(g,f,L.last(r,t,m)),H.depth(ls)),C.product(ls))):
  +n = H.depth(ls)
  +a = N.repeat(L.cap(g,f,L.last(r,t,m)),n)
  +b = N.repeat(N.value(N.power(g,f)),cells(r,t,n))
  price(~leaf,ls,a,ok,M.trans(Z.count(ls),b,a,count(~matrix,g,f,r,t,ls,h),ceiling(g,f,r,t,n,m,steps)))
