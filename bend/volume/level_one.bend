import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/positive.bend as N
import ../math/products.bend as A
import ../math/radix.bend as X
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./combine.bend as C
import ./fixed_sum.bend as F
import ./inverses.bend as U
import ./jet_chain.bend as J
import ./lattice.bend as V
import ./level_plan.bend as L
import ./level_rank.bend as R
import ./plan_bound.bend as H
import ./plan_power.bend as W
import ./plan_size.bend as Z

# When the set of places is empty the level norm is one.
def power(+n: Nat) -> {N.repeat(1n,n) == 1n : Nat}:
  match n:
    case 0n: {==}
    case 1n+j:
      %Equal.sym(Nat,Nat.add(N.repeat(1n,j),0n),N.repeat(1n,j),P.zero(N.repeat(1n,j))) :
        {_ == 1n : Nat}
      power(j)

def none(-T: Type,h: {0n == 1n : Nat}) -> T:
  M.impossible(T,%Equal.sym(Nat,0n,1n,h) : M.Le(1n,_) {==})

def first(+x: Nat,+y: Nat,h: {Nat.mul(x,y) == 1n : Nat}) -> {x == 1n : Nat}:
  match x y:
    case 0n _: h
    case 1n _: {==}
    case 2n+a 0n:
      none({2n+a == 1n : Nat},%A.zero(2n+a) : {_ == 1n : Nat} h)
    case 2n+a 1n+b:
      M.impossible({2n+a == 1n : Nat},
        %h : M.Le(2n,_)
        M.product(2n,2n+a,1n,1n+b,M.zero(a),M.zero(b)))

def second(+x: Nat,+y: Nat,h: {Nat.mul(x,y) == 1n : Nat}) -> {y == 1n : Nat}:
  first(y,x,%A.flip(x,y) : {_ == 1n : Nat} h)

def denominator(+ls: C.Plan,+es: W.Entries,h: {W.aligned(1n,ls,es) == True{} : Bool}) ->
  {C.product(ls) == 1n : Nat}:
  second(W.factor(es),C.product(ls),
    %power(W.degree(es)) : {Nat.mul(W.factor(es),C.product(ls)) == _ : Nat}
    W.cleared(1n,ls,es,h))

def unit(+x: C.Point,h: {C.verified(1n,x) == True{} : Bool}) ->
  {B.value(C.weight(1n,x)) == 1n : Nat}:
  match x:
    case C.At{_,0n,_}: M.impossible({0n == 1n : Nat},h)
    case C.At{_,1n+p,_}:
      +w = B.value(F.weight(1n,p))
      first(w,1n+p,V.equal(Nat.mul(w,1n+p),1n,h))

def items(+xs: C.Points,h: {C.exact(1n,xs) == True{} : Bool}) ->
  {Z.items(1n,xs) == List.length(&2,C.Point,xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +a = B.value(C.weight(1n,x))
      +n = List.length(&2,C.Point,tail)
      U.both(C.verified(1n,x),C.exact(1n,tail),h,{Z.items(1n,x <> tail) == 1n+n : Nat},
        one => rest =>
          %Equal.sym(Nat,a,1n,unit(x,one)) : {Nat.add(_,Z.items(1n,tail)) == 1n+n : Nat}
          Equal.cong(Nat,Nat,j => 1n+j,Z.items(1n,tail),n,items(tail,rest)))

def layer(+d: Nat,+xs: C.Points,+eq: {d == 1n : Nat},h: {C.exact(d,xs) == True{} : Bool}) ->
  {Z.items(d,xs) == List.length(&2,C.Point,xs) : Nat}:
  %Equal.sym(Nat,d,1n,eq) : {Z.items(_,xs) == List.length(&2,C.Point,xs) : Nat}
  items(xs,%eq : {C.exact(_,xs) == True{} : Bool} h)

def mass(+ls: C.Plan,+eq: {C.product(ls) == 1n : Nat},h: {C.valid(ls) == True{} : Bool}) ->
  {Z.mass(ls) == Z.count(ls) : Nat}:
  match ls:
    case Nil{}: {==}
    case C.Cut{+d,+xs} <> +tail:
      +k = C.product(tail)
      +n = List.length(&2,C.Point,xs)
      +u = Z.items(d,xs)
      +v = Z.mass(tail)
      +b = Z.count(tail)
      U.both(C.exact(d,xs),C.valid(tail),h,{Nat.mul(u,v) == Nat.mul(n,b) : Nat},one => rest =>
        W.pair(u,n,v,b,layer(d,xs,first(d,k,eq),one),mass(tail,second(d,k,eq),rest)))

def weight(~leaf: C.Points -> S.Vector,+ls: C.Plan,+es: W.Entries,
           ok: {C.valid(ls) == True{} : Bool},h: {W.aligned(1n,ls,es) == True{} : Bool}) ->
  {J.weight(T.paths(C.flat(~leaf,ls))) == Z.count(ls) : Nat}:
  %mass(ls,denominator(ls,es,h),ok) : {J.weight(T.paths(C.flat(~leaf,ls))) == _ : Nat}
  Z.total(~leaf,ls)

def raw(+ls: C.Plan,+es: W.Entries,+x: Nat,+y: Nat,
        h: {W.aligned(1n,ls,es) == True{} : Bool},u: {x == Nat.mul(C.product(ls),y) : Nat}) ->
  {x == y : Nat}:
  %P.zero(y) : {x == _ : Nat}
  %denominator(ls,es,h) : {x == Nat.mul(_,y) : Nat}
  u

# Specialize to the historical rank schedule t = 5r.
def block(r: Nat) -> Nat: Nat.mul(5n,r)
def cut_bound(g: B.Bits,f: Nat,+r: Nat,m: Nat) -> Nat: R.cap(g,f,R.last(r,block(r),m))
def bound(~leaf: C.Points -> S.Vector,~matrix: Nat -> Nat -> X.Digits,
          +g: B.Bits,+f: Nat,+r: Nat,+m: Nat,+ls: C.Plan,+es: W.Entries,
          ok: {C.valid(ls) == True{} : Bool},one: {W.aligned(1n,ls,es) == True{} : Bool},
          h: {L.check(~matrix,N.power(g,f),r,block(r),ls) == True{} : Bool},steps: M.Le(H.depth(ls),m)) ->
  M.Le(J.weight(T.paths(C.flat(~leaf,ls))),N.repeat(cut_bound(g,f,r,m),H.depth(ls))):
  +n = H.depth(ls)
  +k = N.repeat(N.value(N.power(g,f)),L.cells(r,block(r),n))
  +b = N.repeat(cut_bound(g,f,r,m),n)
  %Equal.sym(Nat,J.weight(T.paths(C.flat(~leaf,ls))),Z.count(ls),weight(~leaf,ls,es,ok,one)) :
    M.Le(_,b)
  M.trans(Z.count(ls),k,b,L.count(~matrix,g,f,r,block(r),ls,h),L.ceiling(g,f,r,block(r),n,m,steps))
