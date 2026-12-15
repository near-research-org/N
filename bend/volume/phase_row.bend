import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/character.bend as H
import ../math/cyclic.bend as C
import ../math/positive.bend as N
import ./branch_sum.bend as S
import ./matrix_linear.bend as L
import ./rail_balance.bend as D
import ./sign_orbit.bend as Z
import ./signed_sum.bend as G

# Coefficients of 1,z,...,z^(N-2) with 1+z+...+z^(N-1)=0.
# The last power contributes -1 in every retained coordinate.
def coord(+p: B.Bits,i: Nat,+r: Nat) -> Z.Atom:
  Z.num(H.hit(i,r),H.hit(B.value(p),r))
def entry(+p: B.Bits,a: Nat,i: Nat,j: Nat) -> Z.Atom:
  coord(p,i,C.red(p,Nat.add(a,j)))
def row(+p: B.Bits,+a: Nat,+i: Nat,n: Nat) -> S.Vector:
  match n:
    case 0n: []
    case 1n++j: entry(p,a,i,j) <> row(p,a,i,j)
def sum(xs: S.Vector) -> Z.Atom:
  match xs:
    case Nil{}: Z.num(0n,0n)
    case x <> rest: G.plus(x,sum(rest))
def index(b: Bool,i: Nat,d: Nat) -> Nat:
  match b:
    case False{}: i
    case True{}: d
def one(+p: B.Bits,+a: Nat,+i: Nat,+j: Nat,+b: Bool) ->
  {L.rail(b,entry(p,a,i,j)) == H.hit(index(b,i,B.value(p)),C.red(p,Nat.add(a,j))) : Nat}:
  match b:
    case False{}: P.encode(H.hit(i,C.red(p,Nat.add(a,j))))
    case True{}: P.encode(H.hit(B.value(p),C.red(p,Nat.add(a,j))))

def total(+p: B.Bits,+a: Nat,+i: Nat,+n: Nat,+b: Bool) ->
  {L.rail(b,sum(row(p,a,i,n))) == H.shifted(p,index(b,i,B.value(p)),a,n) : Nat}:
  match n:
    case 0n: L.zero(b)
    case 1n++j:
      +u = L.rail(b,sum(row(p,a,i,1n+j)))
      +s = index(b,i,B.value(p))
      %one(p,a,i,j,b) : {u == Nat.add(_,H.shifted(p,s,a,j)) : Nat}
      %total(p,a,i,j,b) : {u == Nat.add(L.rail(b,entry(p,a,i,j)),_) : Nat}
      L.add(b,entry(p,a,i,j),sum(row(p,a,i,j)))

# The omitted input column equals minus the sum of the retained
# columns for every shift. Thus multiplying by a phase preserves
# the defining relation, including shifts across the final power.
def balance(+p: B.Bits,+a: Nat,+i: Nat,h: M.Le(1n+i,B.value(p))) ->
  D.Same(L.rail(False{},entry(p,a,i,B.value(p))),L.rail(True{},entry(p,a,i,B.value(p))),
    L.rail(True{},sum(row(p,a,i,B.value(p)))),L.rail(False{},sum(row(p,a,i,B.value(p))))):
  +d = B.value(p)
  +n = N.value(p)
  +v = sum(row(p,a,i,n))
  +x = entry(p,a,i,d)
  +y = sum(row(p,a,i,d))
  +q = Nat.add(L.rail(False{},x),L.rail(False{},y))
  %P.comm(L.rail(True{},x),L.rail(True{},y)) : {q == _ : Nat}
  %L.add(False{},x,y) : {_ == Nat.add(L.rail(True{},x),L.rail(True{},y)) : Nat}
  %L.add(True{},x,y) : {L.rail(False{},v) == _ : Nat}
  %Equal.sym(Nat,L.rail(False{},v),H.shifted(p,i,a,n),total(p,a,i,n,False{})) : {_ == L.rail(True{},v) : Nat}
  %Equal.sym(Nat,L.rail(True{},v),H.shifted(p,d,a,n),total(p,a,i,n,True{})) : {H.shifted(p,i,a,n) == _ : Nat}
  H.cancel(p,i,a,h)
