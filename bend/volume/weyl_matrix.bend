import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../math/cyclic.bend as C
import ../math/cyclic_pair.bend as R
import ../math/pairing.bend as V
import ../math/positive.bend as N
import ../math/radix.bend as X
import ../math/weyl.bend as W
import ../math/weyl_word.bend as Y
import ./branch_sum.bend as S
import ./jet_chain.bend as J
import ./phase_row.bend as F
import ./sign_orbit.bend as Z

# Each basis position has a block of N-1 signed coordinates.
# The product supplies the shift and the phase of that block.
def rank(w: Y.Product) -> Nat:
  match w:
    case Y.At{W.By{a,b},_}: List.length(&2,Nat,V.plus(a,b))
def target(p: B.Bits,w: Y.Product,x: V.Vec) -> V.Vec:
  match w:
    case Y.At{W.By{a,_},_}: R.shift(p,a,x)
def exponent(w: Y.Product,x: V.Vec) -> Nat:
  match w:
    case Y.At{W.By{_,b},e}: Nat.add(e,V.dot(b,x))
def basis(+p: B.Bits,+w: Y.Product,+x: V.Vec,j: Nat) -> W.State:
  W.At{target(p,w,x),C.red(p,Nat.add(exponent(w,x),j))}

def exact(+p: B.Bits,+w: Y.Product,+x: V.Vec,+j: Nat) ->
  {Y.apply(p,w,W.At{x,j}) == basis(p,w,x,j) : W.State}:
  match w:
    case Y.At{W.By{+a,+b},+e}:
      +r = V.dot(b,x)
      +l = Y.apply(p,Y.At{W.By{a,b},e},W.At{x,j})
      %Equal.sym(Nat,Nat.add(Nat.add(e,r),j),Nat.add(e,Nat.add(r,j)),P.assoc(e,r,j)) :
        {l == W.At{R.shift(p,a,x),C.red(p,_)} : W.State}
      %C.add_right(p,e,Nat.add(r,j)) : {l == W.At{R.shift(p,a,x),_} : W.State}
      {==}
def word(+p: B.Bits,+ms: Y.Moves,+x: V.Vec,+j: Nat) ->
  {Y.run(p,ms,W.At{x,j}) == basis(p,Y.collect(ms),x,j) : W.State}:
  %exact(p,Y.collect(ms),x,j) : {Y.run(p,ms,W.At{x,j}) == _ : W.State}
  Y.exact(p,ms,W.At{x,j})

# Positions in lexicographic order, exponents in increasing order.
def reverse(xs: V.Vec,tail: V.Vec) -> V.Vec:
  match xs:
    case Nil{}: tail
    case x <> rest: reverse(rest,x <> tail)
def position(p: B.Bits,d: Nat,j: Nat) -> V.Vec:
  reverse(X.unpack(p,d,B.encode(j)),[])
def same(x: V.Vec,y: V.Vec) -> Bool:
  match x y:
    case Nil{} Nil{}: True{}
    case a <> xs b <> ys: Nat.is_eq(a,b) && same(xs,ys)
    case _ _: False{}
def attach(xs: S.Vector,tail: S.Vector) -> S.Vector:
  match xs:
    case Nil{}: tail
    case x <> more: attach(more,x <> tail)
def zeros(n: Nat,tail: S.Vector) -> S.Vector:
  match n:
    case 0n: tail
    case 1n+j: zeros(j,Z.num(0n,0n) <> tail)
def block(+p: B.Bits,w: Y.Product,x: V.Vec,i: Nat,hit: Bool,tail: S.Vector) -> S.Vector:
  match hit:
    case True{}: attach(F.row(p,exponent(w,x),i,B.value(p)),tail)
    case False{}: zeros(B.value(p),tail)
def line(+p: B.Bits,+w: Y.Product,+y: V.Vec,+i: Nat,n: Nat,tail: S.Vector) -> S.Vector:
  match n:
    case 0n: tail
    case 1n++j:
      +x = position(p,rank(w),j)
      line(p,w,y,i,j,block(p,w,x,i,same(target(p,w,x),y),tail))
def rows(+p: B.Bits,+w: Y.Product,+y: V.Vec,+n: Nat,k: Nat,tail: J.Matrix) -> J.Matrix:
  match k:
    case 0n: tail
    case 1n++i: rows(p,w,y,n,i,line(p,w,y,i,n,[]) <> tail)
def blocks(+p: B.Bits,+w: Y.Product,+n: Nat,k: Nat,tail: J.Matrix) -> J.Matrix:
  match k:
    case 0n: tail
    case 1n++j: blocks(p,w,n,j,rows(p,w,position(p,rank(w),j),n,B.value(p),tail))
def matrix(+p: B.Bits,+w: Y.Product) -> J.Matrix:
  +n = N.repeat(N.value(p),rank(w))
  blocks(p,w,n,n,[])
def product(p: B.Bits,ms: Y.Moves) -> J.Matrix:
  matrix(p,Y.collect(ms))
