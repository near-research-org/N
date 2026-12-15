import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/products.bend as A
import ../volume/cover.bend as C
import ../volume/gains.bend as G
import ../volume/threshold.bend as T
import ../volume/selection.bend as S
import ./batch_ceiling.bend as J

# Charge the actual missing rows, including completion and the
# negative part of the row-height bound. P/E is the inverse tolerance.
def four(e: B.Bits) -> Nat: C.width(C.width(1n+B.value(e)))
def stop(d: Nat,e: B.Bits) -> Nat: C.width(C.edge(d,e))

def threshold(+d: Nat,+e: B.Bits) -> {stop(d,e) == Nat.mul(d,four(e)) : Nat}:
  +u = C.width(1n+B.value(e))
  Equal.sym(Nat,Nat.mul(d,four(e)),stop(d,e),P.add_right(d,u,u))

def missing(+s: Nat,+p: Nat,+d: Nat,+f: Nat,+x: Nat,+b: Nat,
            pos: M.Le(1n,p),rank: M.Le(Nat.mul(s,p),Nat.mul(d,f)),
            rate: M.Le(Nat.mul(f,x),Nat.mul(b,p))) ->
  M.Le(Nat.mul(s,x),Nat.mul(d,b)):
  +a = Nat.mul(Nat.mul(s,p),x)
  +w = Nat.mul(Nat.mul(d,f),x)
  +c = Nat.mul(Nat.mul(d,b),p)
  G.factor(Nat.mul(s,x),Nat.mul(d,b),p,pos,
    %A.rotate(s,p,x) : M.Le(_,c)
    M.trans(a,w,c,A.right(Nat.mul(s,p),Nat.mul(d,f),x,rank),
      %Equal.sym(Nat,w,Nat.mul(d,Nat.mul(f,x)),A.assoc(d,f,x)) : M.Le(_,c)
      %Equal.sym(Nat,c,Nat.mul(d,Nat.mul(b,p)),A.assoc(d,b,p)) : M.Le(Nat.mul(d,Nat.mul(f,x)),_)
      A.left(d,Nat.mul(f,x),Nat.mul(b,p),rate)))


def tight(+p: B.Bits,+e: B.Bits) -> Nat: Nat.mul(2n,1n+T.index(p,e))
def rounded(p: B.Bits,e: B.Bits) -> Nat: Nat.mul(3n,T.index(p,e))

def before_rounding(+d: Nat,+v: Nat,+t: Nat,+p: B.Bits,+e: B.Bits,
                    h: S.Cost(d,v,p,e,t)) ->
  M.Le(Nat.mul(t,v),Nat.mul(d,tight(p,e))):
  +k: Nat = 1n+T.index(p,e)
  +a = Nat.mul(t,v)
  %A.swap(2n,d,k) : M.Le(a,_)
  %A.assoc(2n,d,k) : M.Le(a,_)
  %Equal.sym(Nat,Nat.mul(2n,d),C.width(d),C.twice(d)) : M.Le(a,Nat.mul(_,k))
  %A.flip(k,C.width(d)) : M.Le(a,_)
  h

def index(+d: Nat,+z: Nat,+k: Nat,+b: Nat,+l: Nat,+c: Nat,+delta: Nat,
          local: M.Le(delta,Nat.mul(z,b)),count: M.Le(z,Nat.mul(d,k)),
          scale: M.Le(Nat.mul(k,b),Nat.mul(c,l))) ->
  M.Le(delta,Nat.mul(d,Nat.mul(c,l))):
  +y = Nat.mul(d,k)
  +cap = Nat.mul(d,Nat.mul(c,l))
  M.trans(delta,Nat.mul(z,b),cap,local,
    M.trans(Nat.mul(z,b),Nat.mul(y,b),cap,A.right(z,y,b,count),
      %Equal.sym(Nat,Nat.mul(y,b),Nat.mul(d,Nat.mul(k,b)),A.assoc(d,k,b)) : M.Le(_,cap)
      A.left(d,Nat.mul(k,b),Nat.mul(c,l),scale)))

def rate(q: Nat,+c: Nat) -> Nat: Nat.add(q,Nat.add(c,c))
def cost(s: Nat,x: Nat,+delta: Nat) -> Nat: Nat.add(Nat.mul(s,x),Nat.add(delta,delta))

def combine(+d: Nat,+l: Nat,+s: Nat,+x: Nat,+delta: Nat,+q: Nat,+c: Nat,
            rows: M.Le(Nat.mul(s,x),Nat.mul(d,Nat.mul(q,l))),
            fees: M.Le(delta,Nat.mul(d,Nat.mul(c,l)))) ->
  M.Le(cost(s,x,delta),Nat.mul(d,Nat.mul(rate(q,c),l))):
  +u = Nat.mul(d,Nat.mul(c,l))
  A.pool(d,l,q,Nat.add(c,c),Nat.mul(s,x),Nat.add(delta,delta),rows,
    M.twice(Nat.is_le(delta,u),fees,
      M.Le(Nat.add(delta,delta),Nat.mul(d,Nat.mul(Nat.add(c,c),l))),
      a => b => A.pool(d,l,c,c,delta,delta,a,b)))

# These scale tests mention no selected family. k is the available
# number of columns per dimension, q and c are the two cost rates.
def Scale(p: B.Bits,e: B.Bits,+l: Nat,b: Nat,x: Nat,+q: Nat,c: Nat,k: Nat) -> Type:
  (M.Le(1n,B.value(p)) &
    (M.Le(Nat.mul(four(e),x),Nat.mul(Nat.mul(q,l),B.value(p))) &
     M.Le(Nat.mul(k,b),Nat.mul(c,l))))

def bound(+d: Nat,+p: B.Bits,+e: B.Bits,+l: Nat,+b: Nat,+x: Nat,+q: Nat,+c: Nat,+k: Nat,
          +s: Nat,+delta: Nat,+z: Nat,+r: Nat,
          scale: Scale(p,e,l,b,x,q,c,k),
          count: M.Le(z,Nat.mul(d,k)),low: M.Le(r,stop(d,e)),
          rank: M.Le(Nat.mul(s,B.value(p)),r),local: M.Le(delta,Nat.mul(z,b))) ->
  M.Le(cost(s,x,delta),Nat.mul(d,Nat.mul(rate(q,c),l))):
  (pos,h) = scale
  (rows,price) = h
  +a = Nat.mul(s,B.value(p))
  combine(d,l,s,x,delta,q,c,
    missing(s,B.value(p),d,four(e),x,Nat.mul(q,l),pos,
      %threshold(d,e) : M.Le(a,_)
      M.trans(a,r,stop(d,e),rank,low),rows),
    index(d,z,k,b,l,c,delta,local,count,price))
