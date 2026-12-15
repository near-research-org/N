import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../adder/order.bend as O
import ../adder/monotone.bend as M
import ../math/floor.bend as F
import ../math/log.bend as L
import ./cover.bend as C
import ./threshold.bend as T
import ./decay.bend as D
import ./gains.bend as G

# One slot beyond the maximum possible number of selections.
# 2d(1+floor(log2(1+x))) controls the allocation even if the
# numerator and denominator of x have large common factors.
def cap(d: Nat,p: B.Bits,e: B.Bits) -> Nat:
  Nat.mul(1n+T.index(p,e),C.width(d))

def count(d: Nat,v: Nat,p: B.Bits,e: B.Bits) -> Nat:
  1n+B.value(L.quotient(B.encode(cap(d,p,e)),B.encode(O.pred(v))))

def Left(+d: Nat,v: Nat,p: B.Bits,e: B.Bits,t: Nat,n: Nat) -> Type:
  M.Le(1n+cap(d,p,e),Nat.mul(Nat.add(t,n),v))

def init(+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,pos: M.Le(1n,v)) ->
  Left(d,v,p,e,0n,count(d,v,p,e)):
  match v:
    case 0n: M.impossible(Left(d,0n,p,e,0n,count(d,0n,p,e)),pos)
    case 1n+k:
      +u = cap(d,p,e)
      +a = B.encode(u)
      +b = B.encode(k)
      +q = B.value(L.quotient(a,b))
      %P.encode(u) : M.Le(1n+_,Nat.mul(1n+q,1n+k))
      %P.encode(k) : M.Le(1n+B.value(a),Nat.mul(1n+q,1n+_))
      T.right(Nat.mul(q,1n+B.value(b)),B.value(a),Nat.mul(1n+q,1n+B.value(b)),F.divide(a,b))

def next(+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,+t: Nat,+n: Nat,h: Left(d,v,p,e,t,1n+n)) ->
  Left(d,v,p,e,1n+t,n):
  %P.succ(t,n) : M.Le(1n+cap(d,p,e),Nat.mul(_,v))
  h

def end(+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,+t: Nat,h: Left(d,v,p,e,t,0n),
        pair: (M.Le(2n,T.index(p,e)) & M.Le(Nat.mul(t,v),cap(d,p,e)))) ->
  {False{} == True{} : Bool}:
  (_,limit) = pair
  +b = cap(d,p,e)
  D.less(b,M.trans(1n+b,Nat.mul(t,v),b,
    %P.zero(t) : M.Le(1n+b,Nat.mul(_,v))
    h,limit))

# If all slots were spent before reaching the threshold, treat the
# most recent gain as a final one. The same cost bound contradicts Left.
def empty(+gs: G.Gains,+x: Nat,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,
          pos: M.Le(1n,d),open: M.Le(1n+C.edge(d,e),x),fuel: Left(d,v,p,e,G.count(gs),0n),
          start: {Nat.add(G.first(gs,x),C.edge(d,e)) == Nat.mul(d,B.value(p)) : Nat},
          path: G.Path(gs,C.width(d),v,x)) -> {False{} == True{} : Bool}:
  match gs:
    case Nil{}: fuel
    case +g <> +tail:
      (gain,rest) = path
      +y = Nat.add(g,x)
      +c = C.edge(d,e)
      end(d,v,p,e,1n+G.count(tail),fuel,
        C.size(tail,d,v,y,p,e,pos,start,M.widen(1n+c,x,g,open),rest,
          G.final_gain(C.width(d),v,y,c,g,gain,
            M.trans(g,y,Nat.add(y,c),M.append(g,x),M.append(y,c)))))
