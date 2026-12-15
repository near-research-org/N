import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/rational.bend as Q
import ../math/range.bend as R
import ./batches.bend as A
import ./cost.bend as K
import ./threshold.bend as T
import ./decay.bend as D
import ./gains.bend as G

# 3bf9ddd:nc/nt/grh/translate_span.n. The inverse tolerance is p/E,
# E = 1+value(e). Units on the trajectory are multiplied by E.
def width(+d: Nat) -> Nat: Nat.add(d,d)
def edge(d: Nat,+e: B.Bits) -> Nat:
  Nat.mul(d,Nat.add(1n+B.value(e),1n+B.value(e)))

def positive(+d: Nat,h: M.Le(1n,d)) -> M.Le(1n,width(d)):
  M.trans(1n,d,width(d),h,M.append(d,d))

def first(+gs: G.Gains,+x: Nat) -> M.Le(x,G.first(gs,x)):
  match gs:
    case Nil{}: M.same(x)
    case +g <> +tail:
      M.trans(x,Nat.add(g,x),G.first(tail,Nat.add(g,x)),
        M.widen(x,x,g,M.same(x)),first(tail,Nat.add(g,x)))

def high(+d: Nat,+p: B.Bits,+e: B.Bits,pos: M.Le(1n,d)) ->
  M.Le(1n+Nat.mul(d,B.value(p)),D.scale(T.index(p,e),edge(d,e))):
  +k = T.index(p,e)
  +q = B.value(p)
  +m: Nat = 1n+B.value(e)
  +v = Nat.mul(d,q)
  %D.times(k,d,Nat.add(m,m)) : M.Le(1n+v,_)
  M.trans(1n+v,Nat.mul(d,1n+q),Nat.mul(d,D.scale(1n+k,m)),
    %Equal.sym(Nat,Nat.mul(d,1n+q),Nat.add(d,v),P.mul_succ(d,q)) : M.Le(1n+v,_)
    M.sum(1n,d,v,v,pos,M.same(v)),
    M.product(d,d,1n+q,D.scale(1n+k,m),M.same(d),T.upper(p,e)))

# With at least one block the starting deficit exceeds twice the
# stopping excess. Thus k=0 and k=1 are both impossible.
def big(+x: Nat,+c: Nat,+k: Nat,h: M.Le(1n+c,x),j: M.Le(1n+Nat.add(x,c),D.scale(k,c))) ->
  M.Le(2n,k):
  match k:
    case 0n:
      M.impossible(M.Le(2n,0n),D.less(c,
        M.trans(1n+c,1n+Nat.add(x,c),c,M.widen(c,c,x,M.same(c)),j)))
    case 1n:
      M.impossible(M.Le(2n,1n),D.less(Nat.add(c,c),
        M.trans(1n+Nat.add(c,c),1n+Nat.add(x,c),Nat.add(c,c),
          M.sum(c,x,c,c,R.weaken(c,x,h),M.same(c)),j)))
    case 2n+r: M.zero(r)

def size(+gs: G.Gains,+d: Nat,+v: Nat,+x: Nat,+p: B.Bits,+e: B.Bits,
         pos: M.Le(1n,d),start: {Nat.add(G.first(gs,x),edge(d,e)) == Nat.mul(d,B.value(p)) : Nat},
         open: M.Le(1n+edge(d,e),x),path: G.Path(gs,width(d),v,x),last: G.Last(width(d),v,x,edge(d,e))) ->
  (M.Le(2n,T.index(p,e)) &
   M.Le(Nat.mul(1n+G.count(gs),v),Nat.mul(1n+T.index(p,e),width(d)))):
  +k = T.index(p,e)
  +c = edge(d,e)
  +w = width(d)
  +y = G.first(gs,x)
  +z = D.scale(k,c)
  +cost = Nat.mul(1n+G.count(gs),v)
  +cap = Nat.mul(1n+k,w)
  M.twice(Nat.is_le(1n,d),pos,(M.Le(2n,k) & M.Le(cost,cap)),a => b =>
    M.twice(Nat.is_le(1n+Nat.add(y,c),z),
      %Equal.sym(Nat,Nat.add(y,c),Nat.mul(d,B.value(p)),start) : M.Le(1n+_,z)
      high(d,p,e,a),(M.Le(2n,k) & M.Le(cost,cap)),i => j =>
    M.twice(Nat.is_le(1n+c,x),open,(M.Le(2n,k) & M.Le(cost,cap)),l => r =>
    M.twice(Nat.is_le(1n+c,x),r,(M.Le(2n,k) & M.Le(cost,cap)),s => t =>
    M.twice(Nat.is_le(2n,k),big(y,c,k,M.trans(1n+c,x,y,l,first(gs,x)),i),
      (M.Le(2n,k) & M.Le(cost,cap)),u => m =>
      (u,G.bound(gs,w,v,x,c,k,positive(d,b),R.weaken(1n,k,m),s,
        M.trans(1n+y,z,D.scale(k,x),
          M.trans(1n+y,1n+Nat.add(y,c),z,M.append(y,c),j),D.monotone(k,c,x,R.weaken(c,x,t))),
        path,last)))))))

def twice(+d: Nat) -> {Nat.mul(2n,d) == width(d) : Nat}:
  %P.zero(d) : {Nat.mul(2n,d) == Nat.add(d,_) : Nat}
  {==}

def pay(+d: Nat,+k: Nat,h: M.Le(2n,k)) ->
  M.Le(Nat.mul(1n+k,width(d)),Nat.mul(Nat.mul(3n,d),k)):
  +w = width(d)
  +z = Nat.mul(k,w)
  %Equal.sym(Nat,Nat.mul(2n,d),w,twice(d)) : M.Le(Nat.add(w,z),Nat.mul(Nat.add(d,_),k))
  %Equal.sym(Nat,Nat.mul(Nat.add(d,w),k),Nat.add(Nat.mul(d,k),Nat.mul(w,k)),M.distribute(d,w,k)) :
    M.Le(Nat.add(w,z),_)
  %A.flip(k,w) : M.Le(Nat.add(w,z),Nat.add(Nat.mul(d,k),_))
  %A.flip(k,d) : M.Le(Nat.add(w,z),Nat.add(_,z))
  M.sum(w,Nat.mul(k,d),z,z,
    %twice(d) : M.Le(_,Nat.mul(k,d))
    M.product(2n,k,d,d,h,M.same(d)),M.same(z))

def accepted(+d: Nat,+v: Nat,+t: Nat,+p: B.Bits,+e: B.Bits,pos: M.Le(1n,d),
             h: (M.Le(2n,T.index(p,e)) & M.Le(Nat.mul(t,v),Nat.mul(1n+T.index(p,e),width(d))))) ->
  {K.accepts(d,v,t,Q.Ratio{p,B.End{},e},K.batches(d,v,t)) == True{} : Bool}:
  (big,bound) = h
  +k = T.index(p,e)
  A.accepts(d,v,t,Q.Ratio{p,B.End{},e},k,pos,
    M.trans(Nat.mul(t,v),Nat.mul(1n+k,width(d)),Nat.mul(Nat.mul(3n,d),k),bound,pay(d,k,big)),
    T.lower(p,e))

def result(+gs: G.Gains,+d: Nat,+v: Nat,+x: Nat,+p: B.Bits,+e: B.Bits,
           pos: M.Le(1n,d),start: {Nat.add(G.first(gs,x),edge(d,e)) == Nat.mul(d,B.value(p)) : Nat},
           open: M.Le(1n+edge(d,e),x),path: G.Path(gs,width(d),v,x),last: G.Last(width(d),v,x,edge(d,e))) ->
  {K.accepts(d,v,1n+G.count(gs),Q.Ratio{p,B.End{},e},K.batches(d,v,1n+G.count(gs))) == True{} : Bool}:
  +t: Nat = 1n+G.count(gs)
  M.twice(Nat.is_le(1n,d),pos,{K.accepts(d,v,t,Q.Ratio{p,B.End{},e},K.batches(d,v,t)) == True{} : Bool},
    a => b => accepted(d,v,t,p,e,a,size(gs,d,v,x,p,e,b,start,open,path,last)))
