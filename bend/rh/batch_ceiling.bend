import Base
import ../math/products.bend as A
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../adder/monotone.bend as M
import ../math/rational.bend as Q
import ../math/floor.bend as F
import ../math/log.bend as L
import ../math/range.bend as R
import ../volume/cost.bend as K
import ../volume/cost_proof.bend as C
import ../volume/threshold.bend as T
import ../volume/selection.bend as S
import ../volume/batches.bend as J
import ../volume/decay.bend as D

# 3bf9ddd:nc/nt/grh/translate_span.n. Use the actual accepted count.
# For E=1+value(e), q=floor(P/E), k=floor(log2(1+q)),
# P+E < (q+2)E <= 2^(k+1) E.
def high(+p: B.Bits,+e: B.Bits) ->
  M.Le(1n+Nat.add(B.value(p),1n+B.value(e)),Nat.mul(C.two(1n+T.index(p,e)),1n+B.value(e))):
  +k = T.index(p,e)
  +q = B.value(L.quotient(p,e))
  +a = B.value(p)
  +d: Nat = 1n+B.value(e)
  +z = Nat.mul(1n+q,d)
  +t = C.two(1n+k)
  first = T.right(Nat.mul(q,d),a,z,F.divide(p,e))
  second = T.right(R.pow(k),1n+q,R.pow(1n+k),R.floor_log2(L.quotient(p,e)))
  M.trans(1n+Nat.add(a,d),Nat.mul(2n+q,d),Nat.mul(t,d),
    %P.comm(z,d) : M.Le(1n+Nat.add(a,d),_)
    M.sum(1n+a,z,d,d,first,M.same(d)),
    M.product(2n+q,t,d,d,
      %T.power(1n+k) : M.Le(2n+q,_)
      second,M.same(d)))

def ceiling(+j: Nat,+p: B.Bits,+e: B.Bits,+b: Bool,
            test: {Nat.is_le(j,T.index(p,e)) == b : Bool},
            h: {C.ceiling(Q.Ratio{p,B.End{},e},j) == True{} : Bool}) ->
  M.Le(j,T.index(p,e)):
  match b:
    case True{}: test
    case False{}:
      +k = T.index(p,e)
      +d: Nat = 1n+B.value(e)
      +x = Nat.add(B.value(p),d)
      +a = C.two(1n+k)
      +z = Nat.mul(C.two(j),d)
      M.impossible(M.Le(j,k),D.less(x,
        M.trans(1n+x,Nat.mul(a,d),x,high(p,e),
          M.trans(Nat.mul(a,d),z,x,
            M.product(a,C.two(j),d,d,J.powers(1n+k,j,S.greater(j,k,test)),M.same(d)),
            %P.zero(z) : M.Le(_,x)
            h))))

def both(+a: Bool,+b: Bool,h: {(a && b) == True{} : Bool}) ->
  ({a == True{} : Bool} & {b == True{} : Bool}):
  match a:
    case False{}: M.impossible(({False{} == True{} : Bool} & {b == True{} : Bool}),h)
    case True{}: ({==},h)

def Count(+d: Nat,+v: Nat,+t: Nat,+p: B.Bits,+e: B.Bits) -> Type:
  {K.accepts(d,v,t,Q.Ratio{p,B.End{},e},K.batches(d,v,t)) == True{} : Bool}

def finish(+u: Nat,+w: Nat,+j: Nat,+p: B.Bits,+e: B.Bits,
           pair: (M.Le(u,Nat.mul(w,j)) & {C.ceiling(Q.Ratio{p,B.End{},e},j) == True{} : Bool})) ->
  M.Le(u,Nat.mul(w,T.index(p,e))):
  (size,price) = pair
  +k = T.index(p,e)
  M.trans(u,Nat.mul(w,j),Nat.mul(w,k),size,
    M.product(w,w,j,k,M.same(w),ceiling(j,p,e,Nat.is_le(j,k),{==},price)))

def bound(+d: Nat,+v: Nat,+t: Nat,+p: B.Bits,+e: B.Bits,h: Count(d,v,t,p,e)) ->
  M.Le(Nat.mul(t,v),Nat.mul(d,Nat.mul(3n,T.index(p,e)))):
  +x: Q.Q = Q.Ratio{p,B.End{},e}
  +words = K.batches(d,v,t)
  +j = B.value(words)
  +k = T.index(p,e)
  +u = Nat.mul(t,v)
  +w = Nat.mul(3n,d)
  %A.swap(3n,d,k) : M.Le(u,_)
  %A.assoc(3n,d,k) : M.Le(u,_)
  finish(u,w,j,p,e,both(Nat.is_le(u,Nat.mul(w,j)),C.ceiling(x,j),
    %C.accepts(d,v,t,x,words) : {_ == True{} : Bool}
    h))

# Three batches fit exactly at P/E = 14/2. One unit less in the
# numerator forces the accepted count down to at most two.
def exact() -> M.Le(9n, Nat.mul(1n,Nat.mul(3n,T.index(B.encode(14n),B.encode(1n))))):
  bound(1n,3n,3n,B.encode(14n),B.encode(1n),{==})

def below() -> M.Le(6n, Nat.mul(1n,Nat.mul(3n,T.index(B.encode(13n),B.encode(1n))))):
  bound(1n,3n,2n,B.encode(13n),B.encode(1n),{==})

def rejects() ->
  {K.accepts(1n,3n,3n,Q.frac(13n,0n,1n),K.batches(1n,3n,3n)) == False{} : Bool}: {==}
