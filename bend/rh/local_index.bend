import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/floor.bend as F
import ../math/signed_floor.bend as S
import ../math/product_log.bend as L
import ../math/products.bend as A
import ../volume/decay.bend as D
import ../volume/selection.bend as V
import ../volume/index_sum.bend as Sum
import ./normalize.bend as N
import ./places.bend as Z
import ./height.bend as H
import ./short_cost.bend as K

# Columns/LocalStatement, exists_indexDvd_Bmu_divisible. The index
# exponent is a natural for ONE translate. Round before taking a sum.
def cap(+t: Nat,+v: Nat,+a: Nat) -> Nat:
  S.div(B.mul(B.encode(v),B.encode(a)),t)

def exact(+t: Nat,+v: Nat,+a: Nat) -> F.Quotient(cap(t,v,a),1n+t,Nat.mul(v,a)):
  +q = cap(t,v,a)
  %P.encode(a) : F.Quotient(q,1n+t,Nat.mul(v,_))
  %P.encode(v) : F.Quotient(q,1n+t,Nat.mul(_,B.value(B.encode(a))))
  %P.mul(B.encode(v),B.encode(a)) : F.Quotient(q,1n+t,_)
  S.divide(B.mul(B.encode(v),B.encode(a)),t)

def maximal(+d: Nat,+l: Nat,+q: Nat,+x: Nat,+ok: Bool,h: {Nat.is_le(l,q) == ok : Bool},
            lo: M.Le(Nat.mul(l,d),x),hi: M.Le(1n+x,Nat.mul(1n+q,d))) -> M.Le(l,q):
  match ok:
    case True{}: h
    case False{}:
      M.impossible(M.Le(l,q),D.less(x,
        M.trans(1n+x,Nat.mul(1n+q,d),x,hi,
          M.trans(Nat.mul(1n+q,d),Nat.mul(l,d),x,A.right(1n+q,l,d,V.greater(l,q,h)),lo))))

def cost(h: Nat,w: Nat,l: Nat) -> Nat: Nat.mul(h,Nat.mul(w,l))
def Allowed(+t: Nat,v: Nat,a: Nat,h: Nat,w: Nat,e: Nat) -> Type:
  &l:Nat -> (M.Le(Nat.mul(l,1n+t),Nat.mul(v,a)) & M.Le(e,cost(h,w,l)))

def upper(+d: Nat,+q: Nat,+x: Nat,p: F.Quotient(q,d,x)) -> M.Le(1n+x,Nat.mul(1n+q,d)):
  (_,hi) = p
  hi

def lower(+d: Nat,+q: Nat,+x: Nat,p: F.Quotient(q,d,x)) -> M.Le(Nat.mul(q,d),x):
  (lo,_) = p
  lo

def test(+t: Nat,+v: Nat,+a: Nat,+h: Nat,+w: Nat,+e: Nat,proof: Allowed(t,v,a,h,w,e)) ->
  M.Le(e,cost(h,w,cap(t,v,a))):
  (+l,both) = proof
  (limit,fee) = both
  hi = upper(1n+t,cap(t,v,a),Nat.mul(v,a),exact(t,v,a))
  +q = cap(t,v,a)
  M.trans(e,cost(h,w,l),cost(h,w,q),fee,
    A.left(h,Nat.mul(w,l),Nat.mul(w,q),
      A.left(w,l,q,maximal(1n+t,l,q,Nat.mul(v,a),Nat.is_le(l,q),{==},limit,hi))))

def witness(+t: Nat,+v: Nat,+a: Nat,+h: Nat,+w: Nat,+e: Nat,fee: M.Le(e,cost(h,w,cap(t,v,a)))) ->
  Allowed(t,v,a,h,w,e):
  lo = lower(1n+t,cap(t,v,a),Nat.mul(v,a),exact(t,v,a))
  (cap(t,v,a),(lo,fee))

def bound(+t: Nat,+v: Nat,+a: Nat,+h: Nat,+w: Nat,+e: Nat,data: Allowed(t,v,a,h,w,e)) ->
  M.Le(Nat.mul(1n+t,e),Nat.mul(Nat.mul(h,v),Nat.mul(w,a))):
  (+l,proof) = data
  (size,fee) = proof
  +d = Nat.add(1n,t)
  +u = cost(h,w,l)
  +x = Nat.mul(l,d)
  +y = Nat.mul(v,a)
  M.trans(Nat.mul(d,e),Nat.mul(d,u),Nat.mul(Nat.mul(h,v),Nat.mul(w,a)),A.left(d,e,u,fee),
    %Equal.sym(Nat,Nat.mul(d,u),cost(h,w,Nat.mul(d,l)),
      %A.swap(d,w,l) : {Nat.mul(d,u) == Nat.mul(h,_) : Nat}
      A.swap(d,h,Nat.mul(w,l))) : M.Le(_,Nat.mul(Nat.mul(h,v),Nat.mul(w,a)))
    %A.flip(l,d) : M.Le(cost(h,w,_),Nat.mul(Nat.mul(h,v),Nat.mul(w,a)))
    %Equal.sym(Nat,Nat.mul(Nat.mul(h,v),Nat.mul(w,a)),Nat.mul(h,Nat.mul(v,Nat.mul(w,a))),
      A.assoc(h,v,Nat.mul(w,a))) : M.Le(cost(h,w,x),_)
    %A.swap(w,v,a) : M.Le(cost(h,w,x),Nat.mul(h,_))
    A.left(h,Nat.mul(w,x),Nat.mul(w,y),A.left(w,x,y,size)))

def Checks(+i: Nat,+t: Nat,xs: N.Plan,rows: H.Rows,+h: Nat,+v: Nat) -> Type:
  match xs rows:
    case Nil{} Nil{}: {0n == 0n : Nat}
    case N.At{r,a,_} <> tail x <> rest:
      (M.Le(Z.fee(x),cost(h,L.reading(i,2n+r),cap(t,v,a))) & Checks(i,t,tail,rest,h,v))
    case _ _: {False{} == True{} : Bool}

def fits(+i: Nat,+t: Nat,+xs: N.Plan,+rows: H.Rows,+h: Nat,+v: Nat,
         data: Checks(i,t,xs,rows,h,v)) -> K.Fits(i,1n+t,xs,rows,Nat.mul(h,v)):
  match xs rows:
    case Nil{} Nil{}: data
    case Nil{} +x <> +rest: M.impossible(K.Fits(i,1n+t,[],x <> rest,Nat.mul(h,v)),data)
    case N.At{+r,+a,+b} <> +tail Nil{}:
      M.impossible(K.Fits(i,1n+t,N.At{r,a,b} <> tail,[],Nat.mul(h,v)),data)
    case N.At{+r,+a,_} <> +tail +x <> +rest:
      (fee,later) = data
      +w = L.reading(i,2n+r)
      (bound(t,v,a,h,w,Z.fee(x),witness(t,v,a,h,w,Z.fee(x),fee)),fits(i,t,tail,rest,h,v,later))

def weighted(+h: Nat,+w: Nat,+l: Nat,+j: Nat,index: M.Le(j,Nat.mul(h,l))) ->
  M.Le(Nat.mul(w,j),cost(h,w,l)):
  %A.swap(w,h,l) : M.Le(Nat.mul(w,j),_)
  A.left(w,j,Nat.mul(h,l),index)

# Use the changed family from index_sum.sup itself. Its index
# supplies the local fee before multiplying by any embedding count.
def from_sum(~F: Data,~C: Data,~act: C -> F -> F,~idx: C -> Nat,~S: Nat -> F -> Type,
             +x: F,+t: Nat,+v: Nat,+a: Nat,+h: Nat,+w: Nat,+l: Nat,
             capacity: M.Le(Nat.mul(l,1n+t),Nat.mul(v,a)),
             result: Sum.Cert(F,C,act,idx,S,x,Nat.mul(h,l)),
             -T: Type,k: @+m:C -> S(0n,act(m,x)) -> Allowed(t,v,a,h,w,Nat.mul(w,idx(m))) -> T) -> T:
  result(T,m => price => integral =>
    k(m,integral,(l,(capacity,weighted(h,w,l,idx(m),price)))))
