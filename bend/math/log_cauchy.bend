import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./products.bend as A
import ./power_laws.bend as W
import ./range.bend as R
import ./power_log.bend as E
import ./log_two.bend as T
import ./log_two_compare.bend as C
import ./product_log.bend as L

# At precision p the power exponent is p+1 and the dyadic scale
# is 2^p. The linear schedule keeps the powered word length linear.
def length(+p: Nat) -> M.Le(1n+p,R.pow(p)):
  match p:
    case 0n: {==}
    case 1n+k:
      M.trans(2n+k,Nat.double(1n+k),R.pow(1n+k),
        %P.twice(k) : M.Le(k,_) M.append(k,k),
        R.twice(1n+k,R.pow(k),length(k)))

def size(x: Nat) -> Nat: 2n+E.sample(x,1n)
def error(x: Nat) -> Nat: 1n+Nat.mul(5n,size(x))

def bounded(+x: Nat,+p: Nat,h: M.Le(1n,x)) ->
  M.Le(1n+E.sample(x,1n+p),Nat.mul(size(x),R.pow(p))):
  +m = Nat.add(1n,p)
  +e = E.sample(x,m)
  +y = Nat.add(1n,E.sample(x,1n))
  +z = Nat.mul(m,y)
  %A.flip(R.pow(p),size(x)) : M.Le(1n+e,_)
  M.trans(1n+e,Nat.mul(m,size(x)),Nat.mul(R.pow(p),size(x)),
    %Equal.sym(Nat,Nat.mul(m,1n+y),Nat.add(m,z),P.mul_succ(m,y)) : M.Le(1n+e,_)
    M.sum(1n,m,e,z,M.zero(p),%P.zero(e) : M.Le(_,z) E.cross(x,m,1n,h)),
    A.right(m,R.pow(p),size(x),length(p)))

# (a+5)(e+1) <= ae + S(1+5B) for a <= S and e+1 <= BS.
def cost(+a: Nat,+e: Nat,+s: Nat,+b: Nat,h: M.Le(a,s),j: M.Le(1n+e,Nat.mul(b,s))) ->
  M.Le(Nat.mul(Nat.add(a,5n),1n+e),Nat.add(Nat.mul(a,e),Nat.mul(1n+Nat.mul(5n,b),s))):
  +u = Nat.mul(a,e)
  +v = Nat.mul(5n,1n+e)
  +w = Nat.mul(Nat.mul(5n,b),s)
  %Equal.sym(Nat,Nat.mul(Nat.add(a,5n),1n+e),Nat.add(Nat.mul(a,1n+e),v),M.distribute(a,5n,1n+e)) :
    M.Le(_,Nat.add(u,Nat.add(s,w)))
  %Equal.sym(Nat,Nat.mul(a,1n+e),Nat.add(a,u),P.mul_succ(a,e)) :
    M.Le(Nat.add(_,v),Nat.add(u,Nat.add(s,w)))
  %P.comm(u,a) : M.Le(Nat.add(_,v),Nat.add(u,Nat.add(s,w)))
  %P.assoc(u,s,w) : M.Le(Nat.add(Nat.add(u,a),v),_)
  M.sum(Nat.add(u,a),Nat.add(u,s),v,w,M.sum(u,u,a,s,M.same(u),h),
    %Equal.sym(Nat,w,Nat.mul(5n,Nat.mul(b,s)),A.assoc(5n,b,s)) :
      M.Le(v,_)
    A.left(5n,1n+e,Nat.mul(b,s),j))

def multiply(+b: Nat,+f: Nat,+s: Nat,+m: Nat,+a: Nat,+e: Nat,+t: Nat,+n: Nat,
             l: M.Le(Nat.mul(b,s),Nat.mul(a,t)),r: M.Le(Nat.mul(m,f),Nat.mul(n,e))) ->
  M.Le(Nat.mul(Nat.mul(b,f),Nat.mul(s,m)),Nat.mul(Nat.mul(a,e),Nat.mul(t,n))):
  %W.regroup(b,s,f,m) : M.Le(_,Nat.mul(Nat.mul(a,e),Nat.mul(t,n)))
  %W.regroup(a,t,e,n) : M.Le(Nat.mul(Nat.mul(b,s),Nat.mul(f,m)),_)
  M.product(Nat.mul(b,s),Nat.mul(a,t),Nat.mul(f,m),Nat.mul(e,n),l,
    %A.flip(m,f) : M.Le(_,Nat.mul(e,n))
    %A.flip(n,e) : M.Le(Nat.mul(m,f),_) r)

def numerator(+x: Nat,p: Nat,q: Nat) -> Nat: Nat.mul(L.reading(p,x),L.denominator(q))
def distance(+x: Nat,+p: Nat,q: Nat) -> Nat: Nat.mul(Nat.mul(error(x),R.pow(p)),L.denominator(q))

# Every later or earlier observation lies below a common upper
# endpoint computed at p. The excess in real units is error(x)/(p+1).
def upper(+x: Nat,+p: Nat,+q: Nat,h: M.Le(1n,x)) ->
  M.Le(numerator(x,q,p),Nat.add(numerator(x,p,q),distance(x,p,q))):
  +a = L.unit(p)
  +b = L.unit(q)
  +s = R.pow(p)
  +t = R.pow(q)
  +m = Nat.add(1n,p)
  +n = Nat.add(1n,q)
  +e = E.sample(x,m)
  +f = E.sample(x,n)
  +u = Nat.mul(Nat.add(a,5n),1n+e)
  +v = Nat.mul(a,e)
  +w = Nat.mul(error(x),s)
  +d = L.denominator(q)
  %M.distribute(v,w,d) : M.Le(numerator(x,q,p),_)
  M.twice(Nat.is_le(1n,x),h,M.Le(numerator(x,q,p),Nat.mul(Nat.add(v,w),d)),lo => hi =>
    M.trans(numerator(x,q,p),Nat.mul(u,d),Nat.mul(Nat.add(v,w),d),
      multiply(b,f,s,m,Nat.add(a,5n),1n+e,t,n,C.cross(p,q),E.cross(x,n,m,lo)),
      A.right(u,Nat.add(v,w),d,cost(a,e,s,size(x),T.bound(p),bounded(x,p,hi)))))

def enough(+k: Nat,+x: Nat,+p: Nat,+q: Nat,h: M.Le(Nat.mul(1n+k,error(x)),1n+p)) ->
  M.Le(Nat.mul(1n+k,distance(x,p,q)),Nat.mul(L.denominator(p),L.denominator(q))):
  +s = R.pow(p)
  +d = L.denominator(q)
  +v = Nat.mul(error(x),s)
  %A.assoc(1n+k,v,d) : M.Le(_,Nat.mul(L.denominator(p),d))
  A.right(Nat.mul(1n+k,v),L.denominator(p),d,
    %A.assoc(1n+k,error(x),s) : M.Le(_,L.denominator(p))
    %A.flip(1n+p,s) : M.Le(Nat.mul(Nat.mul(1n+k,error(x)),s),_)
    A.right(Nat.mul(1n+k,error(x)),1n+p,s,h))

def Near(+k: Nat,+x: Nat,+p: Nat,+q: Nat) -> Type:
  L.Near(k,Nat.mul(L.denominator(p),L.denominator(q)),numerator(x,p,q),numerator(x,q,p))

def close(+k: Nat,+x: Nat,+p: Nat,+q: Nat,h: M.Le(1n,x),
          a: M.Le(Nat.mul(1n+k,error(x)),1n+p),b: M.Le(Nat.mul(1n+k,error(x)),1n+q)) ->
  Near(k,x,p,q):
  +d = Nat.mul(L.denominator(p),L.denominator(q))
  +u = numerator(x,p,q)
  +v = numerator(x,q,p)
  M.twice(Nat.is_le(1n,x),h,Near(k,x,p,q),lo => hi =>
    (L.spend(k,d,u,v,distance(x,q,p),upper(x,q,p,lo),
       %A.flip(L.denominator(q),L.denominator(p)) : M.Le(Nat.mul(1n+k,distance(x,q,p)),_)
       enough(k,x,q,p,b)),
     L.spend(k,d,v,u,distance(x,p,q),upper(x,p,q,hi),enough(k,x,p,q,a))))

def Cauchy(x: Nat,k: Nat) -> Type:
  &start:Nat -> @i:Nat -> @j:Nat -> Near(k,x,Nat.add(start,i),Nat.add(start,j))

def after(+k: Nat,+x: Nat,+i: Nat,+j: Nat,h: M.Le(1n,x)) ->
  Near(k,x,Nat.add(Nat.mul(1n+k,error(x)),i),Nat.add(Nat.mul(1n+k,error(x)),j)):
  +s = Nat.mul(1n+k,error(x))
  close(k,x,Nat.add(s,i),Nat.add(s,j),h,
    M.more(s,Nat.add(s,i),M.append(s,i)),M.more(s,Nat.add(s,j),M.append(s,j)))

def cauchy(+x: Nat,+k: Nat,h: M.Le(1n,x)) -> Cauchy(x,k):
  (Nat.mul(1n+k,error(x)),i => j => after(k,x,i,j,h))
