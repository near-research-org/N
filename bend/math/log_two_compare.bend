import Base
import ./log_depth.bend as T
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../volume/gains.bend as G
import ./floor.bend as F
import ./log.bend as L
import ./log_proof.bend as H
import ./log_two.bend as Z
import ./positive.bend as N
import ./products.bend as A
import ./dyadic.bend as Y
import ./range.bend as R

# Transfer a cross-multiplied bound through one floored division.
def charge(+d: Nat,+x: Nat,+a: Nat,+k: Nat,+e: Nat,
           h: M.Le(1n+a,Nat.mul(1n+x,d)),j: M.Le(e,Nat.mul(k,d))) ->
  M.Le(Nat.add(e,a),Nat.mul(1n+Nat.add(k,x),d)):
  %P.succ(k,x) : M.Le(Nat.add(e,a),Nat.mul(_,d))
  %Equal.sym(Nat,Nat.mul(Nat.add(k,1n+x),d),Nat.add(Nat.mul(k,d),Nat.mul(1n+x,d)),M.distribute(k,1n+x,d)) : M.Le(Nat.add(e,a),_)
  M.sum(e,Nat.mul(k,d),a,Nat.mul(1n+x,d),j,R.weaken(a,Nat.mul(1n+x,d),h))

def floor(+s: Nat,+t: Nat,+d: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+e: Nat,+k: Nat,
          pos: M.Le(1n,d),u: F.Quotient(x,d,a),v: F.Quotient(y,d,b),
          cmp: M.Le(Nat.mul(b,s),Nat.mul(Nat.add(e,a),t)),
          pay: M.Le(e,Nat.mul(k,d))) ->
  M.Le(Nat.mul(y,s),Nat.mul(1n+Nat.add(k,x),t)):
  (_,high) = u
  (low,_) = v
  +z = Nat.add(1n,Nat.add(k,x))
  G.factor(Nat.mul(y,s),Nat.mul(z,t),d,pos,
    %A.rotate(y,d,s) : M.Le(_,Nat.mul(Nat.mul(z,t),d))
    %A.rotate(z,d,t) : M.Le(Nat.mul(Nat.mul(y,d),s),_)
    M.trans(Nat.mul(Nat.mul(y,d),s),Nat.mul(b,s),Nat.mul(Nat.mul(z,d),t),
      A.right(Nat.mul(y,d),b,s,low),
      M.trans(Nat.mul(b,s),Nat.mul(Nat.add(e,a),t),Nat.mul(Nat.mul(z,d),t),
        cmp,A.right(Nat.add(e,a),Nat.mul(z,d),t,charge(d,x,a,k,e,high,pay)))))

# The error budget is 3 + 2d where the scale S <= d * 9^n.
# Going one term deeper multiplies d by 9. The return division
# reduces the constant 3 to at most 1, leaving two rounding units.
def error(+d: Nat) -> Nat: 3n+Nat.add(d,d)

def less(+d: Nat) ->
  M.Le(error(Nat.mul(d,9n)),Nat.mul(1n+Nat.add(d,d),9n)):
  %Equal.sym(Nat,Nat.mul(Nat.add(d,d),9n),Nat.add(Nat.mul(d,9n),Nat.mul(d,9n)),M.distribute(d,d,9n)) : M.Le(error(Nat.mul(d,9n)),Nat.add(9n,_))
  +x = Nat.mul(d,9n)
  M.widen(Nat.add(x,x),Nat.add(x,x),6n,M.same(Nat.add(x,x)))

def depth(+s: Nat,+d: Nat,+n: Nat,h: M.Le(s,Nat.mul(d,N.repeat(9n,1n+n)))) ->
  M.Le(s,Nat.mul(Nat.mul(d,9n),N.repeat(9n,n))):
  %Equal.sym(Nat,Nat.mul(Nat.mul(d,9n),N.repeat(9n,n)),Nat.mul(d,N.repeat(9n,1n+n)),
    A.assoc(d,9n,N.repeat(9n,n))) : M.Le(s,_)
  h

def coefficient(+s: Nat,+t: Nat,+j: Nat,+u: Nat,+v: Nat,
                a: F.Quotient(u,1n+j,s),b: F.Quotient(v,1n+j,t)) ->
  M.Le(Nat.mul(v,s),Nat.mul(1n+u,t)):
  floor(s,t,1n+j,s,t,u,v,0n,0n,M.zero(j),a,b,
    %A.flip(t,s) : M.Le(Nat.mul(t,s),_) M.same(Nat.mul(t,s)),{==})

def base(+s: Nat,+t: Nat,+d: Nat,+y: Nat,h: M.Le(s,Nat.mul(d,1n)),
         j: M.Le(Nat.mul(y,2n),Nat.mul(t,3n))) ->
  M.Le(Nat.mul(y,s),Nat.mul(Nat.add(error(d),0n),t)):
  +v = Nat.add(d,d)
  %Equal.sym(Nat,Nat.add(error(d),0n),error(d),P.zero(error(d))) : M.Le(Nat.mul(y,s),Nat.mul(_,t))
  M.trans(Nat.mul(y,s),Nat.mul(Nat.mul(t,2n),d),Nat.mul(error(d),t),
    M.product(y,Nat.mul(t,2n),s,d,
      G.factor(y,Nat.mul(t,2n),2n,{==},
        %Equal.sym(Nat,Nat.mul(Nat.mul(t,2n),2n),Nat.mul(t,4n),A.assoc(t,2n,2n)) :
          M.Le(Nat.mul(y,2n),_)
        M.trans(Nat.mul(y,2n),Nat.mul(t,3n),Nat.mul(t,4n),j,A.left(t,3n,4n,{==}))),
      %N.one(d) : M.Le(s,_) h),
    %Equal.sym(Nat,Nat.mul(Nat.mul(t,2n),d),Nat.mul(t,Nat.mul(2n,d)),A.assoc(t,2n,d)) :
      M.Le(_,Nat.mul(error(d),t))
    %A.flip(t,error(d)) : M.Le(Nat.mul(t,Nat.mul(2n,d)),_)
    A.left(t,Nat.mul(2n,d),error(d),
      %Equal.sym(Nat,Nat.add(d,0n),d,P.zero(d)) : M.Le(Nat.add(d,_),error(d))
      M.widen(v,v,3n,M.same(v))))

def combine(+s: Nat,+t: Nat,+d: Nat,+a: Nat,+b: Nat,+u: Nat,+v: Nat,
            h: M.Le(Nat.mul(u,s),Nat.mul(1n+a,t)),
            j: M.Le(Nat.mul(v,s),Nat.mul(2n+Nat.add(Nat.add(d,d),b),t))) ->
  M.Le(Nat.mul(Nat.add(u,v),s),Nat.mul(Nat.add(error(d),Nat.add(a,b)),t)):
  +f = Nat.add(d,d)
  +g = Nat.add(2n,f)
  %Equal.sym(Nat,Nat.mul(Nat.add(u,v),s),Nat.add(Nat.mul(u,s),Nat.mul(v,s)),M.distribute(u,v,s)) :
    M.Le(_,Nat.mul(Nat.add(error(d),Nat.add(a,b)),t))
  +z = Nat.add(Nat.mul(u,s),Nat.mul(v,s))
  %P.swap(a,g,b) : M.Le(z,Nat.mul(1n+_,t))
  %Equal.sym(Nat,Nat.mul(Nat.add(1n+a,Nat.add(g,b)),t),
    Nat.add(Nat.mul(1n+a,t),Nat.mul(Nat.add(g,b),t)),M.distribute(1n+a,Nat.add(g,b),t)) : M.Le(z,_)
  M.sum(Nat.mul(u,s),Nat.mul(1n+a,t),Nat.mul(v,s),Nat.mul(Nat.add(g,b),t),h,j)

def compare(+n: Nat,+m: Nat,+j: Nat,+s: Nat,+t: Nat,+d: Nat,+x: Nat,+y: Nat,
            h: H.Polynomial(n,j,s,1n,9n,x),k: H.Polynomial(m,j,t,1n,9n,y),
            dep: M.Le(s,Nat.mul(d,N.repeat(9n,n)))) ->
  M.Le(Nat.mul(y,s),Nat.mul(Nat.add(error(d),x),t)):
  match n m:
    case 0n _:
      %Equal.sym(Nat,x,0n,h) : M.Le(Nat.mul(y,s),Nat.mul(Nat.add(error(d),_),t))
      base(s,t,d,y,dep,Z.polynomial(m,j,t,y,k))
    case 1n+i 0n:
      %Equal.sym(Nat,y,0n,k) : M.Le(Nat.mul(_,s),Nat.mul(Nat.add(error(d),x),t))
      M.zero(Nat.mul(Nat.add(error(d),x),t))
    case 1n+i 1n+l:
      (+r,h1) = h
      (+a,h2) = h1
      (+b,h3) = h2
      (hx,h4) = h3
      (ha,h5) = h4
      (hb,ex) = h5
      (+q,k1) = k
      (+u,k2) = k1
      (+v,k3) = k2
      (ky,k4) = k3
      (ku,k5) = k4
      (kv,ey) = k5
      %Equal.sym(Nat,x,Nat.add(a,b),ex) : M.Le(Nat.mul(y,s),Nat.mul(Nat.add(error(d),_),t))
      %Equal.sym(Nat,y,Nat.add(u,v),ey) : M.Le(Nat.mul(_,s),Nat.mul(Nat.add(error(d),Nat.add(a,b)),t))
      combine(s,t,d,a,b,u,v,coefficient(s,t,Nat.double(j),a,u,ha,ku),
        floor(s,t,9n,r,q,b,v,error(Nat.mul(d,9n)),1n+Nat.add(d,d),{==},
          %P.zero(r) : F.Quotient(b,9n,_) hb,
          %P.zero(q) : F.Quotient(v,9n,_) kv,
          compare(i,l,1n+j,s,t,Nat.mul(d,9n),r,q,hx,ky,depth(s,d,i,dep)),less(d)))

def twice(+s: Nat,+t: Nat,+r: Nat,+q: Nat,
          h: M.Le(Nat.mul(q,s),Nat.mul(5n+r,t))) ->
  M.Le(Nat.mul(Nat.double(Nat.mul(1n,q)),s),Nat.mul(10n+Nat.double(Nat.mul(1n,r)),t)):
  %Equal.sym(Nat,Nat.add(q,0n),q,P.zero(q)) :
    M.Le(Nat.mul(Nat.double(_),s),Nat.mul(10n+Nat.double(Nat.mul(1n,r)),t))
  %Equal.sym(Nat,Nat.add(r,0n),r,P.zero(r)) :
    M.Le(Nat.mul(Nat.double(q),s),Nat.mul(10n+Nat.double(_),t))
  %P.shift(q,s) : M.Le(_,Nat.mul(10n+Nat.double(r),t))
  %P.shift(5n+r,t) : M.Le(Nat.double(Nat.mul(q,s)),_)
  R.twice(Nat.mul(q,s),Nat.mul(5n+r,t),h)

def finish(+p: Nat,+q: Nat,+x: Nat,+y: Nat,u: H.Odd(p,1n,3n,x),v: H.Odd(q,1n,3n,y)) ->
  M.Le(Nat.mul(y,R.pow(p)),Nat.mul(Nat.add(x,5n),R.pow(q))):
  (+r,h) = u
  (poly,low) = h
  (+a,k) = v
  (other,high) = k
  +s = R.pow(p)
  +t = R.pow(q)
  +n = H.terms(p)
  %P.comm(5n,x) : M.Le(Nat.mul(y,s),Nat.mul(_,t))
  floor(s,t,3n,Nat.double(Nat.mul(1n,r)),Nat.double(Nat.mul(1n,a)),x,y,10n,4n,
    {==},low,high,
    twice(s,t,r,a,compare(n,H.terms(q),0n,s,t,1n,r,a,poly,other,
      %Equal.sym(Nat,Nat.add(N.repeat(9n,n),0n),N.repeat(9n,n),P.zero(N.repeat(9n,n))) :
        M.Le(s,_) T.bound(p))),{==})

# Any second precision q is covered by five units of the first.
def cross(+p: Nat,+q: Nat) ->
  M.Le(Nat.mul(B.value(L.log_two(q)),R.pow(p)),Nat.mul(Nat.add(B.value(L.log_two(p)),5n),R.pow(q))):
  finish(p,q,B.value(L.log_two(p)),B.value(L.log_two(q)),
    H.odd(p,Y.one(),B.encode(3n),{==}),H.odd(q,Y.one(),B.encode(3n),{==}))
