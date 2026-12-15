import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/power_log.bend as D
import ../math/products.bend as A
import ../math/sums.bend as T
import ./square.bend as S

# A weighted list has moments m=sum w, u=sum w*x and e=sum w*x^2.
# Pair two lists. Young's inequality gives the assertion for two
# singletons. It is linear in each triple and survives both sums.
def Cross(m: Nat,+u: Nat,e: Nat,n: Nat,+v: Nat,f: Nat) -> Type:
  M.Le(Nat.add(Nat.mul(u,v),Nat.mul(u,v)),Nat.add(Nat.mul(m,f),Nat.mul(e,n)))

def reverse(+m: Nat,+u: Nat,+e: Nat,+n: Nat,+v: Nat,+f: Nat,h: Cross(m,u,e,n,v,f)) ->
  Cross(n,v,f,m,u,e):
  %A.flip(u,v) : M.Le(Nat.add(_,_),Nat.add(Nat.mul(n,e),Nat.mul(f,m)))
  %A.flip(e,n) : M.Le(Nat.add(Nat.mul(u,v),Nat.mul(u,v)),Nat.add(_,Nat.mul(f,m)))
  %A.flip(m,f) : M.Le(Nat.add(Nat.mul(u,v),Nat.mul(u,v)),Nat.add(Nat.mul(e,n),_))
  %P.comm(Nat.mul(m,f),Nat.mul(e,n)) : M.Le(Nat.add(Nat.mul(u,v),Nat.mul(u,v)),_) h

def unit(+x: Nat,+y: Nat) -> Cross(1n,x,S.sq(x),1n,y,S.sq(y)):
  +a = S.sq(x)
  +b = S.sq(y)
  +t = Nat.add(Nat.mul(x,y),Nat.mul(x,y))
  %Equal.sym(Nat,Nat.add(b,0n),b,P.zero(b)) : M.Le(t,Nat.add(_,Nat.mul(a,1n)))
  %A.flip(1n,a) : M.Le(t,Nat.add(b,_))
  %Equal.sym(Nat,Nat.add(a,0n),a,P.zero(a)) : M.Le(t,Nat.add(b,_))
  %P.comm(a,b) : M.Le(t,_)
  %A.flip(y,x) : M.Le(Nat.add(Nat.mul(x,y),_),Nat.add(a,b))
  S.young(x,y)

def times(+w: Nat,+m: Nat,+u: Nat,+e: Nat,+n: Nat,+v: Nat,+f: Nat,h: Cross(m,u,e,n,v,f)) ->
  Cross(Nat.mul(w,m),Nat.mul(w,u),Nat.mul(w,e),n,v,f):
  +t = Nat.mul(u,v)
  +a = Nat.mul(m,f)
  +b = Nat.mul(e,n)
  +s = Nat.add(Nat.mul(w,t),Nat.mul(w,t))
  %Equal.sym(Nat,Nat.mul(Nat.mul(w,u),v),Nat.mul(w,t),A.assoc(w,u,v)) :
    M.Le(Nat.add(_,_),Nat.add(Nat.mul(Nat.mul(w,m),f),Nat.mul(Nat.mul(w,e),n)))
  %Equal.sym(Nat,Nat.mul(Nat.mul(w,m),f),Nat.mul(w,a),A.assoc(w,m,f)) :
    M.Le(s,Nat.add(_,Nat.mul(Nat.mul(w,e),n)))
  %Equal.sym(Nat,Nat.mul(Nat.mul(w,e),n),Nat.mul(w,b),A.assoc(w,e,n)) : M.Le(s,Nat.add(Nat.mul(w,a),_))
  %P.add_right(w,t,t) : M.Le(_,Nat.add(Nat.mul(w,a),Nat.mul(w,b)))
  %P.add_right(w,a,b) : M.Le(Nat.mul(w,Nat.add(t,t)),_)
  A.left(w,Nat.add(t,t),Nat.add(a,b),h)

def join(+m: Nat,+u: Nat,+e: Nat,+p: Nat,+s: Nat,+q: Nat,+n: Nat,+v: Nat,+f: Nat,
         h: Cross(m,u,e,n,v,f),k: Cross(p,s,q,n,v,f)) ->
  Cross(Nat.add(m,p),Nat.add(u,s),Nat.add(e,q),n,v,f):
  +x = Nat.mul(u,v)
  +y = Nat.mul(s,v)
  +a = Nat.mul(m,f)
  +b = Nat.mul(e,n)
  +c = Nat.mul(p,f)
  +d = Nat.mul(q,n)
  +l = Nat.add(Nat.add(x,y),Nat.add(x,y))
  %Equal.sym(Nat,Nat.mul(Nat.add(u,s),v),Nat.add(x,y),M.distribute(u,s,v)) :
    M.Le(Nat.add(_,_),Nat.add(Nat.mul(Nat.add(m,p),f),Nat.mul(Nat.add(e,q),n)))
  %Equal.sym(Nat,Nat.mul(Nat.add(m,p),f),Nat.add(a,c),M.distribute(m,p,f)) :
    M.Le(l,Nat.add(_,Nat.mul(Nat.add(e,q),n)))
  %Equal.sym(Nat,Nat.mul(Nat.add(e,q),n),Nat.add(b,d),M.distribute(e,q,n)) :
    M.Le(l,Nat.add(Nat.add(a,c),_))
  %P.interchange(x,x,y,y) : M.Le(_,Nat.add(Nat.add(a,c),Nat.add(b,d)))
  %P.interchange(a,b,c,d) : M.Le(Nat.add(Nat.add(x,x),Nat.add(y,y)),_)
  M.sum(Nat.add(x,x),Nat.add(a,b),Nat.add(y,y),Nat.add(c,d),h,k)

def one(+w: Nat) -> {Nat.mul(w,1n) == w : Nat}:
  %Equal.sym(Nat,Nat.mul(w,1n),Nat.mul(1n,w),A.flip(w,1n)) : {_ == w : Nat}
  P.zero(w)

def scale(+w: Nat,+a: Nat,+n: Nat,+v: Nat,+f: Nat,h: Cross(1n,a,S.sq(a),n,v,f)) ->
  Cross(w,Nat.mul(w,a),Nat.mul(w,S.sq(a)),n,v,f):
  %one(w) : Cross(_,Nat.mul(w,a),Nat.mul(w,S.sq(a)),n,v,f)
  times(w,1n,a,S.sq(a),n,v,f,h)

def mass(~X: Data,~w: @+x:X -> Nat,xs: List<&2,X>) -> Nat: T.total(~X,~w,xs)

def first(~X: Data,~w: @+x:X -> Nat,~a: @+x:X -> Nat -> Nat,+i: Nat,xs: List<&2,X>) -> Nat:
  match xs:
    case Nil{}: 0n
    case +x <> rest: Nat.add(Nat.mul(w(x),a(x,i)),first(~X,~w,~a,i,rest))

def second(~X: Data,~w: @+x:X -> Nat,~a: @+x:X -> Nat -> Nat,+i: Nat,xs: List<&2,X>) -> Nat:
  match xs:
    case Nil{}: 0n
    case +x <> rest: Nat.add(Nat.mul(w(x),S.sq(a(x,i))),second(~X,~w,~a,i,rest))

def against(~X: Data,~w: @+x:X -> Nat,~a: @+x:X -> Nat -> Nat,+i: Nat,+xs: List<&2,X>,+v: Nat) ->
  Cross(mass(~X,~w,xs),first(~X,~w,~a,i,xs),second(~X,~w,~a,i,xs),1n,v,S.sq(v)):
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +z = a(x,i)
      join(w(x),Nat.mul(w(x),z),Nat.mul(w(x),S.sq(z)),
        mass(~X,~w,tail),first(~X,~w,~a,i,tail),second(~X,~w,~a,i,tail),1n,v,S.sq(v),
        scale(w(x),z,1n,v,S.sq(v),unit(z,v)),against(~X,~w,~a,i,tail,v))

def pairs(~X: Data,~w: @+x:X -> Nat,~a: @+x:X -> Nat -> Nat,+i: Nat,+xs: List<&2,X>,+ys: List<&2,X>) ->
  Cross(mass(~X,~w,xs),first(~X,~w,~a,i,xs),second(~X,~w,~a,i,xs),
        mass(~X,~w,ys),first(~X,~w,~a,i,ys),second(~X,~w,~a,i,ys)):
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +n = mass(~X,~w,ys)
      +v = first(~X,~w,~a,i,ys)
      +f = second(~X,~w,~a,i,ys)
      +z = a(x,i)
      join(w(x),Nat.mul(w(x),z),Nat.mul(w(x),S.sq(z)),
        mass(~X,~w,tail),first(~X,~w,~a,i,tail),second(~X,~w,~a,i,tail),n,v,f,
        scale(w(x),z,n,v,f,reverse(n,v,f,1n,z,S.sq(z),against(~X,~w,~a,i,ys,z))),
        pairs(~X,~w,~a,i,tail,ys))

def diagonal(+m: Nat,+u: Nat,+e: Nat,h: Cross(m,u,e,m,u,e)) -> M.Le(S.sq(u),Nat.mul(m,e)):
  +z = Nat.mul(m,e)
  D.unscale(S.sq(u),z,
    %P.twice(S.sq(u)) : M.Le(_,Nat.double(z))
    %P.twice(z) : M.Le(Nat.add(S.sq(u),S.sq(u)),_)
    %A.flip(e,m) : M.Le(Nat.add(S.sq(u),S.sq(u)),Nat.add(z,_)) h)

def cauchy(~X: Data,~w: @+x:X -> Nat,~a: @+x:X -> Nat -> Nat,+i: Nat,+xs: List<&2,X>) ->
  M.Le(S.sq(first(~X,~w,~a,i,xs)),Nat.mul(mass(~X,~w,xs),second(~X,~w,~a,i,xs))):
  diagonal(mass(~X,~w,xs),first(~X,~w,~a,i,xs),second(~X,~w,~a,i,xs),
    pairs(~X,~w,~a,i,xs,xs))
