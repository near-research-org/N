import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./products.bend as A
import ./positive.bend as N
import ./power_log.bend as E
import ./profile.bend as F
import ./log.bend as L
import ./log_two.bend as T
import ./range.bend as R
import ./tails.bend as U

# 3bf9ddd:nc/nt/grh/scale_log.n. Recompute each site's weight from
# the modulus at the same precision. Only the modulus list survives.
def binary(+m: Nat,xs: F.Sites) -> F.Sites:
  match xs:
    case Nil{}: []
    case F.At{+r,_} <> tail: F.At{r,E.sample(2n+r,m)} <> binary(m,tail)

def count(ns: F.Powers) -> Nat:
  match ns:
    case Nil{}: 0n
    case n <> tail: Nat.add(n,count(tail))

def copies(+x: Nat,+m: Nat,+n: Nat,h: M.Le(1n,x)) ->
  E.Box(N.repeat(x,n),m,Nat.mul(E.sample(x,m),n),Nat.add(Nat.mul(E.sample(x,m),n),n)):
  +e = E.sample(x,m)
  +v = N.repeat(x,n)
  %A.flip(n,e) : E.Box(v,m,_,Nat.add(Nat.mul(e,n),n))
  %P.comm(n,Nat.mul(e,n)) : E.Box(v,m,Nat.mul(n,e),_)
  %A.flip(n,e) : E.Box(v,m,Nat.mul(n,e),Nat.add(n,_))
  %P.mul_succ(n,e) : E.Box(v,m,Nat.mul(n,e),_)
  E.copies(x,m,n,h)

def right(+x: Nat,+y: Nat,h: M.Le(1n,Nat.mul(x,y))) -> M.Le(1n,y):
  match y:
    case 0n: %A.zero(x) : M.Le(1n,_) h
    case 1n+k: M.zero(k)

def Product(+m: Nat,+xs: F.Sites,+ns: F.Powers) -> Type:
  E.Box(F.value(xs,ns),m,F.weight(binary(m,xs),ns),Nat.add(F.weight(binary(m,xs),ns),count(ns)))

# Compare the entire product with a pair of powers of two. There is
# no rounding per internal node, only one unit per original factor.
def product(+m: Nat,+xs: F.Sites,+ns: F.Powers,h: M.Le(1n,F.value(xs,ns))) ->
  Product(m,xs,ns):
  match xs ns:
    case Nil{} Nil{}: E.empty(m)
    case Nil{} +n <> +rest: M.impossible(Product(m,[],n <> rest),h)
    case F.At{+r,+w} <> +tail Nil{}: M.impossible(Product(m,F.At{r,w} <> tail,[]),h)
    case F.At{+r,_} <> +tail +n <> +rest:
      +x = N.repeat(2n+r,n)
      +y = F.value(tail,rest)
      +a = Nat.mul(E.sample(2n+r,m),n)
      +b = F.weight(binary(m,tail),rest)
      +c = count(rest)
      %P.interchange(a,n,b,c) : E.Box(Nat.mul(x,y),m,Nat.add(a,b),_)
      E.join(x,y,m,a,Nat.add(a,n),b,Nat.add(b,c),
        copies(2n+r,m,n,M.zero(1n+r)),product(m,tail,rest,right(x,y,h)))

def multiply(+u: Nat,xs: F.Sites) -> F.Sites:
  match xs:
    case Nil{}: []
    case F.At{r,w} <> tail: F.At{r,Nat.mul(u,w)} <> multiply(u,tail)

def distribute(+u: Nat,+xs: F.Sites,+ns: F.Powers) ->
  {F.weight(multiply(u,xs),ns) == Nat.mul(u,F.weight(xs,ns)) : Nat}:
  match xs ns:
    case Nil{} _: Equal.sym(Nat,Nat.mul(u,0n),0n,A.zero(u))
    case F.At{_,_} <> _ Nil{}: Equal.sym(Nat,Nat.mul(u,0n),0n,A.zero(u))
    case F.At{+r,+w} <> +tail +n <> +rest:
      +a = Nat.mul(w,n)
      +b = F.weight(tail,rest)
      +lhs = F.weight(multiply(u,F.At{r,w} <> tail),n <> rest)
      %Equal.sym(Nat,Nat.mul(u,Nat.add(a,b)),Nat.add(Nat.mul(u,a),Nat.mul(u,b)),P.add_right(u,a,b)) :
        {lhs == _ : Nat}
      %distribute(u,tail,rest) : {lhs == Nat.add(Nat.mul(u,a),_) : Nat}
      %A.assoc(u,w,n) : {lhs == Nat.add(_,F.weight(multiply(u,tail),rest)) : Nat}
      {==}

def unit(p: Nat) -> Nat: B.value(L.log_two(p))
def primes(p: Nat,m: Nat,xs: F.Sites) -> F.Sites: multiply(unit(p),binary(m,xs))
def log(p: Nat,m: Nat,x: Nat) -> Nat: Nat.mul(unit(p),E.sample(x,m))
def scale(p: Nat,m: Nat) -> Nat: Nat.mul(R.pow(p),m)
def sum(p: Nat,m: Nat,xs: F.Sites,ns: F.Powers) -> Nat: F.weight(primes(p,m,xs),ns)
def width(p: Nat,ns: F.Powers) -> Nat: Nat.mul(R.pow(p),count(ns))

def Gap(+sum0: Nat,x: Nat,c: Nat) -> Type: E.Within(sum0,x,Nat.add(sum0,c))

def amplify(+u: Nat,+s: Nat,+b: Nat,+x: Nat,+c: Nat,small: M.Le(u,s),h: Gap(b,x,c)) ->
  Gap(Nat.mul(u,b),Nat.mul(u,x),Nat.mul(s,c)):
  (lo,hi) = h
  (A.left(u,b,x,lo),
   M.trans(Nat.mul(u,x),Nat.mul(u,Nat.add(b,c)),Nat.add(Nat.mul(u,b),Nat.mul(s,c)),
     A.left(u,x,Nat.add(b,c),hi),
     %Equal.sym(Nat,Nat.mul(u,Nat.add(b,c)),Nat.add(Nat.mul(u,b),Nat.mul(u,c)),P.add_right(u,b,c)) :
       M.Le(_,Nat.add(Nat.mul(u,b),Nat.mul(s,c)))
     M.sum(Nat.mul(u,b),Nat.mul(u,b),Nat.mul(u,c),Nat.mul(s,c),M.same(Nat.mul(u,b)),A.right(u,s,c,small))))

def measured(+p: Nat,+m: Nat,+xs: F.Sites,+ns: F.Powers,h: M.Le(1n,F.value(xs,ns))) ->
  Gap(sum(p,m,xs,ns),log(p,m,F.value(xs,ns)),width(p,ns)):
  +x = F.value(xs,ns)
  +b = F.weight(binary(m,xs),ns)
  +c = count(ns)
  %Equal.sym(Nat,sum(p,m,xs,ns),Nat.mul(unit(p),b),distribute(unit(p),binary(m,xs),ns)) :
    Gap(_,log(p,m,x),width(p,ns))
  M.twice(Nat.is_le(1n,x),h,Gap(Nat.mul(unit(p),b),log(p,m,x),width(p,ns)),l => r =>
    amplify(unit(p),R.pow(p),b,E.sample(x,m),c,T.bound(p),
      E.read(x,m,b,Nat.add(b,c),l,product(m,xs,ns,r))))

# In a common denominator d the archived withinQ test cancels d
# once. The remaining comparison still uses its 1/(k+1) tolerance.
def Upper(+k: Nat,d: Nat,x: Nat,y: Nat) -> Type:
  M.Le(Nat.mul(1n+k,x),Nat.add(d,Nat.mul(1n+k,y)))

def Near(+k: Nat,+d: Nat,+x: Nat,+y: Nat) -> Type:
  (Upper(k,d,x,y) & Upper(k,d,y,x))

def spend(+k: Nat,+d: Nat,+x: Nat,+y: Nat,+c: Nat,
          h: M.Le(x,Nat.add(y,c)),j: M.Le(Nat.mul(1n+k,c),d)) -> Upper(k,d,x,y):
  +a = Nat.mul(1n+k,y)
  +b = Nat.mul(1n+k,c)
  +v = Nat.mul(1n+k,Nat.add(y,c))
  M.trans(Nat.mul(1n+k,x),v,Nat.add(d,a),A.left(1n+k,x,Nat.add(y,c),h),
    %Equal.sym(Nat,v,Nat.add(a,b),P.add_right(1n+k,y,c)) : M.Le(_,Nat.add(d,a))
    %P.comm(a,d) : M.Le(Nat.add(a,b),_)
    M.sum(a,a,b,d,M.same(a),j))

def close(+k: Nat,+d: Nat,+s: Nat,+x: Nat,+c: Nat,h: Gap(s,x,c),j: M.Le(Nat.mul(1n+k,c),d)) ->
  Near(k,d,x,s):
  (low,high) = h
  (spend(k,d,x,s,c,high,j),
   M.widen(Nat.mul(1n+k,s),Nat.mul(1n+k,x),d,A.left(1n+k,s,x,low)))

def pay(+k: Nat,+s: Nat,+c: Nat,+m: Nat,h: M.Le(Nat.mul(1n+k,c),m)) ->
  M.Le(Nat.mul(1n+k,Nat.mul(s,c)),Nat.mul(s,m)):
  %A.swap(s,1n+k,c) : M.Le(_,Nat.mul(s,m))
  A.left(s,Nat.mul(1n+k,c),m,h)

def at(+k: Nat,+p: Nat,+m: Nat,+xs: F.Sites,+ns: F.Powers,
       pos: M.Le(1n,F.value(xs,ns)),h: M.Le(Nat.mul(1n+k,count(ns)),m)) ->
  Near(k,scale(p,m),log(p,m,F.value(xs,ns)),sum(p,m,xs,ns)):
  close(k,scale(p,m),sum(p,m,xs,ns),log(p,m,F.value(xs,ns)),width(p,ns),
        measured(p,m,xs,ns,pos),pay(k,R.pow(p),count(ns),m,h))

def denominator(+i: Nat) -> Nat: scale(i,1n+i)
def reading(+i: Nat,x: Nat) -> Nat: log(i,1n+i,x)
def total(+i: Nat,xs: F.Sites,ns: F.Powers) -> Nat: sum(i,1n+i,xs,ns)

def observation(+xs: F.Sites,+ns: F.Powers,k: Nat,+i: Nat) -> Type:
  Near(k,denominator(i),reading(i,F.value(xs,ns)),total(i,xs,ns))

def ProductLog(+xs: F.Sites,+ns: F.Powers,k: Nat) -> Type:
  U.Tail(i => observation(xs,ns,k,i))

def later(+xs: F.Sites,+ns: F.Powers,+k: Nat,+i: Nat,h: M.Le(1n,F.value(xs,ns))) ->
  observation(xs,ns,k,Nat.add(Nat.mul(1n+k,count(ns)),i)):
  +a = Nat.mul(1n+k,count(ns))
  at(k,Nat.add(a,i),1n+Nat.add(a,i),xs,ns,h,M.more(a,Nat.add(a,i),M.append(a,i)))

def eventually(+xs: F.Sites,+ns: F.Powers,+k: Nat,h: M.Le(1n,F.value(xs,ns))) ->
  ProductLog(xs,ns,k):
  (Nat.mul(1n+k,count(ns)),i => later(xs,ns,k,i,h))
