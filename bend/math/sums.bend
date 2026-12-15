import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./isqrt.bend as I

def total(~T: Data,~f: @+arg:T -> Nat,xs: List<&2,T>) -> Nat:
  match xs:
    case Nil{}: 0n
    case x <> tail: Nat.add(f(x),total(~T,~f,tail))

def Both(~T: Data,~a: @+arg:T -> Nat,~b: @+arg:T -> Nat,~c: @+arg:T -> Nat,~d: @+arg:T -> Nat,
         xs: List<&2,T>) -> Type:
  match xs:
    case Nil{}: {0n == 0n : Nat}
    case +x <> tail:
      (M.Le(Nat.add(a(x),b(x)),Nat.add(c(x),d(x))) & Both(~T,~a,~b,~c,~d,tail))

def bound(~T: Data,~a: @+arg:T -> Nat,~b: @+arg:T -> Nat,~c: @+arg:T -> Nat,~d: @+arg:T -> Nat,
          +xs: List<&2,T>,h: Both(~T,~a,~b,~c,~d,xs)) ->
  M.Le(Nat.add(total(~T,~a,xs),total(~T,~b,xs)),Nat.add(total(~T,~c,xs),total(~T,~d,xs))):
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      (one,rest) = h
      +u = total(~T,~a,tail)
      +v = total(~T,~b,tail)
      +w = total(~T,~c,tail)
      +z = total(~T,~d,tail)
      %P.interchange(a(x),b(x),u,v) : M.Le(_,Nat.add(Nat.add(c(x),w),Nat.add(d(x),z)))
      %P.interchange(c(x),d(x),w,z) : M.Le(Nat.add(Nat.add(a(x),b(x)),Nat.add(u,v)),_)
      M.sum(Nat.add(a(x),b(x)),Nat.add(c(x),d(x)),Nat.add(u,v),Nat.add(w,z),
        one,bound(~T,~a,~b,~c,~d,tail,rest))


def split(~T: Data,~a: @+arg:T -> Nat,~b: @+arg:T -> Nat,~ab: @+arg:T -> Nat,
          ~eq: @+x:T -> {ab(x) == Nat.add(a(x),b(x)) : Nat},+xs: List<&2,T>) ->
  {total(~T,~ab,xs) == Nat.add(total(~T,~a,xs),total(~T,~b,xs)) : Nat}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +u = total(~T,~a,tail)
      +v = total(~T,~b,tail)
      +z = Nat.add(Nat.add(a(x),u),Nat.add(b(x),v))
      %Equal.sym(Nat,total(~T,~ab,tail),Nat.add(u,v),
        split(~T,~a,~b,~ab,~eq,tail)) : {Nat.add(ab(x),_) == z : Nat}
      %Equal.sym(Nat,ab(x),Nat.add(a(x),b(x)),eq(x)) : {Nat.add(_,Nat.add(u,v)) == z : Nat}
      P.interchange(a(x),b(x),u,v)

# a-b + u-v <= fee and v-u <= cap imply a-b <= cap+fee.
def transfer(+a: Nat,+b: Nat,+u: Nat,+v: Nat,+cap: Nat,+fee: Nat,
             local: M.Le(Nat.add(a,u),Nat.add(b,Nat.add(v,fee))),
             lower: M.Le(v,Nat.add(u,cap))) ->
  M.Le(a,Nat.add(b,Nat.add(cap,fee))):
  +z = Nat.add(cap,fee)
  +r = Nat.add(v,fee)
  +s = Nat.add(u,cap)
  I.cancel(u,a,Nat.add(b,z),
    %P.comm(a,u) : M.Le(_,Nat.add(u,Nat.add(b,z)))
    %P.swap(b,u,z) : M.Le(Nat.add(a,u),_)
    M.trans(Nat.add(a,u),Nat.add(b,r),Nat.add(b,Nat.add(u,z)),local,
      M.sum(b,b,r,Nat.add(u,z),M.same(b),
        %P.assoc(u,cap,fee) : M.Le(r,_)
        M.sum(v,s,fee,fee,lower,M.same(fee)))))

# (a-b)+x <= y and u-v <= l imply (a+u)-(b+v)+x <= y+l.
def attach(+a: Nat,+b: Nat,+u: Nat,+v: Nat,+x: Nat,+y: Nat,+l: Nat,
           h: M.Le(Nat.add(a,x),Nat.add(b,y)),k: M.Le(u,Nat.add(v,l))) ->
  M.Le(Nat.add(Nat.add(a,u),x),Nat.add(Nat.add(b,v),Nat.add(y,l))):
  +dest = Nat.add(Nat.add(b,v),Nat.add(y,l))
  +src = Nat.add(Nat.add(a,x),u)
  %Equal.sym(Nat,Nat.add(Nat.add(a,u),x),Nat.add(a,Nat.add(u,x)),P.assoc(a,u,x)) : M.Le(_,dest)
  %P.swap(u,a,x) : M.Le(_,dest)
  %P.comm(Nat.add(a,x),u) : M.Le(_,dest)
  %P.interchange(b,y,v,l) : M.Le(src,_)
  M.sum(Nat.add(a,x),Nat.add(b,y),u,Nat.add(v,l),h,k)
