import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./positive.bend as N
import ./local.bend as L
import ./units.bend as U
import ./multiplicity.bend as V
import ./products.bend as A

def cancel(+i: Nat,+j: Nat,+r: Nat,h: {Nat.mul(i,2n+r) == Nat.mul(j,2n+r) : Nat}) ->
  {i == j : Nat}:
  match i j:
    case 0n 0n: {==}
    case 0n 1n+b:
      M.impossible({0n == 1n+b : Nat},
        %Equal.sym(Nat,0n,Nat.mul(1n+b,2n+r),h) : M.Le(2n,_) M.zero(Nat.add(r,Nat.mul(b,2n+r))))
    case 1n+a 0n:
      M.impossible({1n+a == 0n : Nat},%h : M.Le(2n,_) M.zero(Nat.add(r,Nat.mul(a,2n+r))))
    case 1n+a 1n+b:
      %cancel(a,b,r,U.cancel(2n+r,Nat.mul(a,2n+r),Nat.mul(b,2n+r),h)) :
        {1n+a == 1n+_ : Nat}
      {==}

def less(+r: Nat,h: M.Le(1n+r,r)) -> {False{} == True{} : Bool}:
  match r:
    case 0n: h
    case 1n+k: less(k,h)

# A remainder in [1,p-1] cannot appear at an exact multiple.
def apart(-T: Type,+i: Nat,+q: Nat,+a: Nat,+r: Nat,lt: M.Le(a,r),
          h: {Nat.add(1n+a,Nat.mul(q,2n+r)) == Nat.mul(i,2n+r) : Nat}) -> T:
  match i q:
    case 0n +b:
      M.impossible(T,%h : M.Le(1n,_) M.zero(Nat.add(a,Nat.mul(b,2n+r))))
    case 1n+b 0n:
      +m = Nat.mul(b,2n+r)
      M.impossible(T,less(r,M.trans(1n+r,1n+Nat.add(r,m),r,M.append(r,m),%h : M.Le(_,1n+r)
        %Equal.sym(Nat,Nat.add(1n+a,0n),1n+a,P.zero(1n+a)) : M.Le(_,1n+r)
        lt)))
    case 1n+b 1n+c:
      +x = Nat.mul(c,2n+r)
      +y = Nat.mul(b,2n+r)
      apart(T,b,c,a,r,lt,U.cancel(2n+r,Nat.add(1n+a,x),y,
        %P.swap(1n+a,2n+r,x) : {_ == Nat.add(2n+r,y) : Nat}
        h))

def factor(+u: Nat,+p: Nat,+k: Nat) ->
  {Nat.mul(Nat.mul(u,N.repeat(p,k)),p) == Nat.mul(u,N.repeat(p,1n+k)) : Nat}:
  %A.rotate(u,p,N.repeat(p,k)) : {_ == Nat.mul(u,N.repeat(p,1n+k)) : Nat}
  A.assoc(u,p,N.repeat(p,k))

def unique(+j: Nat,+k: Nat,+r: Nat,+u: Nat,
           f: V.Factors(Nat.mul(u,N.repeat(2n+r,k)),r,j), inv: U.Invertible(u,2n+r)) ->
  {j == k : Nat}:
  match j k:
    case 0n 0n: {==}
    case 0n 1n+b:
      (+q,w) = f
      (+a,both) = w
      (lt,h) = both
      +v = Nat.mul(u,N.repeat(2n+r,b))
      apart({0n == 1n+b : Nat},v,q,a,r,lt,
        %Equal.sym(Nat,Nat.mul(v,2n+r),Nat.mul(u,N.repeat(2n+r,1n+b)),factor(u,2n+r,b)) :
          {Nat.add(1n+a,Nat.mul(q,2n+r)) == _ : Nat}
        h)
    case 1n+a 0n:
      (+y,both) = f
      (h,_) = both
      U.exclude({1n+a == 0n : Nat},u,y,r,inv,Equal.sym(Nat,Nat.mul(y,2n+r),u,
        %N.one(u) : {Nat.mul(y,2n+r) == _ : Nat}
        h))
    case 1n+a 1n+b:
      (+y,both) = f
      (h,rest) = both
      +v = Nat.mul(u,N.repeat(2n+r,b))
      %unique(a,b,r,u,
        %cancel(y,v,r,
          %Equal.sym(Nat,Nat.mul(v,2n+r),Nat.mul(u,N.repeat(2n+r,1n+b)),factor(u,2n+r,b)) :
            {Nat.mul(y,2n+r) == _ : Nat}
          h) : V.Factors(_,r,a)
        rest,inv) : {1n+a == 1n+_ : Nat}
      {==}

def exact(+x: B.Bits,+r: Nat,+k: Nat,+u: Nat,pos: M.Le(1n,B.value(x)),
          eq: {B.value(x) == Nat.mul(u,N.repeat(2n+r,k)) : Nat},inv: U.Invertible(u,2n+r)) ->
  {L.order(x,r) == k : Nat}:
  unique(L.order(x,r),k,r,u,%eq : V.Factors(_,r,L.order(x,r)) V.exact(x,r,pos),inv)
