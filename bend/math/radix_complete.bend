import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../primes/division.bend as D
import ../primes/euclid.bend as E
import ./isqrt.bend as I
import ./place_digits.bend as G
import ./positive.bend as N
import ./products.bend as A
import ./radix.bend as X

def width(+p: B.Bits,+d: Nat,+z: B.Bits) ->
  {X.width(X.expand(p,d,z)) == d : Nat}:
  match d:
    case 0n: {==}
    case 1n+j:
      Equal.cong(Nat,Nat,x => 1n+x,X.width(X.expand(p,j,X.quotient(z,p))),j,width(p,j,X.quotient(z,p)))

# Strict inequality of equally scaled numbers reflects strict order.
def strict(+a: Nat,+b: Nat,+k: Nat,h: M.Le(1n+Nat.mul(a,k),Nat.mul(b,k))) ->
  M.Le(1n+a,b):
  match a b:
    case +x 0n: M.impossible(M.Le(1n+x,0n),h)
    case 0n 1n+y: M.zero(y)
    case 1n+x 1n+y:
      strict(x,y,k,I.cancel(k,1n+Nat.mul(x,k),Nat.mul(y,k),
        %P.swap(1n,k,Nat.mul(x,k)) : M.Le(_,Nat.add(k,Nat.mul(y,k)))
        h))

def bound(+p: B.Bits,+b: Nat,+z: B.Bits,h: M.Le(1n+B.value(z),Nat.mul(N.value(p),b))) ->
  M.Le(1n+B.value(X.quotient(z,p)),b):
  +k = N.value(p)
  +q = B.value(X.quotient(z,p))
  +u = Nat.mul(q,k)
  +r = X.digit(z,p)
  strict(q,b,k,M.trans(1n+u,1n+Nat.add(r,u),Nat.mul(b,k),
    M.widen(u,u,r,M.same(u)),
    %A.flip(k,b) : M.Le(1n+Nat.add(r,u),_)
    %Equal.sym(Nat,Nat.add(r,u),B.value(z),E.exact(z,p)) : M.Le(1n+_,Nat.mul(k,b))
    h))

def base(+x: Nat,h: M.Le(x,0n)) -> {0n == x : Nat}:
  match x:
    case 0n: {==}
    case 1n+y: M.impossible({0n == 1n+y : Nat},h)

# At each step the quotient still fits in the remaining width.
def complete(+p: B.Bits,+d: Nat,+z: B.Bits,h: M.Le(1n+B.value(z),N.repeat(N.value(p),d))) ->
  {X.code(p,X.expand(p,d,z)) == B.value(z) : Nat}:
  match d:
    case 0n: base(B.value(z),h)
    case 1n+j:
      +k = N.value(p)
      +r = D.residue(z,p)
      +q = X.quotient(z,p)
      +t = X.pack(p,X.expand(p,j,q))
      +l = B.value(X.join(p,r,t))
      %E.exact(z,p) : {l == _ : Nat}
      %complete(p,j,q,bound(p,N.repeat(k,j),z,h)) : {l == Nat.add(B.value(r),Nat.mul(_,k)) : Nat}
      %G.unchanged(p,r,E.remainder_bound(z,p)) : {l == Nat.add(_,Nat.mul(B.value(t),k)) : Nat}
      X.step(p,r,t)
