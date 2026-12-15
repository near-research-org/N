import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./positive.bend as A
import ./products.bend as T
import ./range.bend as R

def regroup(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.mul(Nat.mul(a,b),Nat.mul(c,d)) == Nat.mul(Nat.mul(a,c),Nat.mul(b,d)) : Nat}:
  %Equal.sym(Nat,Nat.mul(Nat.mul(a,c),Nat.mul(b,d)),Nat.mul(a,Nat.mul(c,Nat.mul(b,d))),
             T.assoc(a,c,Nat.mul(b,d))) : {Nat.mul(Nat.mul(a,b),Nat.mul(c,d)) == _ : Nat}
  %T.swap(b,c,d) : {Nat.mul(Nat.mul(a,b),Nat.mul(c,d)) == Nat.mul(a,_) : Nat}
  T.assoc(a,b,Nat.mul(c,d))

def product(+x: Nat,+y: Nat,+m: Nat) ->
  {A.repeat(Nat.mul(x,y),m) == Nat.mul(A.repeat(x,m),A.repeat(y,m)) : Nat}:
  match m:
    case 0n: {==}
    case 1n+k:
      +a = A.repeat(x,k)
      +b = A.repeat(y,k)
      %regroup(x,y,a,b) : {A.repeat(Nat.mul(x,y),1n+k) == _ : Nat}
      %product(x,y,k) : {A.repeat(Nat.mul(x,y),1n+k) == Nat.mul(Nat.mul(x,y),_) : Nat}
      {==}

def add(+x: Nat,+m: Nat,+n: Nat) ->
  {A.repeat(x,Nat.add(m,n)) == Nat.mul(A.repeat(x,m),A.repeat(x,n)) : Nat}:
  match m:
    case 0n: Equal.sym(Nat,Nat.add(A.repeat(x,n),0n),A.repeat(x,n),P.zero(A.repeat(x,n)))
    case 1n+k:
      +a = A.repeat(x,k)
      +b = A.repeat(x,n)
      %Equal.sym(Nat,Nat.mul(Nat.mul(x,a),b),Nat.mul(x,Nat.mul(a,b)),T.assoc(x,a,b)) :
        {A.repeat(x,Nat.add(1n+k,n)) == _ : Nat}
      %add(x,k,n) : {A.repeat(x,Nat.add(1n+k,n)) == Nat.mul(x,_) : Nat}
      {==}

def iterate(+x: Nat,+m: Nat,+n: Nat) ->
  {A.repeat(A.repeat(x,m),n) == A.repeat(x,Nat.mul(n,m)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+k:
      %Equal.sym(Nat,A.repeat(x,Nat.mul(1n+k,m)),Nat.mul(A.repeat(x,m),A.repeat(x,Nat.mul(k,m))),
                 add(x,m,Nat.mul(k,m))) : {A.repeat(A.repeat(x,m),1n+k) == _ : Nat}
      %iterate(x,m,k) : {A.repeat(A.repeat(x,m),1n+k) == Nat.mul(A.repeat(x,m),_) : Nat}
      {==}

def dyadic(+i: Nat,+j: Nat) ->
  {R.pow(Nat.add(i,j)) == Nat.mul(R.pow(i),R.pow(j)) : Nat}:
  match i:
    case 0n: Equal.sym(Nat,Nat.add(R.pow(j),0n),R.pow(j),P.zero(R.pow(j)))
    case 1n+k:
      %P.shift(R.pow(k),R.pow(j)) : {R.pow(Nat.add(1n+k,j)) == _ : Nat}
      %dyadic(k,j) : {R.pow(Nat.add(1n+k,j)) == Nat.double(_) : Nat}
      {==}

def positive(+i: Nat) -> M.Le(1n,R.pow(i)):
  match i:
    case 0n: {==}
    case 1n+k: R.weaken(1n,R.pow(1n+k),R.twice(1n,R.pow(k),positive(k)))

def increasing(+i: Nat,+j: Nat,h: M.Le(i,j)) -> M.Le(R.pow(i),R.pow(j)):
  match i j:
    case 0n _: positive(j)
    case 1n+k 0n: M.impossible(M.Le(R.pow(1n+k),1n),h)
    case 1n+k 1n+l: R.twice(R.pow(k),R.pow(l),increasing(k,l,h))

def halve(+x: Nat,+y: Nat,h: M.Le(1n+Nat.double(x),Nat.double(y))) -> M.Le(1n+x,y):
  match x y:
    case _ 0n: M.impossible(M.Le(1n+x,0n),h)
    case 0n 1n+k: M.zero(k)
    case 1n+i 1n+j: halve(i,j,h)

def conflict(+x: Nat,h: M.Le(1n,x),j: M.Le(1n+x,1n)) -> {False{} == True{} : Bool}:
  match x:
    case 0n: h
    case 1n+k: j

def reflect(+i: Nat,+j: Nat,h: M.Le(1n+R.pow(i),R.pow(j))) -> M.Le(1n+i,j):
  match i j:
    case _ 0n: M.impossible(M.Le(1n+i,0n),conflict(R.pow(i),positive(i),h))
    case 0n 1n+k: M.zero(k)
    case 1n+k 1n+l: reflect(k,l,halve(R.pow(k),R.pow(l),h))
