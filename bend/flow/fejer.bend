import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/order.bend as O
import ../adder/proof.bend as P
import ../math/positive.bend as D
import ../math/rational.bend as Q

# A shift records the absolute coordinate differences of two frequencies.
# Read dim coordinates, padding a short list with zeros.
def Shift() -> Data: List<&2,B.Bits>
def first(x: Shift) -> B.Bits:
  match x:
    case Nil{}: B.End{}
    case h <> _: h
def rest(x: Shift) -> Shift:
  match x:
    case Nil{}: []
    case _ <> xs: xs

def count(+side: B.Bits,+dim: Nat,+offset: Shift) -> B.Bits:
  match dim:
    case 0n: B.encode(1n)
    case 1n+k: B.mul(O.sub(side,first(offset)),count(side,k,rest(offset)))

def size(+side: B.Bits,dim: Nat) -> B.Bits:
  match dim:
    case 0n: B.encode(1n)
    case 1n+k: B.mul(side,size(side,k))

def overlap(+s: B.Bits,+d: Nat,+f: Shift) ->
  M.Below(count(s,d,f),size(s,d)):
  match d:
    case 0n: {==}
    case 1n+k:
      M.scale(O.sub(s,first(f)),s,count(s,k,rest(f)),size(s,k),M.keep(s,first(f)),overlap(s,k,rest(f)))

def sub_zero(+x: Nat) -> {Nat.sub(x,0n) == x : Nat}:
  match x:
    case 0n: {==}
    case 1n+k: {==}

def no_shift(+s: B.Bits) -> {B.value(O.sub(s,B.End{})) == B.value(s) : Nat}:
  %sub_zero(B.value(s)) : {B.value(O.sub(s,B.End{})) == _ : Nat}
  O.sub_ok(s,B.End{})

def full(+s: B.Bits,+d: Nat) -> {B.value(count(s,d,[])) == B.value(size(s,d)) : Nat}:
  match d:
    case 0n: {==}
    case 1n+k:
      +x = B.value(count(s,1n+k,[]))
      %Equal.sym(Nat,B.value(size(s,1n+k)),Nat.mul(B.value(s),B.value(size(s,k))),P.mul(s,size(s,k))) :
        {x == _ : Nat}
      %full(s,k) : {x == Nat.mul(B.value(s),_) : Nat}
      %no_shift(s) : {x == Nat.mul(_,B.value(count(s,k,[]))) : Nat}
      P.mul(O.sub(s,B.End{}),count(s,k,[]))

# Shift by one in the outermost coordinate. A permutation of coordinates
# gives the same result for any face.
def neighbour(+s: B.Bits,d: Nat) -> B.Bits:
  count(s,1n+d,[B.encode(1n)])

def cut(+n: Nat) -> {B.value(O.sub(B.encode(1n+n),B.encode(1n))) == n : Nat}:
  %Equal.sym(Nat,B.value(O.sub(B.encode(1n+n),B.encode(1n))),Nat.sub(B.value(B.encode(1n+n)),1n),
    O.sub_ok(B.encode(1n+n),B.encode(1n))) : {_ == n : Nat}
  %Equal.sym(Nat,B.value(B.encode(1n+n)),1n+n,P.encode(1n+n)) : {Nat.sub(_,1n) == n : Nat}
  sub_zero(n)

def face(+n: Nat,+d: Nat) ->
  {B.value(size(B.encode(1n+n),1n+d)) ==
    B.value(B.add(size(B.encode(1n+n),d),neighbour(B.encode(1n+n),d))) : Nat}:
  +s = B.encode(1n+n)
  +v = B.value(size(s,d))
  +x = B.value(size(s,1n+d))
  %Equal.sym(Nat,B.value(B.add(size(s,d),neighbour(s,d))),Nat.add(v,B.value(neighbour(s,d))),
    P.add(size(s,d),neighbour(s,d))) : {x == _ : Nat}
  %Equal.sym(Nat,B.value(neighbour(s,d)),Nat.mul(B.value(O.sub(s,B.encode(1n))),B.value(count(s,d,[]))),
    P.mul(O.sub(s,B.encode(1n)),count(s,d,[]))) : {x == Nat.add(v,_) : Nat}
  %Equal.sym(Nat,B.value(O.sub(s,B.encode(1n))),n,cut(n)) :
    {x == Nat.add(v,Nat.mul(_,B.value(count(s,d,[])))) : Nat}
  %Equal.sym(Nat,B.value(count(s,d,[])),v,full(s,d)) :
    {x == Nat.add(v,Nat.mul(n,_)) : Nat}
  %P.encode(1n+n) : {x == Nat.mul(_,v) : Nat}
  P.mul(s,size(s,d))

# Nonnegative Fourier magnitudes in units of a common denominator.
type Samples is Data:
  Empty{}
  Sample{offset: Shift,weight: B.Bits,more: Samples}

def total(x: Samples) -> B.Bits:
  match x:
    case Empty{}: B.End{}
    case Sample{_,w,xs}: B.add(w,total(xs))

def weighted(+s: B.Bits,+d: Nat,x: Samples) -> B.Bits:
  match x:
    case Empty{}: B.End{}
    case Sample{f,w,xs}: B.add(B.mul(w,count(s,d,f)),weighted(s,d,xs))

def combine(+u: B.Bits,+x: B.Bits,+w: B.Bits,+y: B.Bits,+v: B.Bits,
            h: M.Below(u,B.mul(w,v)),j: M.Below(x,B.mul(y,v))) ->
  M.Below(B.add(u,x),B.mul(B.add(w,y),v)):
  +a = B.value(w)
  +b = B.value(y)
  +c = B.value(v)
  +z = B.value(B.add(u,x))
  %Equal.sym(Nat,B.value(B.mul(B.add(w,y),v)),Nat.mul(B.value(B.add(w,y)),c),P.mul(B.add(w,y),v)) :
    M.Le(z,_)
  %Equal.sym(Nat,B.value(B.add(w,y)),Nat.add(a,b),P.add(w,y)) : M.Le(z,Nat.mul(_,c))
  %Equal.sym(Nat,Nat.mul(Nat.add(a,b),c),Nat.add(Nat.mul(a,c),Nat.mul(b,c)),M.distribute(a,b,c)) :
    M.Le(z,_)
  %P.mul(w,v) : M.Le(z,Nat.add(_,Nat.mul(b,c)))
  %P.mul(y,v) : M.Le(z,Nat.add(B.value(B.mul(w,v)),_))
  %Equal.sym(Nat,z,Nat.add(B.value(u),B.value(x)),P.add(u,x)) :
    M.Le(_,Nat.add(B.value(B.mul(w,v)),B.value(B.mul(y,v))))
  M.sum(B.value(u),B.value(B.mul(w,v)),B.value(x),B.value(B.mul(y,v)),h,j)

def bound(+s: B.Bits,+d: Nat,+x: Samples) ->
  M.Below(weighted(s,d,x),B.mul(total(x),size(s,d))):
  match x:
    case Empty{}: {==}
    case Sample{+f,+w,+xs}:
      combine(B.mul(w,count(s,d,f)),weighted(s,d,xs),w,total(xs),size(s,d),
        M.scale(w,w,count(s,d,f),size(s,d),M.same(B.value(w)),overlap(s,d,f)),bound(s,d,xs))

# Normalized coefficients. Store each positive side by its predecessor.
def coefficient(+s: B.Bits,+d: Nat,f: Shift) -> Q.Q:
  Q.Ratio{count(Q.den(s),d,f),B.End{},D.power(s,d)}

def volume(+s: B.Bits,+d: Nat) ->
  {D.value(D.power(s,d)) == B.value(size(Q.den(s),d)) : Nat}:
  match d:
    case 0n: {==}
    case 1n+k:
      +x = D.value(D.power(s,1n+k))
      %Equal.sym(Nat,B.value(size(Q.den(s),1n+k)),Nat.mul(B.value(Q.den(s)),B.value(size(Q.den(s),k))),
        P.mul(Q.den(s),size(Q.den(s),k))) : {x == _ : Nat}
      %Equal.sym(Nat,B.value(Q.den(s)),D.value(s),D.exact(s)) :
        {x == Nat.mul(_,B.value(size(Q.den(s),k))) : Nat}
      %volume(s,k) : {x == Nat.mul(D.value(s),_) : Nat}
      D.both(s,D.power(s,k))

# The coefficient has zero negative rail, so its upper bound is a
# comparison of its numerator and denominator.
def capped(x: Q.Q) -> Type:
  match x:
    case Q.Ratio{p,n,e}: {B.value(n) == 0n : Nat} & M.Le(B.value(p),D.value(e))

def coefficient_ok(+s: B.Bits,+d: Nat,+f: Shift) -> capped(coefficient(s,d,f)):
  %Equal.sym(Nat,D.value(D.power(s,d)),B.value(size(Q.den(s),d)),volume(s,d)) :
    ({0n == 0n : Nat} & M.Le(B.value(count(Q.den(s),d,f)),_))
  ({==},overlap(Q.den(s),d,f))

# For a congruence modulo L and real radius 1/(2r), choose side
# d*n*(L*r)^2. The mass outside the neighborhood is at most 1/(2n).
# All four inputs and the output use positive predecessor encoding.
def side(d: Nat,l: B.Bits,r: B.Bits,n: B.Bits) -> B.Bits:
  +z = Q.both(l,r)
  Q.both(Q.both(B.encode(d),n),Q.both(z,z))

def square(+x: Nat) -> Nat: Nat.mul(x,x)
def side_ok(+d: Nat,+l: B.Bits,+r: B.Bits,+n: B.Bits) ->
  {D.value(side(d,l,r,n)) ==
   Nat.mul(Nat.mul(1n+d,D.value(n)),square(Nat.mul(D.value(l),D.value(r)))) : Nat}:
  +z = Q.both(l,r)
  +x = D.value(side(d,l,r,n))
  +a = Q.both(B.encode(d),n)
  %D.both(l,r) : {x == Nat.mul(Nat.mul(1n+d,D.value(n)),square(_)) : Nat}
  %D.both(z,z) : {x == Nat.mul(Nat.mul(1n+d,D.value(n)),_) : Nat}
  %P.encode(d) : {x == Nat.mul(Nat.mul(1n+_,D.value(n)),D.value(Q.both(z,z))) : Nat}
  %D.both(B.encode(d),n) : {x == Nat.mul(_,D.value(Q.both(z,z))) : Nat}
  D.both(a,Q.both(z,z))
