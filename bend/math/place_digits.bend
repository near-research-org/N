import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../primes/division.bend as D
import ../primes/euclid.bend as E
import ./positive.bend as N
import ./products.bend as A
import ./radix.bend as X
import ./rational.bend as Q

# One pair of independent labels per position. The fields only need
# numberings. No integer lift common to different places is required.
type Entry is Data:
  Pair{left: B.Bits,right: B.Bits}
type Value is Data:
  Both{left: Nat,right: Nat}
def Entries() -> Data: List<&2,Entry>
def Values() -> Data: List<&2,Value>
def combine(a: B.Bits,b: B.Bits,x: B.Bits,y: B.Bits) -> B.Bits:
  X.join(a,x,D.residue(y,b))

def limit(+a: B.Bits,+b: B.Bits,+x: B.Bits,+y: B.Bits) ->
  M.Le(1n+B.value(combine(a,b,x,y)),N.value(Q.combine(a,b))):
  +u = X.digit(x,a)
  +v = X.digit(y,b)
  +s = N.value(a)
  +t = N.value(b)
  +m = Nat.mul(v,s)
  %Equal.sym(Nat,N.value(Q.combine(a,b)),Nat.mul(s,t),N.combine(a,b)) : M.Le(1n+B.value(combine(a,b,x,y)),_)
  %A.flip(t,s) : M.Le(1n+B.value(combine(a,b,x,y)),_)
  %Equal.sym(Nat,B.value(combine(a,b,x,y)),Nat.add(u,m),X.step(a,x,D.residue(y,b))) :
    M.Le(1n+_,Nat.mul(t,s))
  M.trans(1n+Nat.add(u,m),Nat.mul(1n+v,s),Nat.mul(t,s),
    M.sum(1n+u,s,m,m,E.remainder_bound(x,a),M.same(m)),
    A.right(1n+v,t,s,E.remainder_bound(y,b)))

def extract(+x: Nat,+y: Nat,+q: Nat,h: ({x == y : Nat} & {q == 0n : Nat})) ->
  {x == y : Nat}:
  (eq,_) = h
  eq

def unchanged(+p: B.Bits,+z: B.Bits,h: M.Le(1n+B.value(z),N.value(p))) ->
  {X.digit(z,p) == B.value(z) : Nat}:
  +r = X.digit(z,p)
  +u = B.value(X.quotient(z,p))
  extract(r,B.value(z),u,X.split(B.value(p),u,0n,r,B.value(z),E.remainder_bound(z,p),h,
    %Equal.sym(Nat,Nat.add(B.value(z),0n),B.value(z),P.zero(B.value(z))) :
      {Nat.add(r,Nat.mul(u,N.value(p))) == _ : Nat}
    E.exact(z,p)))

def split(+a: B.Bits,+x: Nat) -> Value:
  +z = B.encode(x)
  Both{X.digit(z,a),B.value(X.quotient(z,a))}
def pair(+r: Nat,+u: Nat,+x: Nat,+y: Nat,h: ({r == x : Nat} & {u == y : Nat})) ->
  {Both{r,u} == Both{x,y} : Value}:
  (l,k) = h
  %l : {Both{r,u} == Both{_,y} : Value}
  %k : {Both{r,u} == Both{r,_} : Value}
  {==}

def single(+a: B.Bits,+b: B.Bits,+x: B.Bits,+y: B.Bits) ->
  {split(a,X.digit(combine(a,b,x,y),Q.combine(a,b))) == Both{X.digit(x,a),X.digit(y,b)} : Value}:
  +c = B.value(combine(a,b,x,y))
  +z = B.encode(c)
  +r = X.digit(z,a)
  +u = B.value(X.quotient(z,a))
  +s = X.digit(x,a)
  +t = X.digit(y,b)
  +l = Nat.add(r,Nat.mul(u,N.value(a)))
  %Equal.sym(Nat,X.digit(combine(a,b,x,y),Q.combine(a,b)),c,
    unchanged(Q.combine(a,b),combine(a,b,x,y),limit(a,b,x,y))) :
    {split(a,_) == Both{s,t} : Value}
  pair(r,u,s,t,X.split(B.value(a),u,t,r,s,E.remainder_bound(z,a),E.remainder_bound(x,a),
    %X.step(a,x,D.residue(y,b)) : {l == _ : Nat}
    %P.encode(c) : {l == _ : Nat}
    E.exact(z,a)))

def digits(+a: B.Bits,+b: B.Bits,xs: Entries) -> X.Digits:
  match xs:
    case Nil{}: []
    case Pair{x,y} <> tail: combine(a,b,x,y) <> digits(a,b,tail)
def values(+a: B.Bits,+b: B.Bits,xs: Entries) -> Values:
  match xs:
    case Nil{}: []
    case Pair{x,y} <> tail: Both{X.digit(x,a),X.digit(y,b)} <> values(a,b,tail)
def unpack(+a: B.Bits,xs: List<&2,Nat>) -> Values:
  match xs:
    case Nil{}: []
    case x <> tail: split(a,x) <> unpack(a,tail)

def pairs(+a: B.Bits,+b: B.Bits,+xs: Entries) ->
  {unpack(a,X.reduced(Q.combine(a,b),digits(a,b,xs))) == values(a,b,xs) : Values}:
  match xs:
    case Nil{}: {==}
    case Pair{+x,+y} <> +tail:
      +q = Q.combine(a,b)
      +l = unpack(a,X.reduced(q,digits(a,b,Pair{x,y} <> tail)))
      %single(a,b,x,y) : {l == _ <> values(a,b,tail) : Values}
      %pairs(a,b,tail) : {l == split(a,X.digit(combine(a,b,x,y),q)) <> _ : Values}
      {==}

def width(xs: Entries) -> Nat: List.length(&2,Entry,xs)
def count(+a: B.Bits,+b: B.Bits,+xs: Entries) ->
  {X.width(digits(a,b,xs)) == width(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Pair{_,_} <> +tail:
      Equal.cong(Nat,Nat,k => 1n+k,X.width(digits(a,b,tail)),width(tail),count(a,b,tail))

def pack(+a: B.Bits,+b: B.Bits,xs: Entries) -> B.Bits:
  X.pack(Q.combine(a,b),digits(a,b,xs))
def read(+a: B.Bits,b: B.Bits,f: Nat,c: Nat) -> Values:
  unpack(a,X.unpack(Q.combine(a,b),f,B.encode(c)))

def recover(+a: B.Bits,+b: B.Bits,+f: Nat,+xs: Entries,h: {width(xs) == f : Nat}) ->
  {read(a,b,f,X.digit(pack(a,b,xs),N.power(Q.combine(a,b),f))) == values(a,b,xs) : Values}:
  +q = Q.combine(a,b)
  +ys = digits(a,b,xs)
  +n = X.width(ys)
  +w = X.pack(q,ys)
  +p = N.power(q,n)
  +c = X.digit(w,p)
  +z = B.encode(c)
  %h : {read(a,b,_,X.digit(w,N.power(q,_))) == values(a,b,xs) : Values}
  %count(a,b,xs) : {read(a,b,_,X.digit(w,N.power(q,_))) == values(a,b,xs) : Values}
  %pairs(a,b,xs) : {read(a,b,n,c) == _ : Values}
  %X.recover(q,ys,z,
    %Equal.sym(Nat,B.value(z),c,P.encode(c)) : {_ == B.value(w) : Nat}
    unchanged(p,w,
      %Equal.sym(Nat,N.value(p),N.repeat(N.value(q),n),N.power_ok(q,n)) : M.Le(1n+B.value(w),_)
      X.limit(q,ys))) : {read(a,b,n,c) == unpack(a,_) : Values}
  {==}

# One entry list per matrix cell, all using the same number of places.
def Matrix() -> Data: List<&2,Entries>
def Rows() -> Data: List<&2,Values>
def encode(+a: B.Bits,+b: B.Bits,m: Matrix) -> X.Digits:
  match m:
    case Nil{}: []
    case xs <> tail: pack(a,b,xs) <> encode(a,b,tail)
def original(+a: B.Bits,+b: B.Bits,m: Matrix) -> Rows:
  match m:
    case Nil{}: []
    case xs <> tail: values(a,b,xs) <> original(a,b,tail)
def decode(+a: B.Bits,+b: B.Bits,+f: Nat,cs: List<&2,Nat>) -> Rows:
  match cs:
    case Nil{}: []
    case c <> tail: read(a,b,f,c) <> decode(a,b,f,tail)

def Shape(+f: Nat,m: Matrix) -> Type:
  match m:
    case Nil{}: {0n == 0n : Nat}
    case +xs <> tail: ({width(xs) == f : Nat} & Shape(f,tail))

def recover_all(+a: B.Bits,+b: B.Bits,+f: Nat,+m: Matrix,h: Shape(f,m)) ->
  {decode(a,b,f,X.reduced(N.power(Q.combine(a,b),f),encode(a,b,m))) == original(a,b,m) : Rows}:
  match m:
    case Nil{}: {==}
    case +xs <> +tail:
      (one,rest) = h
      +p = N.power(Q.combine(a,b),f)
      +l = decode(a,b,f,X.reduced(p,encode(a,b,xs <> tail)))
      %recover(a,b,f,xs,one) : {l == _ <> original(a,b,tail) : Rows}
      %recover_all(a,b,f,tail,rest) : {l == read(a,b,f,X.digit(pack(a,b,xs),p)) <> _ : Rows}
      {==}
