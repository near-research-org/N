import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/order.bend as O
import ../adder/proof.bend as P
import ../primes/division.bend as D
import ../primes/euclid.bend as E
import ./cofactor.bend as C
import ./positive.bend as N
import ./products.bend as A
import ./rational.bend as Q
import ./units.bend as U

# The radix is 1 + value(p). Store the least significant digit first.
# Representatives need not be reduced, or have a unique bit spelling.
def Digits() -> Data: List<&2,B.Bits>
def width(xs: Digits) -> Nat: List.length(&2,B.Bits,xs)
def join(+p: B.Bits,x: B.Bits,t: B.Bits) -> B.Bits:
  B.add(D.residue(x,p),B.mul(t,Q.den(p)))
def pack(+p: B.Bits,xs: Digits) -> B.Bits:
  match xs:
    case Nil{}: B.End{}
    case x <> tail: join(p,x,pack(p,tail))
def digit(x: B.Bits,p: B.Bits) -> Nat: B.value(D.residue(x,p))
def code(p: B.Bits,xs: Digits) -> Nat: B.value(pack(p,xs))
def quotient(x: B.Bits,p: B.Bits) -> B.Bits: D.quotient(D.divide(x,p))

def step(+p: B.Bits,+x: B.Bits,+t: B.Bits) ->
  {B.value(join(p,x,t)) == Nat.add(digit(x,p),Nat.mul(B.value(t),N.value(p))) : Nat}:
  +l = B.value(join(p,x,t))
  %N.exact(p) : {l == Nat.add(digit(x,p),Nat.mul(B.value(t),_)) : Nat}
  %P.mul(t,Q.den(p)) : {l == Nat.add(digit(x,p),_) : Nat}
  P.add(D.residue(x,p),B.mul(t,Q.den(p)))

def limit(+p: B.Bits,+xs: Digits) -> M.Le(1n+code(p,xs),N.repeat(N.value(p),width(xs))):
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +b = N.value(p)
      +t = pack(p,tail)
      +a = B.value(t)
      +u = N.repeat(b,width(tail))
      +w = Nat.mul(a,b)
      %Equal.sym(Nat,B.value(join(p,x,t)),Nat.add(digit(x,p),w),step(p,x,t)) :
        M.Le(1n+_,Nat.mul(b,u))
      %A.flip(u,b) : M.Le(1n+Nat.add(digit(x,p),w),_)
      M.trans(1n+Nat.add(digit(x,p),w),Nat.mul(1n+a,b),Nat.mul(u,b),
        M.sum(1n+digit(x,p),b,w,w,E.remainder_bound(x,p),M.same(w)),
        A.right(1n+a,u,b,limit(p,tail)))

def lift(+x: Nat,+y: Nat,+u: Nat,+v: Nat,h: ({x == y : Nat} & {u == v : Nat})) ->
  ({x == y : Nat} & {1n+u == 1n+v : Nat}):
  (d,q) = h
  (d,Equal.cong(Nat,Nat,z => 1n+z,u,v,q))

def split(+k: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,i: M.Le(x,k),j: M.Le(y,k),
          h: {Nat.add(x,Nat.mul(a,1n+k)) == Nat.add(y,Nat.mul(b,1n+k)) : Nat}) ->
  ({x == y : Nat} & {a == b : Nat}):
  match a b:
    case 0n 0n:
      (%P.zero(x) : {_ == y : Nat}
       %P.zero(y) : {Nat.add(x,0n) == _ : Nat}
       h,{==})
    case 0n 1n+v:
      +t = Nat.mul(v,1n+k)
      M.impossible(({x == y : Nat} & {0n == 1n+v : Nat}),C.less(k,
        M.trans(1n+k,Nat.add(y,Nat.add(1n+k,t)),k,
          M.widen(1n+k,Nat.add(1n+k,t),y,M.append(1n+k,t)),
          %h : M.Le(_,k)
          %Equal.sym(Nat,Nat.add(x,0n),x,P.zero(x)) : M.Le(_,k)
          i)))
    case 1n+u 0n:
      +t = Nat.mul(u,1n+k)
      M.impossible(({x == y : Nat} & {1n+u == 0n : Nat}),C.less(k,
        M.trans(1n+k,Nat.add(x,Nat.add(1n+k,t)),k,
          M.widen(1n+k,Nat.add(1n+k,t),x,M.append(1n+k,t)),
          %Equal.sym(Nat,Nat.add(x,Nat.add(1n+k,t)),Nat.add(y,0n),h) : M.Le(_,k)
          %Equal.sym(Nat,Nat.add(y,0n),y,P.zero(y)) : M.Le(_,k)
          j)))
    case 1n+u 1n+v:
      +r = Nat.mul(u,1n+k)
      +s = Nat.mul(v,1n+k)
      lift(x,y,u,v,split(k,u,v,x,y,i,j,U.cancel(1n+k,Nat.add(x,r),Nat.add(y,s),
        %P.swap(x,1n+k,r) : {_ == Nat.add(1n+k,Nat.add(y,s)) : Nat}
        %P.swap(y,1n+k,s) : {Nat.add(x,Nat.add(1n+k,r)) == _ : Nat}
        h)))

# Width is part of the representation, since high digits may be zero.
def reduced(+p: B.Bits,xs: Digits) -> List<&2,Nat>:
  match xs:
    case Nil{}: []
    case x <> tail: digit(x,p) <> reduced(p,tail)
def values(xs: Digits) -> List<&2,Nat>:
  match xs:
    case Nil{}: []
    case x <> tail: B.value(x) <> values(tail)
def expand(+p: B.Bits,n: Nat,+z: B.Bits) -> Digits:
  match n:
    case 0n: []
    case 1n+i: D.residue(z,p) <> expand(p,i,quotient(z,p))
def unpack(p: B.Bits,n: Nat,z: B.Bits) -> List<&2,Nat>: values(expand(p,n,z))

def restore(+x: Nat,+y: Nat,+a: Nat,+b: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,
            h: ({x == y : Nat} & {a == b : Nat}),
            k: {a == b : Nat} -> {xs == ys : List<&2,Nat>}) ->
  {x <> xs == y <> ys : List<&2,Nat>}:
  (d,q) = h
  %d : {x <> xs == _ <> ys : List<&2,Nat>}
  %k(q) : {x <> xs == x <> _ : List<&2,Nat>}
  {==}

def recover(+p: B.Bits,+xs: Digits,+z: B.Bits,h: {B.value(z) == code(p,xs) : Nat}) ->
  {unpack(p,width(xs),z) == reduced(p,xs) : List<&2,Nat>}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +t = pack(p,tail)
      +v = quotient(z,p)
      +u = Nat.add(digit(z,p),Nat.mul(B.value(v),N.value(p)))
      restore(digit(z,p),digit(x,p),B.value(v),B.value(t),unpack(p,width(tail),v),reduced(p,tail),
        split(B.value(p),B.value(v),B.value(t),digit(z,p),digit(x,p),
          E.remainder_bound(z,p),E.remainder_bound(x,p),
          %step(p,x,t) : {u == _ : Nat}
          %h : {u == _ : Nat}
          E.exact(z,p)),
        eq => recover(p,tail,v,eq))

def same(+p: B.Bits,+xs: Digits,+ys: Digits,len: {width(xs) == width(ys) : Nat},
         h: {code(p,xs) == code(p,ys) : Nat}) ->
  {reduced(p,xs) == reduced(p,ys) : List<&2,Nat>}:
  +z = pack(p,xs)
  %recover(p,xs,z,{==}) : {_ == reduced(p,ys) : List<&2,Nat>}
  %Equal.sym(Nat,width(xs),width(ys),len) : {unpack(p,_,z) == reduced(p,ys) : List<&2,Nat>}
  recover(p,ys,z,h)

# Public callers give the actual base. Reject a code outside the
# requested width before expanding it into binary digits.
def base(b: B.Bits) -> O.Difference: O.diff(b,B.Digit{True{},B.End{}},False{})
def base_ok(+b: B.Bits) -> {O.code(base(b)) == B.value(b) : Nat}:
  %E.sub_zero(B.value(b)) : {O.code(base(b)) == _ : Nat}
  O.diff_ok(b,B.Digit{True{},B.End{}},False{})
def encode(d: O.Difference,xs: Digits) -> Maybe<B.Bits>:
  match d:
    case O.Short{}: None{}
    case O.Paid{p}: Some{pack(p,xs)}
def accept(ok: Bool,p: B.Bits,n: Nat,x: B.Bits) -> Maybe<Digits>:
  match ok:
    case False{}: None{}
    case True{}: Some{expand(p,n,x)}
def decode(d: O.Difference,+n: Nat,+x: B.Bits) -> Maybe<Digits>:
  match d:
    case O.Short{}: None{}
    case O.Paid{+p}: accept(O.le(x,N.power(p,n)),p,n,x)

def fits(+p: B.Bits,+xs: Digits) -> {O.le(pack(p,xs),N.power(p,width(xs))) == True{} : Bool}:
  +x = pack(p,xs)
  +q = N.power(p,width(xs))
  %Equal.sym(Bool,O.le(x,q),Nat.is_le(B.value(x),B.value(q)),O.le_ok(x,q)) : {_ == True{} : Bool}
  %Equal.sym(Nat,N.value(q),N.repeat(N.value(p),width(xs)),N.power_ok(p,width(xs))) : M.Le(1n+B.value(x),_)
  limit(p,xs)

def round(+p: B.Bits,+xs: Digits) ->
  {decode(O.Paid{p},width(xs),pack(p,xs)) == Some{expand(p,width(xs),pack(p,xs))} : Maybe<Digits>}:
  +n = width(xs)
  +x = pack(p,xs)
  %Equal.sym(Bool,O.le(x,N.power(p,n)),True{},fits(p,xs)) :
    {accept(_,p,n,x) == Some{expand(p,n,x)} : Maybe<Digits>}
  {==}
