import Base
import ./sign_orbit.bend as C
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/order.bend as O
import ../adder/proof.bend as P

def mag(x: C.Atom) -> Nat: B.value(C.magnitude(x))

def plus(x: C.Atom,y: C.Atom) -> C.Atom:
  match x y:
    case C.Diff{p,n} C.Diff{q,m}: C.Diff{B.add(p,q),B.add(n,m)}

def scale(+w: B.Bits,x: C.Atom) -> C.Atom:
  match x:
    case C.Diff{p,n}: C.Diff{B.mul(w,p),B.mul(w,n)}

# Removing one unit from both rails preserves both gap inequalities.
def Gaps(+p: Nat,+n: Nat,+d: Nat) -> Type:
  (M.Le(p,Nat.add(n,d)) & M.Le(n,Nat.add(p,d)))

def distance(+p: Nat,+n: Nat) -> Nat: Nat.add(Nat.sub(p,n),Nat.sub(n,p))

def tight(+p: Nat,+n: Nat) -> Gaps(p,n,distance(p,n)):
  match p n:
    case 0n 0n: ({==},{==})
    case 0n 1n+b: ({==},M.same(b))
    case 1n+a 0n:
      %Equal.sym(Nat,Nat.add(a,0n),a,P.zero(a)) : Gaps(1n+a,0n,1n+_)
      (M.same(a),{==})
    case 1n+a 1n+b: tight(a,b)

def least(+p: Nat,+n: Nat,+d: Nat,h: Gaps(p,n,d)) -> M.Le(distance(p,n),d):
  match p n:
    case 0n 0n: M.zero(d)
    case 0n 1n+b:
      (i,j) = h
      j
    case 1n+a 0n:
      (i,j) = h
      %Equal.sym(Nat,Nat.add(a,0n),a,P.zero(a)) : M.Le(1n+_,d)
      i
    case 1n+a 1n+b: least(a,b,d,h)

def exact(+p: B.Bits,+n: B.Bits) ->
  {mag(C.Diff{p,n}) == distance(B.value(p),B.value(n)) : Nat}:
  %O.sub_ok(p,n) : {mag(C.Diff{p,n}) == Nat.add(_,Nat.sub(B.value(n),B.value(p))) : Nat}
  %O.sub_ok(n,p) : {mag(C.Diff{p,n}) == Nat.add(B.value(O.sub(p,n)),_) : Nat}
  P.add(O.sub(p,n),O.sub(n,p))

def bounds(+p: B.Bits,+n: B.Bits) -> Gaps(B.value(p),B.value(n),mag(C.Diff{p,n})):
  %Equal.sym(Nat,mag(C.Diff{p,n}),distance(B.value(p),B.value(n)),exact(p,n)) :
    Gaps(B.value(p),B.value(n),_)
  tight(B.value(p),B.value(n))

def limit(+p: B.Bits,+n: B.Bits,+d: Nat,h: Gaps(B.value(p),B.value(n),d)) ->
  M.Le(mag(C.Diff{p,n}),d):
  %Equal.sym(Nat,mag(C.Diff{p,n}),distance(B.value(p),B.value(n)),exact(p,n)) : M.Le(_,d)
  least(B.value(p),B.value(n),d,h)

def lift(+p: B.Bits,+n: B.Bits,+a: Nat,+b: Nat,+d: Nat,
         i: {B.value(p) == a : Nat},j: {B.value(n) == b : Nat},h: Gaps(a,b,d)) ->
  M.Le(mag(C.Diff{p,n}),d):
  g : Gaps(B.value(p),B.value(n),d) =
    %Equal.sym(Nat,B.value(p),a,i) : Gaps(_,B.value(n),d)
    %Equal.sym(Nat,B.value(n),b,j) : Gaps(a,_,d)
    h
  limit(p,n,d,g)

def combine(+p: Nat,+n: Nat,+d: Nat,+q: Nat,+m: Nat,+e: Nat,
            h: M.Le(p,Nat.add(n,d)),j: M.Le(q,Nat.add(m,e))) ->
  M.Le(Nat.add(p,q),Nat.add(Nat.add(n,m),Nat.add(d,e))):
  %P.interchange(n,d,m,e) : M.Le(Nat.add(p,q),_)
  M.sum(p,Nat.add(n,d),q,Nat.add(m,e),h,j)

def add_bounds(+p: Nat,+n: Nat,+d: Nat,+q: Nat,+m: Nat,+e: Nat,h: Gaps(p,n,d),g: Gaps(q,m,e)) ->
  Gaps(Nat.add(p,q),Nat.add(n,m),Nat.add(d,e)):
  (i,j) = h
  (k,l) = g
  (combine(p,n,d,q,m,e,i,k),combine(n,p,d,m,q,e,j,l))

def triangle(+x: C.Atom,+y: C.Atom) -> M.Le(mag(plus(x,y)),Nat.add(mag(x),mag(y))):
  match x y:
    case C.Diff{+p,+n} C.Diff{+q,+m}:
      +d = mag(C.Diff{p,n})
      +e = mag(C.Diff{q,m})
      lift(B.add(p,q),B.add(n,m),Nat.add(B.value(p),B.value(q)),Nat.add(B.value(n),B.value(m)),
        Nat.add(d,e),P.add(p,q),P.add(n,m),
        add_bounds(B.value(p),B.value(n),d,B.value(q),B.value(m),e,bounds(p,n),bounds(q,m)))

def stretch(+w: Nat,+p: Nat,+n: Nat,+d: Nat,h: M.Le(p,Nat.add(n,d))) ->
  M.Le(Nat.mul(w,p),Nat.add(Nat.mul(w,n),Nat.mul(w,d))):
  %P.add_right(w,n,d) : M.Le(Nat.mul(w,p),_)
  M.product(w,w,p,Nat.add(n,d),M.same(w),h)

def mul_bounds(+w: Nat,+p: Nat,+n: Nat,+d: Nat,h: Gaps(p,n,d)) ->
  Gaps(Nat.mul(w,p),Nat.mul(w,n),Nat.mul(w,d)):
  (i,j) = h
  (stretch(w,p,n,d,i),stretch(w,n,p,d,j))

def scaled(+w: B.Bits,+x: C.Atom) -> M.Le(mag(scale(w,x)),Nat.mul(B.value(w),mag(x))):
  match x:
    case C.Diff{+p,+n}:
      +d = mag(C.Diff{p,n})
      lift(B.mul(w,p),B.mul(w,n),Nat.mul(B.value(w),B.value(p)),Nat.mul(B.value(w),B.value(n)),
        Nat.mul(B.value(w),d),P.mul(w,p),P.mul(w,n),
        mul_bounds(B.value(w),B.value(p),B.value(n),d,bounds(p,n)))

# Remove the common offset and high zero bits after a long sum.
def reduced(+p: Nat,+n: Nat) -> C.Atom: C.num(Nat.sub(p,n),Nat.sub(n,p))
def normal(x: C.Atom) -> C.Atom:
  match x:
    case C.Diff{p,n}: reduced(B.value(p),B.value(n))

def canonical(+a: Nat,+b: Nat) -> {mag(C.num(a,b)) == distance(a,b) : Nat}:
  %P.encode(a) : {mag(C.num(a,b)) == distance(_,b) : Nat}
  %P.encode(b) : {mag(C.num(a,b)) == distance(B.value(B.encode(a)),_) : Nat}
  exact(B.encode(a),B.encode(b))

def reduced_ok(+p: Nat,+n: Nat) -> {mag(reduced(p,n)) == distance(p,n) : Nat}:
  match p n:
    case 0n 0n: {==}
    case 0n 1n+k: canonical(0n,1n+k)
    case 1n+k 0n: canonical(1n+k,0n)
    case 1n+k 1n+j: reduced_ok(k,j)

def normal_ok(+x: C.Atom) -> {mag(normal(x)) == mag(x) : Nat}:
  match x:
    case C.Diff{+p,+n}:
      %Equal.sym(Nat,mag(C.Diff{p,n}),distance(B.value(p),B.value(n)),exact(p,n)) :
        {mag(normal(C.Diff{p,n})) == _ : Nat}
      reduced_ok(B.value(p),B.value(n))
