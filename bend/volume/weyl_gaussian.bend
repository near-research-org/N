import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../math/cyclic.bend as C
import ../math/cyclic_box.bend as Box
import ../math/pairing.bend as V
import ../math/weyl_word.bend as Y
import ./matrix_linear.bend as L
import ./phase_correlation.bend as R
import ./phase_gaussian.bend as A
import ./sign_orbit.bend as Z
import ./signed_sum.bend as S
import ./weyl_field.bend as G
import ./weyl_inner.bend as I
import ./weyl_matrix.bend as F

# Evaluate the product at i. The real and imaginary coefficients
# are the differences across opposite slots on the four-cycle.
def inner(+d: Nat,+v: G.Field,+w: G.Field) -> Z.Point:
  Z.At{I.inner(A.p(),d,v,w,0n,2n),I.inner(A.p(),d,v,w,1n,3n)}
def exact(+ms: Y.Moves,+v: G.Field,+w: G.Field) ->
  {inner(F.rank(Y.collect(ms)),G.apply(ms,v),G.apply(ms,w)) == inner(F.rank(Y.collect(ms)),v,w) : Z.Point}:
  +d = F.rank(Y.collect(ms))
  +x = G.apply(ms,v)
  +y = G.apply(ms,w)
  %I.exact(A.p(),ms,v,w,0n,2n) : {inner(d,x,y) == Z.At{_,I.inner(A.p(),d,v,w,1n,3n)} : Z.Point}
  %I.exact(A.p(),ms,v,w,1n,3n) : {inner(d,x,y) == Z.At{I.inner(A.p(),d,x,y,0n,2n),_} : Z.Point}
  {==}

# Sum |(c0-c2) + i(c1-c3)|^2 directly over positions.
def square(+p: B.Bits,+v: G.Field,+xs: V.Vec) -> Nat: A.norm(G.block(p,v,xs))
def sum(v: G.Field,d: Nat,n: Nat,xs: V.Vec) -> Nat:
  Box.total(~G.Field,~square,A.p(),v,d,n,xs)
def norm(d: Nat,v: G.Field) -> Nat: sum(v,d,4n,[])
def pick(b: Bool,x: Nat) -> Nat:
  match b:
    case True{}: 0n
    case False{}: x
def zero(+b: Bool) -> {0n == pick(b,0n) : Nat}:
  match b:
    case False{}: {==}
    case True{}: {==}
def add(+b: Bool,+x: Nat,+y: Nat) ->
  {Nat.add(pick(b,x),pick(b,y)) == pick(b,Nat.add(x,y)) : Nat}:
  match b:
    case False{}: {==}
    case True{}: {==}
def rail(+b: Bool,+x: Nat) -> {L.rail(b,Z.num(x,0n)) == pick(b,x) : Nat}:
  match b:
    case False{}: P.encode(x)
    case True{}: {==}
def part(+v: G.Field,+b: Bool,d: Nat,n: Nat,xs: V.Vec) -> Nat:
  Box.total(~I.Query,~I.read,A.p(),I.At{v,v,b,0n,2n},d,n,xs)
def diagonal(+v: G.Field,+b: Bool,+d: Nat,+n: Nat,+xs: V.Vec) ->
  {part(v,b,d,n,xs) == pick(b,sum(v,d,n,xs)) : Nat}:
  match d:
    case 0n:
      +x = G.block(A.p(),v,xs)
      %Equal.sym(Z.Atom,R.coefficient(A.p(),x,x,0n,2n),Z.num(A.norm(x),0n),A.exact(x)) :
        {L.rail(b,_) == pick(b,A.norm(x)) : Nat}
      rail(b,A.norm(x))
    case 1n++r:
      match n:
        case 0n: zero(b)
        case 1n++k:
          +ys: V.Vec = C.red(A.p(),k) <> xs
          +z = part(v,b,1n+r,1n+k,xs)
          %add(b,sum(v,r,4n,ys),sum(v,1n+r,k,xs)) : {z == _ : Nat}
          %diagonal(v,b,r,4n,ys) : {z == Nat.add(_,pick(b,sum(v,1n+r,k,xs))) : Nat}
          %diagonal(v,b,1n+r,k,xs) : {z == Nat.add(part(v,b,r,4n,ys),_) : Nat}
          {==}

def invariant(+ms: Y.Moves,+v: G.Field) ->
  {norm(F.rank(Y.collect(ms)),G.apply(ms,v)) == norm(F.rank(Y.collect(ms)),v) : Nat}:
  +op = Y.collect(ms)
  +d = F.rank(op)
  +x = G.apply(ms,v)
  +p = A.p()
  %diagonal(v,False{},d,4n,[]) : {norm(d,x) == _ : Nat}
  %diagonal(x,False{},d,4n,[]) : {_ == part(v,False{},d,4n,[]) : Nat}
  I.sum(p,op,v,v,x,x,False{},0n,2n,G.built(p,op,v,G.order(op),4n,[],[],[],{==}),
                                  G.built(p,op,v,G.order(op),4n,[],[],[],{==}))
