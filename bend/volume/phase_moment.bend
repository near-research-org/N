import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/positive.bend as N
import ../math/products.bend as A
import ../math/units.bend as U
import ./phase_distance.bend as D
import ./phase_energy.bend as E
import ./phase_layout.bend as K
import ./phase_polar.bend as R
import ./rail_balance.bend as H
import ./sign_orbit.bend as Z
import ./signed_sum.bend as S

# Sum the two rails separately. A common offset in their totals
# disappears when the signed sum is squared.
def pos(+p: B.Bits,+v: E.Block,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n++k: Nat.add(D.pos(E.sample(p,v,0n,k)),pos(p,v,k))
def neg(+p: B.Bits,+v: E.Block,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n++k: Nat.add(D.neg(E.sample(p,v,0n,k)),neg(p,v,k))
def mass(+p: B.Bits,+v: E.Block) -> Nat:
  +n = N.value(p)
  +m = S.distance(pos(p,v,n),neg(p,v,n))
  Nat.mul(m,m)

def pair(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {R.twice(Nat.add(Nat.add(a,b),Nat.add(c,d))) ==
   Nat.add(R.twice(Nat.add(a,c)),R.twice(Nat.add(b,d))) : Nat}:
  +x = Nat.add(a,c)
  +y = Nat.add(b,d)
  %P.interchange(x,y,x,y) : {R.twice(Nat.add(Nat.add(a,b),Nat.add(c,d))) == _ : Nat}
  Equal.cong(Nat,Nat,z => R.twice(z),Nat.add(Nat.add(a,b),Nat.add(c,d)),Nat.add(x,y),
    P.interchange(a,b,c,d))

def left(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+f: Nat) ->
  {R.cross(Nat.add(a,c),Nat.add(b,d),e,f) == Nat.add(R.cross(a,b,e,f),R.cross(c,d,e,f)) : Nat}:
  +r = Nat.add(R.cross(a,b,e,f),R.cross(c,d,e,f))
  %Equal.sym(Nat,Nat.mul(Nat.add(a,c),e),Nat.add(Nat.mul(a,e),Nat.mul(c,e)),M.distribute(a,c,e)) :
    {R.twice(Nat.add(_,Nat.mul(Nat.add(b,d),f))) == r : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(b,d),f),Nat.add(Nat.mul(b,f),Nat.mul(d,f)),M.distribute(b,d,f)) :
    {R.twice(Nat.add(Nat.add(Nat.mul(a,e),Nat.mul(c,e)),_)) == r : Nat}
  pair(Nat.mul(a,e),Nat.mul(c,e),Nat.mul(b,f),Nat.mul(d,f))
def right(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+f: Nat) ->
  {R.cross(a,b,Nat.add(c,e),Nat.add(d,f)) == Nat.add(R.cross(a,b,c,d),R.cross(a,b,e,f)) : Nat}:
  +r = Nat.add(R.cross(a,b,c,d),R.cross(a,b,e,f))
  %Equal.sym(Nat,Nat.mul(a,Nat.add(c,e)),Nat.add(Nat.mul(a,c),Nat.mul(a,e)),P.add_right(a,c,e)) :
    {R.twice(Nat.add(_,Nat.mul(b,Nat.add(d,f)))) == r : Nat}
  %Equal.sym(Nat,Nat.mul(b,Nat.add(d,f)),Nat.add(Nat.mul(b,d),Nat.mul(b,f)),P.add_right(b,d,f)) :
    {R.twice(Nat.add(Nat.add(Nat.mul(a,c),Nat.mul(a,e)),_)) == r : Nat}
  pair(Nat.mul(a,c),Nat.mul(a,e),Nat.mul(b,d),Nat.mul(b,f))

def merge(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+f: Nat,+g: Nat,+h: Nat,+i: Nat,+j: Nat,+k: Nat,
          x: {Nat.add(a,b) == Nat.add(c,d) : Nat},y: {Nat.add(e,f) == Nat.add(g,h) : Nat},
          l: {i == Nat.add(b,f) : Nat},r: {Nat.add(c,g) == j : Nat},s: {k == Nat.add(d,h) : Nat}) ->
  {Nat.add(Nat.add(a,e),i) == Nat.add(j,k) : Nat}:
  %Equal.sym(Nat,i,Nat.add(b,f),l) : {Nat.add(Nat.add(a,e),_) == Nat.add(j,k) : Nat}
  %r : {Nat.add(Nat.add(a,e),Nat.add(b,f)) == Nat.add(_,k) : Nat}
  %Equal.sym(Nat,k,Nat.add(d,h),s) : {Nat.add(Nat.add(a,e),Nat.add(b,f)) == Nat.add(Nat.add(c,g),_) : Nat}
  H.add(a,d,c,b,e,h,g,f,x,y)

def inner(+p: B.Bits,+v: E.Block,+x: Z.Atom,+n: Nat) ->
  {Nat.add(E.line(p,v,x,0n,n),R.cross(D.pos(x),D.neg(x),pos(p,v,n),neg(p,v,n))) ==
   Nat.add(Nat.add(Nat.mul(n,D.square(x)),K.norm(p,v,n)),R.cross(D.pos(x),D.neg(x),neg(p,v,n),pos(p,v,n))) : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      +y = E.sample(p,v,0n,k)
      +a = D.pos(x)
      +b = D.neg(x)
      +c = D.pos(y)
      +d = D.neg(y)
      +u = pos(p,v,k)
      +w = neg(p,v,k)
      +t = Nat.mul(k,D.square(x))
      +z = K.norm(p,v,k)
      merge(D.distance(x,y),R.cross(a,b,c,d),Nat.add(D.square(x),D.square(y)),R.cross(a,b,d,c),
            E.line(p,v,x,0n,k),R.cross(a,b,u,w),Nat.add(t,z),R.cross(a,b,w,u),
            R.cross(a,b,pos(p,v,1n+k),neg(p,v,1n+k)),Nat.add(Nat.mul(1n+k,D.square(x)),K.norm(p,v,1n+k)),
            R.cross(a,b,neg(p,v,1n+k),pos(p,v,1n+k)),
            R.expand(x,y),inner(p,v,x,k),right(a,b,c,d,u,w),P.interchange(D.square(x),D.square(y),t,z),
            right(a,b,d,c,w,u))

def fold(+m: Nat,+x: Nat,+y: Nat,+z: Nat,+k: Nat) ->
  {Nat.add(Nat.add(Nat.mul(m,x),z),Nat.add(Nat.mul(m,y),Nat.mul(k,z))) ==
   Nat.add(Nat.mul(m,Nat.add(x,y)),Nat.mul(1n+k,z)) : Nat}:
  +l = Nat.add(Nat.add(Nat.mul(m,x),z),Nat.add(Nat.mul(m,y),Nat.mul(k,z)))
  %Equal.sym(Nat,Nat.mul(m,Nat.add(x,y)),Nat.add(Nat.mul(m,x),Nat.mul(m,y)),P.add_right(m,x,y)) :
    {l == Nat.add(_,Nat.mul(1n+k,z)) : Nat}
  P.interchange(Nat.mul(m,x),z,Nat.mul(m,y),Nat.mul(k,z))

def outer(+p: B.Bits,+v: E.Block,+n: Nat) ->
  {Nat.add(E.table(p,v,0n,n),R.cross(pos(p,v,n),neg(p,v,n),pos(p,v,N.value(p)),neg(p,v,N.value(p)))) ==
   Nat.add(Nat.add(Nat.mul(N.value(p),K.norm(p,v,n)),Nat.mul(n,K.norm(p,v,N.value(p)))),
           R.cross(pos(p,v,n),neg(p,v,n),neg(p,v,N.value(p)),pos(p,v,N.value(p)))) : Nat}:
  match n:
    case 0n:
      %Equal.sym(Nat,Nat.mul(N.value(p),0n),0n,A.zero(N.value(p))) : {0n == Nat.add(Nat.add(_,0n),0n) : Nat}
      {==}
    case 1n++k:
      +x = E.sample(p,v,0n,k)
      +a = D.pos(x)
      +b = D.neg(x)
      +u = pos(p,v,k)
      +w = neg(p,v,k)
      +m = N.value(p)
      +c = pos(p,v,m)
      +d = neg(p,v,m)
      +t = K.norm(p,v,k)
      +z = K.norm(p,v,m)
      merge(E.line(p,v,x,0n,m),R.cross(a,b,c,d),Nat.add(Nat.mul(m,D.square(x)),z),R.cross(a,b,d,c),
            E.table(p,v,0n,k),R.cross(u,w,c,d),Nat.add(Nat.mul(m,t),Nat.mul(k,z)),R.cross(u,w,d,c),
            R.cross(pos(p,v,1n+k),neg(p,v,1n+k),c,d),
            Nat.add(Nat.mul(m,K.norm(p,v,1n+k)),Nat.mul(1n+k,z)),R.cross(pos(p,v,1n+k),neg(p,v,1n+k),d,c),
            inner(p,v,x,m),outer(p,v,k),left(a,b,u,w,c,d),fold(m,D.square(x),t,z,k),left(a,b,u,w,d,c))

# The two cross terms differ by twice the square of the signed
# coefficient sum. Cancel their common part without truncation.
def finish(+e: Nat,+s: Nat,+b: Nat,+t: Nat,+u: Nat,
           h: {Nat.add(e,t) == Nat.add(b,u) : Nat},g: {t == Nat.add(s,u) : Nat}) ->
  {Nat.add(e,s) == b : Nat}:
  U.cancel(u,Nat.add(e,s),b,
    %P.comm(Nat.add(e,s),u) : {_ == Nat.add(u,b) : Nat}
    %P.comm(b,u) : {Nat.add(Nat.add(e,s),u) == _ : Nat}
    %Equal.sym(Nat,Nat.add(Nat.add(e,s),u),Nat.add(e,Nat.add(s,u)),P.assoc(e,s,u)) : {_ == Nat.add(b,u) : Nat}
    %g : {Nat.add(e,_) == Nat.add(b,u) : Nat}
    h)
def exact(+p: B.Bits,+v: E.Block) ->
  {Nat.add(E.energy(p,v),R.twice(mass(p,v))) == R.twice(Nat.mul(N.value(p),K.norm(p,v,N.value(p)))) : Nat}:
  +m = N.value(p)
  +a = pos(p,v,m)
  +b = neg(p,v,m)
  finish(E.energy(p,v),R.twice(mass(p,v)),R.twice(Nat.mul(m,K.norm(p,v,m))),R.cross(a,b,a,b),
         R.cross(a,b,b,a),outer(p,v,m),R.diagonal(a,b))
