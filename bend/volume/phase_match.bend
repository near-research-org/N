import Base
import ../adder/binary.bend as B
import ../adder/peak.bend as Peak
import ../adder/proof.bend as P
import ../math/cyclic.bend as C
import ../math/positive.bend as N
import ./inverses.bend as U
import ./phase_correlation.bend as R
import ./phase_distance.bend as D
import ./phase_energy.bend as E
import ./phase_product.bend as Q
import ./phase_shift.bend as T
import ./rail_balance.bend as H
import ./sign_orbit.bend as Z
import ./weyl_field.bend as G

# Read a coefficient anywhere in a checked output block.
def lookup(+p: B.Bits,+v: E.Block,+w: E.Block,+a: Nat,+t: Z.Atom,+i: Nat,+k: Nat,
           h: {E.check(p,v,w,a,t,1n+Nat.add(k,i)) == True{} : Bool}) ->
  {E.test(p,v,w,a,t,i) == True{} : Bool}:
  match k:
    case 0n:
      U.both(E.test(p,v,w,a,t,i),E.check(p,v,w,a,t,i),h,{E.test(p,v,w,a,t,i) == True{} : Bool},
        one => rest => one)
    case 1n++s:
      +n: Nat = 1n+Nat.add(s,i)
      U.both(E.test(p,v,w,a,t,n),E.check(p,v,w,a,t,n),h,{E.test(p,v,w,a,t,i) == True{} : Bool},
        one => rest => lookup(p,v,w,a,t,i,s,rest))
def get(+p: B.Bits,+v: E.Block,+w: E.Block,+a: Nat,+i: Nat,h: {G.local(p,v,w,a) == True{} : Bool},
        +le: {Nat.is_le(i,B.value(p)) == True{} : Bool}) ->
  {D.same(E.read(p,w,i),E.read(p,E.turn(p,v,a),i)) == True{} : Bool}:
  +k = Nat.sub(B.value(p),i)
  +t = E.offset(p,v,a)
  %C.small(p,i,le) : {D.same(E.read(p,w,_),E.read(p,E.turn(p,v,a),i)) == True{} : Bool}
  lookup(p,v,w,a,t,i,k,
    %Equal.sym(Nat,Nat.add(k,i),Nat.add(i,k),P.comm(k,i)) :
      {E.check(p,v,w,a,t,1n+_) == True{} : Bool}
    %Equal.sym(Nat,Nat.add(i,k),B.value(p),Peak.restore(i,B.value(p),le)) :
      {E.check(p,v,w,a,t,1n+_) == True{} : Bool}
    h)

def prefix(+p: B.Bits,+v: E.Block,+w: E.Block,+x: E.Block,+y: E.Block,+a: Nat,+l: Nat,+n: Nat,
           +h: {G.local(p,v,x,a) == True{} : Bool},+k: {G.local(p,w,y,a) == True{} : Bool}) ->
  H.Same(R.window(p,x,y,False{},l,0n,n),R.window(p,x,y,True{},l,0n,n),
         R.window(p,E.turn(p,v,a),E.turn(p,w,a),False{},l,0n,n),
         R.window(p,E.turn(p,v,a),E.turn(p,w,a),True{},l,0n,n)):
  match n:
    case 0n: {==}
    case 1n++s:
      +i = C.red(p,s)
      +j = C.red(p,Nat.add(l,i))
      +r = E.turn(p,v,a)
      +t = E.turn(p,w,a)
      +c = E.read(p,x,i)
      +d = E.read(p,y,j)
      +f = E.read(p,r,i)
      +g = E.read(p,t,j)
      H.add(Q.part(False{},c,d),Q.part(True{},c,d),Q.part(False{},f,g),Q.part(True{},f,g),
        R.window(p,x,y,False{},l,0n,s),R.window(p,x,y,True{},l,0n,s),
        R.window(p,r,t,False{},l,0n,s),R.window(p,r,t,True{},l,0n,s),
        Q.congruent(c,d,f,g,get(p,v,x,a,i,h,C.bound(p,s)),get(p,w,y,a,j,k,C.bound(p,Nat.add(l,i)))),
        prefix(p,v,w,x,y,a,l,s,h,k))

def reverse(+a: Nat,+b: Nat,+c: Nat,+d: Nat,h: H.Same(a,b,c,d)) -> H.Same(b,a,d,c):
  %P.comm(c,b) : {_ == Nat.add(d,a) : Nat}
  %P.comm(a,d) : {Nat.add(c,b) == _ : Nat}
  Equal.sym(Nat,Nat.add(a,d),Nat.add(c,b),h)

def preserve(+p: B.Bits,+v: E.Block,+w: E.Block,+x: E.Block,+y: E.Block,+a: Nat,+l: Nat,+r: Nat,
             +h: {G.local(p,v,x,a) == True{} : Bool},+k: {G.local(p,w,y,a) == True{} : Bool}) ->
  {R.coefficient(p,x,y,l,r) == R.coefficient(p,v,w,l,r) : Z.Atom}:
  +s = E.turn(p,v,a)
  +t = E.turn(p,w,a)
  +c = R.component(p,x,y,False{},r)
  +d = R.component(p,x,y,True{},r)
  +f = R.component(p,s,t,False{},r)
  +g = R.component(p,s,t,True{},r)
  %T.invariant(p,v,w,a,E.offset(p,v,a),E.offset(p,w,a),l,r) : {R.coefficient(p,x,y,l,r) == _ : Z.Atom}
  H.normal(R.rail(p,x,y,False{},l,r),R.rail(p,x,y,True{},l,r),
    R.rail(p,s,t,False{},l,r),R.rail(p,s,t,True{},l,r),
    H.add(R.component(p,x,y,False{},l),R.component(p,x,y,True{},l),
      R.component(p,s,t,False{},l),R.component(p,s,t,True{},l),d,c,g,f,
      prefix(p,v,w,x,y,a,l,N.value(p),h,k),reverse(c,d,f,g,prefix(p,v,w,x,y,a,r,N.value(p),h,k))))
