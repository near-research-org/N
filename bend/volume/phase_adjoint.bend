import Base
import ../adder/binary.bend as B
import ../math/cyclic.bend as C
import ../math/cyclic_sum.bend as L
import ../math/positive.bend as N
import ./phase_correlation.bend as R
import ./phase_energy.bend as E
import ./phase_product.bend as Q
import ./sign_orbit.bend as Z
import ./signed_sum.bend as S
import ./weyl_field.bend as G

# Swapping the inputs reverses every lag.
def one(+p: B.Bits,+v: E.Block,+w: E.Block,+b: Bool,+l: Nat,+k: Nat) ->
  {R.term(R.At{p,v,w,b,l},C.red(p,k)) ==
   R.term(R.At{p,w,v,b,G.back(p,l)},C.red(p,Nat.add(l,k))) : Nat}:
  +y = E.sample(p,w,l,k)
  +i = C.red(p,Nat.add(l,C.red(p,k)))
  +j = C.red(p,Nat.add(G.back(p,l),C.red(p,Nat.add(l,k))))
  %G.undo(p,l,k) : {Q.part(b,E.read(p,v,_),E.read(p,w,i)) == Q.part(b,y,E.read(p,v,j)) : Nat}
  %C.add_right(p,l,k) : {Q.part(b,E.read(p,v,j),E.read(p,w,i)) == Q.part(b,E.read(p,w,_),E.read(p,v,j)) : Nat}
  Q.swap(b,E.read(p,v,j),E.read(p,w,i))

def partial(+p: B.Bits,+v: E.Block,+w: E.Block,+b: Bool,+l: Nat,+n: Nat) ->
  {R.window(p,v,w,b,l,0n,n) == R.window(p,w,v,b,G.back(p,l),l,n) : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      +z = R.window(p,v,w,b,l,0n,1n+k)
      %one(p,v,w,b,l,k) : {z == Nat.add(_,R.window(p,w,v,b,G.back(p,l),l,k)) : Nat}
      %partial(p,v,w,b,l,k) : {z == Nat.add(R.term(R.At{p,v,w,b,l},C.red(p,k)),_) : Nat}
      {==}
def reverse(+p: B.Bits,+v: E.Block,+w: E.Block,+b: Bool,+l: Nat) ->
  {R.component(p,v,w,b,l) == R.component(p,w,v,b,G.back(p,l)) : Nat}:
  %L.rotate(~R.Slots,~R.term,p,R.At{p,w,v,b,G.back(p,l)},l) : {R.component(p,v,w,b,l) == _ : Nat}
  partial(p,v,w,b,l,N.value(p))

def rail(+p: B.Bits,+v: E.Block,+w: E.Block,+b: Bool,+l: Nat,+r: Nat) ->
  {R.rail(p,v,w,b,l,r) == R.rail(p,w,v,b,G.back(p,l),G.back(p,r)) : Nat}:
  +z = R.rail(p,v,w,b,l,r)
  %reverse(p,v,w,b,l) : {z == Nat.add(_,R.component(p,w,v,Bool.not(b),G.back(p,r))) : Nat}
  %reverse(p,v,w,Bool.not(b),r) : {z == Nat.add(R.component(p,v,w,b,l),_) : Nat}
  {==}
def exact(+p: B.Bits,+v: E.Block,+w: E.Block,+l: Nat,+r: Nat) ->
  {R.coefficient(p,v,w,l,r) == R.coefficient(p,w,v,G.back(p,l),G.back(p,r)) : Z.Atom}:
  +z = R.coefficient(p,v,w,l,r)
  %rail(p,v,w,False{},l,r) : {z == S.reduced(_,R.rail(p,w,v,True{},G.back(p,l),G.back(p,r))) : Z.Atom}
  %rail(p,v,w,True{},l,r) : {z == S.reduced(R.rail(p,v,w,False{},l,r),_) : Z.Atom}
  {==}
