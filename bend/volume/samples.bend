import Base
import ../math/rational.bend as Q
import ./eliminate.bend as E
import ./lattice.bend as V
import ./mixed.bend as G
import ./power_lattice.bend as L
import ./power_basis.bend as P
import ./field_gram.bend as F
import ../math/polynomial_place.bend as H

# Four family members in three dimensions. At 3 there is one
# independent pole at each of depths 1 and 2. At 5 only the last
# coordinate matters. The signs and common poles force row operations.
def coords() -> G.Matrix:
  +z = Q.natural(0n)
  [[Q.unit(2n),Q.neg(Q.frac(2n,0n,2n)),Q.unit(2n),z],
   [z,Q.unit(8n),Q.unit(8n),z],
   [Q.unit(4n),z,z,Q.neg(Q.unit(4n))]]

def matches(+r: Nat,+k: Nat) -> Bool:
  +u = E.run(r,4n,coords())
  Nat.is_eq(V.exponent(r,V.det(4n,u)),k) && V.test(r,4n,coords(),u,k)

# Lift both residues independently. Test the transformed pair over
# the field and read each change determinant before combining them.
def pair(+v: L.View,+a: Nat,+b: Nat) -> Bool:
  +f = P.quad()
  +xs = F.sample()
  +ys = F.mirror(xs)
  +u = L.run(f,1n,v,2n,xs)
  +w = L.run(f,1n,v,2n,ys)
  +g = F.pairs(f,F.change(xs,u),F.change(ys,w))
  Nat.is_eq(V.exponent(1n,V.det(2n,u)),a) && Nat.is_eq(V.exponent(1n,V.det(2n,w)),b) &&
    L.test(f,1n,v,2n,xs,u,a) && L.test(f,1n,v,2n,ys,w,b) && L.order(f,1n,v,F.det(f,2n,g),0n)

def image(x: Maybe<Q.Q>,a: Nat,b: Nat) -> Bool:
  match x:
    case None{}: False{}
    case Some{t}: pair(L.RootAt{t,6n},a,b)

def main() -> Bool:
  matches(0n,0n) && matches(1n,3n) && matches(3n,1n) &&
    image(H.lift(P.quad(),1n,Q.natural(1n),5n),0n,1n) &&
    image(H.lift(P.quad(),1n,Q.natural(2n),5n),1n,0n)
