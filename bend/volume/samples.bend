import Base
import ../math/rational.bend as Q
import ./eliminate.bend as E
import ./lattice.bend as V
import ./mixed.bend as G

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

def main() -> Bool:
  matches(0n,0n) && matches(1n,3n) && matches(3n,1n)
