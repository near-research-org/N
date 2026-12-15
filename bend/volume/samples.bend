import Base
import ./chain_sample.bend as ChainSample
import ./datum_sample.bend as Datum
import ./unfold_sample.bend as Unfold
import ./stage_sample.bend as Stage
import ./multi_sample.bend as Multi
import ./action_sample.bend as Action
import ./vacuum_sample.bend as Vacuum
import ./weyl_sample.bend as Weyl
import ./fourier_sample.bend as Fourier
import ./ramified_sample.bend as Ramified
import ./energy_sample.bend as Energy
import ./inner_sample.bend as Inner
import ./budget_sample.bend as PhaseBudget
import ./phase_orbit.bend as PhaseOrbit
import ./level_sample.bend as Level
import ./coset_sample.bend as Coset
import ./place_sample.bend as Places
import ./class_sample.bend as ClassSample
import ./mean_sample.bend as MeanSample
import ../math/rational.bend as Q
import ./eliminate.bend as E
import ./lattice.bend as V
import ./mixed.bend as G
import ./power_lattice.bend as L
import ./power_basis.bend as P
import ./field_gram.bend as F
import ./orbit_norm.bend as Orbit
import ./sign_orbit.bend as Sign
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

# In Q(s), s^2=-2, take the sign projection on i-2+s and j-2-s.
# The first cleared output has squared norm (i-j)^2 + 8.
def difference(+i: Nat,+j: Nat) -> Nat: Nat.add(Nat.sub(i,j),Nat.sub(j,i))
def check_pair(+i: Nat,+j: Nat) -> Bool:
  +xs = Sign.orbit(Sign.point(i,2n,1n,0n),Sign.point(j,2n,0n,1n))
  +x = difference(i,j)
  Orbit.check(xs,2n,6n) && Nat.is_eq(Orbit.peak([[xs]]),Nat.add(Nat.mul(x,x),8n))

def pairs(+i: Nat,n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n++j: check_pair(i,j) && pairs(i,j)

def sweep(n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n++k: pairs(k,5n) && sweep(k)

def main() -> Bool:
  matches(0n,0n) && matches(1n,3n) && matches(3n,1n) &&
    MeanSample.matches() && ClassSample.matches() && ChainSample.matches() && Datum.matches() &&
    Unfold.matches() && Stage.matches() && Multi.matches() && Action.matches() && Vacuum.matches() && Weyl.matches() &&
    Fourier.matches() && Ramified.matches() && Energy.matches() && Inner.matches() && PhaseBudget.matches() &&
    PhaseOrbit.matches() && Level.matches() && Coset.matches() && Places.matches() && sweep(5n) &&
    Bool.not(Orbit.check([Sign.entry(Sign.point(2n,0n,0n,1n),Sign.point(1n,0n,0n,0n))],2n,6n)) &&
    image(H.lift(P.quad(),1n,Q.natural(1n),5n),0n,1n) &&
    image(H.lift(P.quad(),1n,Q.natural(2n),5n),1n,0n)
