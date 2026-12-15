import Base
import ./words.bend as P
import ./coeff.bend as R

# A proof that a signed expression is nonnegative, given two explicit
# collections of premises. No subtraction rule for two inequalities.
type Cert<-A: Data, -B: Data, -weak: A -> P.Poly, -strict: B -> P.Poly, -goal: P.Poly> is Type:
  Given{a: A, eq: {weak(a) == goal : P.Poly}}
  Positive{b: B, eq: {strict(b) == goal : P.Poly}}
  Count{n: Nat, eq: {P.k(n) == goal : P.Poly}}
  Join{x: P.Poly, y: P.Poly,
       lhs: Cert<A,B,weak,strict,x>, rhs: Cert<A,B,weak,strict,y>,
       eq: {P.add(x,y) == goal : P.Poly}}
  Scale{x: P.Poly, y: P.Poly,
        lhs: Cert<A,B,weak,strict,x>, rhs: Cert<A,B,weak,strict,y>,
        eq: {P.mul(x,y) == goal : P.Poly}}
  Balance{x: P.Poly, path: Cert<A,B,weak,strict,x>, eq: R.Same(goal,x)}
  Cancel{b: B, path: Cert<A,B,weak,strict,P.mul(strict(b),goal)>}
