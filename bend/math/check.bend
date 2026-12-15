import Base
import ./rational.bend as Q
import ./hasse.bend as H

def residue() -> Q.same(H.regular(0n),Q.natural(1n)): {==}
def at_zero() -> Q.same(H.zeta(0n),Q.frac(0n,1n,1n)): {==}
def at_minus_one() -> Q.same(H.zeta(1n),Q.frac(0n,1n,11n)): {==}
def at_minus_two() -> Q.balanced(H.zeta(2n)): {==}
def at_minus_three() -> Q.same(H.zeta(3n),Q.frac(1n,0n,119n)): {==}
def at_minus_four() -> Q.balanced(H.zeta(4n)): {==}
