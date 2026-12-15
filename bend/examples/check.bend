import Base
import ../standard.bend as S
import ../math/complex.bend as C
import ../math/rational.bend as R
import ../math/hasse.bend as H

def difference() -> {S.value((S.nat(3n) - S.nat(5n) : S.N)) == 0n : Nat}: {==}
def rational() -> {S.Q.is_eq((H.zeta(0n) + R.unit(1n) : S.Q),R.natural(0n)) == True{} : Bool}: {==}
def complex() -> {S.C.is_eq((C.i() * C.i() : S.C),C.neg(C.one())) == True{} : Bool}: {==}

def main() -> List<Nat>:
  +x = S.nat(31n)
  +y = S.nat(17n)
  [S.value((x + y : S.N)),S.value((x * y : S.N))]
