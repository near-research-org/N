import Base
import ../math/rational.bend as Q
import ../math/complex.bend as C
import ../math/units.bend as U
import ../volume/axes.bend as A
import ../volume/mixed.bend as G
import ../volume/determinant.bend as D
import ./places.bend as Z
import ./recombine.bend as R

# The selected i and e2 directions with the first length divided by
# three. All entries of the Gram matrix are real.
def real_part(z: C.C) -> Q.Q:
  match z:
    case C.Plane{x,_}: x

def inner(i: Bool,j: Bool) -> Q.Q:
  real_part(C.inner(A.axis(i),A.axis(j)))

def base() -> G.Matrix:
  [[Q.mul(Q.unit(8n),inner(False{},False{})),inner(False{},True{})],
   [inner(True{},False{}),inner(True{},True{})]]

def shear(c: Nat,k: Nat) -> G.Matrix:
  [[Q.natural(c),Q.natural(k)],[Q.natural(0n),Q.natural(1n)]]

def mixed(+c: Nat) -> G.Matrix: G.gram(shear(c,1n),base(),shear(c,2n))

def values() ->
  (Q.same(D.run(base(),D.det(2n)),Q.unit(8n)) &
    (Q.same(D.run(mixed(1n),D.det(2n)),Q.unit(8n)) &
     Q.same(D.run(mixed(3n),D.det(2n)),Q.natural(1n)))):
  ({==},({==},{==}))

def first(a: Nat) -> Z.Place: Z.At{Z.Diff{0n,16n},Z.Diff{1n,0n},Z.Diff{0n,15n},a}
def second(b: Nat) -> Z.Place: Z.At{Z.Diff{2n,0n},Z.Diff{3n,0n},Z.Diff{9n,0n},b}

def readings(a: Nat,b: Nat) -> List<&2,Z.Place>: [first(a),second(b)]

def at_two() -> R.DataAt(2n,first(0n)):
  R.basis(2n,0n,1n,first(0n),base(),shear(1n,1n),shear(1n,2n),
    ({==},({==},{==})),({==},({==},{==})),({==},({==},{==})),{==},{==},
    ((({==},({==},{==})),{==}),
     ((((1n,4n,{==}),(U.one(2n),{==})),((U.one(2n),(U.one(2n),{==})),{==})),
     ({==},({==},({==},{==}))))))

def at_three() -> R.DataAt(2n,second(2n)):
  R.basis(2n,1n,2n,second(2n),base(),shear(3n,1n),shear(3n,2n),
    ({==},({==},{==})),({==},({==},{==})),({==},({==},{==})),{==},{==},
    ((({==},({==},{==})),{==}),
     (((U.one(3n),(U.one(3n),{==})),((U.one(3n),(U.one(3n),{==})),{==})),
     ({==},({==},({==},{==}))))))

def family() -> R.Family(2n,readings(0n,2n)): (at_two(),(at_three(),{==}))

# The denominator of 3/3 has no inverse modulo 3. Its exact
# positive log is zero after counting the numerator as well.
def cancelled() -> R.OnePlace(first(0n)):
  R.checked(R.AtPrime{1n,1n,[[Q.frac(3n,0n,2n)]]},1n,first(0n),
    Z.Diff{0n,0n},Z.Diff{0n,0n},{==},{==},({==},(({==},({==},{==})),{==})),{==})

def pole() -> {R.defect(R.AtPrime{1n,1n,[[Q.unit(2n)]]},D.det(1n)) == 1n : Nat}: {==}
