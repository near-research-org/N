import Base
import ../math/rational.bend as Q
import ../math/complex.bend as Z
import ../math/cuts.bend as C
import ./rays.bend as R
import ./scale.bend as Scale
import ./line.bend as Line
import ./samples.bend as Samples
import ./rounding.bend as Rounding

# Half-angle spin (1+i) gives directed powers 1, 2i, -4, -8i.
def turn() -> Z.C: Z.Plane{Q.natural(1n),Q.natural(1n)}
def quarter() -> R.Wave:
  R.Series{Z.one(),turn(),[Q.natural(1n),Q.natural(1n),Q.natural(1n),Q.natural(1n)]}

def quarter_x() -> Q.same(R.projected(quarter()),Q.frac(0n,3n,0n)): {==}
def quarter_total() -> Q.same(R.radial(quarter()),Q.natural(15n)): {==}

# Mixed denominators and a negative amplitude. Squaring the first
# spin gives real part -5/36, mass 13/36. The next spin is i times
# the first and has one quarter of its mass.
def fractional() -> R.Wave:
  R.Series{Z.Plane{Q.unit(2n),Q.unit(1n)},Z.i(),[Q.natural(1n),Q.neg(Q.unit(1n))]}

def fractional_x() -> Q.same(R.projected(fractional()),Q.frac(0n,5n,47n)): {==}
def fractional_total() -> Q.same(R.radial(fractional()),Q.frac(65n,0n,143n)): {==}
def fractional_cut() -> C.Below(R.radial(fractional()),Q.unit(1n)): {==}

# Equality is possible. No strict gap may be inferred by the prover.
def aligned() -> R.Wave:
  R.Series{Z.one(),Z.one(),[Q.unit(2n),Q.unit(2n)]}

def touches() -> Q.same(R.projected(aligned()),R.radial(aligned())): {==}
def from_above() -> C.Above(R.projected(aligned()),Q.unit(4n)): {==}
def empty() -> Q.balanced(R.radial(R.Series{Z.i(),Z.one(),[]})): {==}

# Same rational unit step at all three positions. The squared spin
# has real parts 1, -7/25, -527/625. There is no intermediate rounding.
def rotation() -> R.Wave:
  R.Series{Z.one(),Z.Plane{Q.frac(3n,0n,4n),Q.frac(4n,0n,4n)},
    [Q.natural(1n),Q.natural(1n),Q.natural(1n)]}

def rotation_x() -> Q.same(R.projected(rotation()),Q.frac(0n,77n,624n)): {==}
def rotation_total() -> Q.same(R.radial(rotation()),Q.natural(3n)): {==}

# The initial and step axes both have unequal denominators.
def crossed() -> R.Wave:
  R.Series{Z.Plane{Q.unit(2n),Q.unit(1n)},Z.Plane{Q.unit(1n),Q.neg(Q.unit(2n))},
    [Q.natural(1n),Q.neg(Q.natural(6n))]}

def crossed_x() -> Q.same(R.projected(crossed()),Q.frac(19n,0n,5n)): {==}
def crossed_total() -> Q.same(R.radial(crossed()),Q.frac(91n,0n,17n)): {==}
