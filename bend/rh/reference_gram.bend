import Base
import ../math/rational.bend as Q
import ../math/complex.bend as C
import ../volume/determinant.bend as D

def first() -> List<&2,C.C>: [C.Plane{Q.natural(0n),Q.unit(3n)}]

def second() -> List<&2,C.C>:
  [C.zero(),C.Plane{Q.natural(9n),Q.natural(9n)},C.real(Q.natural(9n))]

def gram() -> List<&2,List<&2,Q.Q>>:
  [[Q.unit(15n),Q.natural(0n)],[Q.natural(0n),Q.natural(243n)]]

def Entry(z: C.C,i: Nat,j: Nat) -> Type:
  match z:
    case C.Plane{x,y}: (Q.same(x,D.cell(gram(),i,j)) & Q.balanced(y))

def top_left() -> Entry(C.inner(first(),first()),0n,0n): ({==},{==})
def top_right() -> Entry(C.inner(first(),second()),0n,1n): ({==},{==})
def bottom_left() -> Entry(C.inner(second(),first()),1n,0n): ({==},{==})
def bottom_right() -> Entry(C.inner(second(),second()),1n,1n): ({==},{==})

def norm() -> Q.Q: D.run(gram(),D.det(2n))
def value() -> Q.same(norm(),Q.frac(243n,0n,15n)): {==}
