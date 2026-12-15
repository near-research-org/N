import Base
import ../math/rational.bend as Q
import ../math/local.bend as L
import ./mixed.bend as G
import ./eliminate.bend as E
import ./lattice.bend as V
import ./determinant.bend as D
import ./inverses.bend as U

def z() -> Q.Q: Q.natural(0n)
def one() -> Q.Q: Q.natural(1n)
def third() -> Q.Q: Q.unit(2n)
def two_thirds() -> Q.Q: Q.frac(2n,0n,2n)

# Two family members, one shared pole. The second coordinate is integral.
def shared() -> G.Matrix: [[third(),two_thirds()],[z(),one()]]
def cancel() -> G.Matrix: [[Q.natural(3n),z()],[Q.neg(Q.natural(2n)),one()]]
def solution() -> {E.run(1n,2n,shared()) == cancel() : G.Matrix}: {==}

def independent() -> G.Matrix: [[third(),z()],[z(),third()]]
def separate() -> G.Matrix: [[Q.natural(3n),z()],[z(),Q.natural(3n)]]
def diagonal() -> {E.run(1n,2n,independent()) == separate() : G.Matrix}: {==}

def order(m: G.Matrix) -> Nat: L.order(L.numerator(D.run(m,D.det(2n))),1n)
def once() -> {order(cancel()) == 1n : Nat}: {==}
def twice() -> {order(separate()) == 2n : Nat}: {==}
def valid() -> {U.check(G.pairs(cancel(),shared()),1n) == True{} : Bool}: {==}
def missing() -> {U.check(G.pairs(cancel(),independent()),1n) == False{} : Bool}: {==}
def untouched() -> {E.run(0n,2n,shared()) == E.identity(2n) : G.Matrix}: {==}
def zero() -> {E.depth(Q.frac(1n,1n,8n),1n) == 0n : Nat}: {==}

# The largest pole is in the second row. Using the first nonzero
# entry would produce a coefficient with a pole.
def deep() -> G.Matrix: [[third(),Q.unit(8n)]]
def bottom() -> G.Matrix: [[one(),Q.neg(Q.natural(3n))],[z(),Q.natural(9n)]]
def pick() -> {E.run(1n,2n,deep()) == bottom() : G.Matrix}: {==}

def shared_index() -> V.Solution(1n,2n,shared(),E.run(1n,2n,shared()),1n):
  V.found(1n,2n,shared(),1n,{==})

def independent_index() -> V.Solution(1n,2n,independent(),E.run(1n,2n,independent()),2n):
  V.found(1n,2n,independent(),2n,{==})

def too_small() -> {V.check(1n,2n,independent(),1n) == False{} : Bool}: {==}
def singular() -> {V.test(1n,2n,shared(),[[z(),z()],[z(),z()]],1n) == False{} : Bool}: {==}
def malformed() -> {V.check(1n,2n,[[third()]],1n) == False{} : Bool}: {==}
def missing_row() -> {V.test(1n,2n,shared(),[],1n) == False{} : Bool}: {==}
def empty() -> {V.check(1n,0n,[],0n) == True{} : Bool}: {==}
def bad_coefficient() -> {V.test(1n,1n,[[Q.natural(3n)]],[[third()]],0n) == False{} : Bool}: {==}
def cancelled() -> {V.check(1n,1n,[[Q.frac(3n,0n,2n)]],0n) == True{} : Bool}: {==}
