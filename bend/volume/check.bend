import Base
import ../math/complex.bend as C
import ../math/rational.bend as Q
import ./exterior.bend as X

def v() -> List<&2,C.C>: [C.one(),C.i()]
def w() -> List<&2,C.C>: [C.one(),C.one()]
def seed() -> X.Form: X.Scalar{C.one()}

# Test the full components of a return. A norm alone would miss a phase error.
def repeated() -> X.Form: X.act(v(),X.act(v(),X.act(w(),seed())))
def returns() -> Q.balanced(X.total(X.add(repeated(),
    X.scale(X.act(w(),seed()),C.real(Q.neg(Q.natural(2n))))))): {==}

def empty() -> Q.same(X.gram([]),Q.natural(1n)): {==}
def dependent() -> Q.balanced(X.gram([v(),v()])): {==}
def area() -> Q.same(X.gram([v(),w()]),Q.natural(2n)): {==}
def budget() -> Q.same(X.total(X.evolve([v(),w()],seed())),Q.natural(4n)): {==}
def too_many() -> Q.balanced(X.gram([v(),w(),v()])): {==}
def third_axis() -> List<&2,C.C>: [C.zero(),C.zero(),C.i()]
def volume() -> Q.same(X.gram([v(),w(),third_axis()]),Q.natural(2n)): {==}
