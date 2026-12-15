import Base
import ../math/complex.bend as C
import ../math/rational.bend as Q
import ./exterior.bend as X
import ./basis.bend as B
import ./paths.bend as T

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

def selected() -> B.Basis:
  B.scan([v(),v(),[],w(),third_axis()],0n,B.empty())

def chosen() -> {B.chosen(selected()) == [4n,3n,0n] : List<&2,Nat>}: {==}
def rank() -> {B.rank(selected()) == 3n : Nat}: {==}
def reject_returns() ->
  Q.balanced(X.total(X.add(B.form(B.scan([v(),v()],0n,B.empty())),
    X.scale(X.act(v(),seed()),C.neg(C.one()))))): {==}

# Exercise the sign, conjugation and endpoint on act itself. Axis 0
# is already occupied, axis 1 is not. The two orders must disagree in sign.
def a() -> List<&2,C.C>: [C.i()]
def b() -> List<&2,C.C>: [C.zero(),C.one()]
def unit0() -> X.Form: X.act([C.one()],seed())
def unit1() -> X.Form: X.act([C.zero(),C.one()],seed())
def path01() -> X.Form: X.act(b(),X.act(a(),unit0()))
def path10() -> X.Form: X.act(a(),X.act(b(),unit0()))
def negative_i() -> Q.balanced(X.total(X.add(path01(),X.scale(unit1(),C.i())))): {==}
def cancel() -> Q.balanced(X.total(X.add(path01(),path10()))): {==}
