import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../adder/monotone.bend as M
import ../math/rational.bend as Q
import ../math/complex.bend as Z
import ../primes/division.bend as D
import ./axes.bend as A
import ./gram.bend as G
import ./projection.bend as L
import ./square.bend as S
import ./compression.bend as C
import ./ramify.bend as R
import ./offers.bend as F
import ./fill.bend as H

# First column (3+3i,0,3,1)/6, second column e_2. The projections
# reject coordinates {3,4} and {4}. Keep the numerator until the end.
def good() -> Z.C: Z.Plane{Q.natural(3n),Q.natural(3n)}
def third() -> Z.C: Z.real(Q.natural(3n))
def fourth() -> Z.C: Z.one()
def column() -> H.Column: [good(),Z.zero(),third(),fourth()]

# Squared lengths measured in units of 1/72, twice the integer norm.
def read(x: Q.Q) -> B.Bits:
  match x:
    case Q.Ratio{p,n,d}: D.quotient(D.divide(B.mul(B.encode(2n),O.sub(p,n)),d))

def real_part(x: Z.C) -> B.Bits:
  match x:
    case Z.Plane{r,_}: read(r)

def amount(+x: H.Column) -> B.Bits: real_part(Z.inner(x,x))

def kept() -> Nat: B.value(amount(column()))
def visible() -> Nat: B.value(amount([good()]))
def left() -> Nat: B.value(amount([third(),fourth()]))
def right() -> Nat: B.value(amount([fourth()]))
def common() -> Nat: B.value(amount([fourth()]))
def error() -> B.Bits: O.sub(B.encode(72n),amount(column()))

def exact(+x: H.Column) -> Type:
  Z.same(Z.inner(x,x),Z.real(Q.frac(B.value(amount(x)),0n,1n)))
def full() -> exact(column()): {==}
def first() -> exact([good()]): {==}
def bad() -> exact([third(),fourth()]): {==}
def joint() -> exact([fourth()]): {==}
def same_column() ->
  Z.same(good(),Z.mul(Z.real(Q.natural(6n)),Z.inner([Z.one()],A.short()))): {==}

def columns() -> G.Columns: G.Term{error(),G.Last{False{},B.encode(1n),B.encode(1n)},G.End{}}
def a() -> L.Parts: L.Slice{left(),0n}
def b() -> L.Parts: L.Slice{right(),0n}
def loss() -> Nat: L.loss(columns(),a(),b(),R.Stop{},0n)
def spent() -> {loss() == 38n : Nat}: {==}

def overlap() -> Nat: S.overlap(A.reduced())
def projection() -> M.Le(72n,Nat.add(overlap(),loss())):
  L.prove(72n,overlap(),72n,kept(),columns(),1n,
    L.Slice{visible(),0n},a(),b(),common(),0n,R.Stop{},0n,
    {==},(({==},{==}),{==}),{==},{==},{==},{==})

def gain() -> F.Mean(F.More{0n,9n,F.Last{9n,0n}},4n,5n):
  C.mean(F.More{0n,9n,F.Last{9n,0n}},[1n,0n],9n,1n,4n,5n,
    A.reduced(),2n,loss(),88n,({==},{==}),{==},projection(),{==},{==})

# For a sign change U on the rejected axes, (I-U)/2 is the
# projector. Pair its two coefficients with the two measured products.
def reflect(both: Bool) -> H.Column:
  match both:
    case True{}: [good(),Z.zero(),Z.neg(third()),Z.neg(fourth())]
    case False{}: [good(),Z.zero(),third(),Z.neg(fourth())]

def dot(+both: Bool) -> B.Bits: real_part(Z.inner(column(),reflect(both)))
def reflected(+both: Bool) -> Z.same(Z.inner(column(),reflect(both)),
  Z.real(Q.frac(B.value(dot(both)),0n,1n))):
  match both:
    case True{}: {==}
    case False{}: {==}

# The coefficients are (1,-1)/2. With q = 56 pair (q,-q) with
# (q,measured dot) and use squared radius 2q². The charge is q.
def terms(both: Bool) -> G.Paired:
  +q = amount(column())
  G.Next{False{},q,q,G.Last{True{},q,dot(both)}}

def bill(both: Bool) -> G.Columns:
  G.Term{amount(column()),terms(both),G.End{}}

def radius() -> B.Bits:
  +q = amount(column())
  B.mul(B.encode(2n),B.mul(q,q))

def measures(both: Bool) -> B.Bits:
  match both:
    case True{}: amount([third(),fourth()])
    case False{}: amount([fourth()])

def signed(+both: Bool) ->
  G.Binary(bill(both),radius(),measures(both),B.End{}):
  match both:
    case True{}: ({==},{==})
    case False{}: ({==},{==})

def norms(+both: Bool) -> G.Test(terms(both),radius()):
  match both:
    case True{}: ({==},{==})
    case False{}: ({==},{==})

def sized() -> {O.le(B.encode(1n),radius()) == True{} : Bool}: {==}
def receipt(+both: Bool) -> M.Le(B.value(measures(both)),G.cost(bill(both))):
  L.single(amount(column()),terms(both),radius(),measures(both),sized(),norms(both),signed(both))

def charges() -> Nat: L.allowance(columns(),bill(True{}),bill(False{}),R.Stop{},0n)
def receipts() -> M.Le(72n,Nat.add(overlap(),charges())):
  L.charge(72n,overlap(),columns(),a(),b(),R.Stop{},0n,bill(True{}),bill(False{}),
    receipt(True{}),receipt(False{}),projection())

def coarse_fails() -> {Nat.is_le(Nat.add(S.energy(A.reduced()),charges()),88n) == False{} : Bool}: {==}

# Two precompositions. Starting with dimension 5, the new dimensions
# are 4+2=6 and 6+1=7. Both kernels have dimension at most two.
def maps() -> R.Steps: R.Via{4n,1n,2n,R.Via{6n,0n,1n,R.Stop{}}}
def paid_maps() -> M.Le(7n,Nat.add(5n,R.cost(maps(),2n))):
  R.bound(maps(),5n,7n,2n,({==},({==},({==},({==},{==})))))
