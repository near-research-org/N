import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/copowers.bend as Coprime
import ../math/product_log.bend as Log
import ../math/rational.bend as Q
import ../volume/chain_orbit.bend as R
import ../volume/chain_sample.bend as Sample
import ../volume/field_gram.bend as F
import ../volume/orbit_norm.bend as O
import ../volume/phase_orbit.bend as Phase
import ../volume/sign_orbit.bend as C
import ./chain_price.bend as Price
import ./height.bend as V
import ./local_index.bend as Index
import ./log_example.bend as X
import ./normalize.bend as N
import ./orbit_height.bend as H
import ./places.bend as Z
import ./short_cost.bend as K
import ./short_example.bend as T

# Two orbits on the two diagonal entries, in units of 1/3. The
# first has a negative inner-product contribution in the second slot.
def a() -> C.Point: C.point(2n,0n,0n,1n)
def b() -> C.Point: C.point(1n,0n,0n,0n)
def c() -> C.Point: C.point(2n,0n,0n,0n)
def d() -> C.Point: C.point(0n,1n,0n,0n)
def first() -> O.Orbit: C.orbit(a(),b())
def second() -> O.Orbit: C.orbit(c(),d())
def rows() -> O.Family: [[first()],[second()]]

def start() -> F.Family:
  +z = Q.natural(0n)
  F.scale(Q.natural(18n),[[C.value(C.project(a(),b())),[z,z]],[[z,z],C.value(C.project(c(),d()))]])

def scale() -> Q.same(Q.mul(Q.natural(18n),N.scale(1n,T.whole())),Q.unit(2n)): {==}

def cancellation() ->
  ({O.positive(first()) == 16n : Nat} & {O.negative(first()) == 4n : Nat}): ({==},{==})
def norm() -> ({O.norm(first()) == 6n : Nat} & {O.norm(second()) == 18n : Nat}): ({==},{==})
def check_left() -> O.Clears(first(),2n,6n):
  %Sample.point_a() : O.Clears(C.orbit(_,b()),2n,6n)
  %Sample.point_b() : O.Clears(C.orbit(R.value(Sample.a()),_),2n,6n)
  Phase.original_left()
def check_right() -> O.Clears(second(),2n,6n):
  %Sample.point_c() : O.Clears(C.orbit(_,d()),2n,6n)
  %Sample.point_d() : O.Clears(C.orbit(R.value(Sample.c()),_),2n,6n)
  Phase.original_right()

def checked() -> O.Checked(1n,2n,6n,rows()):
  (({==},(check_left(),{==})),(({==},(check_right(),{==})),{==}))

def other() -> O.Family:
  [[C.orbit(C.conjugate(a()),C.conjugate(b()))],[C.orbit(C.conjugate(c()),C.conjugate(d()))]]

def readings() -> {rows() == other() : O.Family}: {==}
def conjugate() -> O.Checked(1n,2n,6n,other()):
  %readings() : O.Checked(1n,2n,6n,_) checked()

def drop_slot(-U: Type,h: O.Orthogonal([C.entry(a(),b())])) -> U:
  M.impossible(U,%h : M.Le(_,6n) {==})

def missing() -> {O.check([C.entry(a(),b())],2n,6n) == False{} : Bool}: {==}
def too_small() -> {O.check(first(),2n,5n) == False{} : Bool}: {==}
def too_many() -> {O.check(first(),1n,100n) == False{} : Bool}: {==}
def zero() -> {O.peak([[C.orbit(a(),a())]]) == 1n : Nat}: {==}
def energies() -> ({O.size([first()]) == 3n : Nat} & {O.peak(rows()) == 9n : Nat}): ({==},{==})
def price() -> {H.price(3n,1n,2n) == 65n : Nat}: {==}
def measured() -> {H.measure(3n,rows()) == 60n : Nat}: {==}

def pre() -> K.Projected(3n,2n,T.whole(),N.scale(1n,T.whole()),9n,30n,0n,Log.reading(3n,6n)):
  Price.pre()

def fee() -> {H.remaining(3n,1n,2n,9n) == 5n : Nat}: {==}
def base_reading() -> {Log.reading(3n,6n) == 50n : Nat}: {==}
def Verified() -> Type:
  H.Verified(3n,2n,T.whole(),N.scale(1n,T.whole()),9n,30n,rows(),9n,5n,55n)

def projected() -> Verified:
  %base_reading() : H.Verified(3n,2n,T.whole(),N.scale(1n,T.whole()),9n,30n,rows(),9n,5n,Nat.add(5n,_))
  %fee() : H.Verified(3n,2n,T.whole(),N.scale(1n,T.whole()),9n,30n,rows(),9n,_,Nat.add(_,Log.reading(3n,6n)))
  H.project(3n,2n,T.whole(),N.scale(1n,T.whole()),9n,30n,1n,2n,6n,rows(),9n,{==},{==},{==},checked(),pre())

def Covered() -> Type: M.Le(H.measure(3n,rows()),Nat.add(Log.reading(3n,9n),55n))
def Short(+k: Nat) -> Type:
  K.Short(3n,1n,T.whole(),X.rows(),Nat.mul(2n+k,1n),30n,155n,134n,55n)

def integral(+k: Nat,checks: Index.Checks(3n,1n,T.whole(),X.rows(),2n+k,1n),proof: Verified) ->
  (Covered & Short(k)):
  (observed,budget) = proof
  (observed,K.certify(3n,1n,T.whole(),X.rows(),Nat.mul(2n+k,1n),30n,155n,134n,55n,9n,5n,
    Coprime.two_three(0n,0n),Index.fits(3n,1n,T.whole(),X.rows(),2n+k,1n,checks),
    T.local_budget(),budget,{==},{==}))

def auxiliary() -> V.Arch(X.sites(),X.rows(),2n,0n,55n,4n):
  V.relax(~Z.jm,~Z.jp,X.sites(),X.rows(),0n,108n,0n,110n,X.auxiliary(),{==})
