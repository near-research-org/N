import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../volume/axes.bend as A
import ../volume/field_gram.bend as F
import ../volume/fill.bend as Fill
import ../volume/power_basis.bend as P
import ./endgame.bend as E
import ./field_cost.bend as C
import ./field_example.bend as I
import ./field_lifts.bend as J
import ./group.bend as G
import ./height.bend as V
import ./local_index.bend as Index
import ./log_example.bend as X
import ./normalize.bend as N
import ./orbit_example.bend as Orbit
import ./places.bend as Z
import ./quadratic.bend as Y
import ./selected.bend as S
import ./short_cost.bend as K
import ./short_example.bend as T

# Scale the columns (18(1-s),0) and (0,54) by the very same
# rational from the local loss and gain intervals.
def start() -> F.Family: Orbit.start()

def scaled() -> F.Family: F.scale(N.scale(1n,T.whole()),start())

def projection() -> {scaled() == F.sample() : F.Family}: {==}
def pair(+cs: F.Family) -> J.Form: J.Pairing{cs,F.mirror(cs)}

# At logarithm precision 3 the weights are 20 and 30. The mixed
# change costs 30 on each image above 3, giving fees 15 and 15.
def two() -> Z.Place: Y.residue(0n,20n,0n,0n,0n)
def minus() -> Z.Place: Y.residue(1n,30n,2n,1n,15n)
def plus() -> Z.Place: Y.residue(1n,30n,1n,2n,15n)
def groups() -> G.Groups: [[two(),two()],[minus(),plus()]]
def values() -> {G.totals(groups()) == X.rows() : V.Rows}: {==}

def ramified() -> J.AtImage(P.quad(),2n,I.form(),0n,I.all(),20n,two()):
  J.submit(P.quad(),2n,I.form(),0n,I.all(),20n,two(),I.id(),I.id(),0n,Y.det(),
    J.pick(P.quad(),2n,F.sample(),0n,I.all(),I.id(),0n,I.ramified(),I.at_two()),
    J.pick(P.quad(),2n,I.bar(),0n,I.all(),I.id(),0n,I.opposite_two(),I.reflected_two()),
    I.base(),{==},{==},{==},{==},{==})

def first() -> J.AtImage(P.quad(),2n,I.form(),1n,I.minus(),30n,minus()):
  J.submit(P.quad(),2n,I.form(),1n,I.minus(),30n,minus(),I.clear(),I.id(),0n,I.one(),
    J.pick(P.quad(),2n,F.sample(),1n,I.minus(),I.clear(),1n,I.first(),I.at_minus()),
    J.pick(P.quad(),2n,I.bar(),1n,I.minus(),I.id(),0n,I.opposite_minus(),I.reflected_minus()),
    I.left(),{==},{==},{==},{==},{==})

def second() -> J.AtImage(P.quad(),2n,I.form(),1n,I.plus(),30n,plus()):
  J.submit(P.quad(),2n,I.form(),1n,I.plus(),30n,plus(),I.id(),I.clear(),0n,I.one(),
    J.pick(P.quad(),2n,F.sample(),1n,I.plus(),I.id(),0n,I.second(),I.at_plus()),
    J.pick(P.quad(),2n,I.bar(),1n,I.plus(),I.clear(),1n,I.opposite_plus(),I.reflected_plus()),
    I.right(),{==},{==},{==},{==},{==})

def data() -> J.Sources(P.quad(),2n,I.form(),N.sites(3n,T.whole()),I.schedule(),groups()):
  ({==},({==},((ramified(),(ramified(),{==})),
    ({==},({==},((first(),(second(),{==})),{==}))))))

# Keep the same projections as C.Room. Expanding the inputs here
# makes the kernel normalize the entire elimination a second time.
def left_two() -> {C.total(P.quad(),2n,J.left(I.form()),0n,[I.all(),I.all()]) == 0n : Nat}:
  C.two(P.quad(),2n,J.left(I.form()),0n,I.all(),I.all(),I.id(),I.id(),0n,I.ramified(),I.ramified(),{==})

def right_two() -> {C.total(P.quad(),2n,J.right(I.form()),0n,[I.all(),I.all()]) == 0n : Nat}:
  C.two(P.quad(),2n,J.right(I.form()),0n,I.all(),I.all(),I.id(),I.id(),0n,I.opposite_two(),I.opposite_two(),{==})

def left_three() -> {C.total(P.quad(),2n,J.left(I.form()),1n,[I.minus(),I.plus()]) == 1n : Nat}:
  C.two(P.quad(),2n,J.left(I.form()),1n,I.minus(),I.plus(),I.clear(),I.id(),1n,I.first(),I.second(),{==})

def right_three() -> {C.total(P.quad(),2n,J.right(I.form()),1n,[I.minus(),I.plus()]) == 1n : Nat}:
  C.two(P.quad(),2n,J.right(I.form()),1n,I.minus(),I.plus(),I.id(),I.clear(),1n,I.opposite_minus(),I.opposite_plus(),{==})

def room(+k: Nat) -> C.Room(P.quad(),2n,I.form(),1n,T.whole(),I.schedule(),2n+k,1n):
  ((0n,0n,(left_two(),(right_two(),(M.zero(Nat.mul(2n+k,0n)),M.zero(Nat.mul(2n+k,0n)))))),
   ((1n,1n,(left_three(),(right_three(),(M.zero(1n+Nat.mul(k,1n)),M.zero(1n+Nat.mul(k,1n)))))),{==}))

def original() -> {pair(scaled()) == I.form() : J.Form}:
  %Equal.sym(F.Family,scaled(),F.sample(),projection()) : {pair(_) == I.form() : J.Form}
  {==}

def Evidence(+cs: J.Form,k: Nat) -> Type:
  (J.Sources(P.quad(),2n,cs,N.sites(3n,T.whole()),I.schedule(),groups()) &
   C.Room(P.quad(),2n,cs,1n,T.whole(),I.schedule(),2n+k,1n))

def scaled_data(+k: Nat) -> Evidence(pair(scaled()),k):
  %Equal.sym(J.Form,pair(scaled()),I.form(),original()) : Evidence(_,k)
  (data(),room(k))

def paid(+cs: J.Form,+k: Nat,proof: Evidence(cs,k)) ->
  C.Priced(2n,3n,1n,T.whole(),groups(),2n+k,1n):
  (sources,limits) = proof
  C.price(P.quad(),2n,cs,3n,1n,T.whole(),I.schedule(),groups(),2n+k,1n,sources,limits)

def Grouped(t: Nat,r: Nat) -> Type: (Orbit.Covered & T.Grouped(t,r))

def complete(+j: Nat,+k: Nat,+r: Nat,local: Z.Local(X.rows()),data: (Orbit.Covered & Orbit.Short(k))) ->
  Grouped(2n+k,r):
  (covered,short) = data
  (covered,E.from_local_rows(X.sites(),X.rows(),2n,B.encode(9n),155n,30n,4n,259n,0n,Nat.mul(2n+k,1n),r,
    List.length(&2,Fill.Column,A.basis(3n+j)),0n,134n,55n,{==},M.zero(r),
    K.both(3n,1n,T.whole(),X.rows(),Nat.mul(2n+k,1n),30n,155n,134n,55n,short),
    local,Orbit.auxiliary(),T.larger(),T.rescale()))

def assemble(+j: Nat,+k: Nat,+r: Nat,proof: C.Priced(2n,3n,1n,T.whole(),groups(),2n+k,1n)) ->
  Grouped(2n+k,r):
  (local,checks) = proof
  complete(j,k,r,%values() : Z.Local(_) G.collect(2n,groups(),local),
    Orbit.integral(k,%values() : Index.Checks(3n,1n,T.whole(),_,2n+k,1n) checks,Orbit.projected()))

def finish(+t: Nat,+r: Nat,low: M.Le(r,8n),state: A.State(t,r)) -> Grouped(t,r):
  S.with_basis(Grouped,t,r,low,state,j => k => assemble(j,k,r,paid(pair(scaled()),k,scaled_data(k))))

def Bound() -> Type: M.Le(259n,Nat.add(0n,E.limit(155n,1n,2n)))

def keep(+t: Nat,+r: Nat,h: Grouped(t,r),done: T.Grouped(t,r) -> Bound) -> (Orbit.Covered & Bound):
  (covered,family) = h
  (covered,done(family))

def observed() -> (Orbit.Covered & Bound):
  E.with_tight((Orbit.Covered & Bound),A.State,2n,1n,B.encode(9n),B.End{},155n,30n,4n,1n,2n,259n,0n,
    {==},({==},({==},{==})),S.path(),t => r => low => state => done =>
      keep(t,r,finish(t,r,low,state),done))

def conclusion(h: (Orbit.Covered & Bound)) -> Bound:
  (_,goal) = h
  goal

def selected() -> Bound: conclusion(observed())

# The half-unit plan yields the same rational scale. Each side has
# a nonzero index above 3. Its integer capacity stays zero for all h.
def too_small(-U: Type,+h: Nat,attempt: C.Room(P.quad(),2n,I.form(),1n,T.plan(),I.schedule(),h,1n)) -> U:
  (_,tail) = attempt
  (both,_) = tail
  C.reject(h,C.total(P.quad(),2n,J.left(I.form()),1n,[I.minus(),I.plus()]),
    C.total(P.quad(),2n,J.right(I.form()),1n,[I.minus(),I.plus()]),U,both,left_three())
