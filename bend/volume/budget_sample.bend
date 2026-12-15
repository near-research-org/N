import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ./branch_sum.bend as S
import ./energy_sample.bend as X
import ./jet_chain.bend as J
import ./phase_budget.bend as H
import ./phase_chain.bend as C
import ./phase_sum.bend as P
import ./weyl_energy.bend as A
import ./weyl_field.bend as G
import ./weyl_sample.bend as T

def result() -> S.Vector: A.run(T.p(),X.moves(),X.multi())
def correction() ->
  ({J.energy(X.multi()) == 33n : Nat} &
    ({H.savings(T.p(),1n,G.Plain{X.multi()}) == 49n : Nat} &
     {C.cost(T.p(),1n,X.multi()) == 50n : Nat})):
  ({==},({==},{==}))
def moved() -> {J.energy(result()) == 21n : Nat}: {==}
def whole() -> M.Le(J.energy(result()),50n):
  C.bound(T.p(),1n,X.moves(),X.multi(),{==})
def price() -> M.Le(J.energy(result()),99n):
  C.uniform(T.p(),1n,X.moves(),X.multi(),{==})
def direct() -> M.Le(H.norm(T.p(),1n,X.image()),2n):
  H.word(T.p(),T.loop(),G.Plain{T.first()})
def binary() -> M.Le(J.energy(A.apply(X.binary(),X.mixed(),X.input())),30n):
  C.bound(X.binary(),2n,[X.mixed()],X.input(),{==})

# Two terms of opposite sign advance by one and four laps.
# The same one-row projection then gives -2 and +2.
def negative() -> S.Vector: [T.o(),T.n(),T.o(),T.o(),T.o(),T.o()]
def four() -> A.Words: T.loop() <> X.laps()
def tail(k: Nat) -> J.Steps: [J.Jet{k,[[T.u(),T.u(),T.o(),T.o(),T.o(),T.o()]]}]
def pair(+k: Nat) -> P.Paths:
  [P.From{B.encode(2n),T.p(),1n,T.first(),[T.loop()],tail(k)},
   P.From{B.encode(1n),T.p(),1n,negative(),four(),tail(k)}]
def sample() -> P.Paths: pair(2n)
def before() -> {P.budget(sample()) == 36n : Nat}: {==}
def after() -> {J.spread(1n,P.paths(sample())) == 32n : Nat}: {==}
def predicted() -> M.Le(P.energy(1n,sample()),36n): P.bound(1n,sample(),{==})
def tight() -> M.Le(P.energy(1n,sample()),4n): P.sharpen(1n,sample(),4n,{==},{==})
def measured() -> {P.energy(1n,sample()) == 4n : Nat}: {==}

def matches() -> Bool:
  +p = T.p()
  +v = X.multi()
  +w = X.moves()
  +s = sample()
  +b = X.binary()
  C.valid(p,1n,w,v) && Nat.is_eq(J.energy(result()),21n) && Nat.is_eq(C.cost(p,1n,v),50n) &&
    Nat.is_eq(H.savings(p,1n,G.Plain{v}),49n) &&
    Nat.is_eq(C.cost(p,1n,result()),C.cost(p,1n,v)) &&
    C.valid(b,2n,[X.mixed()],X.input()) && Nat.is_eq(C.cost(b,2n,X.input()),30n) &&
    C.valid(X.four(),0n,[],X.even()) && Nat.is_eq(C.cost(X.four(),0n,X.even()),4n) &&
    Bool.not(C.valid(p,1n,[],[])) && Bool.not(C.valid(p,1n,[],T.o() <> v)) &&
    P.check(1n,s) && Nat.is_eq(P.energy(1n,s),4n) && Nat.is_eq(P.budget(s),36n) &&
    Nat.is_eq(J.spread(1n,P.paths(s)),32n) &&
    Bool.not(P.check(1n,pair(1n))) && Bool.not(P.check(2n,s)) &&
    P.check(1n,[]) && Nat.is_eq(P.budget([]),0n)
