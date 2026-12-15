import Base
import ../adder/binary.bend as B
import ../math/place_digits.bend as G
import ../math/positive.bend as N
import ../math/radix.bend as X
import ./class_set.bend as E
import ./combine.bend as C
import ./coset_sample.bend as A
import ./level_fiber.bend as F
import ./level_image.bend as I
import ./level_plan.bend as L
import ./level_scan.bend as S
import ./level_section.bend as H
import ./reindex.bend as R

# GL(1,F2)^2 x GL(1,F3)^2. The second ternary place alone acts on
# the observed coordinate. The first ternary place varies independently.
def data(u: Nat,v: Nat) -> G.Matrix:
  [[G.Pair{B.encode(1n),B.encode(u)},G.Pair{B.encode(1n),B.encode(v)}]]
def scalar(u: Nat,v: Nat) -> X.Digits: G.encode(A.two(),A.three(),data(u,v))
def source(j: Nat) -> F.Lifts:
  match j:
    case 0n: [scalar(1n,1n),scalar(2n,1n),scalar(1n,2n),scalar(2n,2n)]
    case _: []
def observe(j: Nat,rs: G.Rows) -> Nat:
  match rs:
    case (G.Both{_,_} <> G.Both{_,v} <> Nil{}) <> Nil{}: v
    case _: 0n
def action(j: Nat,xs: R.Labels) -> Nat: H.places(~observe,~(A.two()),~(A.three()),~2n,j,xs)
def modulus() -> B.Bits: N.power(A.base(),2n)
def recovered(+m: G.Matrix,h: G.Shape(2n,m)) ->
  {H.key(~action,modulus(),0n,G.encode(A.two(),A.three(),m)) ==
    observe(0n,G.original(A.two(),A.three(),m)) : Nat}:
  H.product(~observe,~(A.two()),~(A.three()),~2n,0n,m,h)
def id(k: Nat,x: Nat) -> Nat: x
def side(k: Nat,x: Nat) -> Nat:
  match k:
    case 0n: x
    case _: Nat.sub(3n,x)
def domain() -> R.Labels: E.classes(F.keys(~action,modulus(),0n,source(0n)))
def pts() -> C.Points: S.points(~id,~id,~side,1n,2n,domain())
def matrix(j: Nat,x: Nat) -> X.Digits: F.matrix(~source,~action,~(modulus()),j,x)
def plan() -> C.Plan: [C.Cut{1n,pts()}]
def section() -> {H.valid(~matrix,~action,modulus(),1n,5n,plan()) == True{} : Bool}:
  S.extend(~source,~action,~(modulus()),~id,~id,~side,1n,5n,1n,2n,domain(),1n,[],{==},{==})
def checked() -> {L.check(~matrix,modulus(),1n,5n,plan()) == True{} : Bool}:
  H.plan(~matrix,~action,modulus(),1n,5n,plan(),section())
def labels() -> {domain() == [1n,2n] : R.Labels}: {==}
def selected() -> {I.codes(~matrix,modulus(),0n,pts()) == [21n,33n] : R.Labels}: {==}
def matches() -> Bool:
  +w = scalar(1n,1n)
  +v = scalar(1n,2n)
  Nat.is_eq(X.code(A.modulus(),w),X.code(A.modulus(),v)) &&
    Nat.is_eq(H.key(~action,modulus(),0n,w),1n) &&
    Nat.is_eq(H.key(~action,modulus(),0n,v),2n) &&
    R.perm(I.codes(~matrix,modulus(),0n,pts()),[21n,33n]) &&
    L.check(~matrix,modulus(),1n,5n,plan())
