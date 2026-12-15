import Base
import ../adder/monotone.bend as M
import ./stage_sample.bend as A
import ./datum_sample.bend as B
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./combine.bend as C
import ./jet_chain.bend as J
import ./linear_test.bend as Q
import ./mean_sample.bend as Map
import ./multi_cut.bend as Y
import ./plan_bound.bend as H
import ./plan_power.bend as Power
import ./plan_size.bend as Z
import ./reindex.bend as R
import ./sign_orbit.bend as Sign
import ./tuple.bend as V
import ./tuple_cut.bend as U
import ./unfold_table.bend as W

# Innermost is the seven-point system. Each successive layer adds
# a five-point system. The input may depend jointly on all labels.
def den(j: Nat) -> Nat:
  match j:
    case 0n: 3n
    case _: 2n
def pts(j: Nat) -> C.Points:
  match j:
    case 0n: C.points(~A.front,~A.back,A.chosen(),3n,[5n,2n,6n])
    case _: C.points(~B.back,~B.back,B.cut(),2n,[0n,1n,2n])
def dom(j: Nat) -> R.Labels:
  match j:
    case 0n: A.domain()
    case _: R.range(5n)

def ok(j: Nat) -> Bool:
  match j:
    case 0n: W.check(~A.front,~A.back,~A.back,A.chosen(),3n,A.domain())
    case _: W.check(~B.back,~B.back,~B.shift,B.cut(),2n,R.range(5n))

def all(+n: Nat) -> {Y.passes(~ok,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n: {==}
    case 2n+k: all(1n+k)

def good(~f: R.Labels -> S.Vector,+j: Nat,+v: V.Test,+ps: C.Points,+ys: R.Labels,h: {ok(j) == True{} : Bool}) ->
  V.Law(~f,den(j),pts(j),dom(j),v,ps,ys):
  match j:
    case 0n: U.checked(~f,~A.front,~A.back,~A.back,3n,[5n,2n,6n],3n,A.domain(),v,ps,ys,h)
    case 1n+k: U.checked(~f,~B.back,~B.back,~B.shift,2n,[0n,1n,2n],2n,R.range(5n),v,ps,ys,h)

def plan(n: Nat) -> C.Plan: Y.plan(~den,~pts,n)
def prove(~f: R.Labels -> S.Vector,+n: Nat,+b: Bool,+i: Nat,+ks: J.Steps) ->
  {T.value(b,i,ks,C.flat(~(V.leaf(~f)),plan(n))) ==
    Nat.mul(C.product(plan(n)),Q.read(b,i,ks,Y.ordinary(~f,~dom,n))) : Nat}:
  Y.unfold(~f,~den,~pts,~dom,~ok,~(good(~f)),n,b,i,ks,all(n))

def bound(~f: R.Labels -> S.Vector) ->
  M.Le(J.weight(T.paths(C.flat(~(V.leaf(~f)),plan(2n)))),54n):
  H.uniform(~(V.leaf(~f)),plan(2n),3n,{==},{==})

# Swapping the two coordinates would lose the positive entry.
def signal(ts: R.Labels) -> S.Vector:
  match ts:
    case 1n <> 6n <> Nil{}: [Sign.num(2n,0n)]
    case 4n <> 3n <> Nil{}: [Sign.num(0n,1n)]
    case _: []

# Lose two copies of the fixed point, retaining the original price.
def drop(xs: C.Points) -> C.Points:
  match xs:
    case Nil{}: []
    case C.At{6n,m,_} <> rest: C.At{6n,m,[6n]} <> rest
    case x <> rest: x <> drop(rest)
def damaged() -> C.Plan:
  [C.Cut{2n,pts(1n)},C.Cut{3n,drop(pts(0n))}]

def bad_third(j: Nat) -> Bool:
  match j:
    case 2n: W.check(~B.back,~B.back,~B.shift,B.cut(),1n,R.range(5n))
    case x: ok(x)

def datum(xs: R.Labels) -> S.Vector:
  match xs:
    case Nil{}: [Sign.num(1n,0n)]
    case 0n <> 0n <> 6n <> Nil{}: [Sign.num(1n,0n)]
    case _: []

def check(+b: Bool,+u: Nat,+w: Nat) -> Bool:
  Nat.is_eq(Q.read(b,0n,[],Y.ordinary(~signal,~dom,2n)),u) &&
    Nat.is_eq(T.value(b,0n,[],C.flat(~(V.leaf(~signal)),plan(2n))),w) &&
    Nat.is_eq(T.value(b,0n,[],C.nested(~(V.leaf(~signal)),plan(2n))),w)

# Local denominators 2 and 3 both divide 6. The product divides 36.
def entries() -> Power.Entries: [Power.At{1n,3n},Power.At{1n,2n}]

def cleared(~f: R.Labels -> S.Vector,+b: Bool,+i: Nat,+ks: J.Steps) ->
  {T.value(b,i,ks,Power.scale(entries(),C.flat(~(V.leaf(~f)),plan(2n)))) ==
    Nat.mul(36n,Q.read(b,i,ks,Y.ordinary(~f,~dom,2n))) : Nat}:
  Power.value(6n,plan(2n),entries(),C.flat(~(V.leaf(~f)),plan(2n)),b,i,ks,
    Q.read(b,i,ks,Y.ordinary(~f,~dom,2n)),{==},prove(~f,2n,b,i,ks))

def estimate(~f: R.Labels -> S.Vector) ->
  M.Le(J.weight(T.paths(Power.scale(entries(),C.flat(~(V.leaf(~f)),plan(2n))))),324n):
  Power.uniform(~(V.leaf(~f)),6n,plan(2n),entries(),3n,{==},{==},{==})

def matches() -> Bool:
  +t = Power.scale(entries(),C.flat(~(V.leaf(~signal)),plan(2n)))
  +ks: J.Steps = [Map.minus(2n),Map.plus(3n)]
  Y.passes(~bad_third,2n) && Bool.not(Y.passes(~bad_third,3n)) &&
    Power.aligned(6n,plan(2n),entries()) &&
    Bool.not(Power.aligned(0n,[],[])) &&
    Nat.is_eq(T.value(False{},0n,ks,t),216n) && Nat.is_eq(T.value(True{},0n,ks,t),432n) &&
    Bool.not(Power.aligned(6n,plan(2n),[Power.At{1n,2n},Power.At{1n,3n}])) &&
    Bool.not(Power.aligned(6n,plan(2n),[Power.At{1n,3n}])) &&
    Nat.is_eq(T.value(False{},0n,[],t),72n) && Nat.is_eq(T.value(True{},0n,[],t),36n) &&
    Nat.is_eq(J.weight(T.paths(t)),210n) && Nat.is_eq(List.length(&2,J.Path,T.paths(t)),9n) &&
    check(False{},2n,12n) && check(True{},1n,6n) &&
    Nat.is_eq(C.product(plan(2n)),6n) && Nat.is_eq(Z.count(plan(2n)),9n) &&
    Nat.is_eq(Z.mass(plan(2n)),35n) && Bool.not(H.small(2n,plan(2n))) &&
    C.valid(damaged()) && Nat.is_eq(Z.mass(damaged()),35n) &&
    Nat.is_eq(T.value(False{},0n,[],C.flat(~(V.leaf(~signal)),damaged())),4n) &&
    Nat.is_eq(T.value(False{},0n,[],C.flat(~(V.leaf(~datum)),plan(0n))),1n) &&
    Nat.is_eq(T.value(False{},0n,[],C.flat(~(V.leaf(~datum)),plan(3n))),12n) &&
    Nat.is_eq(Q.read(False{},0n,[],Y.ordinary(~datum,~dom,3n)),1n)
