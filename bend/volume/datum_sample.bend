import Base
import ../adder/binary.bend as B
import ./cut.bend as K
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./fixed_sum.bend as F
import ./fixed_mean.bend as W
import ./mean_sample.bend as Pair
import ./rail_balance.bend as D
import ./class_mean.bend as H
import ./jet_chain.bend as J
import ./linear_test.bend as Q
import ./reindex.bend as R
import ./sign_orbit.bend as C

# A sends (x,1) to (2-x,1). Form both the values and the
# rows of the action on pairs by the same tensor product.
def pair(+a: C.Atom,+b: C.Atom,+c: C.Atom,+d: C.Atom) -> S.Vector:
  [J.mul(a,c),J.mul(a,d),J.mul(b,c),J.mul(b,d)]
def pos(j: Nat) -> C.Atom: C.num(j,0n)
def value(+j: Nat) -> S.Vector: pair(pos(j),pos(1n),pos(j),pos(1n))

# The cut {0,1,2} and its translate {3,4,2} cover five points.
# The translating involution swaps 0 with 3 and 1 with 4.
def cut() -> K.Cut: K.At{2n,[0n,1n,2n]}
def back(k: Nat,t: Nat) -> Nat:
  match k t:
    case 0n x: x
    case _ 0n: 3n
    case _ 1n: 4n
    case _ 2n: 2n
    case _ 3n: 0n
    case _ 4n: 1n
    case _ 5n+x: 5n+x
def shift(k: Nat,j: Nat) -> Nat:
  match k j:
    case 0n x: x
    case _ 0n: 1n
    case _ _: 0n
def entry(t: Nat) -> S.Vector:
  match t:
    case 0n: value(0n)
    case 1n: value(2n)
    case _: value(1n)
def data() -> F.Table: K.take(K.table(~back,~entry,cut()),{==})
def mismatch() -> F.Table: [F.At{0n,value(0n)},F.At{1n,value(2n)},F.At{1n,value(1n)}]
def computed() ->
  {data() == [F.At{0n,value(0n)},F.At{0n,value(2n)},F.At{1n,value(1n)}] : F.Table}: {==}

def covered() -> {K.covered(~back,~shift,cut(),2n,R.range(5n)) == True{} : Bool}: {==}
def integrate(~f: Nat -> B.Bits) ->
  {B.value(K.weighted(~f,~back,cut(),2n,R.range(5n))) == Nat.mul(2n,B.value(K.total(~f,R.range(5n)))) : Nat}:
  K.integrate(~f,~back,~shift,cut(),2n,R.range(5n),covered())

def unchanged(k: Nat,j: Nat) -> Nat: j
def overlap() -> Bool:
  K.covered(~back,~shift,cut(),2n,R.range(5n)) &&
    Nat.is_eq(K.count(~back,cut(),2n),2n) && Nat.is_eq(K.count(~back,cut(),3n),1n) &&
    Nat.is_eq(B.value(K.mass(~back,cut(),2n,2n)),2n) &&
    Bool.not(K.covered(~back,~shift,cut(),2n,R.range(6n))) &&
    Bool.not(K.covered(~back,~unchanged,cut(),2n,R.range(5n))) &&
    Bool.not(K.covered(~back,~shift,cut(),1n,R.range(5n))) &&
    Bool.not(K.formed(K.table(~back,~entry,K.At{2n,[0n,1n,1n]}))) &&
    Bool.not(K.formed(K.table(~back,~entry,K.At{0n,[0n]})))

def action(+b: Nat) -> J.Step:
  +x = C.num(0n,1n)
  +y = pos(b)
  +z = pos(0n)
  +u = pos(1n)
  J.Jet{36n,[pair(x,y,x,y),pair(x,y,z,u),pair(z,u,x,y),pair(z,u,z,u)]}

# Source labels in descending order [2,1,0], with weights [1,2,2].
def image() -> R.Labels: [2n,0n,1n]
def sum() -> T.Tree: F.sum(2n,data())
def ok() -> {F.accepted(action(2n),2n,data(),image()) == True{} : Bool}: {==}
def weights() -> F.Weights(2n,data()): F.covers(action(2n),2n,data(),image(),ok())
def invariant(+i: Nat,+ks: J.Steps) ->
  {F.observe(i,action(2n) <> ks,sum()) == F.observe(i,ks,sum()) : C.Atom}:
  F.invariant(i,action(2n),ks,2n,data(),image(),ok())

# The signed coordinate stays 9 while the raw pair changes.
def before() ->
  ({T.value(False{},0n,[],sum()) == 9n : Nat} & {T.value(True{},0n,[],sum()) == 0n : Nat}):
  ({==},{==})
def after() ->
  ({T.value(False{},0n,[action(2n)],sum()) == 29n : Nat} &
   {T.value(True{},0n,[action(2n)],sum()) == 20n : Nat}):
  ({==},{==})

# Equal zero vectors prevent a numerical mismatch from masking an
# error in label accounting. A missing coordinate also matters at zero.
def zeros() -> F.Table: [F.At{0n,[pos(0n)]},F.At{0n,[pos(0n)]}]
def labels() -> Bool:
  +k: J.Step = J.Jet{1n,[[pos(1n)]]}
  F.accepted(k,1n,zeros(),[0n,1n]) &&
    Bool.not(F.accepted(k,1n,zeros(),[0n,0n])) &&
    Bool.not(F.accepted(k,1n,zeros(),[0n,2n])) &&
    Bool.not(F.accepted(k,1n,zeros(),[0n])) &&
    Bool.not(F.accepted(J.Jet{1n,[[]]},1n,zeros(),[0n,1n])) &&
    Bool.not(F.accepted(J.Jet{1n,[]},1n,zeros(),[0n,1n]))

# The last coordinate alone cannot distinguish the wrong action.
def valid() -> Bool:
  +v = T.direct(sum())
  F.accepted(action(2n),2n,data(),image()) &&
    Q.check(v,[pos(9n),pos(5n),pos(5n),pos(5n)]) &&
    Q.check(J.run([action(2n)],v),v) &&
    Nat.is_eq(T.value(False{},3n,[action(1n)],sum()),5n) &&
    Bool.not(F.accepted(action(1n),2n,data(),image())) &&
    Bool.not(F.accepted(action(2n),2n,mismatch(),image())) &&
    Bool.not(F.accepted(action(2n),1n,data(),image())) &&
    Bool.not(F.accepted(action(2n),0n,data(),image())) &&
    Bool.not(F.accepted(action(2n),2n,data(),[2n,0n,0n]))

# Two representatives observe respectively the identity and
# the difference of the last and first coordinates. Their images
# have the same tests after applying the action to the sum.
def difference() -> J.Step: J.Jet{2n,[[C.num(0n,1n),pos(0n),pos(0n),pos(1n)]]}
def probe(g: Nat) -> J.Steps:
  match g:
    case 0n: []
    case 1n: [difference()]
    case 2n: [action(2n)]
    case _: [action(2n),difference()]

def same(+ks: J.Steps) -> W.Link(2n,data(),ks,ks): (W.Stop{},({==},{==}))
def moved(+ks: J.Steps) -> W.Link(2n,data(),action(2n) <> ks,ks):
  (W.More{action(2n),image(),W.Stop{}},(ok(),{==}))

def family() -> W.Family(~probe,~Pair.move,2n,data(),2n,2n):
  ({==},((moved([difference()]),(same([difference()]),{==})),
    ({==},((moved([]),(same([]),{==})),{==}))))

def input(i: Nat) -> W.Input: W.At{2n,data(),i}
def full(i: Nat,b: Bool) -> Nat: H.sum(~W.Input,~(W.read(~probe)),input(i),4n,b)
def twice(i: Nat,b: Bool) -> Nat: H.times(~W.Input,~(W.read(~probe)),input(i),2n,2n,b)
def mean(+i: Nat) -> D.Same(full(i,False{}),full(i,True{}),twice(i,False{}),twice(i,True{})):
  W.mean(~probe,~Pair.move,2n,data(),i,2n,2n,4n,Pair.free(),family())

def first() -> D.Same(68n,58n,28n,18n): mean(0n)

def matches() -> Bool:
  overlap() && labels() && valid() && Nat.is_eq(full(0n,False{}),68n) && Nat.is_eq(full(0n,True{}),58n) &&
    Nat.is_eq(twice(0n,False{}),28n) && Nat.is_eq(twice(0n,True{}),18n)

def repeated(+i: Nat,+ks: J.Steps) -> W.Same(i,action(2n) <> action(2n) <> ks,ks,sum()):
  W.fixed(i,ks,2n,data(),W.More{action(2n),image(),W.More{action(2n),image(),W.Stop{}}},{==})
