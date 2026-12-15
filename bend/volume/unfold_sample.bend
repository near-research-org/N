import Base
import ../adder/binary.bend as B
import ../math/products.bend as A
import ../math/cofactor.bend as C
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./cut.bend as K
import ./datum_sample.bend as X
import ./fixed_sum.bend as F
import ./jet_chain.bend as J
import ./matrix_linear.bend as L
import ./reindex.bend as R
import ./unfold.bend as W
import ./unfold_table.bend as U

# The translating involution is its own inverse. Both the chart
# check and successful table construction precede any observation.
def grouped(~f: Nat -> S.Vector) -> T.Tree:
  F.sum(2n,K.take(U.build(~f,~X.back,~X.back,X.cut()),{==}))
def total(~f: Nat -> S.Vector,i: Nat,ks: J.Steps,b: Bool,ts: R.Labels) -> Nat:
  W.total(~f,W.At{b,i,ks},ts)
def unfold(~f: Nat -> S.Vector,+b: Bool,+i: Nat,+ks: J.Steps) ->
  {T.value(b,i,ks,grouped(~f)) == Nat.mul(2n,total(~f,i,ks,b,R.range(5n))) : Nat}:
  U.unfold(~f,~X.back,~X.back,~X.shift,X.cut(),2n,R.range(5n),b,i,ks,{==},{==})

# Extend the three values constantly along the translating involution.
# Now each pair sums to twice its value on the cut.
def field(t: Nat) -> S.Vector:
  match t:
    case 3n: X.entry(0n)
    case 4n: X.entry(1n)
    case j: X.entry(j)

def twice() -> S.Vector: L.mix(L.Scale{B.encode(2n)},T.direct(X.sum()),[])
def values() -> {L.view(T.direct(grouped(~field))) == L.view(twice()) : S.Vector}: {==}

def reduced(+b: Bool,+i: Nat,+ks: J.Steps) ->
  {T.value(b,i,ks,grouped(~field)) == Nat.mul(2n,T.value(b,i,ks,X.sum())) : Nat}:
  +x = T.direct(grouped(~field))
  +y = twice()
  +u = J.run(ks,x)
  +v = J.run(ks,y)
  +r = Nat.mul(2n,T.value(b,i,ks,X.sum()))
  %L.at(b,u,i) : {_ == r : Nat}
  %Equal.sym(S.Vector,L.view(u),L.view(v),L.run_eq(ks,x,y,values())) : {L.rail(b,S.at(_,i)) == r : Nat}
  %Equal.sym(Nat,L.rail(b,S.at(L.view(v),i)),L.rail(b,S.at(v,i)),L.at(b,v,i)) : {_ == r : Nat}
  L.image(L.Scale{B.encode(2n)},b,i,ks,T.direct(X.sum()),[])

def original(+b: Bool,+i: Nat,+ks: J.Steps) ->
  {T.value(b,i,ks,X.sum()) == total(~field,i,ks,b,R.range(5n)) : Nat}:
  +x = T.value(b,i,ks,X.sum())
  +y = total(~field,i,ks,b,R.range(5n))
  C.cancel(x,y,0n,
    %A.flip(2n,x) : {_ == Nat.mul(y,2n) : Nat}
    %A.flip(2n,y) : {Nat.mul(2n,x) == _ : Nat}
    %reduced(b,i,ks) : {_ == Nat.mul(2n,y) : Nat}
    unfold(~field,b,i,ks))

# Unequal values on the two sides distinguish the full orbit sum
# from simply duplicating a representative.
def trial(t: Nat) -> S.Vector: [X.pos(t)]
def matches() -> Bool:
  Nat.is_eq(total(~trial,0n,[],False{},R.range(5n)),10n) &&
    Nat.is_eq(T.value(False{},0n,[],grouped(~trial)),20n) &&
    Nat.is_eq(total(~field,0n,[],False{},R.range(5n)),9n) &&
    Nat.is_eq(T.value(False{},0n,[],grouped(~field)),18n) &&
    Nat.is_eq(total(~field,0n,[X.action(2n)],True{},R.range(5n)),20n)
