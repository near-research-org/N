import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ./action_sample.bend as A
import ./branch_sum.bend as F
import ./class_chain.bend as T
import ./cover_action.bend as G
import ./datum_sample.bend as D
import ./integral_box.bend as I
import ./jet_chain.bend as J
import ./linear_test.bend as Q
import ./multi_cut.bend as Y
import ./sign_orbit.bend as Z
import ./split_residue.bend as S
import ./split_weyl.bend as K
import ./translate_action.bend as H
import ./translate_rank.bend as R
import ./translated.bend as U
import ./tuple.bend as L
import ./vacuum.bend as V

# One paired tensor, two binary places on complementary sides.
# X on the first factor exchanges the two blocks. Z on the
# second negates the second coordinate of each block.
def p() -> B.Bits: B.encode(1n)
def places() -> S.Layout: [False{},True{}]
def ms() -> S.Layout: R.layout(places(),[1n])
def flip() -> J.Step:
  +u = D.pos(1n)
  +o = D.pos(0n)
  J.Jet{1n,[[o,o,u,o],[o,o,o,u],[u,o,o,o],[o,u,o,o]]}
def phase() -> J.Step:
  +u = D.pos(1n)
  +o = D.pos(0n)
  +n = Z.num(0n,1n)
  J.Jet{1n,[[u,o,o,o],[o,n,o,o],[o,o,u,o],[o,o,o,n]]}
# Retain the original signed matrices as independent checks on the
# generated operators. Production of the chain reads the residues.
def ops(j: Nat) -> J.Steps: K.binary(S.at(p(),ms(),j))
def generated() ->
  ({ops(1n) == [flip()] : J.Steps} & ({ops(2n) == [phase()] : J.Steps} &
   {ops(3n) == [flip(),phase()] : J.Steps})):
  ({==},({==},{==}))
def terms(t: T.Tree) -> U.Terms: V.expand(~ops,p(),ms(),t)
def sum(t: T.Tree) -> T.Tree: V.sum(terms(t))
def projected(+t: T.Tree) -> {V.project(ms(),terms(t)) == t : T.Tree}:
  V.recover(~ops,p(),ms(),t,{==})
def restored(+t: T.Tree) -> {V.restore(~ops,p(),ms(),terms(t)) == terms(t) : U.Terms}:
  V.fixed(~ops,p(),ms(),t,{==})
def third(+t: T.Tree) ->
  {U.project(S.Cell{1n,0n,S.Cell{0n,1n,S.End{}}},terms(t)) == T.Lift{phase(),T.Lift{flip(),t}} : T.Tree}:
  U.coefficient(~(V.term(~ops)),p(),ms(),t,3n,{==})

def base(j: Nat,b: Bool) -> Nat:
  match b:
    case False{}: 3n+j
    case True{}: 7n+j
def shifted(+t: T.Tree) -> {I.project(~base,p(),S.origin(ms()),terms(t)) == t : T.Tree}:
  I.vacuum(~base,~ops,p(),ms(),t,{==})

def limit(+t: T.Tree,+b: Bool) ->
  M.Le(T.amount(b,T.paths(sum(t))),Nat.mul(4n,T.amount(b,T.paths(t)))):
  V.limit(~ops,p(),places(),[1n],1n,t,b,{==})

# Apply the two checked generators before every residue-dependent map.
def invariant(+i: Nat,+ks: J.Steps) ->
  H.Same(i,ks,sum(V.lift(A.pair(),A.tree())),sum(A.tree())):
  H.all(~(L.leaf(~A.input)),~(G.point(~A.hits,~A.images)),~ops,p(),ms(),
    Y.plan(~A.den,~A.pts,2n),A.pair(),i,ks,4n,A.word())

# Both places are necessary. Erasing either one admits an extra
# term at the origin. Adding a duplicate changes the answer too.
def keep(b: Bool,x: Nat) -> Nat:
  match b:
    case True{}: x
    case False{}: 0n
def mask(+column: Bool,+row: Bool,s: S.Slot) -> S.Slot:
  match s:
    case S.End{}: S.End{}
    case S.Cell{a,b,x}: S.Cell{keep(column,a),keep(row,b),mask(column,row,x)}
def erase(+column: Bool,+row: Bool,ts: U.Terms) -> U.Terms:
  match ts:
    case Nil{}: []
    case U.At{s,x} <> tail: U.At{mask(column,row,s),x} <> erase(column,row,tail)
def check(+v: F.Vector,ts: U.Terms) -> Bool: Q.check(T.direct(V.project(ms(),ts)),v)
def damaged() -> Bool:
  +u = D.pos(1n)
  +z = D.pos(0n)
  +v: F.Vector = [u,z,z,z]
  +t: T.Tree = T.Seed{B.encode(1n),v}
  +a = terms(t)
  check(v,a) && Bool.not(check(v,erase(True{},False{},a))) &&
    Bool.not(check(v,erase(False{},True{},a))) &&
    Bool.not(check(v,U.At{S.origin(ms()),t} <> a)) &&
    Bool.not(check(v,[])) &&
    Q.check(T.direct(I.project(~base,p(),S.origin(ms()),a)),v) &&
    J.valid(ops(3n),v) && Q.check(J.run(ops(3n),v),[z,z,u,z])

# Add a whole lattice unit to the first numerator. This term
# has a different spelling but belongs to the zero residue class.
def extra() -> Bool:
  +z = S.origin(ms())
  +v: F.Vector = [D.pos(3n)]
  +t: T.Tree = T.Seed{B.encode(1n),v}
  +xs: U.Terms = U.At{S.Cell{2n,0n,S.Cell{0n,0n,S.End{}}},t} <> terms(t)
  check(v,xs) && Q.check(T.direct(I.project(~base,p(),z,xs)),[D.pos(6n)])

def sizes() -> Bool:
  +places: S.Layout = [True{},False{}]
  +p = B.encode(2n)
  Nat.is_eq(S.count(p,R.layout(places,[1n,2n])),729n) &&
    R.fits(2n,[1n,2n]) && Bool.not(R.fits(1n,[1n,2n])) &&
    Nat.is_eq(S.count(p,R.layout(places,[])),1n) &&
    Nat.is_eq(S.count(p,R.layout([],[2n,3n])),1n) &&
    S.same(S.at(p,places,8n),S.Cell{0n,2n,S.Cell{2n,0n,S.End{}}}) &&
    Nat.is_eq(S.read(p,S.at(p,places,8n)),8n)

def matches() -> Bool:
  +t = A.tree()
  +v = T.direct(t)
  +x = sum(t)
  +u = D.pos(560n)
  +z = D.pos(0n)
  +n = Z.num(0n,560n)
  +answer: F.Vector = [u,z,u,z]
  sizes() && damaged() && extra() && check(v,terms(t)) &&
    Nat.is_eq(T.amount(True{},T.paths(x)),36n) &&
    Nat.is_eq(T.amount(False{},T.paths(x)),100n) &&
    Q.check(T.direct(x),answer) &&
    Q.check(T.direct(sum(V.lift(A.pair(),t))),answer) &&
    Q.check(J.run([D.action(2n)],T.direct(x)),[n,z,n,z]) &&
    Bool.not(Q.check(J.run([D.action(2n)],T.direct(x)),answer))
