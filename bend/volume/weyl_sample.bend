import Base
import ../adder/binary.bend as B
import ../math/cyclic.bend as C
import ../math/weyl.bend as W
import ../math/weyl_loop.bend as Loop
import ../math/weyl_word.bend as Y
import ./branch_sum.bend as S
import ./jet_chain.bend as J
import ./linear_test.bend as Q
import ./sign_orbit.bend as Z
import ./class_chain.bend as T
import ./split_residue.bend as R
import ./split_weyl.bend as K
import ./vacuum.bend as V
import ./weyl_matrix.bend as F

# One ternary coordinate. Each position has two signed components
# for 1 and z, with z^2 = -1-z. Read products right to left.
def p() -> B.Bits: B.encode(2n)
def x() -> W.Move: W.By{[1n],[]}
def z() -> W.Move: W.By{[],[1n]}
def zero() -> W.State: W.At{[0n],0n}
def zx() -> Y.Moves: [z(),x()]
def xz() -> Y.Moves: [x(),z()]
def loop() -> Y.Moves: Loop.laps(p(),[1n],[1n],1n)
def order() ->
  ({Y.run(p(),zx(),zero()) == W.At{[1n],1n} : W.State} &
   {Y.run(p(),xz(),zero()) == W.At{[1n],0n} : W.State}):
  ({==},{==})
def back() ->
  ({Y.run(p(),loop(),zero()) == W.At{[0n],1n} : W.State} &
   {Y.phase(p(),Y.collect(loop())) == 1n : Nat}):
  ({==},{==})
def repeat(+s: W.State) -> W.State:
  Y.run(p(),loop(),Y.run(p(),loop(),Y.run(p(),loop(),s)))
def closed() -> {repeat(zero()) == zero() : W.State}: {==}

def o() -> Z.Atom: Z.num(0n,0n)
def u() -> Z.Atom: Z.num(1n,0n)
def n() -> Z.Atom: Z.num(0n,1n)
def seed() -> S.Vector: [u(),o(),o(),o(),o(),o()]
def first() -> S.Vector: [o(),u(),o(),o(),o(),o()]
def second() -> S.Vector: [n(),n(),o(),o(),o(),o()]
def step(ms: Y.Moves) -> J.Step: J.Jet{3n,F.product(p(),ms)}
def each(ms: Y.Moves,tail: J.Steps) -> J.Steps:
  match ms:
    case Nil{}: tail
    case k <> more: each(more,step([k]) <> tail)
def run(ms: Y.Moves,v: S.Vector) -> S.Vector: J.run(each(ms,[]),v)
def compiled(ms: Y.Moves,v: S.Vector) -> S.Vector: J.run([step(ms)],v)

# The combined operator really rotates the two coefficients at
# each position. Its inverse phase gives the other nonreal root.
def matrix() ->
  {F.product(p(),loop()) ==
    [[o(),n(),o(),o(),o(),o()],[u(),n(),o(),o(),o(),o()],
     [o(),o(),o(),n(),o(),o()],[o(),o(),u(),n(),o(),o()],
     [o(),o(),o(),o(),o(),n()],[o(),o(),o(),o(),u(),n()]] : J.Matrix}: {==}
def actual() ->
  ({Q.check(compiled(loop(),seed()),first()) == True{} : Bool} &
    ({Q.check(compiled(loop(),first()),second()) == True{} : Bool} &
     {Q.check(compiled(loop(),second()),seed()) == True{} : Bool})):
  ({==},({==},{==}))

# At frequency zero all three terms add. At either other
# frequency the three nonzero terms cancel.
def layout() -> R.Layout: [True{}]
def ops(j: Nat) -> J.Steps:
  match j:
    case 0n: []
    case 1n+k: [step([K.move(R.at(p(),layout(),1n+k))])]
def tree(v: S.Vector) -> T.Tree: T.Seed{B.encode(1n),v}
def project(+t: T.Tree) -> {V.project(layout(),V.expand(~ops,p(),layout(),t)) == t : T.Tree}:
  V.recover(~ops,p(),layout(),t,{==})
def sum(v: S.Vector) -> S.Vector: T.direct(V.sum(V.expand(~ops,p(),layout(),tree(v))))
def signal() -> S.Vector: [o(),o(),u(),o(),o(),o()]
def other() -> S.Vector: [o(),o(),o(),o(),o(),u()]
def triple() -> S.Vector: [Z.num(3n,0n),o(),o(),o(),o(),o()]
def orthogonal() ->
  ({Q.check(sum(seed()),triple()) == True{} : Bool} &
    ({Q.check(sum(signal()),[]) == True{} : Bool} &
     {Q.check(sum(other()),[]) == True{} : Bool})):
  ({==},({==},{==}))

def agrees(+ms: Y.Moves,+v: S.Vector) -> Bool:
  J.valid(each(ms,[]),v) && J.valid([step(ms)],v) && Q.check(run(ms,v),compiled(ms,v))
def matches() -> Bool:
  +a = seed()
  +b = first()
  +c = second()
  +u = loop()
  +v: S.Vector = [Z.num(2n,1n),Z.num(0n,3n),Z.num(5n,4n),Z.num(2n,0n),Z.num(1n,4n),Z.num(0n,3n)]
  Q.check(sum(a),triple()) && Q.check(sum(signal()),[]) && Q.check(sum(other()),[]) &&
    Bool.not(Q.check(J.run(ops(1n),signal()),[])) && Bool.not(Q.check(J.run(ops(2n),signal()),[])) &&
    agrees(u,v) && agrees(zx(),v) && agrees(xz(),v) &&
    Bool.not(Q.check(compiled(zx(),a),compiled(xz(),a))) &&
    Q.check(run(u,a),b) && Q.check(run(u,b),c) && Q.check(run(u,c),a) &&
    Q.check(compiled(u,compiled(u,compiled(u,v))),v) &&
    Nat.is_eq(Y.phase(p(),Y.collect(u)),1n) &&
    Nat.is_eq(C.red(p(),W.cross(z(),x())),1n) && Nat.is_eq(C.red(p(),W.cross(x(),z())),0n)
