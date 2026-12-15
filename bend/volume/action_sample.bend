import Base
import ../adder/binary.bend as Bits
import ./action_word.bend as Word
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./combine.bend as C
import ./cover_action.bend as G
import ./cut.bend as K
import ./datum_sample.bend as B
import ./fixed_mean.bend as Mean
import ./fixed_sum.bend as F
import ./jet_chain.bend as J
import ./linear_test.bend as Q
import ./matrix_linear.bend as L
import ./multi_cut.bend as Y
import ./ordinary_action.bend as A
import ./plan_action.bend as P
import ./reindex.bend as R
import ./sign_orbit.bend as Z
import ./transfer_action.bend as Transfer
import ./tuple.bend as V
import ./tuple_cut.bend as U
import ./unfold_table.bend as W

# Two five-point axes with respective cuts {0,1,2}. Exchange
# 0 and 1 in each cut. Each covering representative stays put.
def hits(j: Nat,x: Nat) -> R.Labels: K.hits(~B.back,B.cut(),x)
def images(j: Nat,x: Nat) -> R.Labels: C.images(~B.back,x,2n)
def move(j: Nat,x: Nat) -> Nat:
  match x:
    case 0n: 1n
    case 1n: 0n
    case y: y
def axis(j: Nat) -> P.Stage: G.axis(~move,j,2n,[0n,1n,2n])
def stages() -> P.Stages: [axis(1n),axis(0n)]

# Both factors of the tensor change by a -> 2-a. The first
# depends on the pair, using x only on the fixed slice y = 2.
def val(x: Nat) -> Nat:
  match x:
    case 0n: 0n
    case 1n: 2n
    case 2n: 1n
    case 3n: 0n
    case _: 2n
def left(x: Nat,y: Nat) -> Nat:
  match y:
    case 2n: val(x)
    case z: val(z)
def input(ts: R.Labels) -> S.Vector:
  match ts:
    case x <> +y <> Nil{}: B.pair(B.pos(left(x,y)),B.pos(1n),B.pos(val(y)),B.pos(1n))
    case _: []
def tree() -> T.Tree: P.tree(~(V.leaf(~input)),~(G.point(~hits,~images)),stages())
def stable() -> {P.stable(~(G.point(~hits,~images)),stages()) == True{} : Bool}:
  G.stable(~hits,~images,~B.unchanged,stages(),{==})
def equivariant() ->
  {P.leaves(~(V.leaf(~input)),~(G.point(~hits,~images)),B.action(2n),stages(),[],[]) == True{} : Bool}: {==}
def fixed(+i: Nat,+ks: J.Steps) -> F.Related(i,B.action(2n),ks,tree(),tree()):
  P.fixed(~(V.leaf(~input)),~(G.point(~hits,~images)),stages(),i,B.action(2n),ks,stable(),equivariant())

def den(j: Nat) -> Nat: 2n
def pts(j: Nat) -> C.Points: C.points(~B.back,~B.back,B.cut(),2n,[0n,1n,2n])
def dom(j: Nat) -> R.Labels: R.range(5n)
def ok(j: Nat) -> Bool: W.check(~B.back,~B.back,~B.shift,B.cut(),2n,R.range(5n))
def good(~f: R.Labels -> S.Vector,+j: Nat,+v: V.Test,+ps: C.Points,+ys: R.Labels,h: {ok(j) == True{} : Bool}) ->
  V.Law(~f,den(j),pts(j),dom(j),v,ps,ys):
  U.checked(~f,~B.back,~B.back,~B.shift,2n,[0n,1n,2n],2n,R.range(5n),v,ps,ys,h)
def full() -> S.Vector: Y.ordinary(~input,~dom,2n)
def prove(~f: R.Labels -> S.Vector,+i: Nat,+us: J.Steps,+ks: J.Steps,
          h: Mean.Same(i,us,ks,A.tree(~f,~den,~pts,2n))) ->
  Transfer.Same(Y.ordinary(~f,~dom,2n),i,us,ks):
  A.ordinary(~f,~den,~pts,~dom,~ok,~(good(~f)),2n,i,us,ks,{==},{==},h)

def scale() -> {T.direct(tree()) == L.mix(L.Scale{Bits.encode(4n)},full(),[]) : S.Vector}: {==}
def ordinary(+i: Nat,+ks: J.Steps) -> Transfer.Same(full(),i,B.action(2n) <> ks,ks):
  Transfer.direct(4n,tree(),full(),i,B.action(2n) <> ks,ks,{==},fixed(i,ks),scale())

# On (ab,a,b,1) the first swap sends a to 2b-a, leaving b
# fixed. The second sends a to a+2-2b and b to 2-b. These
# matrices are tested on the joint input, including the b=1 slice.
def first() -> J.Step:
  +o = B.pos(0n)
  +u = B.pos(1n)
  +d = B.pos(2n)
  J.Jet{16n,[[u,Z.num(0n,2n),d,o],[o,Z.num(0n,1n),d,o],[o,o,u,o],[o,o,o,u]]}
def second() -> J.Step:
  +o = B.pos(0n)
  +u = B.pos(1n)
  +d = B.pos(2n)
  J.Jet{48n,[[u,o,Z.num(0n,4n),B.pos(4n)],[o,u,Z.num(0n,2n),d],[o,o,Z.num(0n,1n),d],[o,o,o,u]]}
def stay(j: Nat) -> P.Stage: G.axis(~B.unchanged,j,2n,[0n,1n,2n])
def outer() -> P.Stages: [axis(1n),stay(0n)]
def inner() -> P.Stages: [stay(1n),axis(0n)]
def pair() -> J.Steps: [first(),second()]
def word() ->
  Word.Valid(~(V.leaf(~input)),~(G.point(~hits,~images)),Y.plan(~den,~pts,2n),pair()):
  (outer(),({==},({==},(inner(),({==},({==},{==}))))))
def both(+i: Nat,+ks: J.Steps) -> Transfer.Same(full(),i,Word.prepend(pair(),ks),ks):
  Transfer.direct(4n,tree(),full(),i,Word.prepend(pair(),ks),ks,{==},
    Word.fixed(~(V.leaf(~input)),~(G.point(~hits,~images)),Y.plan(~den,~pts,2n),pair(),i,ks,word()),scale())

# The first coordinate changes from 45 - 0 to 145 - 100.
def before() ->
  ({Q.read(False{},0n,[],full()) == 45n : Nat} & {Q.read(True{},0n,[],full()) == 0n : Nat}):
  ({==},{==})
def after() ->
  ({Q.read(False{},0n,[B.action(2n)],full()) == 145n : Nat} &
   {Q.read(True{},0n,[B.action(2n)],full()) == 100n : Nat}):
  ({==},{==})

def ready(k: J.Step,ls: P.Stages) -> Bool:
  P.ready(~(V.leaf(~input)),~(G.point(~hits,~images)),k,ls)
def bad_weights() -> P.Stage: P.At{1n,2n,[0n,1n,2n],[2n,1n,0n]}
# Adding a-b to the first coordinate is invisible in the total.
# On the route (0,2), however, a=0 and b=1.
def hidden() -> J.Step:
  +o = B.pos(0n)
  +u = B.pos(1n)
  J.Jet{6n,[[u,u,Z.num(0n,1n),o],[o,u,o,o],[o,o,u,o],[o,o,o,u]]}
def missed() -> ({Q.check(J.run([hidden()],full()),full()) == True{} : Bool} &
  {ready(hidden(),[stay(1n),stay(0n)]) == False{} : Bool}):
  ({==},{==})

def tests() -> Bool:
  +k = B.action(2n)
  +xs: R.Labels = [0n,1n,2n]
  +st = stages()
  ready(first(),outer()) && ready(second(),inner()) &&
    Bool.not(ready(first(),inner())) && Bool.not(ready(second(),outer())) &&
    ready(k,st) && G.check(~hits,~B.unchanged,st) &&
    Bool.not(G.check(~hits,~B.shift,st)) &&
    Bool.not(G.check(~hits,~B.unchanged,[bad_weights(),axis(0n)])) &&
    Bool.not(ready(k,[bad_weights(),axis(0n)])) &&
    Bool.not(ready(k,[P.At{1n,2n,xs,[0n,0n,2n]},axis(0n)])) &&
    Bool.not(ready(k,[P.At{1n,1n,xs,[1n,0n,2n]},axis(0n)])) &&
    Bool.not(ready(k,[P.At{1n,2n,xs,xs},axis(0n)])) &&
    Bool.not(ready(B.action(1n),st)) &&
    Bool.not(ready(k,[P.At{1n,0n,[],[]}])) &&
    ready(k,[P.At{1n,1n,[],[]}]) && ready(J.Jet{0n,[]},[]) && Bool.not(ready(k,[]))
def matches() -> Bool:
  +k = B.action(2n)
  +v = full()
  +w = tree()
  tests() && Q.check(v,[B.pos(45n),B.pos(25n),B.pos(25n),B.pos(25n)]) &&
    Q.check(J.run([hidden()],v),v) && Bool.not(ready(hidden(),[stay(1n),stay(0n)])) &&
    Q.check(J.run([k],v),v) && Q.check(J.run(pair(),v),v) &&
    Nat.is_eq(T.value(False{},0n,[],w),180n) && Nat.is_eq(T.value(True{},0n,[],w),0n) &&
    Nat.is_eq(T.value(False{},0n,[k],w),580n) && Nat.is_eq(T.value(True{},0n,[k],w),400n) &&
    Q.check(J.run([k,B.difference()],v),J.run([B.difference()],v))
