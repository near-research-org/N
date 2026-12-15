import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/positive.bend as N
import ../math/radix.bend as X
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./combine.bend as C
import ./cut.bend as K
import ./jet_chain.bend as J
import ./level_image.bend as I
import ./level_one.bend as O
import ./level_plan.bend as L
import ./linear_test.bend as Q
import ./multi_cut.bend as Y
import ./plan_power.bend as W
import ./reindex.bend as R
import ./sign_orbit.bend as Sign
import ./stage_cut.bend as D
import ./stage_sample.bend as A
import ./tuple.bend as V
import ./tuple_cut.bend as U
import ./unfold_table.bend as Table

# GL(2,F_2) on the two triangles of stage_sample. Use natural lifts
# until packing. Left multiplication by [[0,1],[1,1]] has order three
# after reduction. Right multiplication by [[0,1],[1,0]] swaps columns.
def base() -> B.Bits: B.encode(1n)
def left(xs: X.Digits) -> X.Digits:
  match xs:
    case +a <> +b <> +c <> +d <> Nil{}: [c,d,B.add(a,c),B.add(b,d)]
    case _: []
def right(xs: X.Digits) -> X.Digits:
  match xs:
    case a <> b <> c <> d <> Nil{}: [b,a,d,c]
    case _: []
def identity() -> X.Digits: [B.encode(1n),B.End{},B.End{},B.encode(1n)]
def matrix(j: Nat,x: Nat) -> X.Digits:
  match j x:
    case 0n 0n: identity()
    case 0n 1n: left(identity())
    case 0n 2n: left(left(identity()))
    case 0n 3n: right(identity())
    case 0n 4n: right(left(identity()))
    case 0n 5n: right(left(left(identity())))
    case _ _: []

def agree(+x: Nat) -> Bool:
  +a = matrix(0n,x)
  Nat.is_eq(X.code(base(),left(a)),X.code(base(),matrix(0n,A.turn(x)))) &&
    Nat.is_eq(X.code(base(),right(a)),X.code(base(),matrix(0n,A.side(1n,x))))

def action(xs: R.Labels) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> tail: agree(x) && action(tail)
def images(xs: R.Labels) -> R.Labels:
  match xs:
    case Nil{}: []
    case x <> tail: X.code(base(),matrix(0n,x)) <> images(tail)

# Determinant over F_2. Enumerate all sixteen possibilities only in
# this example, as a check independent of the orbit construction.
def invertible(xs: R.Labels) -> Bool:
  match xs:
    case a <> b <> c <> d <> Nil{}: Bool.not(Nat.is_eq(Nat.mul(a,d),Nat.mul(b,c)))
    case _: False{}
def keep(ok: Bool,x: Nat,xs: R.Labels) -> R.Labels:
  match ok:
    case True{}: x <> xs
    case False{}: xs
def units(n: Nat) -> R.Labels:
  match n:
    case 0n: []
    case 1n++j: keep(invertible(X.unpack(base(),4n,B.encode(j))),j,units(j))

def labels() -> R.Labels: R.range(6n)
def group() -> {R.perm(images(labels()),units(16n)) == True{} : Bool}: {==}
def actions() -> {action(labels()) == True{} : Bool}: {==}
def cut() -> K.Cut: K.At{3n,[5n,2n]}
def selected() -> {D.cut(~A.back,~A.side,3n,2n,labels()) == cut() : K.Cut}: {==}
def stable() -> {D.check(~A.front,~A.back,~A.back,~A.side,cut(),2n,1n,labels()) == True{} : Bool}: {==}

def den(j: Nat) -> Nat: 1n
def pts(j: Nat) -> C.Points: C.points(~A.front,~A.back,cut(),3n,[5n,2n])
def dom(j: Nat) -> R.Labels: labels()
def ok(j: Nat) -> Bool: Table.check(~A.front,~A.back,~A.back,cut(),1n,labels())
def good(~f: R.Labels -> S.Vector,+j: Nat,+v: V.Test,+ps: C.Points,+ys: R.Labels,h: {ok(j) == True{} : Bool}) ->
  V.Law(~f,den(j),pts(j),dom(j),v,ps,ys):
  U.checked(~f,~A.front,~A.back,~A.back,3n,[5n,2n],1n,labels(),v,ps,ys,h)
def plan() -> C.Plan: Y.plan(~den,~pts,1n)
def divisors() -> W.Entries: [W.At{0n,1n}]
def flat(~f: R.Labels -> S.Vector) -> T.Tree: C.flat(~(V.leaf(~f)),plan())

def unscaled(~f: R.Labels -> S.Vector,+b: Bool,+i: Nat,+ks: J.Steps) ->
  {T.value(b,i,ks,flat(~f)) == Q.read(b,i,ks,Y.ordinary(~f,~dom,1n)) : Nat}:
  O.raw(plan(),divisors(),T.value(b,i,ks,flat(~f)),Q.read(b,i,ks,Y.ordinary(~f,~dom,1n)),{==},
    Y.unfold(~f,~den,~pts,~dom,~ok,~(good(~f)),1n,b,i,ks,{==}))

def total(~f: R.Labels -> S.Vector) -> {J.weight(T.paths(flat(~f))) == 2n : Nat}:
  O.weight(~(V.leaf(~f)),plan(),divisors(),{==},{==})
def checked() -> {L.check(~matrix,N.power(base(),1n),2n,10n,plan()) == True{} : Bool}: {==}
def sharp(~f: R.Labels -> S.Vector) -> M.Le(J.weight(T.paths(flat(~f))),16n):
  L.sharp(~(V.leaf(~f)),~matrix,base(),1n,2n,10n,plan(),{==},checked())
def uniform(~f: R.Labels -> S.Vector,+m: Nat,h: M.Le(1n,m)) ->
  M.Le(J.weight(T.paths(flat(~f))),O.cut_bound(base(),1n,2n,m)):
  %N.one(O.cut_bound(base(),1n,2n,m)) : M.Le(J.weight(T.paths(flat(~f))),_)
  O.bound(~(V.leaf(~f)),~matrix,base(),1n,2n,m,plan(),divisors(),{==},{==},checked(),h)

# At 5 use a different integer lift of the matrix at 2. The list
# lengths and all weights still pass, but the residue codes now collide.
def alias(j: Nat,x: Nat) -> X.Digits:
  match j x:
    case 0n 5n: [B.encode(3n),B.encode(1n),B.encode(1n),B.End{}]
    case a b: matrix(a,b)
def collision() ->
  {X.reduced(base(),alias(0n,5n)) == X.reduced(base(),matrix(0n,2n)) : R.Labels}:
  X.same(base(),alias(0n,5n),matrix(0n,2n),{==},{==})
def reject() -> {L.check(~alias,base(),2n,10n,plan()) == False{} : Bool}: {==}

# Independent test of the varying-rank count. Use a singleton inner
# cut and the two matrices above in the outer cut, with g = f = 2.
def inner() -> C.Layer: C.Cut{1n,[C.At{0n,1n,[0n]}]}
def outer() -> C.Layer: C.Cut{1n,pts(0n)}
def ranked(j: Nat,x: Nat) -> X.Digits:
  match j:
    case 0n: [B.encode(1n)]
    case _: matrix(0n,x)
def two(~f: C.Points -> S.Vector) ->
  M.Le(J.weight(T.paths(C.flat(~f,[outer(),inner()]))),1024n):
  L.sharp(~f,~ranked,base(),2n,1n,1n,[outer(),inner()],{==},{==})

def field(ts: R.Labels) -> S.Vector:
  match ts:
    case x <> Nil{}: [Sign.num(X.code(base(),matrix(0n,x)),1n)]
    case _: []
def matches() -> Bool:
  +s = flat(~field)
  +xs = pts(0n)
  +p = N.power(base(),2n)
  L.check(~ranked,p,1n,1n,[outer(),inner()]) && Bool.not(L.check(~ranked,p,1n,1n,[inner(),outer()])) &&
    R.perm(images(labels()),units(16n)) && action(labels()) &&
    D.check(~A.front,~A.back,~A.back,~A.side,D.cut(~A.back,~A.side,3n,2n,labels()),2n,1n,labels()) &&
    L.check(~matrix,base(),2n,10n,plan()) && Bool.not(L.check(~alias,base(),2n,10n,plan())) &&
    Bool.not(I.check(~matrix,base(),0n,1n,xs)) && Bool.not(I.check(~matrix,base(),0n,3n,xs)) &&
    Nat.is_eq(J.weight(T.paths(s)),2n) &&
    Nat.is_eq(T.value(False{},0n,[],s),60n) && Nat.is_eq(T.value(True{},0n,[],s),6n) &&
    Nat.is_eq(Q.read(False{},0n,[],Y.ordinary(~field,~dom,1n)),60n) &&
    Nat.is_eq(Q.read(True{},0n,[],Y.ordinary(~field,~dom,1n)),6n)
