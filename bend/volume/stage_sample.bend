import Base
import ../math/positive.bend as A
import ./fixed_point.bend as H
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./cut.bend as K
import ./fixed_sum.bend as F
import ./jet_chain.bend as J
import ./reindex.bend as R
import ./sign_orbit.bend as C
import ./stage_cut.bend as D
import ./unfold.bend as G
import ./unfold_table.bend as W

# The subgroup interchanges two triangles, matching vertices.
# Three coset representatives rotate both triangles together.
# A seventh point is fixed by every action.
def turn(t: Nat) -> Nat:
  match t:
    case 0n: 1n
    case 1n: 2n
    case 2n: 0n
    case 3n: 4n
    case 4n: 5n
    case 5n: 3n
    case 6n+i: 6n+i
def front(k: Nat,t: Nat) -> Nat:
  match k:
    case 0n: t
    case 1n: turn(t)
    case _: turn(turn(t))
def back(k: Nat,t: Nat) -> Nat:
  match k:
    case 0n: t
    case 1n: turn(turn(t))
    case _: turn(t)
def side(k: Nat,t: Nat) -> Nat:
  match k t:
    case 0n x: x
    case _ 0n: 3n
    case _ 1n: 4n
    case _ 2n: 5n
    case _ 3n: 0n
    case _ 4n: 1n
    case _ 5n: 2n
    case _ 6n+x: 6n+x

def domain() -> R.Labels: R.range(7n)
def cut() -> K.Cut: D.cut(~back,~side,3n,2n,domain())
def den() -> Nat: D.denominator(~back,cut(),3n,2n)
def passes(c: K.Cut,d: Nat) -> Bool: D.check(~front,~back,~back,~side,c,2n,d,domain())

# Normalize the generated input once. Keeping the scan out of
# each individual lookup makes the kernel check tractable.
def chosen() -> K.Cut: K.At{3n,[5n,2n,6n]}
def selected() -> {cut() == chosen() : K.Cut}: {==}
def price() -> {den() == 3n : Nat}:
  %Equal.sym(K.Cut,cut(),chosen(),selected()) : {D.denominator(~back,_,3n,2n) == 3n : Nat}
  {==}
def certified() -> {passes(chosen(),3n) == True{} : Bool}: {==}
def automatic() -> {passes(cut(),den()) == True{} : Bool}:
  %Equal.sym(K.Cut,cut(),chosen(),selected()) : {passes(_,den()) == True{} : Bool}
  %Equal.sym(Nat,den(),3n,price()) : {passes(chosen(),_) == True{} : Bool}
  certified()

def proof(~f: Nat -> S.Vector,+b: Bool,+i: Nat,+ks: J.Steps) ->
  D.Unfolded(b,i,ks,3n,3n,W.build(~f,~front,~back,chosen()),Nat.mul(3n,G.total(~f,G.At{b,i,ks},domain()))):
  D.stage(~f,~front,~back,~back,~side,chosen(),2n,3n,domain(),b,i,ks,certified())

# Signed input. Its two components sum to 21 and 7 respectively.
def field(t: Nat) -> S.Vector: [C.num(t,1n)]
def table() -> F.Table: K.take(W.build(~field,~front,~back,chosen()),{==})
def tree() -> T.Tree: F.sum(3n,table())
def extract(+b: Bool,+x: Nat,h: D.Unfolded(b,0n,[],3n,3n,K.Counted{table()},x)) ->
  {T.value(b,0n,[],tree()) == x : Nat}:
  (eq,_) = h
  eq
def positive() -> {T.value(False{},0n,[],tree()) == 63n : Nat}:
  extract(False{},63n,proof(~field,False{},0n,[]))
def negative() -> {T.value(True{},0n,[],tree()) == 21n : Nat}:
  extract(True{},21n,proof(~field,True{},0n,[]))

def run(d: Nat,q: K.Build) -> Bool:
  match q:
    case K.NoTable{}: False{}
    case K.Counted{ys}:
      +t = F.sum(d,ys)
      Nat.is_eq(J.weight(T.paths(t)),7n) && Nat.is_eq(List.length(&2,J.Path,T.paths(t)),3n) &&
        Nat.is_eq(T.value(False{},0n,[],t),63n) && Nat.is_eq(T.value(True{},0n,[],t),21n)
def matches() -> Bool:
  +c = cut()
  +d = D.denominator(~back,c,3n,2n)
  passes(c,d) && Nat.is_eq(d,3n) && Nat.is_eq(D.size(c),3n) &&
    run(d,W.build(~field,~front,~back,c)) &&
    Bool.not(D.check(~back,~back,~back,~side,c,2n,d,domain())) &&
    Bool.not(D.check(~front,~back,~front,~side,c,2n,d,domain())) &&
    Bool.not(D.check(~front,~back,~back,~side,c,2n,d,[0n,1n,2n,3n,4n,5n,5n,6n])) &&
    Bool.not(D.check(~front,~back,~back,~side,c,2n,d,R.range(6n))) &&
    Bool.not(passes(c,D.denominator(~back,c,2n,3n))) &&
    Bool.not(passes(c,D.denominator(~back,c,3n,0n))) &&
    Bool.not(passes(K.At{3n,[5n,1n,6n]},3n)) &&
    Bool.not(passes(K.At{3n,[5n,5n,2n,6n]},3n))

# Six is fixed by the three rotations. Modulo 3 the inverse of
# 2 is 2, so even changing the chosen cut cannot make 2^e work.
def no_dyadic(+xs: R.Labels,+e: Nat) ->
  {passes(K.At{3n,xs},A.repeat(2n,e)) == False{} : Bool}:
  +c: K.Cut = K.At{3n,xs}
  +d = A.repeat(2n,e)
  +q = G.charts(~front,~back,xs,domain(),3n)
  +v = K.covered(~back,~back,c,d,domain())
  +u = W.check(~front,~back,~back,c,d,domain())
  H.fail(D.stable(~side,xs,2n),D.pays(~back,c,d) && u,
    H.fail(D.pays(~back,c,d),u,
      H.fail(Nat.is_le(1n,d),q && v,
        H.fail(q,v,
          %Equal.sym(Bool,K.check(~back,~back,c,d,6n),False{},
            H.blocked(~back,~back,6n,1n,xs,2n,e,({==},({==},({==},{==}))),(2n,1n,{==}))) :
            {(_ && K.covered(~back,~back,c,d,R.range(6n))) == False{} : Bool}
          {==}))))
