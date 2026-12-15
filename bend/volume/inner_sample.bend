import Base
import ../math/weyl_word.bend as Y
import ./branch_sum.bend as S
import ./linear_test.bend as Q
import ./energy_sample.bend as X
import ./phase_gaussian.bend as A
import ./sign_orbit.bend as Z
import ./weyl_energy.bend as D
import ./weyl_field.bend as G
import ./weyl_gaussian.bend as H
import ./weyl_inner.bend as I
import ./weyl_sample.bend as T

# At i the first block of v vanishes. At position one the
# values are 1-i and -2+3i. Their Hermitian product is -5+i.
def v() -> S.Vector:
  [T.u(),T.o(),T.u(),Z.num(2n,0n),T.n(),T.u(),T.o(),T.o(),T.o(),T.o(),T.o(),T.o()]
def w() -> S.Vector:
  [T.o(),T.o(),T.o(),T.n(),Z.num(3n,0n),T.u(),T.o(),T.o(),T.o(),T.o(),T.o(),T.o()]
def a() -> G.Field: G.Plain{v()}
def b() -> G.Field: G.Plain{w()}
def move() -> Y.Moves: T.xz()
def x() -> G.Field: G.apply(move(),a())
def y() -> G.Field: G.apply(move(),b())
def missed() -> G.Field: G.apply([T.x()],b())
def same() -> {H.inner(1n,x(),y()) == H.inner(1n,a(),b()) : Z.Point}:
  H.exact(move(),a(),b())
def start() -> {H.inner(1n,a(),b()) == Z.point(0n,5n,1n,0n) : Z.Point}: {==}
def swap() -> {H.inner(1n,b(),a()) == Z.point(0n,5n,0n,1n) : Z.Point}: {==}
def changed() -> {H.inner(1n,x(),missed()) == Z.point(1n,0n,5n,0n) : Z.Point}: {==}
def length() -> {H.norm(1n,x()) == 2n : Nat}: H.invariant(move(),a())
def still() -> {H.norm(1n,missed()) == 13n : Nat}: H.invariant([T.x()],b())
def alone() -> G.Field: G.Plain{X.even()}
def vanishes() -> ({G.energy(A.p(),0n,alone()) == 8n : Nat} & {H.norm(0n,alone()) == 0n : Nat}):
  ({==},{==})

def matrix(+s: S.Vector) -> G.Field: G.Plain{D.apply(A.p(),move(),s)}
def dense(+l: Nat,+r: Nat) ->
  {I.inner(A.p(),1n,matrix(v()),matrix(w()),l,r) == I.inner(A.p(),1n,a(),b(),l,r) : Z.Atom}:
  I.certified(A.p(),Y.collect(move()),a(),b(),matrix(v()),matrix(w()),l,r,{==},{==})

def point(t: Z.Point,x: Z.Atom,y: Z.Atom) -> Bool:
  match t:
    case Z.At{c,d}: Q.equal(c,x) && Q.equal(d,y)
def matches() -> Bool:
  +p = A.p()
  +m = move()
  +n = Z.num(0n,5n)
  +s: G.Field = G.Plain{T.seed()}
  +t: G.Field = G.Plain{T.first()}
  D.verify(p,m,v()) && D.verify(p,m,w()) &&
    Bool.not(D.valid(p,Y.collect(m),w(),D.apply(p,[T.x()],w()))) &&
    point(H.inner(1n,matrix(v()),matrix(w())),n,T.u()) &&
    point(H.inner(1n,x(),y()),n,T.u()) && point(H.inner(1n,b(),a()),n,T.n()) &&
    point(H.inner(1n,x(),missed()),T.u(),Z.num(5n,0n)) &&
    Nat.is_eq(H.norm(1n,x()),2n) && Nat.is_eq(H.norm(1n,y()),13n) && Nat.is_eq(H.norm(1n,missed()),13n) &&
    Nat.is_eq(G.energy(p,0n,alone()),8n) && Nat.is_eq(H.norm(0n,alone()),0n) &&
    Q.equal(I.inner(T.p(),1n,s,t,1n,2n),T.u()) &&
    Q.equal(I.inner(T.p(),1n,t,s,2n,1n),T.u()) &&
    Q.equal(I.inner(T.p(),1n,G.apply(T.loop(),s),G.apply(T.loop(),t),1n,2n),T.u())

def first() -> {D.accepts(T.p(),1n,X.moves(),T.seed()) == True{} : Bool}: {==}
def second() -> {D.accepts(T.p(),1n,X.moves(),X.multi()) == True{} : Bool}: {==}
def chain(+l: Nat,+r: Nat) ->
  {I.form(T.p(),1n,D.run(T.p(),X.moves(),T.seed()),D.run(T.p(),X.moves(),X.multi()),l,r) ==
   I.form(T.p(),1n,T.seed(),X.multi(),l,r) : Z.Atom}:
  I.chain(T.p(),1n,X.moves(),T.seed(),X.multi(),l,r,first(),second())
