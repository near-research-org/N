import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/positive.bend as N
import ../math/radix.bend as X
import ../math/rational.bend as Q
import ../math/reduce_again.bend as W
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./class_set.bend as E
import ./combine.bend as C
import ./jet_chain.bend as J
import ./level_fiber.bend as F
import ./level_image.bend as I
import ./level_one.bend as O
import ./level_plan.bend as L
import ./level_sample.bend as Six
import ./level_scan.bend as G
import ./level_section.bend as H
import ./reindex.bend as R
import ./stage_sample.bend as A
import ./tuple.bend as V

# GL(2,Z/6) acts on the nonzero vectors modulo two and the
# nonzero determinants modulo three. Observe the image of (e1,1).
def two() -> B.Bits: B.encode(1n)
def three() -> B.Bits: B.encode(2n)
def base() -> B.Bits: Q.combine(two(),three())
def modulus() -> B.Bits: W.common(two(),three(),0n)

def det(ys: R.Labels) -> Nat:
  match ys:
    case a <> b <> c <> d <> Nil{}:
      X.digit(B.encode(Nat.add(Nat.mul(a,d),Nat.mul(2n,Nat.mul(b,c)))),three())
    case _: 0n
def label(first: Nat,second: Nat,sign: Nat) -> Nat:
  match first second sign:
    case 1n 0n 1n: 0n
    case 0n 1n 1n: 1n
    case 1n 1n 1n: 2n
    case 1n 0n 2n: 3n
    case 0n 1n 2n: 4n
    case 1n 1n 2n: 5n
    case _ _ _: 6n
def observe(j: Nat,xs: R.Labels,ys: R.Labels) -> Nat:
  match xs:
    case a <> _ <> c <> _ <> Nil{}: label(a,c,det(ys))
    case _: 6n
def action(j: Nat,ys: R.Labels) -> Nat: H.local(~observe,~(two()),~(three()),j,ys)
def point(+w: X.Digits) -> Nat: observe(0n,X.reduced(two(),w),X.reduced(three(),w))
def descends(+w: X.Digits) -> {H.key(~action,modulus(),0n,w) == point(w) : Nat}:
  H.descend(~observe,~(two()),~(three()),0n,0n,w)

def row(a: Nat,b: Nat,c: Nat,d: Nat) -> X.Digits: [B.encode(a),B.encode(b),B.encode(c),B.encode(d)]
def turn(xs: X.Digits) -> X.Digits:
  match xs:
    case a <> b <> +c <> +d <> Nil{}: [B.mul(B.encode(5n),c),B.mul(B.encode(5n),d),B.add(a,c),B.add(b,d)]
    case _: []
def flip(xs: X.Digits) -> X.Digits:
  match xs:
    case a <> b <> c <> d <> Nil{}: [a,b,B.mul(B.encode(5n),c),B.mul(B.encode(5n),d)]
    case _: []
def unit(+w: X.Digits) -> Bool:
  Six.invertible(X.reduced(two(),w)) && Nat.is_le(1n,det(X.reduced(three(),w)))
def moves(+w: X.Digits) -> Bool:
  +x = point(w)
  Nat.is_eq(point(turn(w)),A.turn(x)) && Nat.is_eq(point(flip(w)),A.side(1n,x))
def verify(rs: F.Lifts) -> Bool:
  match rs:
    case Nil{}: True{}
    case +w <> tail: unit(w) && moves(w) && verify(tail)

# The first two lifts duplicate classes 5 and 2. The first differs
# by a multiple of six. The second differs by a column operation.
def source(j: Nat) -> F.Lifts:
  match j:
    case 0n:
      [row(11n,5n,5n,0n),row(5n,10n,1n,7n),
       row(5n,5n,5n,0n),row(0n,5n,5n,5n),row(1n,0n,0n,5n),
       row(5n,5n,1n,0n),row(0n,5n,1n,1n),row(1n,0n,0n,1n)]
    case _: []
def domain() -> R.Labels: E.classes(F.keys(~action,modulus(),0n,source(0n)))
def classes() -> {domain() == R.range(6n) : R.Labels}: {==}
def permitted() -> {verify(source(0n)) == True{} : Bool}: {==}

def points(ts: R.Labels) -> C.Points: G.points(~A.front,~A.back,~A.side,3n,2n,ts)
def chosen() -> {points(domain()) == Six.pts(0n) : C.Points}:
  %Equal.sym(R.Labels,domain(),R.range(6n),classes()) : {points(_) == Six.pts(0n) : C.Points}
  {==}
def representative(j: Nat,x: Nat) -> X.Digits:
  F.matrix(~source,~action,~(modulus()),j,x)
def available() -> {G.ready(~source,~action,~A.side,modulus(),0n,2n,2n,domain()) == True{} : Bool}:
  %Equal.sym(R.Labels,domain(),R.range(6n),classes()) :
    {G.ready(~source,~action,~A.side,modulus(),0n,2n,2n,_) == True{} : Bool}
  {==}

# Discharge the old index check using closure and the orbit scan.
def section() -> {H.valid(~representative,~action,modulus(),2n,10n,Six.plan()) == True{} : Bool}:
  %chosen() : {H.valid(~representative,~action,modulus(),2n,10n,[C.Cut{1n,_}]) == True{} : Bool}
  G.extend(~source,~action,~(modulus()),~A.front,~A.back,~A.side,2n,10n,3n,2n,domain(),1n,[],available(),{==})
def checked() -> {L.check(~representative,modulus(),2n,10n,Six.plan()) == True{} : Bool}:
  H.plan(~representative,~action,modulus(),2n,10n,Six.plan(),section())
def uniform(~f: R.Labels -> S.Vector,+m: Nat,h: M.Le(1n,m)) ->
  M.Le(J.weight(T.paths(Six.flat(~f))),O.cut_bound(base(),1n,2n,m)):
  %N.one(O.cut_bound(base(),1n,2n,m)) : M.Le(J.weight(T.paths(Six.flat(~f))),_)
  O.bound(~(V.leaf(~f)),~representative,base(),1n,2n,m,Six.plan(),Six.divisors(),{==},{==},checked(),h)

def congruent(+w: X.Digits,+v: X.Digits,len: {X.width(w) == X.width(v) : Nat},
              h: {X.code(modulus(),w) == X.code(modulus(),v) : Nat}) ->
  {point(w) == point(v) : Nat}:
  %descends(w) : {_ == point(v) : Nat}
  %descends(v) : {H.key(~action,modulus(),0n,w) == _ : Nat}
  Equal.cong(R.Labels,Nat,z => action(0n,z),X.reduced(modulus(),w),X.reduced(modulus(),v),
    X.same(modulus(),w,v,len,h))

# A^{-1}B fixes e1 modulo 2 iff its first column is (1,0).
# Every unit modulo 3 is its own inverse. The stabilizer requires
# the determinant of A^{-1}B to reduce to one there.
def dot(x: Nat,y: Nat,u: Nat,v: Nat) -> Nat:
  X.digit(B.encode(Nat.add(Nat.mul(x,u),Nat.mul(y,v))),two())
def same(a: Bool,b: Bool) -> Bool:
  match a:
    case True{}: b
    case False{}: Bool.not(b)
def relation(x: R.Labels,y: R.Labels,+u: Nat,+v: Nat) -> Bool:
  match x y:
    case +a <> b <> +c <> d <> Nil{} +e <> _ <> +g <> _ <> Nil{}:
      same(Nat.is_eq(label(a,c,u),label(e,g,v)),
        Nat.is_eq(dot(d,b,e,g),1n) && Nat.is_eq(dot(c,a,e,g),0n) &&
        Nat.is_eq(X.digit(B.encode(Nat.mul(u,v)),three()),1n))
    case _ _: False{}
def pair(+x: R.Labels,+y: R.Labels) -> Bool:
  relation(x,y,1n,1n) && relation(x,y,1n,2n) && relation(x,y,2n,1n) && relation(x,y,2n,2n)

def compare(+x: R.Labels,ys: R.Labels) -> Bool:
  match ys:
    case Nil{}: True{}
    case y <> tail: pair(x,X.unpack(two(),4n,B.encode(y))) && compare(x,tail)
def cosets(xs: R.Labels,+ys: R.Labels) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> tail: compare(X.unpack(two(),4n,B.encode(x)),ys) && cosets(tail,ys)
def stabilizer() -> {cosets(Six.units(16n),Six.units(16n)) == True{} : Bool}: {==}

# Runtime cross-check on all 6^4 matrices. Enumerate the entries
# directly, independently of the list of representatives above.
def include(ok: Bool,w: X.Digits,rs: F.Lifts) -> F.Lifts:
  match ok:
    case True{}: w <> rs
    case False{}: rs
def enumerate(+n: Nat,+w: X.Digits,ys: R.Labels,tail: F.Lifts) -> F.Lifts:
  match n ys:
    case 0n _: include(unit(w),w,tail)
    case 1n+i Nil{}: tail
    case 1n++i y <> rest:
      enumerate(i,B.encode(y) <> w,R.range(6n),enumerate(1n+i,w,rest,tail))
def bit(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n
def census(+x: Nat,ys: R.Labels) -> Nat:
  match ys:
    case Nil{}: 0n
    case y <> tail: Nat.add(bit(Nat.is_eq(x,y)),census(x,tail))
def sizes(xs: R.Labels,+ys: R.Labels) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> tail: Nat.is_eq(census(x,ys),48n) && sizes(tail,ys)

def missing(j: Nat) -> F.Lifts:
  [row(5n,5n,1n,0n),row(0n,5n,1n,1n),row(1n,0n,0n,1n)]
def matches() -> Bool:
  +rs = enumerate(4n,[],R.range(6n),[])
  +ys = F.keys(~action,modulus(),0n,rs)
  +n = List.length(&2,X.Digits,rs)
  Nat.is_eq(n,288n) && sizes(R.range(6n),ys) &&
    R.perm(E.classes(ys),domain()) && verify(rs) &&
    cosets(Six.units(16n),Six.units(16n)) &&
    G.ready(~source,~action,~A.side,modulus(),0n,2n,2n,domain()) &&
    Bool.not(G.ready(~missing,~action,~A.side,modulus(),0n,2n,2n,R.range(3n))) &&
    I.check(~representative,modulus(),0n,2n,points(domain())) &&
    Nat.is_eq(X.code(modulus(),representative(0n,5n)),215n) &&
    Nat.is_eq(X.code(modulus(),representative(0n,2n)),281n)
