import Base
import ../adder/binary.bend as B
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./class_descent.bend as E
import ./jet_chain.bend as J
import ./sign_orbit.bend as C
import ./class_mean.bend as H
import ./rail_balance.bend as D

# The right action of the order-two group on four points.
def flip(g: Nat) -> Nat:
  match g:
    case 0n: 2n
    case 1n: 3n
    case 2n: 0n
    case 3n: 1n
    case 4n+i: 4n+i

def back(+g: Nat) -> {flip(flip(g)) == g : Nat}:
  match g:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n+i: {==}

def move(+k: Nat,+g: Nat) -> Nat:
  match k:
    case 0n: g
    case _: flip(g)

def free() -> {H.covers(~move,2n,2n,4n) == True{} : Bool}: {==}

def rail(+v: Nat,+b: Bool,+i: Nat) -> Nat:
  match b:
    case False{}: 1n+i
    case True{}: i

def sum() -> D.Same(10n,6n,6n,2n):
  H.mean(~Nat,~rail,~move,0n,2n,2n,4n,free(),{==})

# Neither translation is invariant separately. Their signed totals
# are [2,-3,2,-3] at the four points of the middle level.
def seed(g: Nat) -> S.Vector: [C.num(1n,0n)]
def plus(+k: Nat) -> J.Step: J.Jet{Nat.mul(k,k),[[C.num(k,0n)]]}
def minus(+k: Nat) -> J.Step: J.Jet{Nat.mul(k,k),[[C.num(0n,k)]]}

def kernel(x: Nat,j: Nat,g: Nat,h: Nat) -> J.Step:
  match x j h:
    case 0n 0n 0n: plus(3n)
    case 0n 0n 1n: minus(5n)
    case 0n 0n 2n: plus(4n)
    case 0n 0n _: minus(7n)
    case _ 0n 0n: minus(1n)
    case _ 0n 1n: plus(2n)
    case _ 0n 2n: minus(2n)
    case _ 0n _: plus(4n)
    case _ 1n _: minus(1n)
    case _ _ _: minus(1n)

def weights() -> T.Support: [B.encode(1n),B.encode(1n)]
def level(ws: T.Support) -> E.Focus: E.At{[1n],[1n],ws,0n,0n}
def joint(ws: T.Support) -> Bool: E.stable(~seed,~kernel,~move,level(ws),2n,2n)

def full(+n: Nat) -> T.Tree: T.build(~seed,~kernel,[1n,n,1n],weights(),0n,0n)

def accounting() -> D.Same(13n,15n,10n,12n):
  E.descend(~seed,~kernel,~move,level(weights()),2n,2n,4n,free(),{==})

def normalized() -> {D.divide(1n,E.at(0n,full(4n))) == E.at(0n,full(2n)) : C.Atom}:
  E.recover(~seed,~kernel,~move,[1n],[1n],weights(),0n,0n,1n,2n,4n,free(),{==})

def correct() -> {D.divide(1n,E.at(0n,full(4n))) == C.num(0n,1n) : C.Atom}: normalized()

# A nontrivial stabilizer, a missing point and an out-of-range
# image are separate failure modes, even on a constant integrand.
def stuck(+k: Nat,+g: Nat) -> Nat: g
def missing(+k: Nat,+g: Nat) -> Nat:
  match k:
    case 0n: g
    case _: 2n
def outside(+k: Nat,+g: Nat) -> Nat:
  match k:
    case 0n: g
    case _: 3n+g

def individual() -> {joint([B.encode(1n)]) == False{} : Bool}: {==}
def mismatch() -> {joint([B.encode(1n),B.encode(2n)]) == False{} : Bool}: {==}
def stabilizer() -> {H.covers(~stuck,2n,2n,4n) == False{} : Bool}: {==}
def matches() -> Bool:
  H.covers(~move,2n,2n,4n) && joint(weights()) &&
    J.check(1n,T.paths(full(4n))) && J.check(1n,T.paths(full(2n))) &&
    Nat.is_eq(T.read(False{},0n,T.paths(full(4n))),13n) &&
    Nat.is_eq(T.read(True{},0n,T.paths(full(4n))),15n) &&
    Bool.not(joint([B.encode(1n)])) && Bool.not(joint([B.End{},B.encode(1n)])) &&
    Bool.not(joint([B.encode(1n),B.encode(2n)])) &&
    Bool.not(H.covers(~stuck,2n,2n,4n)) && Bool.not(H.covers(~missing,2n,2n,4n)) &&
    Bool.not(H.covers(~outside,2n,2n,4n)) && Bool.not(H.covers(~move,0n,0n,0n))
