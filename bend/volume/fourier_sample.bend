import Base
import ../adder/proof.bend as P
import ../adder/binary.bend as B
import ../math/character_basis.bend as Basis
import ../math/cyclic.bend as C
import ../math/dual.bend as D
import ../math/fourier.bend as F
import ../math/pairing.bend as V
import ../math/probe_sum.bend as T
import ../math/weyl.bend as W
import ./fourier_sum.bend as S
import ./phase_distance.bend as E
import ./sign_orbit.bend as Z

def p() -> B.Bits: B.encode(2n)
def weights() -> V.Vec: [2n,1n]
def x() -> V.Vec: [1n,2n]
def y() -> V.Vec: [1n,1n]

# Supply an additive exponent using noncanonical representatives.
def f(+v: V.Vec) -> Nat: V.dot([5n,4n],v)
def add(+u: V.Vec,+v: V.Vec) ->
  {C.red(p(),f(V.plus(u,v))) == C.red(p(),Nat.add(f(u),f(v))) : Nat}:
  Basis.linear(p(),[5n,4n],u,v)
def recovered() -> {Basis.weights(~f,p(),2n,0n) == weights() : V.Vec}: {==}
def actuate(+a: Nat) ->
  {W.act(p(),D.move(weights(),[1n,2n]),W.At{x(),a}) ==
   W.At{x(),C.red(p(),Nat.add(f(D.times([1n,2n],x())),a))} : W.State}:
  D.realise(~f,~p(),~add,[1n,2n],x(),a)

# At x the signal is 3 + 2z - z^2 = 4 + 3z, at y it is 7z^2.
def plus() -> S.Pulses:
  S.Pulse{x(),0n,3n,S.Pulse{[4n,5n],4n,2n,S.Pulse{y(),2n,7n,S.Empty{}}}}
def minus() -> S.Pulses: S.Pulse{x(),2n,1n,S.Empty{}}
def read(w: V.Vec,v: V.Vec,i: Nat) -> Z.Atom: S.invert(p(),w,v,plus(),minus(),i)
def first() -> {read(weights(),x(),0n) == Z.num(36n,0n) : Z.Atom}:
  S.inversion(p(),weights(),x(),plus(),minus(),0n,{==},{==},{==},{==})
def second() -> {read(weights(),x(),1n) == Z.num(27n,0n) : Z.Atom}:
  S.inversion(p(),weights(),x(),plus(),minus(),1n,{==},{==},{==},{==})
def zero() -> {read(weights(),[0n,0n],1n) == Z.num(0n,0n) : Z.Atom}:
  S.inversion(p(),weights(),[0n,0n],plus(),minus(),1n,{==},{==},{==},{==})

def accepted() -> {S.checked(p(),weights(),x(),plus(),minus(),0n) == Some{Z.num(36n,0n)} : Maybe<Z.Atom>}:
  S.sound(p(),weights(),x(),plus(),minus(),0n,{==})
def rejected() -> {S.checked(p(),[2n,0n],x(),plus(),minus(),0n) == None{} : Maybe<Z.Atom>}: {==}
def omitted() -> {S.checked(p(),weights(),x(),plus(),minus(),2n) == None{} : Maybe<Z.Atom>}: {==}
def trivial() -> {F.field(B.End{}) == False{} : Bool}: {==}

# The two positions differ only in the digit that has lost its
# weight. Every probe of their difference leaves the phase alone.
def zero_dot(+j: V.Vec) -> {V.dot([0n,0n],j) == 0n : Nat}:
  match j:
    case Nil{}: {==}
    case _ <> Nil{}: {==}
    case _ <> _ <> _: {==}
def alias(+j: V.Vec,+a: Nat) ->
  {T.exponent(W.act(p(),D.move([2n,0n],j),W.At{D.delta(p(),x(),y()),a})) == C.red(p(),a) : Nat}:
  +w: V.Vec = [2n,0n]
  +m = W.act(p(),D.move(w,j),W.At{D.delta(p(),x(),y()),a})
  %P.zero(a) : {T.exponent(m) == C.red(p(),_) : Nat}
  %zero_dot(j) : {T.exponent(m) == C.red(p(),Nat.add(a,_)) : Nat}
  %D.probe(p(),w,j,x(),y(),a) : {T.exponent(m) == T.exponent(_) : Nat}
  {==}

def missing() -> {S.valid(p(),[2n,0n],x(),plus()) == False{} : Bool}: {==}
def short() -> {S.valid(p(),[2n],x(),plus()) == False{} : Bool}: {==}
def composite() -> {F.field(B.encode(3n)) == False{} : Bool}: {==}
def other_prime() -> {F.field(B.encode(4n)) == True{} : Bool}: {==}

def matches() -> Bool:
  +w = weights()
  +bad: V.Vec = [2n,0n]
  +q = B.encode(3n)
  E.same(read(w,x(),0n),Z.num(36n,0n)) && E.same(read(w,x(),1n),Z.num(27n,0n)) &&
    E.same(read(w,y(),0n),Z.num(0n,63n)) && E.same(read(w,y(),1n),Z.num(0n,63n)) &&
    E.same(read(w,[0n,0n],0n),Z.num(0n,0n)) &&
    E.same(read(bad,x(),0n),Z.num(0n,27n)) && E.same(read(bad,x(),1n),Z.num(0n,36n)) &&
    E.same(read(bad,y(),0n),read(bad,x(),0n)) && E.same(read(bad,y(),1n),read(bad,x(),1n)) &&
    Nat.is_eq(S.kernel(q,[1n],[2n],[0n],0n,0n),2n) &&
    Nat.is_eq(S.kernel(q,[1n],[2n],[0n],0n,2n),2n) &&
    Nat.is_eq(S.kernel(q,[1n],[2n],[0n],0n,3n),0n) &&
    Bool.not(F.ready(q,[2n])) && F.ready(q,[2n,3n,0n])
