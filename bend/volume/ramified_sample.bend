import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/character.bend as Hit
import ../math/products.bend as Product
import ../math/cyclic.bend as C
import ../math/cyclic_pair.bend as D
import ../math/fourier.bend as F
import ../math/last_axis.bend as Axis
import ../math/pairing.bend as V
import ../math/ramified.bend as A
import ../math/split_lift.bend as K
import ../math/unit_support.bend as U
import ./fourier_lift.bend as H
import ./fourier_sum.bend as S
import ./phase_distance.bend as E
import ./ramified_sum.bend as R
import ./sign_orbit.bend as Z
import ./unit_lift.bend as L

def p() -> B.Bits: B.encode(2n)
def us() -> V.Vec: [2n,2n]
def w() -> V.Vec: [1n,1n]
def upper() -> K.Upper: [[1n,2n],[2n,0n]]
def seed() -> S.Pulses:
  S.Pulse{[1n,2n],1n,1n,S.Pulse{[1n,1n],0n,2n,S.Pulse{[3n,2n],0n,5n,S.Pulse{[2n,0n],1n,4n,S.Empty{}}}}}
def output(mode: Bool,i: Nat) -> Z.Atom:
  R.read(mode,p(),us(),w(),upper(),seed(),i)

def every_power(+i: Nat) -> {output(False{},i) == output(True{},i) : Z.Atom}:
  R.exact(p(),us(),w(),upper(),seed(),i,{==},{==})

# Nonunit contributions are present on both sides of the difference.
def positive() -> {R.fiber(p(),us(),w(),[0n,2n],seed(),2n,False{}) == 5n : Nat}: {==}
def negative() -> {R.fiber(p(),us(),w(),[0n,2n],seed(),2n,True{}) == 5n : Nat}: {==}
def second_place() -> {R.fiber(p(),us(),w(),[2n,0n],seed(),0n,True{}) == 4n : Nat}: {==}

def columns() ->
  {K.image(p(),[1n,2n],upper()) == [Axis.At{[1n,2n],1n},Axis.At{[2n,0n],2n}] : K.Column}:
  K.complete(p(),[1n,2n],upper(),{==})

# A nonunit scalar maps a nonzero entry to zero. The omitted
# term has weight -1. The full answer is z-1, the unit sum is z.
def bad(mode: Bool,i: Nat) -> Z.Atom:
  R.read(mode,p(),[0n],[1n],[[2n]],S.Pulse{[1n],0n,1n,S.Empty{}},i)
def reject() -> {A.allowed(p(),[0n]) == False{} : Bool}: {==}
def lost() -> {bad(False{},0n) == Z.num(0n,1n) : Z.Atom}: {==}
def wrong() -> {bad(True{},0n) == Z.num(0n,0n) : Z.Atom}: {==}

# Rank one over the ternary field. The scalar 2 acts by negation.
# phi=2 is the difference of 1 and its image. The datum at t is
# multiplication by t, and the two diagonal maps are identities.
def id(x: Nat) -> Nat: x
def coeff(t: V.Vec,v: Nat) -> Nat:
  match t:
    case Nil{}: 0n
    case a <> _: C.red(p(),Nat.mul(a,v))
def test(y: K.Column,v: Nat) -> Nat: coeff(K.corner(y),v)
def action(q: B.Bits,t: V.Vec,y: K.Upper,v: Nat) -> Nat: coeff(D.reduce(q,t),v)
def ok(q: B.Bits,t: V.Vec,y: K.Upper) -> Bool:
  match t y:
    case _ <> Nil{} Nil{}: Nat.is_eq(B.value(q),2n)
    case _ _: False{}
def equiv(+q: B.Bits,+t: V.Vec,+y: K.Upper,+v: Nat,valid: {ok(q,t,y) == True{} : Bool},
          h: {U.units(q,t) == True{} : Bool}) ->
  {test(K.image(q,t,y),v) == action(q,t,y,v) : Nat}:
  %K.projection(q,t,y) : {test(K.image(q,t,y),v) == coeff(_,v) : Nat}
  %K.complete(q,t,y,h) : {test(K.image(q,t,y),v) == test(_,v) : Nat}
  {==}
def diagonal(+v: Nat) -> {id(id(v)) == id(id(v)) : Nat}: {==}
def transfer() -> H.Both(Nat,coeff([2n],2n),1n,1n):
  H.transfer(~Nat,~Nat,~Nat.add,~ok,~test,~test,~action,~action,~id,~id,~id,~id,~id,~equiv,~equiv,~diagonal,
    p(),[2n],2n,0n,[[]],coeff([2n],2n),{==},{==},({==},{==}))

def scalar(i: Nat,u: Nat,v: Nat) -> Nat:
  match i:
    case 0n: C.red(p(),Nat.mul(u,v))
    case 1n+_: v
def minus(a: Nat,b: Nat) -> Nat: C.red(p(),Nat.add(a,Nat.mul(2n,b)))

def ram(+i: Nat,h: M.Le(1n+i,1n)) ->
  &u:Nat -> &v:Nat -> ({F.unit(p(),u) == True{} : Bool} & {2n == minus(v,scalar(i,u,v)) : Nat}):
  match i:
    case 0n: (2n,1n,{==},{==})
    case 1n++j:
      M.impossible((&u:Nat -> &v:Nat -> ({F.unit(p(),u) == True{} : Bool} &
        {2n == minus(v,scalar(1n+j,u,v)) : Nat})),h)

def linear(+a: Nat,+b: Nat,h: {coeff([0n],b) == coeff([0n],a) : Nat}) ->
  {coeff([0n],minus(a,b)) == 0n : Nat}: {==}
def invariant(+i: Nat,+u: Nat,+v: Nat,h: {F.unit(p(),u) == True{} : Bool},s: L.Invariant(p(),i,u,[0n])) ->
  {coeff([0n],scalar(i,u,v)) == coeff([0n],v) : Nat}: {==}
def equal_two(+x: Nat,h: {(F.one_at(Hit.hit(x,2n)) && True{}) == True{} : Bool}) ->
  {x == 2n : Nat}:
  match x:
    case 0n: M.impossible({0n == 2n : Nat},h)
    case 1n: M.impossible({1n == 2n : Nat},h)
    case 2n: {==}
    case 3n+k: M.impossible({3n+k == 2n : Nat},h)

def linear_two(+a: Nat,+b: Nat,h: {coeff([2n],b) == coeff([2n],a) : Nat}) ->
  {coeff([2n],minus(a,b)) == 0n : Nat}:
  +q = p()
  +d = Nat.mul(2n,b)
  +e = Nat.mul(2n,a)
  +s = Nat.add(a,e)
  %C.period(q,a) : {C.red(q,Nat.mul(2n,minus(a,b))) == C.red(q,Nat.mul(2n,_)) : Nat}
  %Product.flip(3n,a) : {C.red(q,Nat.mul(2n,minus(a,b))) == C.red(q,Nat.mul(2n,C.red(q,_))) : Nat}
  Equal.cong(Nat,Nat,x => C.red(q,Nat.mul(2n,x)),minus(a,b),C.red(q,s),
    D.add(q,a,d,a,e,{==},h))

def invariant_two(+i: Nat,+u: Nat,+v: Nat,h: {F.unit(p(),u) == True{} : Bool},s: L.Invariant(p(),i,u,[2n])) ->
  {coeff([2n],scalar(i,u,v)) == coeff([2n],v) : Nat}:
  match i:
    case 1n+_: {==}
    case 0n:
      +q = p()
      +l = coeff([2n],scalar(0n,u,v))
      +a = Nat.mul(u,2n)
      +b = C.red(q,a)
      %equal_two(C.red(q,b),s([2n])) : {l == C.red(q,Nat.mul(_,v)) : Nat}
      %Equal.sym(Nat,C.red(q,b),b,C.small(q,b,C.bound(q,a))) : {l == C.red(q,Nat.mul(_,v)) : Nat}
      %Equal.sym(Nat,C.red(q,Nat.mul(b,v)),C.red(q,Nat.mul(a,v)),C.mul_left(q,a,v)) : {l == _ : Nat}
      %Product.flip(2n,u) : {l == C.red(q,Nat.mul(_,v)) : Nat}
      %Equal.sym(Nat,Nat.mul(Nat.mul(2n,u),v),Nat.mul(2n,Nat.mul(u,v)),Product.assoc(2n,u,v)) :
        {l == C.red(q,_) : Nat}
      C.mul_right(q,2n,Nat.mul(u,v))

def surviving() -> H.Both(Nat,coeff([2n],2n),1n,1n):
  H.corner(~Nat,~Nat,~Nat,~id,~scalar,~minus,~coeff,p(),[2n],2n,0n,1n,1n,
    {==},ram,linear_two,invariant_two,_ => transfer())

def discarded() -> H.Both(Nat,coeff([0n],2n),0n,0n):
  H.corner(~Nat,~Nat,~Nat,~id,~scalar,~minus,~coeff,p(),[0n],2n,0n,1n,1n,
    {==},ram,linear,invariant,h => M.impossible(H.Both(Nat,0n,1n,1n),h))

# Remove the difference factor altogether. A pulse at zero now
# survives intact, so applying the same unit mask loses a term.
def plain(mode: Bool) -> Nat:
  R.box(mode,p(),[],[1n],[],S.Pulse{[0n],0n,1n,S.Empty{}},0n,False{},1n,3n,[])
def indispensable() -> ({plain(False{}) == 1n : Nat} & {plain(True{}) == 0n : Nat}):
  ({==},{==})

def checked() ->
  {R.checked(p(),us(),w(),upper(),seed(),0n) == Some{output(False{},0n)} : Maybe<Z.Atom>}:
  R.sound(p(),us(),w(),upper(),seed(),0n,{==})
def invalid() ->
  {R.checked(p(),[2n,0n],w(),upper(),seed(),1n) == None{} : Maybe<Z.Atom>}: {==}
def mismatch() ->
  {R.checked(p(),[2n],[1n],upper(),seed(),0n) == None{} : Maybe<Z.Atom>}: {==}
def accepted(r: Maybe<Z.Atom>,b: Z.Atom) -> Bool:
  match r:
    case None{}: False{}
    case Some{a}: E.same(a,b)

def matches() -> Bool:
  +a = Z.num(0n,6n)
  +b = Z.num(3n,0n)
  E.same(output(False{},0n),a) && E.same(output(False{},1n),b) &&
    accepted(R.checked(p(),us(),w(),upper(),seed(),0n),a) &&
  accepted(R.checked(p(),us(),w(),upper(),seed(),1n),b) &&
    Bool.not(E.same(bad(False{},0n),bad(True{},0n))) &&
    Nat.is_eq(plain(False{}),1n) && Nat.is_eq(plain(True{}),0n) &&
    Bool.not(U.units(p(),[4n,3n])) && U.units(p(),[4n,5n])
