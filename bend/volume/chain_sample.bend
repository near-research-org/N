import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ./branch_sum.bend as S
import ./chain_orbit.bend as R
import ./class_chain.bend as T
import ./class_descent.bend as E
import ./paired_lift.bend as Pairing
import ./sign_pair.bend as Sign
import ./mean_sample.bend as Pair
import ./rail_balance.bend as Bal
import ./jet_chain.bend as J
import ./orbit_norm.bend as O
import ./sign_orbit.bend as C
import ./signed_sum.bend as D

# Coordinates [b,b,a] for a+b*s. Build a multiplication matrix
# from its field element. The checker still verifies its gain.
def z() -> C.Atom: C.num(0n,0n)
def p() -> C.Atom: C.num(1n,0n)
def n() -> C.Atom: C.num(0n,1n)
def seed() -> S.Vector: [z(),z(),p()]
def product(+a: C.Atom,+b: C.Atom) -> J.Matrix:
  [[a,z(),b],[z(),a,b],[Sign.neg(b),Sign.neg(b),a]]

def times(+a: C.Atom,+b: C.Atom) -> J.Step: J.Jet{R.length(a,b),product(a,b)}
def matrix() -> J.Matrix: product(z(),p())
def root() -> J.Step: times(z(),p())
def path(steps: J.Steps) -> J.Path: J.PathAt{B.encode(1n),seed(),steps}

# One source at level 0. The two classes at level 1 carry 1 and s.
# Four targets share this first stage. At target 2 the s branch
# extracts b, so its factor 1 is loose on the actual input.
def input(g: Nat) -> S.Vector: seed()
def kernel(x: Nat,j: Nat,g: Nat,h: Nat) -> J.Step:
  match j g h:
    case 0n _ 0n: times(p(),z())
    case 0n _ _: root()
    case _ 0n 0n: times(C.num(2n,0n),z())
    case _ 0n 1n: times(p(),p())
    case _ 0n _: times(p(),z())
    case _ _ 0n: times(n(),z())
    case _ _ 1n: times(n(),z())
    case _ _ 2n: J.Jet{1n,[[z(),z(),z()],[z(),z(),z()],[p(),z(),z()]]}
    case _ _ _: root()

# The two signs of each intermediate basis element form a free
# orbit. Changing sign negates the two adjacent linear maps.
def lift(x: Nat,j: Nat,g: Nat,h: Nat) -> J.Step:
  match j g h:
    case 0n +u 0n: kernel(x,0n,u,0n)
    case 0n +u 1n: kernel(x,0n,u,1n)
    case 0n +u 2n+v: Sign.invert(kernel(x,0n,u,v))
    case 1n 0n +v: kernel(x,1n,0n,v)
    case 1n 1n +v: kernel(x,1n,1n,v)
    case 1n 2n+u +v: Sign.invert(kernel(x,1n,u,v))
    case 2n+y +u +v: kernel(x,2n+y,u,v)

# These are equalities on the matrices. They make no reference to
# the output of the chain. The two pairs are (0,2) and (1,3).
def pair_zero(+h: Nat) -> Pairing.All(~lift,[],1n,0n,1n,0n,2n,0n,h):
  ((({==},{==}),{==}),{==})
def pair_one(+h: Nat) -> Pairing.All(~lift,[],1n,0n,1n,0n,3n,1n,h):
  ((({==},{==}),{==}),{==})
def pairs(+h: Nat) -> Pairing.Family(~lift,~Pair.move,[],1n,0n,1n,h,2n):
  ({==},(pair_one(h),({==},(pair_zero(h),{==}))))

def weights() -> T.Support: [B.encode(1n)]
def full(h: Nat) -> T.Tree: T.build(~input,~lift,[4n,1n],weights(),0n,h)
def data(h: Nat) -> T.Tree: T.build(~input,~lift,[2n,1n],weights(),0n,h)

def a() -> J.Paths: T.paths(data(0n))
def b() -> J.Paths: T.paths(data(1n))
def c() -> J.Paths: T.paths(data(2n))
def d() -> J.Paths: T.paths(data(3n))

def ready_a() -> R.Ready(a(),6n): (J.certify(3n,a(),{==}),({==},{==}))
def ready_b() -> R.Ready(b(),6n): (J.certify(3n,b(),{==}),({==},{==}))
def ready_c() -> R.Ready(c(),6n): (J.certify(3n,c(),{==}),({==},{==}))
def ready_d() -> R.Ready(d(),6n): (J.certify(3n,d(),{==}),({==},{==}))

# The maximum budget occurs at the first target.
def span() -> M.Le(12n,Nat.mul(Nat.mul(2n,2n),4n)):
  T.estimate(~input,~lift,[2n,1n],[B.encode(1n)],0n,4n,2n,{==},{==})

def point(+t: T.Tree) -> C.Point:
  C.At{D.normal(S.at(T.direct(t),2n)),D.normal(S.at(T.direct(t),1n))}

def agree(+t: T.Tree) -> {R.value(T.paths(t)) == point(t) : C.Point}:
  +ts = J.terms(T.paths(t))
  +l = R.value(T.paths(t))
  %T.coordinate(2n,t) : {l == C.At{_,D.normal(S.at(T.direct(t),1n))} : C.Point}
  %T.coordinate(1n,t) : {l == C.At{D.normal(S.sum(2n,ts)),_} : C.Point}
  {==}

def stable(h: Nat,i: Nat) -> Bool:
  E.stable(~input,~lift,~Pair.move,E.At{[],[1n],weights(),h,i},2n,2n)
def average(+h: Nat) -> C.Point:
  C.At{Bal.divide(1n,E.at(2n,full(h))),Bal.divide(1n,E.at(1n,full(h)))}

def invariant(+h: Nat,+i: Nat) -> {stable(h,i) == True{} : Bool}:
  Pairing.joint(~input,~lift,~Pair.move,[],1n,[],weights(),h,i,2n,pairs(h))

def integral(+h: Nat) -> {R.value(T.paths(data(h))) == average(h) : C.Point}:
  +l = R.value(T.paths(data(h)))
  %Equal.sym(C.Atom,Bal.divide(1n,E.at(2n,full(h))),E.at(2n,data(h)),
    E.recover(~input,~lift,~Pair.move,[],[1n],weights(),h,2n,1n,2n,4n,Pair.free(),invariant(h,2n))) :
    {l == C.At{_,Bal.divide(1n,E.at(1n,full(h)))} : C.Point}
  %Equal.sym(C.Atom,Bal.divide(1n,E.at(1n,full(h))),E.at(1n,data(h)),
    E.recover(~input,~lift,~Pair.move,[],[1n],weights(),h,1n,1n,2n,4n,Pair.free(),invariant(h,1n))) :
    {l == C.At{E.at(2n,data(h)),_} : C.Point}
  agree(data(h))

def point_a() -> {R.value(a()) == C.point(2n,0n,0n,1n) : C.Point}: integral(0n)
def point_b() -> {R.value(b()) == C.point(1n,0n,0n,0n) : C.Point}: integral(1n)
def point_c() -> {R.value(c()) == C.point(2n,0n,0n,0n) : C.Point}: integral(2n)
def point_d() -> {R.value(d()) == C.point(0n,1n,0n,0n) : C.Point}: integral(3n)

def left() -> O.Clears(C.orbit(R.value(a()),R.value(b())),2n,6n):
  R.pass(a(),b(),6n,ready_a(),ready_b(),{==})
def right() -> O.Clears(C.orbit(R.value(c()),R.value(d())),2n,6n):
  R.pass(c(),d(),6n,ready_c(),ready_d(),{==})

def test(+xs: J.Paths,e: Nat,budget: Nat,spread: Nat) -> Bool:
  J.check(3n,xs) && Nat.is_eq(S.energy(3n,J.terms(xs)),e) &&
    Nat.is_eq(J.budget(xs),budget) && Nat.is_eq(J.spread(3n,xs),spread)

# The bad multipliers still give the right final product 4.
def bad() -> J.Paths: [path([J.Jet{1n,matrix()},J.Jet{4n,matrix()}])]
def check_level(+h: Nat) -> Bool:
  J.check(3n,T.paths(full(h))) && stable(h,0n) && stable(h,1n) && stable(h,2n)

def matches() -> Bool:
  check_level(0n) && check_level(1n) && check_level(2n) && check_level(3n) &&
  test(a(),6n,12n,6n) && test(b(),1n,10n,9n) && test(c(),4n,6n,0n) && test(d(),1n,10n,9n) &&
    test([J.PathAt{B.encode(3n),seed(),[]},path([root(),root()])],1n,28n,27n) &&
    test([path([J.Jet{4n,matrix()}])],2n,4n,0n) &&
    test([J.PathAt{B.End{},seed(),[root()]}],0n,0n,0n) &&
    Nat.is_eq(S.energy(3n,J.terms(bad())),J.budget(bad())) &&
    Bool.not(J.check(3n,bad())) &&
    Bool.not(J.check(3n,[path([J.Jet{1n,[[z()],[z(),z(),z()],[z(),z(),z()]]}])])) &&
    Bool.not(J.check(2n,a()))
