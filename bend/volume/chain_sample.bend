import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ./branch_sum.bend as S
import ./chain_orbit.bend as R
import ./jet_chain.bend as J
import ./orbit_norm.bend as O
import ./sign_orbit.bend as C

# Encode a+b*s by [b,b,a]. The maps multiply by s, -s, 1+s
# and 1-s respectively, with s^2=-2.
def z() -> C.Atom: C.num(0n,0n)
def p() -> C.Atom: C.num(1n,0n)
def n() -> C.Atom: C.num(0n,1n)
def seed() -> S.Vector: [z(),z(),p()]
def matrix() -> J.Matrix: [[z(),z(),p()],[z(),z(),p()],[n(),n(),z()]]
def root() -> J.Step: J.Jet{2n,matrix()}
def negative_root() -> J.Step: J.Jet{2n,[[z(),z(),n()],[z(),z(),n()],[p(),p(),z()]]}
def plus() -> J.Step: J.Jet{3n,[[p(),z(),p()],[z(),p(),p()],[n(),n(),p()]]}
def minus() -> J.Step: J.Jet{3n,[[p(),z(),n()],[z(),p(),n()],[p(),p(),p()]]}
def path(steps: J.Steps) -> J.Path: J.PathAt{B.encode(1n),seed(),steps}
def a() -> J.Paths: [path([minus()]),path([])]
def b() -> J.Paths: [path([plus()]),path([negative_root()])]
def c() -> J.Paths: [path([plus()]),path([minus()])]
def d() -> J.Paths: [path([root(),root()]),path([])]

def ready_a() -> R.Ready(a(),6n): (J.certify(3n,a(),{==}),({==},{==}))
def ready_b() -> R.Ready(b(),6n): (J.certify(3n,b(),{==}),({==},{==}))
def ready_c() -> R.Ready(c(),6n): (J.certify(3n,c(),{==}),({==},{==}))
def ready_d() -> R.Ready(d(),6n): (J.certify(3n,d(),{==}),({==},{==}))

# c attains the maximum branch budget.
def span() -> M.Le(12n,Nat.mul(Nat.mul(2n,2n),4n)):
  J.ceiling(c(),4n,2n,({==},({==},{==})),{==})

def point_a() -> {R.value(a()) == C.point(2n,0n,0n,1n) : C.Point}: {==}
def point_b() -> {R.value(b()) == C.point(1n,0n,0n,0n) : C.Point}: {==}
def point_c() -> {R.value(c()) == C.point(2n,0n,0n,0n) : C.Point}: {==}
def point_d() -> {R.value(d()) == C.point(0n,1n,0n,0n) : C.Point}: {==}

def left() -> O.Clears(C.orbit(R.value(a()),R.value(b())),2n,6n):
  R.pass(a(),b(),6n,ready_a(),ready_b(),{==})
def right() -> O.Clears(C.orbit(R.value(c()),R.value(d())),2n,6n):
  R.pass(c(),d(),6n,ready_c(),ready_d(),{==})

def test(+xs: J.Paths,e: Nat,budget: Nat,spread: Nat) -> Bool:
  J.check(3n,xs) && Nat.is_eq(S.energy(3n,J.terms(xs)),e) &&
    Nat.is_eq(J.budget(xs),budget) && Nat.is_eq(J.spread(3n,xs),spread)

# The bad multipliers still give the right final product 4.
def bad() -> J.Paths: [path([J.Jet{1n,matrix()},J.Jet{4n,matrix()}])]
def matches() -> Bool:
  test(a(),6n,8n,2n) && test(b(),1n,10n,9n) && test(c(),4n,12n,8n) && test(d(),1n,10n,9n) &&
    test([J.PathAt{B.encode(3n),seed(),[]},path([root(),root()])],1n,28n,27n) &&
    test([path([J.Jet{4n,matrix()}])],2n,4n,0n) &&
    test([J.PathAt{B.End{},seed(),[root()]}],0n,0n,0n) &&
    Nat.is_eq(S.energy(3n,J.terms(bad())),J.budget(bad())) &&
    Bool.not(J.check(3n,bad())) &&
    Bool.not(J.check(3n,[path([J.Jet{1n,[[z()],[z(),z(),z()],[z(),z(),z()]]}])])) &&
    Bool.not(J.check(2n,a()))
