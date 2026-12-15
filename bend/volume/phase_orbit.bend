import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/weyl.bend as W
import ./branch_sum.bend as S
import ./chain_orbit.bend as R
import ./chain_sample.bend as T
import ./inverses.bend as U
import ./jet_chain.bend as J
import ./orbit_norm.bend as O
import ./phase_sum.bend as P
import ./sign_orbit.bend as Z
import ./weyl_energy.bend as A

# Supply the quadratic projection with the translated-path budget.
# This uses the same orthogonality and equal-coordinate checks.
def ready(+xs: P.Paths,+u: Nat,h: {P.check(3n,xs) == True{} : Bool},
          twin: R.Twin(J.terms(P.paths(xs))),fee: M.Le(P.budget(xs),Nat.add(J.spread(3n,P.paths(xs)),u))) ->
  R.Ready(P.paths(xs),u):
  +ys = P.paths(xs)
  U.both(P.translated(xs),J.check(3n,ys),h,R.Ready(ys,u),ok => suffix =>
    (J.certify(3n,ys,suffix),(twin,
      M.trans(J.budget(ys),P.budget(xs),Nat.add(J.spread(3n,ys),u),P.cover(xs,ok),fee))))

# The two positions encode 1 and s in the existing quadratic
# example. X maps the seed s to 1, and Z maps it to -s.
def p() -> B.Bits: B.encode(1n)
def seed() -> S.Vector: [T.z(),T.p()]
def x() -> A.Words: [[W.By{[1n],[]}]]
def z() -> A.Words: [[W.By{[],[1n]}]]
def phase(h: Nat) -> A.Words:
  match h:
    case 0n: z()
    case 1n: z()
    case 2n+_: []
def embed(k: Nat) -> J.Step: J.Jet{k,[[T.z(),T.p()],[T.z(),T.p()],[T.p(),T.z()]]}
def last(h: Nat) -> J.Step:
  match h:
    case 0n: T.times(T.p(),T.z())
    case 1n: T.times(T.p(),T.z())
    case 2n+k: T.kernel(0n,1n,1n,2n+k)
def build(+h: Nat,ws: A.Words) -> P.Paths:
  [P.From{B.encode(1n),p(),1n,seed(),x(),[embed(1n),T.kernel(0n,1n,0n,h)]},
   P.From{B.encode(1n),p(),1n,seed(),ws,[embed(2n),last(h)]}]
def terms(+h: Nat) -> P.Paths: build(h,phase(h))
def paths(h: Nat) -> J.Paths: P.paths(terms(h))
def point(h: Nat) -> Z.Point: R.value(paths(h))

def a() -> R.Ready(paths(0n),6n): ready(terms(0n),6n,{==},{==},{==})
def b() -> R.Ready(paths(1n),6n): ready(terms(1n),6n,{==},{==},{==})
def c() -> R.Ready(paths(2n),6n): ready(terms(2n),6n,{==},{==},{==})
def d() -> R.Ready(paths(3n),6n): ready(terms(3n),6n,{==},{==},{==})
def left() -> O.Clears(Z.orbit(point(0n),point(1n)),2n,6n):
  R.pass(paths(0n),paths(1n),6n,a(),b(),{==})
def right() -> O.Clears(Z.orbit(point(2n),point(3n)),2n,6n):
  R.pass(paths(2n),paths(3n),6n,c(),d(),{==})

# Compare each signed point before the orbit sum. These equalities
# also let the original height calculation reuse the new proof.
def first() -> {point(0n) == R.value(T.a()) : Z.Point}: {==}
def second() -> {point(1n) == R.value(T.b()) : Z.Point}: {==}
def third() -> {point(2n) == R.value(T.c()) : Z.Point}: {==}
def fourth() -> {point(3n) == R.value(T.d()) : Z.Point}: {==}

def original_left() -> O.Clears(Z.orbit(R.value(T.a()),R.value(T.b())),2n,6n):
  %first() : O.Clears(Z.orbit(_,R.value(T.b())),2n,6n)
  %second() : O.Clears(Z.orbit(point(0n),_),2n,6n)
  left()
def original_right() -> O.Clears(Z.orbit(R.value(T.c()),R.value(T.d())),2n,6n):
  %third() : O.Clears(Z.orbit(_,R.value(T.d())),2n,6n)
  %fourth() : O.Clears(Z.orbit(point(2n),_),2n,6n)
  right()

# Removing Z leaves the two path lengths unchanged, but turns
# the first point into 2+s and removes cancellation at the second.
def unsigned(h: Nat) -> P.Paths: build(h,[])
def missed() -> {P.energy(3n,unsigned(1n)) == 9n : Nat}: {==}
def reject() -> {Nat.is_le(P.budget(unsigned(1n)),Nat.add(J.spread(3n,P.paths(unsigned(1n))),6n)) == False{} : Bool}: {==}
def test(+h: Nat,e: Nat,+b: Nat,s: Nat) -> Bool:
  +v = terms(h)
  P.check(3n,v) && Nat.is_eq(P.budget(v),b) && T.test(P.paths(v),e,b,s)
def matches() -> Bool:
  test(0n,6n,12n,6n) && test(1n,1n,10n,9n) && test(2n,4n,6n,0n) && test(3n,1n,10n,9n) &&
    P.check(3n,unsigned(1n)) && Nat.is_eq(P.budget(unsigned(1n)),10n) &&
    Nat.is_eq(P.energy(3n,unsigned(1n)),9n) && Nat.is_eq(J.spread(3n,P.paths(unsigned(1n))),1n)
