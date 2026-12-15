import Base
import ./words.bend as P
import ./volume.bend as V

# For the gamma weight g and I=[t,t^2] divide all four integrals
# by the same mass of I. The signs are chosen for E_M - X E_1.
def multiplier() -> P.Poly: P.x(38n)
def ceiling() -> P.Poly: P.x(39n)
def tolerance() -> P.Poly: P.x(40n)
def full_m() -> P.Poly: P.x(41n)
def outside_m() -> P.Poly: P.x(42n)
def full_one() -> P.Poly: P.x(43n)
def outside_one() -> P.Poly: P.x(44n)
def local_m() -> P.Poly: P.sub(full_m(),outside_m())
def local_one() -> P.Poly: P.sub(full_one(),outside_one())
def average() -> P.Poly:
  P.sub(local_m(),P.mul(multiplier(),local_one()))

def minimum() -> P.Poly: P.sub(average(),V.shift())
def head_m() -> P.Poly: P.sub(tolerance(),full_m())
def tail_m() -> P.Poly: P.add(tolerance(),outside_m())
def head_one() -> P.Poly: P.add(tolerance(),full_one())
def tail_one() -> P.Poly: P.sub(tolerance(),outside_one())
def range() -> P.Poly: P.sub(ceiling(),multiplier())
def price() -> P.Poly: V.twice(tolerance())
def allowance() -> P.Poly: P.add(price(),P.mul(ceiling(),price()))
def room() -> P.Poly: P.sub(V.win(),allowance())
def goal() -> P.Poly: P.sub(V.win(),V.shift())

def first() -> P.Poly: P.add(head_m(),tail_m())
def second() -> P.Poly: P.add(head_one(),tail_one())
def both() -> P.Poly: P.add(first(),P.mul(multiplier(),second()))
def reserve() -> P.Poly: P.add(room(),P.mul(range(),price()))
def terms() -> P.Poly: P.add(P.add(both(),reserve()),minimum())
def identity() -> P.Closed(P.sub(goal(),terms())): {==}
