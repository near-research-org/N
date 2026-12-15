import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../math/rational.bend as Q
import ./gram.bend as G
import ./orbit_norm.bend as H
import ./power_basis.bend as P

# The sign character of the two-element group. Multiplying its
# orthogonal projector by two gives (x-z,z-x) on each pair of slots.
# The coefficient basis (1,s), s^2=-2, has real norm a^2 + 2 b^2.
type Atom is Data:
  Diff{p: B.Bits,n: B.Bits}

type Point is Data:
  At{a: Atom,b: Atom}

def num(p: Nat,n: Nat) -> Atom: Diff{B.encode(p),B.encode(n)}
def point(a: Nat,b: Nat,c: Nat,d: Nat) -> Point: At{num(a,b),num(c,d)}
def rational(x: Atom) -> Q.Q:
  match x:
    case Diff{p,n}: Q.Ratio{p,n,B.End{}}

def value(x: Point) -> P.Row:
  match x:
    case At{a,b}: [rational(a),rational(b)]

def sub(x: Atom,y: Atom) -> Atom:
  match x y:
    case Diff{p,n} Diff{a,b}: Diff{B.add(p,b),B.add(n,a)}

def project(x: Point,z: Point) -> Point:
  match x z:
    case At{a,b} At{c,d}: At{sub(a,c),sub(b,d)}

def conjugate(x: Point) -> Point:
  match x:
    case At{a,Diff{p,n}}: At{a,Diff{n,p}}

def negative(x: Atom) -> Bool:
  match x:
    case Diff{p,n}: Bool.not(O.le(n,p))

def nonzero(x: Atom) -> Bool:
  match x:
    case Diff{+p,+n}: Bool.not(O.le(n,p) && O.le(p,n))

# Orthogonal components can change sign under conjugation, but a
# zero scalar product always belongs to the positive rail.
def relative(+x: Atom,+y: Atom) -> Bool:
  nonzero(x) && nonzero(y) && B.sum_bit(negative(x),negative(y),False{})

def magnitude(x: Atom) -> B.Bits:
  match x:
    case Diff{+p,+n}: B.add(O.sub(p,n),O.sub(n,p))

def doubled(x: Atom) -> B.Bits: B.mul(B.encode(2n),magnitude(x))

def measure(y: Point,x: Point) -> G.Paired:
  match y x:
    case At{+a,+b} At{+c,+d}:
      +sign = relative(b,d)
      +u = magnitude(b)
      +v = doubled(d)
      G.Next{relative(a,c),magnitude(a),doubled(c),G.Next{sign,u,v,G.Last{sign,u,v}}}

def entry(+x: Point,z: Point) -> G.Paired: measure(project(x,z),x)
def orbit(+x: Point,+z: Point) -> H.Orbit: [entry(x,z),entry(z,x)]
