import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../rh/words.bend as P
import ./division.bend as D
import ./lucas.bend as L

# 6305be4:math/rh/grh/Scales.lean, unit_class_sq_mod.
# Put v = 4620 q. The class is a unit for every positive q.
def class_square() -> P.Poly:
  +v = P.x(0n)
  +one = P.k(1n)
  +a = P.sub(P.mul(P.k(2n),v),one)
  level = P.mul(P.k(4n),v)
  P.sub(P.sub(P.mul(a,a),one),P.mul(level,P.sub(v,one)))

def unit_class() -> P.Closed(class_square()): {==}
def level() -> B.Bits: B.mul(B.encode(120n),B.encode(154n))
def half() -> B.Bits: B.mul(B.encode(60n),B.encode(154n))
def predecessor(x: B.Bits) -> B.Bits: O.sub(x,B.encode(1n))
def d() -> B.Bits: predecessor(half())
def square() -> B.Bits: B.mul(d(),d())
def pair() -> D.QR: D.divide(square(),predecessor(level()))

def euclid() -> {D.reconstruction(pair(),square(),predecessor(level())) == True{} : Bool}: {==}
def residue() -> {D.equal(D.remainder(pair()),B.encode(1n)) == True{} : Bool}: {==}
def mod_eight() -> {D.equal(D.residue(d(),B.encode(7n)),B.encode(7n)) == True{} : Bool}: {==}

# For an odd prime d, Euler's criterion gives (n/d) modulo d.
def character(x: B.Bits) -> B.Bits:
  D.power(O.tail(predecessor(d())),x,predecessor(d()))

def candidate(k: Nat) -> B.Bits: B.bump(B.mul(B.encode(k),level()),True{})
def split() -> {D.equal(character(candidate(1n)),B.encode(1n)) == True{} : Bool}: {==}
def ramified() -> {D.equal(character(d()),B.End{}) == True{} : Bool}: {==}

def auxiliary_prime() -> {L.prime(d(),B.encode(19n),[2n,31n,149n]) == True{} : Bool}: {==}
def first_prime() ->
  {L.prime(candidate(1n),B.encode(13n),[2n,2n,2n,2n,3n,5n,7n,11n]) == True{} : Bool}: {==}
def reject_pseudoprime() ->
  {L.prime(B.mul(B.encode(11n),B.encode(31n)),B.encode(2n),[2n,2n,5n,17n]) == False{} : Bool}: {==}
