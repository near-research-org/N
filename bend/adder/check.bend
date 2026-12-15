import Base
import ./binary.bend as B
import ./proof.bend as P
import ./symmetry.bend as Symmetry
import ./order.bend as O

# Reject even out-of-range readings that happen to decode as two zero bits.
def row00() -> {B.half(False{},False{}) == 0n : Nat}: {==}
def row01() -> {B.half(False{},True{}) == 1n : Nat}: {==}
def row10() -> {B.half(True{},False{}) == 1n : Nat}: {==}
def row11() -> {B.half(True{},True{}) == 2n : Nat}: {==}

def plus(+x: Nat, +y: Nat) ->
  {B.value(B.add(B.encode(x),B.encode(y))) == Nat.add(x,y) : Nat}:
  %P.encode(x) : {B.value(B.add(B.encode(x),B.encode(y))) == Nat.add(_,y) : Nat}
  %P.encode(y) : {B.value(B.add(B.encode(x),B.encode(y))) == Nat.add(B.value(B.encode(x)),_) : Nat}
  P.add(B.encode(x),B.encode(y))

def times(+x: Nat, +y: Nat) ->
  {B.value(B.mul(B.encode(x),B.encode(y))) == Nat.mul(x,y) : Nat}:
  %P.encode(x) : {B.value(B.mul(B.encode(x),B.encode(y))) == Nat.mul(_,y) : Nat}
  %P.encode(y) : {B.value(B.mul(B.encode(x),B.encode(y))) == Nat.mul(B.value(B.encode(x)),_) : Nat}
  P.mul(B.encode(x),B.encode(y))

def borrow() -> {B.value(O.sub(B.encode(32n),B.encode(17n))) == 15n : Nat}: {==}
def underflow() -> {B.value(O.sub(B.encode(17n),B.encode(32n))) == 0n : Nat}: {==}
def less() -> {O.le(B.encode(17n),B.encode(32n)) == True{} : Bool}: {==}
def greater() -> {O.le(B.encode(32n),B.encode(17n)) == False{} : Bool}: {==}
def padded() -> {O.le(B.Digit{False{},B.End{}},B.End{}) == True{} : Bool}: {==}

def main() -> List<Nat>:
  +x = B.encode(31n)
  +y = B.encode(17n)
  [B.value(B.add(x,B.encode(1n))), B.value(B.add(x,y)), B.value(B.mul(x,y))]
