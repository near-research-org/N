import Base
import ./adder/binary.bend as B
import ./adder/order.bend as O
import ./adder/peak.bend as P
import ./math/rational.bend as R
import ./math/complex.bend as Z
import ./math/isqrt.bend as I
import ./math/radix.bend as X
import ./primes/division.bend as D

# Operator notation shares the binary representation and the observed gates.
def N() -> Data: B.Bits
def nat(x: Nat) -> N: B.encode(x)
def value(x: N) -> Nat: B.value(x)
def N.add(x: N, y: N) -> N: B.add(x,y)
def N.sub(x: N, y: N) -> N: O.sub(x,y)
def N.mul(x: N, y: N) -> N: B.mul(x,y)
def N.is_le(x: N, y: N) -> Bool: O.le(x,y)
def N.is_lt(x: N, y: N) -> Bool: Bool.not(O.le(y,x))
def N.is_eq(x: N, y: N) -> Bool: D.equal(x,y)

# These use ordinary natural inputs. Division by zero returns None.
def divmod(x: N, y: N) -> Maybe<D.QR>: D.divmod(x,y)
def isqrt(x: N) -> N: D.trim(I.root(x))
def maximum(xs: List<&2,N>) -> N: P.peak(xs)

# Least significant digit first. Reduce each entry before packing.
def pack_residues(base: N,xs: List<&2,N>) -> Maybe<N>: X.encode(X.base(base),xs)
def unpack_digits(base: N,width: Nat,x: N) -> Maybe<List<&2,N>>: X.decode(X.base(base),width,x)

def Q() -> Data: R.Q
def Q.add(x: Q, y: Q) -> Q: R.add(x,y)
def Q.sub(x: Q, y: Q) -> Q: R.sub(x,y)
def Q.mul(x: Q, y: Q) -> Q: R.mul(x,y)
def Q.is_le(x: Q, y: Q) -> Bool: R.le(x,y)
def Q.is_lt(x: Q, y: Q) -> Bool: Bool.not(R.le(y,x))
def Q.is_eq(x: Q, y: Q) -> Bool: R.zero_test(R.sub(x,y))

def C() -> Data: Z.C
def C.add(x: C, y: C) -> C: Z.add(x,y)
def C.sub(x: C, y: C) -> C: Z.add(x,Z.neg(y))
def C.mul(x: C, y: C) -> C: Z.mul(x,y)
def C.is_eq(x: C, y: C) -> Bool: R.zero_test(Z.norm(C.sub(x,y)))
