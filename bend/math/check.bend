import Base
import ./wide.bend as Wide
import ../adder/binary.bend as B
import ./rational.bend as Q
import ./comparison.bend as Comparison
import ./reduce.bend as R
import ./hasse.bend as H
import ./eta.bend as E
import ./log_proof.bend as Log
import ./multiplicity.bend as V
import ./local.bend as Local

def residue() -> Q.same(H.regular(0n),Q.natural(1n)): {==}
def at_zero() -> Q.same(H.zeta(0n),Q.frac(0n,1n,1n)): {==}
def at_minus_one() -> Q.same(H.zeta(1n),Q.frac(0n,1n,11n)): {==}
def at_minus_two() -> Q.balanced(H.zeta(2n)): {==}
def at_minus_three() -> Q.same(H.zeta(3n),Q.frac(1n,0n,119n)): {==}
def at_minus_four() -> Q.balanced(H.zeta(4n)): {==}

# Decimal input, with all place values evaluated through the same adder.
def prefix(tail: Nat) -> B.Bits:
  +hundred = B.encode(100n)
  B.add(B.mul(B.add(B.mul(B.encode(14n),hundred),B.encode(60n)),hundred),B.encode(tail))

def hundred_thousand() -> B.Bits:
  +hundred = B.encode(100n)
  B.mul(B.mul(hundred,hundred),B.encode(10n))

def center() ->
  {E.enclosure(0n,0n,21n,26n,prefix(35n),prefix(36n),hundred_thousand()) == True{} : Bool}: {==}

def reject_zero() ->
  {E.enclosure(0n,0n,9n,12n,B.encode(0n),B.encode(1n),B.encode(100n)) == False{} : Bool}: {==}

def reciprocal_ok(+x: Q.Q, result: Maybe<Q.Q>) -> Bool:
  match result:
    case None{}: Q.zero_test(x)
    case Some{inv}: Q.zero_test(Q.sub(Q.mul(x,inv),Q.natural(1n)))

def inverse_checked(+x: Q.Q) -> Type:
  {reciprocal_ok(x,Q.inverse(x)) == True{} : Bool}

def negative_inverse() -> inverse_checked(Q.frac(2n,5n,6n)): {==}
def positive_inverse() -> inverse_checked(Q.frac(5n,2n,6n)): {==}
def zero_inverse() -> {Q.inverse(Q.frac(5n,5n,6n)) == None{} : Maybe<Q.Q>}: {==}

def negative_reduced() -> {R.normal(Q.frac(2n,14n,17n)) == Q.frac(0n,2n,2n) : Q.Q}: {==}
def unit_reduced() -> {R.normal(Q.frac(12n,3n,8n)) == Q.natural(1n) : Q.Q}: {==}
def zero_reduced() -> {R.normal(Q.frac(5n,5n,6n)) == Q.natural(0n) : Q.Q}: {==}
def coprime() -> {R.normal(Q.frac(34n,0n,54n)) == Q.frac(34n,0n,54n) : Q.Q}: {==}

# 54 = 3^3 * 2, with three exact divisions. Leading zero bits on
# the same input leave the scan unchanged.
def padded() -> B.Bits:
  B.Digit{False{},B.Digit{True{},B.Digit{True{},B.Digit{False{},
    B.Digit{True{},B.Digit{True{},B.Digit{False{},B.End{}}}}}}}}

def order_three() -> V.Factors(54n,1n,3n):
  V.exact(padded(),1n,{==})

def sixteenths() -> {Local.order(Local.denominator(Q.frac(0n,3n,15n)),0n) == 4n : Nat}: {==}
