import Base
import ./radix.bend as Radix
import ./radix_complete.bend as RadixComplete
import ./character.bend as Character
import ./probe_sum.bend as ProbeSum
import ./ramified.bend as Ramified
import ./split_lift.bend as SplitLift
import ./weyl_loop.bend as WeylLoop
import ./reduce_again.bend as ReduceAgain
import ./place_digits.bend as PlaceDigits
import ./log_order.bend as LogOrder
import ./word_log.bend as WordLog
import ./log_cauchy.bend as Cauchy
import ./log_formula.bend as Formula
import ./product_log.bend as ProductLog
import ./quad_order.bend as QuadOrder
import ./polynomial_place.bend as PolynomialPlace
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
import ./profile.bend as Sites
import ./scale_product.bend as Scale
import ./copowers.bend as Co
import ./signed_floor.bend as SignedFloor
import ./units.bend as Units
import ../adder/monotone.bend as M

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

# 54/12 is deliberately unreduced. Both primes occur on both sides.
def support() -> Sites.Sites: [Sites.At{0n,1n},Sites.At{1n,2n}]

def top() -> Sites.Complete(support(),padded(),[1n,3n]):
  ({==},({==},((1n,13n,{==}),((2n,1n,{==}),{==}))))

def bottom() -> Sites.Complete(support(),B.encode(12n),[2n,1n]):
  ({==},({==},((1n,1n,{==}),((1n,1n,{==}),{==}))))

def product_formula() ->
  {Nat.add(7n,Sites.weight(support(),Sites.read(support(),B.encode(12n)))) ==
   Nat.add(4n,Sites.weight(support(),Sites.read(support(),padded()))) : Nat}:
  Sites.formula(support(),padded(),B.encode(12n),[1n,3n],[2n,1n],top(),bottom())

def outside_five() -> {Local.order(padded(),3n) == 0n : Nat}:
  Sites.outside(support(),padded(),[1n,3n],3n,top(),((3n,1n,{==}),((2n,1n,{==}),{==})))

# Multiplication alone would accept 2*2 = 4. Its two copies of the
# prime cannot both claim to have counted the entire order.
def repeated(-T: Type,h: Sites.Complete([Sites.At{0n,1n},Sites.At{0n,1n}],B.encode(4n),[1n,1n])) -> T:
  (_,both) = h
  (_,units) = both
  (bad,_) = units
  Units.exclude(T,2n,1n,0n,bad,{==})

def omitted(-T: Type,h: Sites.Complete([Sites.At{0n,1n}],padded(),[1n])) -> T:
  (_,both) = h
  (eq,_) = both
  M.impossible(T,%eq : M.Le(3n,_) {==})

# Quantify over the requested accuracy even for an unreduced fraction.
def rational_log(+k: Nat) -> Formula.Formula(support(),padded(),B.encode(12n),k):
  Formula.formula(support(),padded(),B.encode(12n),[1n,3n],[2n,1n],k,top(),bottom())

def empty_log(+k: Nat) -> ProductLog.ProductLog([],[],k): ProductLog.eventually([],[],k,{==})

def logs(+k: Nat) -> Cauchy.Cauchy(54n,k): Cauchy.cauchy(54n,k,{==})

def recomputed() ->
  {ProductLog.primes(3n,4n,[Sites.At{0n,99n},Sites.At{1n,0n}]) ==
   [Sites.At{0n,20n},Sites.At{1n,30n}] : Sites.Sites}: {==}

def unit() -> {ProductLog.denominator(3n) == 32n : Nat}: {==}

def scaled() -> Q.Q: Scale.scale(support(),[1n,3n],[2n,1n])
def ratio() -> Q.same(scaled(),Q.frac(9n,0n,1n)): {==}

def created() -> Scale.Complete(support(),scaled(),[1n,3n],[2n,1n]):
  Scale.complete(support(),[1n,3n],[2n,1n],Co.two_three(1n,2n),{==},{==})

def recovered() -> Scale.Orders(support(),scaled(),[1n,3n],[2n,1n]):
  Scale.orders(support(),scaled(),[1n,3n],[2n,1n],created())

def away_five() ->
  ({Local.order(Local.numerator(scaled()),3n) == 0n : Nat} &
   {Local.order(Local.denominator(scaled()),3n) == 0n : Nat}):
  Scale.outside(support(),scaled(),[1n,3n],[2n,1n],3n,created(),
    ((3n,1n,{==}),((2n,1n,{==}),{==})),((3n,1n,{==}),((2n,1n,{==}),{==})))
