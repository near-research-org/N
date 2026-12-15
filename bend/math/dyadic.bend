import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O

# A root is sampled to precision 1/2^places. Use the largest admissible
# prefix at each step, then check the defining integer inequalities afresh.
def shift(n: Nat, x: B.Bits) -> B.Bits:
  match n:
    case 0n: x
    case 1n+k: B.Digit{False{},shift(k,x)}

def one() -> B.Bits: B.Digit{True{},B.End{}}
def scale(n: Nat) -> B.Bits: shift(n,one())

def power(n: Nat, +x: B.Bits) -> B.Bits:
  match n:
    case 0n: one()
    case 1n+k: B.mul(x,power(k,x))

def fits(q: Nat, factor: B.Bits, x: B.Bits, limit: B.Bits) -> Bool:
  O.le(B.mul(factor,power(q,x)),limit)

def initial(ok: Bool) -> B.Bits:
  match ok:
    case False{}: B.End{}
    case True{}: one()

# factor = n^p. The target value is n^(-p/q), n>=1, q>=1.
def prefix(+places: Nat, +q: Nat, +factor: B.Bits) -> B.Bits:
  match places:
    case 0n: initial(O.le(factor,one()))
    case 1n+k:
      +x = prefix(k,q,factor)
      next = fits(q,factor,B.Digit{True{},x},power(q,scale(1n+k)))
      B.Digit{next,x}

def bounds(+q: Nat, +factor: B.Bits, +x: B.Bits, +limit: B.Bits) -> Bool:
  fits(q,factor,x,limit) && Bool.not(fits(q,factor,B.bump(x,True{}),limit))
