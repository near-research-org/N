import Base
import ../adder/binary.bend as B
import ../adder/evaluate.bend as E
import ./dyadic.bend as D

# A 129-bit answer checked without expanding the inputs as naturals.
# The two cross terms in (2^64 + 1)^2 carry into position 65.
def input() -> E.Expr: E.Word{B.Digit{True{},D.scale(63n)}}
def square() -> E.Expr: E.Times{input(),input()}
def output() -> E.Expr: E.Word{B.Digit{True{},D.shift(64n,B.Digit{True{},D.scale(62n)})}}
def checked() -> E.Same(square(),output()): ({==},{==})
def exact() -> {E.value(square()) == E.value(output()) : Nat}:
  E.equal(square(),output(),checked())
