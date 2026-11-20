import Base
import ./CanonicalMath.bend as M
import ./MathAlgebra.bend as A
import ./ExampleCalculus.bend as Calc

# These checks use closed forms from the ordinary-mathematics text as an
# oracle. Solve the extracted N scope independently of these expectations.
def variable(name: String) -> A.Poly:
  A.atom(A.Variable{name})

def integer(value: Nat) -> A.Poly:
  A.integer(False{}, value)

def fraction(n: Nat, d: Nat) -> A.Poly:
  A.constant(A.rational(False{}, n, d))

def divide(numerator: A.Poly, denominator: A.Poly) -> A.Poly:
  A.mul(numerator, Calc.inverse(denominator))

def named_inputs(names: List<&2, String>) -> List<&2, M.Binding>:
  match names:
    case Nil{}: Nil{}
    case Con{name, rest}: Con{M.Binding{name, None{}}, named_inputs(rest)}

def inputs(number: Nat) -> List<&2, M.Binding>:
  match number:
    case 2n:
      named_inputs(String.split("c b", ' '))
    case 9n:
      named_inputs(String.split("c b", ' '))
    case 3n:
      named_inputs(String.split("a b", ' '))
    case 4n:
      named_inputs(String.split("a b", ' '))
    case 8n:
      named_inputs(String.split("a b", ' '))
    case 7n:
      named_inputs(String.split("x", ' '))
    case 11n:
      named_inputs(String.split("x", ' '))
    case 16n:
      named_inputs(String.split("x", ' '))
    case 18n:
      named_inputs(String.split("x", ' '))
    case 19n:
      named_inputs(String.split("x", ' '))
    case 21n:
      named_inputs(String.split("x", ' '))
    case 10n:
      named_inputs(String.split("a", ' '))
    case 12n:
      named_inputs(String.split("a", ' '))
    case 13n:
      named_inputs(String.split("A x", ' '))
    case 14n:
      named_inputs(String.split("A x y", ' '))
    case 15n:
      named_inputs(String.split("B x", ' '))
    case 20n:
      named_inputs(String.split("x c", ' '))
    case 22n:
      named_inputs(String.split("x c", ' '))
    case 23n:
      named_inputs(String.split("x c", ' '))
    case 24n:
      named_inputs(String.split("x y", ' '))
    case 25n:
      named_inputs(String.split("x y", ' '))
    case 26n:
      named_inputs(String.split("x y", ' '))
    case 30n:
      named_inputs(String.split("x y", ' '))
    case 33n:
      named_inputs(String.split("x y", ' '))
    case 34n:
      named_inputs(String.split("x y", ' '))
    case 35n:
      named_inputs(String.split("x y", ' '))
    case 27n:
      named_inputs(String.split("t", ' '))
    case 28n:
      named_inputs(String.split("x t", ' '))
    case 29n:
      named_inputs(String.split("x t", ' '))
    case 31n:
      named_inputs(String.split("x t", ' '))
    case 32n:
      named_inputs(String.split("x t", ' '))
    case 17n: Con{M.Binding{"B", Some{integer(2n)}}, named_inputs(Con{"x", Nil{}})}
    case _: Nil{}

def domains(number: Nat) -> List<&2, M.Domain>:
  match number:
    case 9n: Con{M.Domain{"b", "nonzero"}, Nil{}}
    case 10n: Con{M.Domain{"a", "nonzero"}, Nil{}}
    case 12n: Con{M.Domain{"a", "nonnegative"}, Con{M.Domain{"r", "nonnegative"}, Nil{}}}
    case 19n: Con{M.Domain{"x", "nonzero"}, Nil{}}
    case 23n: Con{M.Domain{"x", "positive"}, Nil{}}
    case 29n: Con{M.Domain{"t", "nonnegative"}, Nil{}}
    case 31n: Con{M.Domain{"t", "nonnegative"}, Nil{}}
    case _: Nil{}

type Expected is Data:
  Expected{name: String, value: A.Poly}

def expected(number: Nat) -> List<&2, Expected>:
  match number:
    case 1n:
      a = integer(2n)
      b = integer(3n)
      c = integer(5n)
      Con{Expected{"a", a}, Con{Expected{"b", b}, Con{Expected{"c", c}, Nil{}}}}
    case 2n:
      a = A.sub(variable("c"), variable("b"))
      Con{Expected{"a", a}, Nil{}}
    case 5n:
      h = fraction(1n, 2n)
      q = fraction(1n, 4n)
      r = fraction(1n, 3n)
      Con{Expected{"h", h}, Con{Expected{"q", q}, Con{Expected{"r", r}, Nil{}}}}
    case 6n:
      s = fraction(5n, 6n)
      Con{Expected{"s", s}, Nil{}}
    case 7n:
      y = A.mul(integer(3n), variable("x"))
      Con{Expected{"y", y}, Nil{}}
    case 8n:
      exponent_base = A.exp(variable("a"))
      c = A.mul(variable("a"), variable("b"))
      Con{Expected{"A", exponent_base}, Con{Expected{"c", c}, Nil{}}}
    case 9n:
      q = divide(variable("c"), variable("b"))
      Con{Expected{"q", q}, Nil{}}
    case 10n:
      r = divide(integer(1n), variable("a"))
      Con{Expected{"r", r}, Nil{}}
    case 11n:
      q = A.mul(variable("x"), variable("x"))
      Con{Expected{"q", q}, Nil{}}
    case 12n:
      r = A.sqrt(variable("a"))
      Con{Expected{"r", r}, Nil{}}
    case 13n:
      B = A.exp(A.mul(variable("x"), A.atom(A.LogVariable{"A"})))
      Con{Expected{"B", B}, Nil{}}
    case 14n:
      B = A.exp(A.mul(variable("x"), A.atom(A.LogVariable{"A"})))
      C = A.exp(A.mul(A.mul(variable("x"), variable("y")), A.atom(A.LogVariable{"A"})))
      Con{Expected{"B", B}, Con{Expected{"C", C}, Nil{}}}
    case 15n:
      u = A.mul(variable("x"), A.atom(A.LogVariable{"B"}))
      Con{Expected{"u", u}, Nil{}}
    case 16n:
      f = A.exp(variable("x"))
      Con{Expected{"f", f}, Nil{}}
    case 17n:
      u = A.mul(variable("x"), A.atom(A.LogConstant{A.rational(False{}, 2n, 1n)}))
      f = A.exp(A.mul(variable("x"), A.atom(A.LogConstant{A.rational(False{}, 2n, 1n)})))
      Con{Expected{"u", u}, Con{Expected{"f", f}, Nil{}}}
    case 18n:
      exponent_base = A.exp(variable("x"))
      f = A.exp(A.mul(variable("x"), variable("x")))
      Con{Expected{"A", exponent_base}, Con{Expected{"f", f}, Nil{}}}
    case 19n:
      r = divide(integer(1n), variable("x"))
      Con{Expected{"r", r}, Nil{}}
    case 20n:
      f = A.exp(variable("x"))
      p = A.add(A.exp(variable("x")), variable("c"))
      Con{Expected{"f", f}, Con{Expected{"p", p}, Nil{}}}
    case 21n:
      p = A.sub(A.exp(variable("x")), integer(1n))
      Con{Expected{"p", p}, Nil{}}
    case 22n:
      f = A.exp(A.mul(integer(2n), variable("x")))
      h = divide(A.exp(A.mul(integer(2n), variable("x"))), integer(2n))
      p = A.add(divide(A.exp(A.mul(integer(2n), variable("x"))), integer(2n)), variable("c"))
      Con{Expected{"f", f}, Con{Expected{"h", h}, Con{Expected{"p", p}, Nil{}}}}
    case 23n:
      r = A.atom(A.LogVariable{"x"})
      p = A.add(A.atom(A.LogVariable{"x"}), variable("c"))
      Con{Expected{"r", r}, Con{Expected{"p", p}, Nil{}}}
    case 24n:
      f = A.exp(A.add(A.mul(integer(2n), variable("x")), A.mul(integer(3n), variable("y"))))
      Con{Expected{"f", f}, Nil{}}
    case 25n:
      f = A.exp(A.mul(variable("x"), variable("y")))
      Con{Expected{"f", f}, Nil{}}
    case 26n:
      q = A.add(A.mul(variable("x"), variable("x")), A.mul(variable("y"), variable("y")))
      Con{Expected{"q", q}, Nil{}}
    case 27n:
      f = A.exp(A.neg(variable("t")))
      Con{Expected{"f", f}, Nil{}}
    case 28n:
      u = A.exp(A.sub(variable("x"), variable("t")))
      Con{Expected{"u", u}, Nil{}}
    case 29n:
      +s = A.add(integer(1n), A.mul(integer(4n), variable("t")))
      +q = A.mul(variable("x"), variable("x"))
      +r = divide(q, s)
      +h = A.sqrt(s)
      u = divide(A.exp(A.neg(r)), h)
      Con{Expected{"s", s}, Con{Expected{"q", q}, Con{Expected{"r", r}, Con{Expected{"h", h}, Con{Expected{"u", u}, Nil{}}}}}}
    case 30n:
      u = A.sub(A.mul(variable("x"), variable("x")), A.mul(variable("y"), variable("y")))
      Con{Expected{"u", u}, Nil{}}
    case 31n:
      u = divide(variable("x"), A.add(integer(1n), variable("t")))
      Con{Expected{"u", u}, Nil{}}
    case 32n:
      q = A.sub(variable("x"), variable("t"))
      Con{Expected{"q", q}, Nil{}}
    case 33n:
      f = A.add(variable("x"), variable("y"))
      u = A.add(divide(A.mul(variable("x"), variable("x")), integer(2n)), A.mul(variable("x"), variable("y")))
      v = A.add(A.mul(variable("x"), variable("y")), divide(A.mul(variable("y"), variable("y")), integer(2n)))
      m = divide(A.mul(A.mul(variable("x"), variable("y")), A.add(variable("x"), variable("y"))), integer(2n))
      Con{Expected{"f", f}, Con{Expected{"u", u}, Con{Expected{"v", v}, Con{Expected{"m", m}, Nil{}}}}}
    case 34n:
      u = A.add(A.mul(A.neg(integer(2n)), variable("x")), variable("y"))
      v = A.mul(integer(3n), variable("y"))
      f = A.add(A.mul(A.neg(integer(2n)), variable("x")), A.mul(integer(4n), variable("y")))
      g = A.mul(integer(6n), A.add(A.mul(A.neg(integer(2n)), variable("x")), A.mul(integer(4n), variable("y"))))
      j = A.neg(integer(6n))
      Con{Expected{"u", u}, Con{Expected{"v", v}, Con{Expected{"f", f}, Con{Expected{"g", g}, Con{Expected{"j", j}, Nil{}}}}}}
    case 35n:
      p = divide(A.neg(variable("y")), integer(2n))
      q = divide(variable("x"), integer(2n))
      Con{Expected{"p", p}, Con{Expected{"q", q}, Nil{}}}
    case _: Nil{}
