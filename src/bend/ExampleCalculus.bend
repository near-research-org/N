import Base
import ./MathAlgebra.bend as A

def unknown() -> A.Poly:
  A.constant(A.Overflow{})

def choose_inverse(value: Maybe<&2, A.Poly>) -> A.Poly:
  match value:
    case Some{inverse}: inverse
    case None{}: unknown()

def inverse(value: A.Poly) -> A.Poly:
  choose_inverse(A.invert(value))

def variable(name: String) -> A.Poly:
  A.atom(A.Variable{name})

def constant(n: Nat) -> A.Poly:
  A.integer(False{}, n)

type ExpressionPart is Data:
  Terms{items: List<&2, A.Monomial>}
  Factors{items: List<&2, A.Atom>}
  Factor{item: A.Atom}

def terms(value: A.Poly) -> ExpressionPart:
  match value:
    case A.Poly{items}: Terms{items}

def product(factors: List<&2, A.Atom>) -> A.Poly:
  A.Poly{Con{A.Monomial{A.Q{False{}, 1n, 1n}, factors}, Nil{}}}

def reciprocal_derivative(+inverse_value: A.Poly, derivative_value: A.Poly) -> A.Poly:
  A.neg(A.mul(A.mul(inverse_value, inverse_value), derivative_value))

def derive(fuel: Nat, +name: String, part: ExpressionPart) -> A.Poly:
  match fuel:
    case 0n: unknown()
    case 1n++p:
      match part:
        case Terms{Nil{}}: A.zero()
        case Factors{Nil{}}: A.zero()
        case Terms{Con{A.Monomial{q, factors}, rest}}:
          A.add(A.mul(A.constant(q), derive(p, name, Factors{factors})), derive(p, name, Terms{rest}))
        case Factors{Con{+value, +rest}}:
          A.add(A.mul(derive(p, name, Factor{value}), product(rest)),
            A.mul(A.atom(value), derive(p, name, Factors{rest})))
        case Factor{A.Variable{key}}:
          Bool.pick(A.Poly, String.eq(name, key), A.one(), A.zero())
        case Factor{A.LogVariable{+key}}:
          Bool.pick(A.Poly, String.eq(name, key), inverse(variable(key)), A.zero())
        case Factor{A.Exp{+text, +power}}:
          A.mul(A.atom(A.Exp{text, power}), derive(p, name, terms(power)))
        case Factor{A.LogSum{_, +value}}:
          A.mul(derive(p, name, terms(value)), inverse(value))
        case Factor{A.Reciprocal{A.Root{+text, +value}}}:
          A.mul(A.mul(A.constant(A.rational(True{}, 1n, 2n)), A.atom(A.Reciprocal{A.Root{text, value}})),
            A.mul(derive(p, name, terms(value)), inverse(value)))
        case Factor{A.Reciprocal{+factor}}:
          reciprocal_derivative(A.atom(A.Reciprocal{factor}), derive(p, name, Factor{factor}))
        case Factor{A.ReciprocalSum{+text, +value}}:
          reciprocal_derivative(A.atom(A.ReciprocalSum{text, value}), derive(p, name, terms(value)))
        case Factor{A.Root{+text, +value}}:
          A.mul(derive(p, name, terms(value)), inverse(A.mul(constant(2n), A.atom(A.Root{text, value}))))
        case _: A.zero()

def derivative(name: String, value: A.Poly) -> A.Poly:
  derive(512n, name, terms(value))

def known_log(value: Maybe<&2, A.Poly>) -> A.Poly:
  match value:
    case Some{log}: log
    case None{}: unknown()

def evaluate_part(fuel: Nat, +name: String, +at: A.Poly, part: ExpressionPart) -> A.Poly:
  match fuel:
    case 0n: unknown()
    case 1n++p:
      match part:
        case Terms{Nil{}}: A.zero()
        case Factors{Nil{}}: A.one()
        case Terms{Con{A.Monomial{q, factors}, rest}}:
          A.add(A.mul(A.constant(q), evaluate_part(p, name, at, Factors{factors})),
            evaluate_part(p, name, at, Terms{rest}))
        case Factors{Con{value, rest}}:
          A.mul(evaluate_part(p, name, at, Factor{value}), evaluate_part(p, name, at, Factors{rest}))
        case Factor{A.Variable{+key}}:
          Bool.pick(A.Poly, String.eq(name, key), at, variable(key))
        case Factor{A.LogVariable{+key}}:
          Bool.pick(A.Poly, String.eq(name, key), known_log(A.log_value(at)), A.atom(A.LogVariable{key}))
        case Factor{A.LogSum{_, value}}: known_log(A.log_value(evaluate_part(p, name, at, terms(value))))
        case Factor{A.Exp{_, power}}: A.exp(evaluate_part(p, name, at, terms(power)))
        case Factor{A.Reciprocal{factor}}: inverse(evaluate_part(p, name, at, Factor{factor}))
        case Factor{A.ReciprocalSum{_, value}}: inverse(evaluate_part(p, name, at, terms(value)))
        case Factor{A.Root{_, value}}: A.sqrt(evaluate_part(p, name, at, terms(value)))
        case Factor{value}: A.atom(value)

def evaluate(name: String, at: A.Poly, value: A.Poly) -> A.Poly:
  evaluate_part(512n, name, at, terms(value))

def second(+name: String, value: A.Poly) -> A.Poly:
  derivative(name, derivative(name, value))

def count_factor(+name: String, factors: List<&2, A.Atom>) -> Nat:
  match factors:
    case Nil{}: 0n
    case Con{value, rest}:
      Nat.add(Bool.pick(Nat, A.atom_equal(value, A.Variable{name}), 1n, 0n), count_factor(name, rest))

def antiderivative_monomial(+name: String, coefficient: A.Rat, +factors: List<&2, A.Atom>) -> A.Poly:
  divisor = A.constant(A.rational(False{}, 1n, 1n+count_factor(name, factors)))
  A.mul(A.mul(divisor, variable(name)), A.Poly{Con{A.Monomial{coefficient, factors}, Nil{}}})

def antiderivative_terms(+name: String, terms: List<&2, A.Monomial>) -> A.Poly:
  match terms:
    case Nil{}: A.zero()
    case Con{A.Monomial{coefficient, factors}, rest}:
      A.add(antiderivative_monomial(name, coefficient, factors), antiderivative_terms(name, rest))

# Definite integrals on the polynomial scopes have exact rational coefficients.
def polynomial_primitive(name: String, value: A.Poly) -> A.Poly:
  match value:
    case A.Poly{terms}: antiderivative_terms(name, terms)

def polynomial_integral(+name: String, lower: A.Poly, upper: A.Poly, value: A.Poly) -> A.Poly:
  +primitive = polynomial_primitive(name, value)
  A.sub(evaluate(name, upper, primitive), evaluate(name, lower, primitive))

def affine_exponential_rate(+name: String, +power: A.Poly) -> A.Poly:
  +rate = derivative(name, power)
  Bool.pick(A.Poly, A.is_zero(derivative(name, rate)), inverse(rate), unknown())

def exponential_primitive(name: String, f: A.Poly) -> A.Poly:
  match f:
    case A.Poly{Con{A.Monomial{q, Con{A.Exp{+text, +power}, Nil{}}}, Nil{}}}:
      A.mul(A.mul(A.constant(q), A.atom(A.Exp{text, power})), affine_exponential_rate(name, power))
    case _: unknown()

def exponential_integral(+name: String, lower: A.Poly, upper: A.Poly, f: A.Poly) -> A.Poly:
  +primitive = exponential_primitive(name, f)
  A.sub(evaluate(name, upper, primitive), evaluate(name, lower, primitive))
