import Base
import ./Canonical.bend as C
import ./CanonicalMath.bend as M
import ./MathAlgebra.bend as A
import ./ExampleCalculus.bend as Calc

type Residual is Data:
  Residual{label: String, value: A.Poly}

def value(+name: String, bindings: List<&2, M.Binding>) -> A.Poly:
  match bindings:
    case Nil{}: Calc.unknown()
    case Con{M.Binding{+key, Some{found}}, rest}:
      Bool.pick(A.Poly, String.eq(name, key), found, value(name, rest))
    case Con{_, rest}: value(name, rest)

def scale(n: Nat, p: A.Poly) -> A.Poly:
  A.mul(Calc.constant(n), p)

def square(+p: A.Poly) -> A.Poly:
  A.mul(p, p)

def derivative_equals(+label: String, coordinate: String, f: A.Poly, g: A.Poly) -> Residual:
  Residual{label, A.sub(Calc.derivative(coordinate, f), g)}

def initial(coordinate: String, f: A.Poly, g: A.Poly) -> Residual:
  Residual{"initial value", A.sub(Calc.evaluate(coordinate, A.zero(), f), g)}

def inverse_log(found: Maybe<&2, A.Poly>) -> A.Poly:
  match found:
    case None{}: Calc.unknown()
    case Some{power}:
      A.sub(A.mul(power, Calc.inverse(A.atom(A.LogVariable{"A"}))), Calc.variable("x"))

def rectangle(+f: A.Poly, +first: String, second: String) -> A.Poly:
  +a = Calc.variable("a")
  +b = Calc.variable("b")
  +c = Calc.variable("c")
  +d = Calc.variable("d")
  +order = String.eq(first, "x")
  inner = Calc.polynomial_integral(first, Bool.pick(A.Poly, order, a, c), Bool.pick(A.Poly, order, b, d), f)
  Calc.polynomial_integral(second, Bool.pick(A.Poly, order, c, a), Bool.pick(A.Poly, order, d, b), inner)

def corner_sum(+m: A.Poly) -> A.Poly:
  +across = A.sub(Calc.evaluate("x", Calc.variable("b"), m), Calc.evaluate("x", Calc.variable("a"), m))
  A.sub(Calc.evaluate("y", Calc.variable("d"), across), Calc.evaluate("y", Calc.variable("c"), across))

def mixed_primitive(+f: A.Poly, +u: A.Poly, +v: A.Poly, +m: A.Poly) -> List<&2, Residual>:
  +corners = corner_sum(m)
  Con{derivative_equals("x primitive", "x", u, f),
  Con{derivative_equals("y primitive", "y", v, f),
  Con{derivative_equals("mixed primitive via x", "y", m, u),
  Con{derivative_equals("mixed primitive via y", "x", m, v),
  Con{Residual{"rectangle x then y", A.sub(rectangle(f, "x", "y"), corners)},
  Con{Residual{"rectangle y then x", A.sub(rectangle(f, "y", "x"), corners)}, Nil{}}}}}}}

def absolute(value: Maybe<&2, A.Rat>) -> A.Poly:
  match value:
    case Some{A.Q{_, n, d}}: A.constant(A.rational(False{}, n, d))
    case _: Calc.unknown()

def affine_image(+u: A.Poly, +v: A.Poly, f: A.Poly, +u_slope: A.Poly, +v_slope: A.Poly) -> A.Poly:
  +image_u = Calc.variable("image_u")
  +image_v = Calc.variable("image_v")
  +source_y = A.mul(A.sub(image_v, Calc.evaluate("y", A.zero(), v)), Calc.inverse(v_slope))
  +u_at_height = Calc.evaluate("y", source_y, u)
  source_x = A.mul(A.sub(image_u, Calc.evaluate("x", A.zero(), u_at_height)), Calc.inverse(u_slope))
  density = Calc.evaluate("x", source_x, Calc.evaluate("y", source_y, f))
  strip = Calc.polynomial_integral("image_u", Calc.evaluate("x", Calc.variable("b"), u_at_height),
    Calc.evaluate("x", Calc.variable("a"), u_at_height), density)
  Calc.polynomial_integral("image_v", Calc.evaluate("y", Calc.variable("c"), v),
    Calc.evaluate("y", Calc.variable("d"), v), strip)

def area_weight(+u: A.Poly, +v: A.Poly, +f: A.Poly, +g: A.Poly, j: A.Poly) -> List<&2, Residual>:
  +u_slope = Calc.derivative("x", u)
  +v_slope = Calc.derivative("y", v)
  +determinant = A.sub(A.mul(u_slope, v_slope), A.mul(Calc.derivative("y", u), Calc.derivative("x", v)))
  Con{Residual{"Jacobian determinant", A.sub(determinant, j)},
  Con{Residual{"absolute determinant weight", A.sub(g, A.mul(f, absolute(A.as_rat(determinant))))},
  Con{Residual{"affine change of variables", A.sub(affine_image(u, v, f, u_slope, v_slope), rectangle(g, "x", "y"))}, Nil{}}}}

def green(+p: A.Poly, +q: A.Poly) -> List<&2, Residual>:
  +a = Calc.variable("a")
  +b = Calc.variable("b")
  +c = Calc.variable("c")
  +d = Calc.variable("d")
  curl = A.sub(Calc.derivative("x", q), Calc.derivative("y", p))
  +boundary = A.add(Calc.polynomial_integral("x", a, b, A.sub(Calc.evaluate("y", c, p), Calc.evaluate("y", d, p))),
    Calc.polynomial_integral("y", c, d, A.sub(Calc.evaluate("x", b, q), Calc.evaluate("x", a, q))))
  Con{Residual{"Green rectangle circulation", A.sub(boundary, rectangle(curl, "x", "y"))},
  Con{Residual{"rectangle area from circulation", A.sub(boundary, A.mul(A.sub(b, a), A.sub(d, c)))}, Nil{}}}

def for_example(number: Nat, +bindings: List<&2, M.Binding>) -> List<&2, Residual>:
  match number:
    case 13n: Con{Residual{"inverse logarithm with A != 1", inverse_log(A.log_value(value("B", bindings)))}, Nil{}}
    case 16n:
      +f = value("f", bindings)
      Con{derivative_equals("self derivative", "x", f, f),
      Con{Residual{"second derivative", A.sub(Calc.second("x", f), f)}, Nil{}}}
    case 17n:
      +f = value("f", bindings)
      ln2 = A.atom(A.LogConstant{A.rational(False{}, 2n, 1n)})
      Con{derivative_equals("base two derivative", "x", f, A.mul(ln2, f)), Nil{}}
    case 18n:
      +f = value("f", bindings)
      +x = Calc.variable("x")
      Con{derivative_equals("chain rule", "x", f, A.mul(scale(2n, x), f)),
      Con{Residual{"second derivative", A.sub(Calc.second("x", f), A.mul(A.add(Calc.constant(2n), scale(4n, square(x))), f))}, Nil{}}}
    case 19n:
      Con{derivative_equals("reciprocal derivative", "x", value("r", bindings), A.neg(square(Calc.inverse(Calc.variable("x"))))), Nil{}}
    case 20n:
      +p = value("p", bindings)
      Con{derivative_equals("antiderivative", "x", p, value("f", bindings)),
      Con{derivative_equals("additive constant", "c", p, A.one()), Nil{}}}
    case 21n:
      +p = value("p", bindings)
      +f = value("f", bindings)
      +x = Calc.variable("x")
      Con{derivative_equals("antiderivative", "x", p, f),
      Con{initial("x", p, A.zero()),
      Con{Residual{"definite integral", A.sub(Calc.exponential_integral("x", A.zero(), x, f), p)}, Nil{}}}}
    case 22n: Con{derivative_equals("antiderivative", "x", value("p", bindings), value("f", bindings)), Nil{}}
    case 23n:
      Con{derivative_equals("logarithmic antiderivative", "x", value("p", bindings), Calc.inverse(Calc.variable("x"))), Nil{}}
    case 24n:
      +f = value("f", bindings)
      +dx = Calc.derivative("x", f)
      +dy = Calc.derivative("y", f)
      +v = Calc.variable("v")
      +w = Calc.variable("w")
      Con{Residual{"partial x", A.sub(dx, scale(2n, f))},
      Con{Residual{"partial y", A.sub(dy, scale(3n, f))},
      Con{derivative_equals("xx", "x", dx, scale(4n, f)),
      Con{derivative_equals("xy", "y", dx, scale(6n, f)),
      Con{derivative_equals("yx", "x", dy, scale(6n, f)),
      Con{derivative_equals("yy", "y", dy, scale(9n, f)),
      Con{Residual{"directional derivative", A.sub(A.add(A.mul(v, dx), A.mul(w, dy)),
        A.mul(A.add(scale(2n, v), scale(3n, w)), f))}, Nil{}}}}}}}}
    case 25n:
      +f = value("f", bindings)
      +x = Calc.variable("x")
      +y = Calc.variable("y")
      +dx = Calc.derivative("x", f)
      Con{Residual{"partial x", A.sub(dx, A.mul(y, f))},
      Con{derivative_equals("partial y", "y", f, A.mul(x, f)),
      Con{derivative_equals("mixed", "y", dx, A.mul(A.add(A.one(), A.mul(x, y)), f)), Nil{}}}}
    case 26n:
      +q = value("q", bindings)
      +dx = Calc.derivative("x", q)
      Con{Residual{"gradient x", A.sub(dx, scale(2n, Calc.variable("x")))},
      Con{derivative_equals("gradient y", "y", q, scale(2n, Calc.variable("y"))),
      Con{derivative_equals("xx", "x", dx, Calc.constant(2n)),
      Con{derivative_equals("xy", "y", dx, A.zero()),
      Con{Residual{"yy", A.sub(Calc.second("y", q), Calc.constant(2n))}, Nil{}}}}}}
    case 27n:
      +f = value("f", bindings)
      Con{derivative_equals("ODE", "t", f, A.neg(f)), Con{initial("t", f, A.one()), Nil{}}}
    case 28n:
      +u = value("u", bindings)
      +dt = Calc.derivative("t", u)
      +initial_value = A.exp(Calc.variable("x"))
      Con{Residual{"transport", A.add(dt, Calc.derivative("x", u))},
      Con{Residual{"wave", A.sub(Calc.second("t", u), Calc.second("x", u))},
      Con{initial("t", u, initial_value),
      Con{Residual{"initial time derivative", A.add(Calc.evaluate("t", A.zero(), dt), initial_value)}, Nil{}}}}}
    case 29n:
      +u = value("u", bindings)
      +x = Calc.variable("x")
      +s_inv = Calc.inverse(value("s", bindings))
      +dt = Calc.derivative("t", u)
      Con{Residual{"heat", A.sub(dt, Calc.second("x", u))},
      Con{Residual{"initial Gaussian", A.sub(Calc.evaluate("t", A.zero(), u), A.exp(A.neg(square(x))))},
      Con{Residual{"explicit time derivative", A.sub(dt, A.mul(A.sub(scale(4n, square(A.mul(x, s_inv))), scale(2n, s_inv)), u))}, Nil{}}}}
    case 30n:
      +u = value("u", bindings)
      Con{Residual{"Laplace", A.add(Calc.second("x", u), Calc.second("y", u))}, Nil{}}
    case 31n:
      +u = value("u", bindings)
      Con{Residual{"Burgers", A.add(Calc.derivative("t", u), A.mul(u, Calc.derivative("x", u)))},
      Con{initial("t", u, Calc.variable("x")), Nil{}}}
    case 33n: mixed_primitive(value("f", bindings), value("u", bindings), value("v", bindings), value("m", bindings))
    case 34n: area_weight(value("u", bindings), value("v", bindings), value("f", bindings), value("g", bindings), value("j", bindings))
    case 35n: green(value("p", bindings), value("q", bindings))
    case _: Nil{}

def observations(rows: List<&2, C.Statement>) -> List<&2, A.Poly>:
  match rows:
    case Nil{}: Nil{}
    case Con{C.Statement{_, terms, Nil{}}, rest}:
      Con{M.terms(M.Circle{}, terms, A.zero()), observations(rest)}
    case Con{_, rest}: observations(rest)

def circle_observation(scope: C.Scope) -> List<&2, A.Poly>:
  match scope:
    case C.Scope{rows}: observations(rows)

type Projection is Data:
  Projection{text: String, residuals: List<&2, Residual>}

def circle_checks(+turns: A.Poly) -> Projection:
  +k = scale(2n, A.atom(A.Pi{}))
  +phase = A.mul(k, turns)
  +dx = Calc.derivative("x", phase)
  +dt = Calc.derivative("t", phase)
  +wave_cos = A.sub(square(dx), square(dt))
  +wave_sin = A.sub(Calc.derivative("t", dt), Calc.derivative("x", dx))
  +z = A.endpoint(turns)
  expected = A.endpoint(A.sub(Calc.variable("x"), Calc.variable("t")))
  # For z = exp(i*phase), z_x / (i*z) = phase_x. The coefficients
  # of cos(phase) and sin(phase) in the real wave residual are both checked.
  Projection{A.show(z),
    Con{Residual{"circular projection", A.sub(z, expected)},
    Con{Residual{"circular derivative x", A.sub(dx, k)},
    Con{Residual{"circular derivative t", A.add(dt, k)},
    Con{Residual{"circular transport", A.add(dt, dx)},
    Con{Residual{"circular wave", A.add(wave_cos, A.mul(Calc.variable("I"), wave_sin))},
    Con{Residual{"real wave", A.add(A.mul(Calc.variable("cos(phase)"), wave_cos),
      A.mul(Calc.variable("sin(phase)"), wave_sin))}, Nil{}}}}}}}}

def project_circle(observed: List<&2, A.Poly>, bindings: List<&2, M.Binding>) -> Projection:
  match observed:
    case Con{turns, Nil{}}: circle_checks(M.substitutions(bindings, turns))
    case _: Projection{"", Con{Residual{"circular observation", Calc.unknown()}, Nil{}}}

def project(number: Nat, scope: C.Scope, bindings: List<&2, M.Binding>) -> Projection:
  match number:
    case 32n: project_circle(circle_observation(scope), bindings)
    case _: Projection{"", Nil{}}
