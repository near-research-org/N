# Exact sparse polynomials for the ordinary-math readings of N.
import Base
import ./CanonicalAmounts.bend as Amounts

type Rat is Data:
  Q{negative: Bool, numerator: Nat, denominator: Nat}
  Overflow{}

def max_nat() -> Nat:
  Nat.add(Nat.mul(2814749767n, 100000n), 10655n)

def checked_mul(+a: Nat, +b: Nat) -> Maybe<&2, Nat>:
  match a:
    case 0n: Some{0n}
    case 1n+p:
      Bool.pick(Maybe<&2, Nat>, Nat.is_le(b, Nat.div(max_nat(), 1n+p)),
        Some{Nat.mul(1n+p, b)}, None{})

def gcd(fuel: Nat, a: Nat, +b: Nat) -> Nat:
  match fuel b:
    case _ 0n: a
    case 0n _: 1n
    case 1n+p 1n+q: gcd(p, 1n+q, Nat.mod(a, 1n+q))

def rational(negative: Bool, +n: Nat, +d: Nat) -> Rat:
  match n d:
    case _ 0n: Overflow{}
    case 0n _: Q{False{}, 0n, 1n}
    case 1n+p 1n+q:
      +g = gcd(80n, 1n+p, 1n+q)
      Q{negative, Nat.div(1n+p, g), Nat.div(1n+q, g)}

def rational_parts(negative: Bool, n: Maybe<&2, Nat>, d: Maybe<&2, Nat>) -> Rat:
  match n d:
    case Some{a} Some{b}: rational(negative, a, b)
    case _ _: Overflow{}

def rneg(q: Rat) -> Rat:
  match q:
    case Q{_, 0n, _}: Q{False{}, 0n, 1n}
    case Q{sign, n, d}: Q{Bool.not(sign), n, d}
    case Overflow{}: Overflow{}

def same_bool(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}: True{}
    case False{} False{}: True{}
    case _ _: False{}

def rmul(a: Rat, b: Rat) -> Rat:
  match a b:
    case Q{sa, +na, +da} Q{sb, +nb, +db}:
      +x = gcd(80n, na, db)
      +y = gcd(80n, nb, da)
      rational_parts(Bool.not(same_bool(sa, sb)), checked_mul(Nat.div(na, x), Nat.div(nb, y)),
        checked_mul(Nat.div(da, y), Nat.div(db, x)))
    case _ _: Overflow{}

def added(sign: Bool, other: Bool, same: Bool, +n: Nat, +m: Nat, +d: Maybe<&2, Nat>) -> Rat:
  match same:
    case True{}:
      Bool.pick(Rat, Nat.is_le(n, Nat.sub(max_nat(), m)),
        rational_parts(sign, Some{Nat.add(n, m)}, d), Overflow{})
    case False{}:
      Bool.pick(Rat, Nat.is_le(m, n),
        rational_parts(sign, Some{Nat.sub(n, m)}, d), rational_parts(other, Some{Nat.sub(m, n)}, d))

def add_parts(+sa: Bool, +sb: Bool, a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, d: Maybe<&2, Nat>) -> Rat:
  match a b:
    case Some{n} Some{m}: added(sa, sb, same_bool(sa, sb), n, m, d)
    case _ _: Overflow{}

def radd(a: Rat, b: Rat) -> Rat:
  match a b:
    case Q{sa, na, +da} Q{sb, nb, +db}:
      +g = gcd(80n, da, db)
      +f = Nat.div(db, g)
      add_parts(sa, sb, checked_mul(na, f), checked_mul(nb, Nat.div(da, g)), checked_mul(da, f))
    case _ _: Overflow{}

def rinv(value: Rat) -> Rat:
  match value:
    case Q{sign, n, d}: rational(sign, d, n)
    case Overflow{}: Overflow{}

def rshow(value: Rat) -> String:
  match value:
    case Q{sign, n, 1n}: Bool.pick(String, sign, "-", "") ++ Nat.show(n)
    case Q{sign, n, d}: Bool.pick(String, sign, "-", "") ++ Nat.show(n) ++ "/" ++ Nat.show(d)
    case Overflow{}: "exact arithmetic exceeded its supported range"

type Atom is Data:
  Variable{name: String}
  LogVariable{name: String}
  E{}
  Pi{}
  LogConstant{value: Rat}
  LogPi{}
  LogSum{text: String, value: Poly}
  Reciprocal{factor: Atom}
  ReciprocalSum{text: String, value: Poly}
  Root{text: String, radicand: Poly}
  Endpoint{text: String, turns: Poly}
  Exp{text: String, power: Poly}

type Monomial is Data:
  Monomial{coefficient: Rat, factors: List<&2, Atom>}

type Poly is Data:
  Poly{terms: List<&2, Monomial>}

def zero() -> Poly:
  Poly{Nil{}}

def constant(value: Rat) -> Poly:
  match value:
    case Q{_, 0n, _}: zero()
    case _: Poly{Con{Monomial{value, Nil{}}, Nil{}}}

def integer(negative: Bool, n: Nat) -> Poly:
  constant(rational(negative, n, 1n))

def one() -> Poly:
  integer(False{}, 1n)

def atom(value: Atom) -> Poly:
  Poly{Con{Monomial{Q{False{}, 1n, 1n}, Con{value, Nil{}}}, Nil{}}}

def is_zero(value: Poly) -> Bool:
  match value:
    case Poly{Nil{}}: True{}
    case _: False{}

def as_rat(value: Poly) -> Maybe<&2, Rat>:
  match value:
    case Poly{Nil{}}: Some{Q{False{}, 0n, 1n}}
    case Poly{Con{Monomial{q, Nil{}}, Nil{}}}: Some{q}
    case _: None{}

def atom_show(value: Atom) -> String:
  match value:
    case Variable{"E"}: "Symbol('E')"
    case Variable{"pi"}: "Symbol('pi')"
    case Variable{name}: name
    case LogVariable{name}: "log(" ++ name ++ ")"
    case E{}: "E"
    case Pi{}: "pi"
    case LogConstant{q}: "log(" ++ rshow(q) ++ ")"
    case Exp{text, _}: text
    case LogPi{}: "log(pi)"
    case LogSum{text, _}: text
    case Endpoint{text, _}: text
    case Root{text, _}: text
    case ReciprocalSum{text, _}: text
    case Reciprocal{a}: atom_show(a) ++ "**(-1)"

def factors_show(factors: List<&2, Atom>) -> String:
  match factors:
    case Nil{}: ""
    case Con{a, Nil{}}: atom_show(a)
    case Con{a, rest}: atom_show(a) ++ "*" ++ factors_show(rest)

def monomial_show(q: Rat, factors: List<&2, Atom>) -> String:
  match q factors:
    case _ Nil{}: rshow(q)
    case Q{False{}, 1n, 1n} _: factors_show(factors)
    case Q{True{}, 1n, 1n} _: "-" ++ factors_show(factors)
    case _ _: rshow(q) ++ "*" ++ factors_show(factors)

def remaining_show(terms: List<&2, Monomial>) -> String:
  match terms:
    case Nil{}: ""
    case Con{Monomial{Q{True{}, n, d}, factors}, rest}:
      " - " ++ monomial_show(Q{False{}, n, d}, factors) ++ remaining_show(rest)
    case Con{Monomial{q, factors}, rest}:
      " + " ++ monomial_show(q, factors) ++ remaining_show(rest)

def show(value: Poly) -> String:
  match value:
    case Poly{Nil{}}: "0"
    case Poly{Con{Monomial{q, factors}, tail}}: monomial_show(q, factors) ++ remaining_show(tail)

def atom_key(value: Atom) -> String:
  match value:
    case Variable{name}: "v:" ++ name
    case _: "a:" ++ atom_show(value)

def atom_equal(a: Atom, b: Atom) -> Bool:
  String.eq(atom_key(a), atom_key(b))

def keep_factor(a: Atom, dropped: Maybe<&2, List<&2, Atom>>) -> Maybe<&2, List<&2, Atom>>:
  match dropped:
    case Some{rest}: Some{Con{a, rest}}
    case None{}: None{}

def drop_factor(+target: Atom, factors: List<&2, Atom>) -> Maybe<&2, List<&2, Atom>>:
  match factors:
    case Nil{}: None{}
    case Con{+a, +tail}: Bool.pick(Maybe<&2, List<&2, Atom>>, atom_equal(target, a),
      Some{tail}, keep_factor(a, drop_factor(target, tail)))

def same_factors(a: List<&2, Atom>, b: List<&2, Atom>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case Con{a1, tail1} Con{b1, tail2}: {atom_equal(a1, b1) && same_factors(tail1, tail2) : Bool}
    case _ _: False{}

def atom_order(a: Atom, b: Atom) -> Bool:
  String.is_ge(atom_key(a), atom_key(b))

def cons_term(q: Rat, factors: List<&2, Atom>, rest: List<&2, Monomial>) -> List<&2, Monomial>:
  match q:
    case Q{_, 0n, _}: rest
    case _: Con{Monomial{q, factors}, rest}

def insert(+q: Rat, +a: List<&2, Atom>, terms: List<&2, Monomial>) -> List<&2, Monomial>:
  match terms:
    case Nil{}: cons_term(q, a, Nil{})
    case Con{Monomial{+p, +b}, +rest}:
      Bool.pick(List<&2, Monomial>, same_factors(a, b), cons_term(radd(p, q), b, rest),
        Con{Monomial{p, b}, insert(q, a, rest)})

def add_terms(a: List<&2, Monomial>, b: List<&2, Monomial>) -> List<&2, Monomial>:
  match a:
    case Nil{}: b
    case Con{Monomial{q, factors}, rest}: add_terms(rest, insert(q, factors, b))

def add(a: Poly, b: Poly) -> Poly:
  match a b:
    case Poly{left} Poly{right}: Poly{add_terms(right, left)}

def neg_terms(terms: List<&2, Monomial>) -> List<&2, Monomial>:
  match terms:
    case Nil{}: Nil{}
    case Con{Monomial{q, factors}, rest}: Con{Monomial{rneg(q), factors}, neg_terms(rest)}

def neg(value: Poly) -> Poly:
  match value:
    case Poly{terms}: Poly{neg_terms(terms)}

def sub(a: Poly, b: Poly) -> Poly:
  add(a, neg(b))

def inverse_factor(a: Atom) -> Atom:
  match a:
    case Reciprocal{inner}: inner
    case _: Reciprocal{a}

def add_factor(a: Atom, found: Maybe<&2, List<&2, Atom>>, previous: List<&2, Atom>) -> List<&2, Atom>:
  match found:
    case Some{rest}: rest
    case None{}: Con{a, previous}

def cancel_factors(a: List<&2, Atom>, +b: List<&2, Atom>) -> List<&2, Atom>:
  match a:
    case Nil{}: List.sort(~Atom, ~atom_order, b)
    case Con{+head, tail}: cancel_factors(tail, add_factor(head, drop_factor(inverse_factor(head), b), b))

def times_term(+q: Rat, +a: List<&2, Atom>, b: List<&2, Monomial>, acc: List<&2, Monomial>) -> List<&2, Monomial>:
  match b:
    case Nil{}: acc
    case Con{Monomial{p, factors}, rest}:
      times_term(q, a, rest, insert(rmul(q, p), cancel_factors(a, factors), acc))

def times_terms(a: List<&2, Monomial>, +b: List<&2, Monomial>, acc: List<&2, Monomial>) -> List<&2, Monomial>:
  match a:
    case Nil{}: acc
    case Con{Monomial{q, factors}, rest}: times_terms(rest, b, times_term(q, factors, b, acc))

def mul(a: Poly, b: Poly) -> Poly:
  match a b:
    case Poly{left} Poly{right}: Poly{times_terms(left, right, Nil{})}

def exp(+power: Poly) -> Poly:
  match power:
    case Poly{Nil{}}: one()
    case Poly{Con{Monomial{Q{False{}, 1n, 1n}, Nil{}}, Nil{}}}: atom(E{})
    case Poly{Con{Monomial{Q{False{}, 1n, 1n}, Con{LogVariable{name}, Nil{}}}, Nil{}}}: atom(Variable{name})
    case Poly{Con{Monomial{Q{False{}, 1n, 1n}, Con{LogConstant{q}, Nil{}}}, Nil{}}}: constant(q)
    case Poly{Con{Monomial{Q{False{}, 1n, 1n}, Con{LogPi{}, Nil{}}}, Nil{}}}: atom(Pi{})
    case Poly{Con{Monomial{Q{False{}, 1n, 1n}, Con{LogSum{_, value}, Nil{}}}, Nil{}}}: value
    case _: atom(Exp{"exp(" ++ show(power) ++ ")", power})

def log_value(+value: Poly) -> Maybe<&2, Poly>:
  match value:
    case Poly{Con{Monomial{Q{False{}, 1n, 1n}, Con{E{}, Nil{}}}, Nil{}}}: Some{one()}
    case Poly{Con{Monomial{Q{False{}, 1n, 1n}, Con{Pi{}, Nil{}}}, Nil{}}}: Some{atom(LogPi{})}
    case Poly{Con{Monomial{Q{False{}, 1n, 1n}, Con{Exp{_, power}, Nil{}}}, Nil{}}}: Some{power}
    case Poly{Con{Monomial{Q{False{}, 1n, 1n}, Con{Variable{name}, Nil{}}}, Nil{}}}: Some{atom(LogVariable{name})}
    case Poly{Con{Monomial{Q{False{}, 1n, 1n}, Nil{}}, Nil{}}}: Some{zero()}
    case Poly{Con{Monomial{Q{False{}, 1n+n, d}, Nil{}}, Nil{}}}:
      Some{atom(LogConstant{Q{False{}, 1n+n, d}})}
    case Poly{Con{Monomial{_, Nil{}}, Nil{}}}: None{}
    case Poly{Nil{}}: None{}
    case _: Some{atom(LogSum{"log(" ++ show(value) ++ ")", value})}

def rat_from_parts(sign: Bool, left: Maybe<&2, Nat>, right: Maybe<&2, Nat>) -> Maybe<&2, Rat>:
  match left right:
    case Some{n} Some{1n+d}: Some{rational(sign, n, 1n+d)}
    case _ _: None{}

def digits(text: String) -> Maybe<&2, Nat>:
  match text:
    case SNil{}: None{}
    case _: Amounts.decimal(text, Some{0n})

def times_ten(value: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match value:
    case Some{n}: checked_mul(n, 10n)
    case None{}: None{}

def pow10(n: Nat) -> Maybe<&2, Nat>:
  match n:
    case 0n: Some{1n}
    case 1n+p: times_ten(pow10(p))

def decimal_parts(sign: Bool, input: List<&2, String>) -> Maybe<&2, Rat>:
  match input:
    case Con{n, Nil{}}: rat_from_parts(sign, digits(n), Some{1n})
    case Con{before, Con{+after, Nil{}}}:
      rat_from_parts(sign, digits(before ++ after), pow10(Nat.min(String.length(after), 16n)))
    case _: None{}

def decimal(+text: String) -> Maybe<&2, Rat>:
  match text:
    case SCon{Chr{45}, rest}: decimal_parts(True{}, String.split(rest, '.'))
    case SCon{Chr{43}, rest}: decimal_parts(False{}, String.split(rest, '.'))
    case _: decimal_parts(False{}, String.split(text, '.'))

def parsed_rat(value: Rat) -> Maybe<&2, Poly>:
  match value:
    case Overflow{}: None{}
    case _: Some{constant(value)}

def divided(a: Maybe<&2, Rat>, b: Maybe<&2, Rat>) -> Maybe<&2, Poly>:
  match a b:
    case Some{q} Some{d}: parsed_rat(rmul(q, rinv(d)))
    case _ _: None{}

def scale_power(negative: Bool, value: Rat, power: Maybe<&2, Nat>) -> Maybe<&2, Rat>:
  match power:
    case Some{+p}: Some{rmul(value, Bool.pick(Rat, negative,
      Q{False{}, 1n, p}, Q{False{}, p, 1n}))}
    case None{}: None{}

def scale_decimal(negative: Bool, mantissa: Maybe<&2, Rat>, exponent: Maybe<&2, Nat>) -> Maybe<&2, Rat>:
  match mantissa exponent:
    case Some{Q{_, 0n, _}} Some{_}: Some{Q{False{}, 0n, 1n}}
    case Some{q} Some{p}: scale_power(negative, q, pow10(Nat.min(p, 16n)))
    case _ _: None{}

def exponent_of(+text: String, mantissa: Maybe<&2, Rat>) -> Maybe<&2, Rat>:
  match text:
    case SCon{Chr{45}, rest}: scale_decimal(True{}, mantissa, digits(rest))
    case SCon{Chr{43}, rest}: scale_decimal(False{}, mantissa, digits(rest))
    case _: scale_decimal(False{}, mantissa, digits(text))

def scientific_parts(parts: List<&2, String>) -> Maybe<&2, Rat>:
  match parts:
    case Con{n, Nil{}}: decimal(n)
    case Con{n, Con{p, Nil{}}}: exponent_of(p, decimal(n))
    case _: None{}

def scientific_split(has_lower: Bool, value: String) -> Maybe<&2, Rat>:
  match has_lower:
    case True{}: scientific_parts(String.split(value, 'e'))
    case False{}: scientific_parts(String.split(value, 'E'))

def scientific(+value: String) -> Maybe<&2, Rat>:
  scientific_split(String.contains(value, "e"), value)

def denominator(has_dot: Bool, n: String, d: String) -> Maybe<&2, Poly>:
  match has_dot:
    case True{}: None{}
    case False{}: divided(scientific(n), decimal(d))

def parse_parts(parts: List<&2, String>) -> Maybe<&2, Poly>:
  match parts:
    case Con{n, Nil{}}: divided(scientific(n), Some{Q{False{}, 1n, 1n}})
    case Con{n, Con{+d, Nil{}}}: denominator(String.contains(d, "."), n, d)
    case _: None{}

def parse_value(+text: String) -> Maybe<&2, Poly>:
  match text:
    case "e": Some{atom(E{})}
    case "pi": Some{atom(Pi{})}
    case _: parse_parts(String.split(text, '/'))

def terms_valid(terms: List<&2, Monomial>) -> Bool:
  match terms:
    case Nil{}: True{}
    case Con{Monomial{Overflow{}, _}, _}: False{}
    case Con{_, rest}: terms_valid(rest)

def valid(value: Poly) -> Bool:
  match value:
    case Poly{terms}: terms_valid(terms)

def term_apply(+target: Atom, +replacement: Poly, factors: List<&2, Atom>, acc: Poly) -> Poly:
  match factors:
    case Nil{}: acc
    case Con{+factor, rest}: term_apply(target, replacement, rest,
      mul(acc, Bool.pick(Poly, atom_equal(factor, target), replacement, atom(factor))))

def terms_apply(+target: Atom, +replacement: Poly, terms: List<&2, Monomial>, acc: Poly) -> Poly:
  match terms:
    case Nil{}: acc
    case Con{Monomial{q, factors}, rest}:
      terms_apply(target, replacement, rest, add(acc, term_apply(target, replacement, factors, constant(q))))

def substitute(target: Atom, replacement: Poly, value: Poly) -> Poly:
  match value:
    case Poly{terms}: terms_apply(target, replacement, terms, zero())

def has_factor(+target: Atom, factors: List<&2, Atom>) -> Bool:
  match factors:
    case Nil{}: False{}
    case Con{a, rest}: {atom_equal(target, a) || has_factor(target, rest) : Bool}

def remove_target(q: Rat, found: Maybe<&2, List<&2, Atom>>) -> Poly:
  match found:
    case None{}: zero()
    case Some{factors}: Poly{Con{Monomial{q, factors}, Nil{}}}

def affine_with(+target: Atom, terms: List<&2, Monomial>, +coefficient: Poly, +rest: Poly) -> Poly & Poly:
  match terms:
    case Nil{}: (coefficient, rest)
    case Con{Monomial{+q, +factors}, tail}:
      +found = drop_factor(target, factors)
      affine_with(target, tail, add(coefficient, remove_target(q, found)),
        Bool.pick(Poly, has_factor(target, factors),
          rest, add(rest, Poly{Con{Monomial{q, factors}, Nil{}}})))

def affine(target: Atom, value: Poly) -> Poly & Poly:
  match value:
    case Poly{terms}: affine_with(target, terms, zero(), zero())

def contains_term(+target: Atom, terms: List<&2, Monomial>) -> Bool:
  match terms:
    case Nil{}: False{}
    case Con{Monomial{_, factors}, tail}:
      {has_factor(target, factors) || contains_term(target, tail) : Bool}

def contains(target: Atom, value: Poly) -> Bool:
  match value:
    case Poly{terms}: contains_term(target, terms)

def whole(value: Maybe<&2, Rat>) -> Bool:
  match value:
    case Some{Q{_, _, 1n}}: True{}
    case _: False{}


def inverse_factors(factors: List<&2, Atom>) -> List<&2, Atom>:
  match factors:
    case Nil{}: Nil{}
    case Con{factor, rest}: Con{inverse_factor(factor), inverse_factors(rest)}

def invert(+value: Poly) -> Maybe<&2, Poly>:
  match value:
    case Poly{Con{Monomial{q, factors}, Nil{}}}:
      Some{Poly{Con{Monomial{rinv(q), List.sort(~Atom, ~atom_order, inverse_factors(factors))}, Nil{}}}}
    case Poly{Nil{}}: None{}
    case _: Some{atom(ReciprocalSum{"(" ++ show(value) ++ ")**(-1)", value})}

def endpoint_constant(q: Rat, +turns: Poly) -> Poly:
  match q:
    case Q{_, _, 1n}: one()
    case Q{_, _, 2n}: integer(True{}, 1n)
    case Q{sign, n, 4n}:
      atom(Endpoint{Bool.pick(String, {same_bool(sign, Nat.is_eq(Nat.mod(n, 4n), 1n)) : Bool}, "-I", "I"), turns})
    case _: atom(Endpoint{"exp(2*I*pi*(" ++ show(turns) ++ "))", turns})

def endpoint_at(+turns: Poly, value: Maybe<&2, Rat>) -> Poly:
  match value:
    case Some{q}: endpoint_constant(q, turns)
    case None{}: atom(Endpoint{"exp(2*I*pi*(" ++ show(turns) ++ "))", turns})

def endpoint(+turns: Poly) -> Poly:
  endpoint_at(turns, as_rat(turns))

def sqrt_search(fuel: Nat, +n: Nat, +lo: Nat, +hi: Nat) -> Nat:
  match fuel:
    case 0n: lo
    case 1n+p:
      +mid = Nat.add(lo, Nat.div(Nat.sub(hi, lo), 2n))
      +small = Nat.is_le(mid, Nat.div(n, mid))
      sqrt_search(p, n, Bool.pick(Nat, small, mid, lo), Bool.pick(Nat, small, hi, mid))

def integer_sqrt(n: Nat) -> Nat:
  sqrt_search(49n, n, 0n, 16777216n)

def sqrt_rat(+n: Nat, +d: Nat, +value: Poly) -> Poly:
  +a = integer_sqrt(n)
  +b = integer_sqrt(d)
  Bool.pick(Poly, {Nat.is_eq(Nat.mul(a, a), n) && Nat.is_eq(Nat.mul(b, b), d) : Bool},
    constant(rational(False{}, a, b)), atom(Root{"sqrt(" ++ show(value) ++ ")", value}))

def sqrt_of(+value: Poly, numeric: Maybe<&2, Rat>) -> Poly:
  match numeric:
    case Some{Q{False{}, n, d}}: sqrt_rat(n, d, value)
    case _: atom(Root{"sqrt(" ++ show(value) ++ ")", value})

def sqrt(+value: Poly) -> Poly:
  sqrt_of(value, as_rat(value))

# A square-root atom denotes the nonnegative real root on its declared domain.
def square_multiply(root_found: Maybe<&2, List<&2, Atom>>, radicand: Poly, a: Atom,
                    previous: Poly, +later: List<&2, Atom>) -> Poly & List<&2, Atom>:
  match root_found:
    case Some{rest}: (mul(previous, radicand), rest)
    case None{}: (mul(previous, atom(a)), later)

def square_step(+a: Atom, previous: Poly, +later: List<&2, Atom>) -> Poly & List<&2, Atom>:
  match a:
    case Root{_, +radicand}: square_multiply(drop_factor(a, later), radicand, a, previous, later)
    case _: (mul(previous, atom(a)), later)

def square_join(fuel: Nat, next: Poly & List<&2, Atom>) -> Poly:
  match fuel next:
    case _ Tuple{value, Nil{}}: value
    case 1n+p Tuple{value, Con{factor, rest}}: square_join(p, square_step(factor, value, rest))
    case _ Tuple{_, _}: constant(Overflow{})

def square_terms(terms: List<&2, Monomial>, acc: Poly) -> Poly:
  match terms:
    case Nil{}: acc
    case Con{Monomial{q, +factors}, rest}:
      square_terms(rest, add(acc, square_join(List.length(&2, Atom, factors), (constant(q), factors))))

def reduce_squares(value: Poly) -> Poly:
  match value:
    case Poly{terms}: square_terms(terms, zero())

def clear_term(found: Maybe<&2, List<&2, Atom>>, q: Rat, factors: List<&2, Atom>, denominator: Poly) -> Poly:
  match found:
    case Some{remaining}: Poly{Con{Monomial{q, remaining}, Nil{}}}
    case None{}: mul(Poly{Con{Monomial{q, factors}, Nil{}}}, denominator)

def clear_terms(+inverse: Atom, +denominator: Poly, terms: List<&2, Monomial>, acc: Poly) -> Poly:
  match terms:
    case Nil{}: acc
    case Con{Monomial{q, +factors}, rest}:
      clear_terms(inverse, denominator, rest, add(acc, clear_term(drop_factor(inverse, factors), q, factors, denominator)))

def clear_reciprocal(inverse: Atom, denominator: Poly, value: Poly) -> Poly:
  match value:
    case Poly{terms}: clear_terms(inverse, denominator, terms, zero())

def sum_denominator(factors: List<&2, Atom>) -> Maybe<&2, Atom>:
  match factors:
    case Nil{}: None{}
    case Con{+factor, rest}:
      match factor:
        case ReciprocalSum{_, _}: Some{factor}
        case _: sum_denominator(rest)

def first_denominator(found: Maybe<&2, Atom>, alternate: Maybe<&2, Atom>) -> Maybe<&2, Atom>:
  match found:
    case Some{_}: found
    case None{}: alternate

def denominator_in(terms: List<&2, Monomial>) -> Maybe<&2, Atom>:
  match terms:
    case Nil{}: None{}
    case Con{Monomial{_, factors}, rest}: first_denominator(sum_denominator(factors), denominator_in(rest))

# Clearing denominators is only valid for equation residuals, under the recorded
# nonzero conditions. Never use this to simplify an ordinary expression value.
def clear_residual_step(value: Poly, found: Maybe<&2, Atom>) -> Poly:
  match found:
    case Some{ReciprocalSum{+text, +denom}}:
      clear_reciprocal(ReciprocalSum{text, denom}, denom, value)
    case _: value
def clear_residual(fuel: Nat, +value: Poly) -> Poly:
  match fuel value:
    case 1n+p Poly{+terms}:
      clear_residual(p, clear_residual_step(Poly{terms}, denominator_in(terms)))
    case _ _: value


type RewriteTask is Data:
  RewritePoly{value: Poly}
  RewriteAtom{value: Atom}
  RewriteFactors{factors: List<&2, Atom>}
  SumStep{}
  ProductStep{}
  ExpStep{}
  LogStep{}
  InverseStep{}
  RootStep{}
  EndpointStep{}

def may_invert(result: Maybe<&2, Poly>) -> Poly:
  match result:
    case Some{value}: value
    case None{}: constant(Overflow{})

def atom_tasks(+a: Atom, next: List<&2, RewriteTask>, stack: List<&2, Poly>) -> List<&2, RewriteTask> & List<&2, Poly>:
  match a:
    case Exp{_, power}: (Con{RewritePoly{power}, Con{ExpStep{}, next}}, stack)
    case LogSum{_, value}: (Con{RewritePoly{value}, Con{LogStep{}, next}}, stack)
    case Reciprocal{factor}: (Con{RewriteAtom{factor}, Con{InverseStep{}, next}}, stack)
    case ReciprocalSum{_, value}: (Con{RewritePoly{value}, Con{InverseStep{}, next}}, stack)
    case Root{_, value}: (Con{RewritePoly{value}, Con{RootStep{}, next}}, stack)
    case Endpoint{_, turns}: (Con{RewritePoly{turns}, Con{EndpointStep{}, next}}, stack)
    case _: (next, Con{atom(a), stack})

def atom_rewrite(exact: Bool, replacement: Poly, factor: Atom, tasks: List<&2, RewriteTask>,
                 stack: List<&2, Poly>) -> List<&2, RewriteTask> & List<&2, Poly>:
  match exact:
    case True{}: (tasks, Con{replacement, stack})
    case False{}: atom_tasks(factor, tasks, stack)

def rewrite(fuel: Nat, +target: Atom, +replacement: Poly,
            pending: List<&2, RewriteTask> & List<&2, Poly>) -> Poly:
  match fuel pending:
    case _ Tuple{Nil{}, Con{result, Nil{}}}: result
    case 1n+p Tuple{Con{RewritePoly{Poly{Nil{}}}, rest}, stack}:
      rewrite(p, target, replacement, (rest, Con{zero(), stack}))
    case 1n+p Tuple{Con{RewritePoly{Poly{Con{Monomial{q, factors}, terms}}}, rest}, stack}:
      rewrite(p, target, replacement, (Con{RewriteFactors{factors}, Con{ProductStep{},
        Con{RewritePoly{Poly{terms}}, Con{SumStep{}, rest}}}}, Con{constant(q), stack}))
    case 1n+p Tuple{Con{RewriteFactors{Nil{}}, rest}, stack}:
      rewrite(p, target, replacement, (rest, Con{one(), stack}))
    case 1n+p Tuple{Con{RewriteFactors{Con{factor, tail}}, rest}, stack}:
      rewrite(p, target, replacement, (Con{RewriteAtom{factor},
        Con{RewriteFactors{tail}, Con{ProductStep{}, rest}}}, stack))
    case 1n+p Tuple{Con{RewriteAtom{+factor}, rest}, stack}:
      rewrite(p, target, replacement, atom_rewrite(atom_equal(target, factor), replacement, factor, rest, stack))
    case 1n+p Tuple{Con{SumStep{}, rest}, Con{b, Con{a, stack}}}:
      rewrite(p, target, replacement, (rest, Con{add(a, b), stack}))
    case 1n+p Tuple{Con{ProductStep{}, rest}, Con{b, Con{a, stack}}}:
      rewrite(p, target, replacement, (rest, Con{mul(a, b), stack}))
    case 1n+p Tuple{Con{ExpStep{}, rest}, Con{value, stack}}:
      rewrite(p, target, replacement, (rest, Con{exp(value), stack}))
    case 1n+p Tuple{Con{LogStep{}, rest}, Con{value, stack}}:
      rewrite(p, target, replacement, (rest, Con{may_invert(log_value(value)), stack}))
    case 1n+p Tuple{Con{InverseStep{}, rest}, Con{value, stack}}:
      rewrite(p, target, replacement, (rest, Con{may_invert(invert(value)), stack}))
    case 1n+p Tuple{Con{RootStep{}, rest}, Con{value, stack}}:
      rewrite(p, target, replacement, (rest, Con{sqrt(value), stack}))
    case 1n+p Tuple{Con{EndpointStep{}, rest}, Con{value, stack}}:
      rewrite(p, target, replacement, (rest, Con{endpoint(value), stack}))
    case _ _: constant(Overflow{})

def substitute_everywhere(target: Atom, replacement: Poly, value: Poly) -> Poly:
  rewrite(65536n, target, replacement, (Con{RewritePoly{value}, Nil{}}, Nil{}))

def search_atom(a: Atom, rest: List<&2, RewriteTask>) -> List<&2, RewriteTask>:
  match a:
    case Exp{_, value}: Con{RewritePoly{value}, rest}
    case LogSum{_, value}: Con{RewritePoly{value}, rest}
    case Reciprocal{factor}: Con{RewriteAtom{factor}, rest}
    case ReciprocalSum{_, value}: Con{RewritePoly{value}, rest}
    case Root{_, value}: Con{RewritePoly{value}, rest}
    case Endpoint{_, value}: Con{RewritePoly{value}, rest}
    case _: rest

def find_nested(fuel: Nat, +target: Atom, tasks: List<&2, RewriteTask>) -> Bool:
  match fuel tasks:
    case _ Nil{}: False{}
    case 1n+p Con{RewritePoly{Poly{Nil{}}}, rest}: find_nested(p, target, rest)
    case 1n+p Con{RewritePoly{Poly{Con{Monomial{_, factors}, terms}}}, rest}:
      find_nested(p, target, Con{RewriteFactors{factors}, Con{RewritePoly{Poly{terms}}, rest}})
    case 1n+p Con{RewriteFactors{Nil{}}, rest}: find_nested(p, target, rest)
    case 1n+p Con{RewriteFactors{Con{factor, tail}}, rest}:
      find_nested(p, target, Con{RewriteAtom{factor}, Con{RewriteFactors{tail}, rest}})
    case 1n+p Con{RewriteAtom{+factor}, rest}:
      {atom_equal(target, factor) || find_nested(p, target, search_atom(factor, rest)) : Bool}
    case 1n+p Con{_, rest}: find_nested(p, target, rest)
    case 0n _: True{}

def contains_everywhere(target: Atom, value: Poly) -> Bool:
  find_nested(65536n, target, Con{RewritePoly{value}, Nil{}})
