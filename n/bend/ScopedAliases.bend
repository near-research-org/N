# Scoped equality witnesses for the real reading of native N comparisons.
import Base
import ./Canonical.bend as C
import ./CanonicalAmounts.bend as Amounts

type Coeff is Data:
  Coeff{negative: Bool, magnitude: Nat}

type Entry is Data:
  Entry{key: String, value: Coeff}

type Equation is Data:
  Equation{terms: List<&2, Entry>, givens: List<&2, Entry>, factor: Nat}

type Alias is Data:
  Alias{base: Bool, label: String, representative: String, givens: List<&2, Entry>, factor: Nat}

def add_coeff(same: Bool, +a: Nat, +b: Nat, left: Bool, right: Bool) -> Coeff:
  match same:
    case True{}: Coeff{left, Nat.add(a, b)}
    case False{}:
      Bool.pick(Coeff, Nat.is_lt(a, b), Coeff{right, Nat.sub(b, a)}, Coeff{left, Nat.sub(a, b)})

def add(left: Coeff, right: Coeff) -> Coeff:
  match left right:
    case Coeff{+a, n} Coeff{+b, m}: add_coeff(Bool.not(Bool.xor(a, b)), n, m, a, b)

def multiply(left: Coeff, right: Coeff) -> Coeff:
  match left right:
    case Coeff{a, n} Coeff{b, m}: Coeff{Bool.xor(a, b), Nat.mul(n, m)}

def prepend(entry: Entry, tail: List<&2, Entry>) -> List<&2, Entry>:
  match entry:
    case Entry{_, Coeff{_, 0n}}: tail
    case _: Con{entry, tail}

def add_at(entries: List<&2, Entry>, +key: String, +value: Coeff) -> List<&2, Entry>:
  match entries:
    case Nil{}: prepend(Entry{key, value}, Nil{})
    case Con{Entry{+other, +old}, +tail}:
      Bool.pick(List<&2, Entry>, String.eq(key, other),
        prepend(Entry{key, add(old, value)}, tail), Con{Entry{other, old}, add_at(tail, key, value)})

def coefficient(entries: List<&2, Entry>, +key: String) -> Coeff:
  match entries:
    case Nil{}: Coeff{False{}, 0n}
    case Con{Entry{other, value}, rest}:
      Bool.pick(Coeff, String.eq(other, key), value, coefficient(rest, key))

def scaled_add(+scale: Coeff, entries: List<&2, Entry>, target: List<&2, Entry>) -> List<&2, Entry>:
  match entries:
    case Nil{}: target
    case Con{Entry{key, value}, rest}: scaled_add(scale, rest, add_at(target, key, multiply(scale, value)))

def gcd(fuel: Nat, a: Nat, b: Nat) -> Nat:
  match fuel b:
    case _ 0n: a
    case 1n+remaining 1n++n: gcd(remaining, 1n+n, Nat.mod(a, 1n+n))
    case _ _: 1n

def common_factor(entries: List<&2, Entry>, divisor: Nat) -> Nat:
  match entries divisor:
    case Nil{} _: divisor
    case _ 1n: 1n
    case Con{Entry{_, Coeff{_, +magnitude}}, rest} +d: common_factor(rest, gcd(Nat.add(d, magnitude), d, magnitude))

def divide(entries: List<&2, Entry>, +divisor: Nat) -> List<&2, Entry>:
  match entries:
    case Nil{}: Nil{}
    case Con{Entry{key, Coeff{negative, magnitude}}, rest}:
      Con{Entry{key, Coeff{negative, Nat.div(magnitude, divisor)}}, divide(rest, divisor)}

def primitive(row: Equation) -> Equation:
  match row:
    case Equation{+terms, +givens, +factor}:
      +divisor = common_factor(terms, common_factor(givens, factor))
      Bool.pick(Equation, Nat.is_gt(divisor, 1n),
        Equation{divide(terms, divisor), divide(givens, divisor), Nat.div(factor, divisor)},
        Equation{terms, givens, factor})

# A working row is factor * query plus a linear combination of givens.
# Basis rows have factor zero. To prove a query that reduces to zero,
# negate the given coefficients and divide by the query factor.
def eliminate(value: Coeff, pivot: Coeff, +eq: Equation, row: Equation) -> Equation:
  match value pivot eq row:
    case Coeff{_, 0n} _ _ _: row
    case Coeff{a, n} Coeff{b, +m} Equation{ts, hs, _} Equation{terms, givens, factor}:
      +subtract = {Coeff{Bool.not(Bool.xor(a, b)), n} : Coeff}
      +scale = {Coeff{False{}, m} : Coeff}
      primitive(Equation{scaled_add(subtract, ts, scaled_add(scale, terms, Nil{})),
        scaled_add(subtract, hs, scaled_add(scale, givens, Nil{})), Nat.mul(factor, m)})

def reduce(basis: List<&2, Equation>, +row: Equation) -> Equation:
  match basis row:
    case Con{Equation{Con{Entry{+key, +pivot}, tail}, givens, factor}, rest} Equation{+terms, hs, f}:
      reduce(rest, eliminate(coefficient(terms, key), pivot,
        Equation{Con{Entry{key, pivot}, tail}, givens, factor}, Equation{terms, hs, f}))
    case _ _: row

def coordinate(base: Bool, +label: String) -> String:
  Bool.pick(String, base, label ++ "|τ", "ε|" ++ label)

def plain_amount(expr: Amounts.Expr) -> Bool:
  match expr:
    case Amounts.Symbol{"ε"}: False{}
    case Amounts.Symbol{_}: True{}
    case _: False{}

def supported(terms: List<&2, C.Term>) -> Bool:
  match terms:
    case Nil{}: True{}
    case Con{C.Spin{base, _, amount, False{}}, rest}:
      {Bool.not(String.eq(base, "τ")) && plain_amount(Amounts.value(amount)) && supported(rest) : Bool}
    case _: False{}

def signed_terms(terms: List<&2, C.Term>, +rhs: Bool, row: List<&2, Entry>) -> List<&2, Entry>:
  match terms:
    case Nil{}: row
    case Con{C.Spin{base, forward, amount, _}, rest}:
      signed_terms(rest, rhs, add_at(row, base ++ "|" ++ amount, Coeff{Bool.xor(Bool.not(forward), rhs), 1n}))

def difference(left: List<&2, C.Term>, right: List<&2, C.Term>) -> List<&2, Entry>:
  signed_terms(right, True{}, signed_terms(left, False{}, Nil{}))

def extend_basis(row: Equation, basis: List<&2, Equation>) -> List<&2, Equation>:
  match row:
    case Equation{Nil{}, _, _}: basis
    case _: List.append(&2, Equation, basis, [row])

def basis_from(givens: List<&2, C.Statement>, +basis: List<&2, Equation>) -> Maybe<&2, List<&2, Equation>>:
  match givens:
    case Nil{}: Some{basis}
    case Con{C.Statement{line, +left, +right}, rest}:
      +row = {Equation{difference(left, right), [Entry{Nat.show(line), Coeff{False{}, 1n}}], 0n} : Equation}
      Bool.pick(Maybe<&2, List<&2, Equation>>, {supported(left) && supported(right) : Bool},
        basis_from(rest, extend_basis(reduce(basis, row), basis)), None{})

def zero_row(row: Equation) -> Maybe<&2, Equation>:
  match row:
    case Equation{Nil{}, givens, factor}: Some{Equation{Nil{}, givens, factor}}
    case _: None{}

def entails(basis: List<&2, Equation>, terms: List<&2, Entry>) -> Maybe<&2, Equation>:
  zero_row(reduce(basis, Equation{terms, Nil{}, 1n}))

def select_alias(proven: Maybe<&2, Equation>, base: Bool, name: String, rep: String,
                 fallback: Maybe<&2, Alias>) -> Maybe<&2, Alias>:
  match proven:
    case Some{Equation{_, givens, factor}}: Some{Alias{base, name, rep, givens, factor}}
    case None{}: fallback

def find_alias(+base: Bool, +name: String, previous: List<&2, String>, +basis: List<&2, Equation>) -> Maybe<&2, Alias>:
  match previous:
    case Nil{}: None{}
    case Con{+rep, rest}:
      +query = {[Entry{coordinate(base, name), Coeff{False{}, 1n}}, Entry{coordinate(base, rep), Coeff{True{}, 1n}}] : List<&2, Entry>}
      select_alias(entails(basis, query), base, name, rep, find_alias(base, name, rest, basis))

def new_representative(found: Maybe<&2, Alias>, name: String, previous: List<&2, String>) -> List<&2, String>:
  match found:
    case Some{_}: previous
    case None{}: List.append(&2, String, previous, [name])

def prepend_alias(found: Maybe<&2, Alias>, rest: List<&2, Alias>) -> List<&2, Alias>:
  match found:
    case Some{alias}: Con{alias, rest}
    case None{}: rest

def collect_aliases(+base: Bool, names: List<&2, String>, +basis: List<&2, Equation>,
                    +previous: List<&2, String>) -> List<&2, Alias>:
  match names:
    case Nil{}: Nil{}
    case Con{+name, rest}:
      +found = find_alias(base, name, previous, basis)
      prepend_alias(found, collect_aliases(base, rest, basis, new_representative(found, name, previous)))

def representative(+base: Bool, +name: String, aliases: List<&2, Alias>) -> String:
  match aliases:
    case Nil{}: name
    case Con{Alias{role, label, rep, _, _}, rest}:
      Bool.pick(String, {Bool.not(Bool.xor(base, role)) && String.eq(name, label) : Bool},
        rep, representative(base, name, rest))

def rewrite(terms: List<&2, C.Term>, +aliases: List<&2, Alias>) -> List<&2, C.Term>:
  match terms:
    case Nil{}: Nil{}
    case Con{C.Spin{base, forward, amount, unit}, rest}:
      Con{C.Spin{representative(True{}, base, aliases), forward, representative(False{}, amount, aliases), unit},
        rewrite(rest, aliases)}

def all_terms(givens: List<&2, C.Statement>, acc: List<&2, C.Term>) -> List<&2, C.Term>:
  match givens:
    case Nil{}: acc
    case Con{C.Statement{_, left, right}, rest}:
      all_terms(rest, List.append(&2, C.Term, left, List.append(&2, C.Term, right, acc)))

def insert_unique(+key: String, +seen: List<&2, String>) -> List<&2, String>:
  Bool.pick(List<&2, String>, List.contains(~String, ~String.eq, seen, key), seen, Con{key, seen})

def labels(+base: Bool, terms: List<&2, C.Term>, seen: List<&2, String>) -> List<&2, String>:
  match terms:
    case Nil{}: seen
    case Con{C.Spin{b, _, a, _}, rest}: labels(base, rest, insert_unique(Bool.pick(String, base, b, a), seen))

def signed_nodes(terms: List<&2, C.Term>, seen: List<&2, String>) -> Nat:
  match terms:
    case Nil{}: List.length(&2, String, seen)
    case Con{C.Spin{base, forward, amount, _}, rest}:
      signed_nodes(rest, insert_unique(Bool.pick(String, forward, "+", "-") ++ base ++ "|" ++ amount, seen))

def used_aliases(aliases: List<&2, Alias>, +bases: List<&2, String>, +amounts: List<&2, String>) -> List<&2, Alias>:
  match aliases:
    case Nil{}: Nil{}
    case Con{Alias{+base, +label, rep, givens, factor}, rest}:
      +tail = used_aliases(rest, bases, amounts)
      Bool.pick(List<&2, Alias>, List.contains(~String, ~String.eq, Bool.pick(List<&2, String>, base, bases, amounts), label),
        Con{Alias{base, label, rep, givens, factor}, tail}, tail)

def lean_coordinate(+base: Bool, +label: String) -> String:
  Bool.pick(String, String.eq(label, Bool.pick(String, base, "ε", "τ")), "(1 : ℝ)",
    Bool.pick(String, base, "Real.log ", "") ++ "«" ++ label ++ "»")

def combination(givens: List<&2, Entry>, +factor: Nat) -> String:
  match givens:
    case Nil{}: ""
    case Con{Entry{line, Coeff{negative, magnitude}}, rest}:
      +sign = Bool.pick(String, negative, "", "-")
      +den = Bool.pick(String, Nat.is_eq(factor, 1n), "", "/" ++ Nat.show(factor))
      +summand = "((" ++ sign ++ Nat.show(magnitude) ++ den ++ ") : ℝ) * line" ++ line
      C.join(" + ", summand, combination(rest, factor))

def alias_name(n: Nat) -> String:
  "«n.alias." ++ Nat.show(n) ++ "»"

def simp_aliases(+names: String) -> String:
  Bool.pick(String, String.is_empty(names), "", "simp only [" ++ names ++ "] <;> ")

def replay(aliases: List<&2, Alias>, +n: Nat, +base_names: String, +amount_names: String) -> String:
  match aliases:
    case Nil{}: "  " ++ simp_aliases(base_names) ++ simp_aliases(amount_names) ++ "ring\n\n"
    case Con{Alias{+base, label, rep, givens, factor}, rest}:
      +proof = alias_name(n)
      "  have " ++ proof ++ " : " ++ lean_coordinate(base, label) ++ " = " ++ lean_coordinate(base, rep) ++ " := by\n" ++
        "    linear_combination " ++ combination(givens, factor) ++ "\n" ++
        replay(rest, 1n+n, Bool.pick(String, base, C.join(", ", base_names, proof), base_names),
          Bool.pick(String, base, amount_names, C.join(", ", amount_names, proof)))

def source_lines(givens: List<&2, Entry>) -> String:
  match givens:
    case Nil{}: ""
    case Con{Entry{line, _}, rest}: C.join(",", line, source_lines(rest))

def alias_json(aliases: List<&2, Alias>) -> String:
  match aliases:
    case Nil{}: ""
    case Con{Alias{base, label, rep, givens, _}, rest}:
      +role = Bool.pick(String, base, "base", "amount")
      +item = "{\"role\":\"" ++ role ++ "\",\"label\":\"" ++ label ++ "\",\"representative\":\"" ++ rep ++
        "\",\"given_lines\":[" ++ source_lines(givens) ++ "]}"
      C.join(",", item, alias_json(rest))

def render(scope: String, +terms: List<&2, C.Term>, +aliases: List<&2, Alias>) -> String:
  "  -- N symbol sharing {\"scope\":" ++ String.drop(scope, 5n) ++ ",\"before\":" ++ Nat.show(signed_nodes(terms, Nil{})) ++
    ",\"after\":" ++ Nat.show(signed_nodes(rewrite(terms, aliases), Nil{})) ++
    ",\"aliases\":[" ++ alias_json(aliases) ++ "]}\n" ++ replay(aliases, 1n, "", "")

def render_plan(aliases: List<&2, Alias>, remaining: List<&2, Entry>, scope: String, terms: List<&2, C.Term>) -> String:
  match aliases remaining:
    case Con{head, tail} Nil{}: render(scope, terms, Con{head, tail})
    case _ _: ""

def without(names: List<&2, String>, +unit: String) -> List<&2, String>:
  match names:
    case Nil{}: Nil{}
    case Con{+name, rest}:
      +tail = without(rest, unit)
      Bool.pick(List<&2, String>, String.eq(unit, name), tail, Con{name, tail})

def unit_first(+unit: String, +names: List<&2, String>) -> List<&2, String>:
  Bool.pick(List<&2, String>, List.contains(~String, ~String.eq, names, unit),
    Con{unit, without(names, unit)}, names)

def alias_plan(scope: String, +basis: List<&2, Equation>, +terms: List<&2, C.Term>,
               +left: List<&2, C.Term>, +right: List<&2, C.Term>) -> String:
  +target = List.append(&2, C.Term, left, right)
  +bases = unit_first("ε", List.sort(~String, ~String.is_le, labels(True{}, terms, Nil{})))
  +amounts = unit_first("τ", List.sort(~String, ~String.is_le, labels(False{}, terms, Nil{})))
  +aliases = used_aliases(List.append(&2, Alias, collect_aliases(True{}, bases, basis, Nil{}),
      collect_aliases(False{}, amounts, basis, Nil{})), labels(True{}, target, Nil{}), labels(False{}, target, Nil{}))
  render_plan(aliases, difference(rewrite(left, aliases), rewrite(right, aliases)), scope, terms)

def eligible_scope(eligible: Bool, contradiction: Maybe<&2, Equation>, scope: String,
                   givens: List<&2, C.Statement>, basis: List<&2, Equation>, +left: List<&2, C.Term>,
                   +right: List<&2, C.Term>) -> String:
  match eligible contradiction:
    case True{} None{}:
      alias_plan(scope, basis, all_terms(givens, List.append(&2, C.Term, left, right)), left, right)
    case _ _: ""

def plan_from(rows: Maybe<&2, List<&2, Equation>>, scope: String, givens: List<&2, C.Statement>, goal: C.Statement) -> String:
  match rows goal:
    case Some{+basis} C.Statement{_, +left, +right}:
      +eligible = {supported(left) && supported(right) &&
        Bool.not(List.is_empty(&2, Entry, difference(left, right))) : Bool}
      eligible_scope(eligible, entails(basis, [Entry{"ε|τ", Coeff{False{}, 1n}}]),
        scope, givens, basis, left, right)
    case _ _: ""

def plan(valid: Bool, scope: String, +givens: List<&2, C.Statement>, goal: C.Statement) -> String:
  match valid:
    case True{}: plan_from(basis_from(givens, Nil{}), scope, givens, goal)
    case False{}: ""
