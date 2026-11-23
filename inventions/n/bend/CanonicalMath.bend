import Base
import ./Canonical.bend as C
import ./MathAlgebra.bend as A

type Reading is Data:
  Real{}
  Amount{}
  Circle{}

type Binding is Data:
  Binding{name: String, value: Maybe<&2, A.Poly>}

type Domain is Data:
  Domain{name: String, predicate: String}

type Metadata is Data:
  Metadata{inputs: List<&2, Binding>, domains: List<&2, Domain>}

type Branch is Data:
  Branch{assignments: List<&2, Binding>, residuals: List<&2, A.Poly>, conditions: List<&2, String>}

type Answer is Data:
  Answer{status: String, solutions: List<&2, Branch>, diagnostics: List<&2, String>}

type Row is Data:
  Row{statement: C.Statement, left: A.Poly, right: Maybe<&2, A.Poly>}

def reading_name(reading: Reading) -> String:
  match reading:
    case Real{}: "real"
    case Amount{}: "amount"
    case Circle{}: "circle"

def member(+name: String, names: List<&2, String>) -> Bool:
  match names:
    case Nil{}: False{}
    case Con{n, rest}: {String.eq(name, n) || member(name, rest) : Bool}

def remember(+name: String, +names: List<&2, String>) -> List<&2, String>:
  Bool.pick(List<&2, String>, {String.eq(name, "τ") || String.eq(name, "ε") || member(name, names) : Bool},
    names, Con{name, names})

def term_names(terms: List<&2, C.Term>, names: List<&2, String>) -> List<&2, String>:
  match terms:
    case Nil{}: names
    case Con{C.Spin{base, _, amount, _}, rest}: term_names(rest, remember(base, remember(amount, names)))

def statement_names(rows: List<&2, C.Statement>, names: List<&2, String>) -> List<&2, String>:
  match rows:
    case Nil{}: List.sort(~String, ~String.is_ge, names)
    case Con{C.Statement{_, left, right}, tail}: statement_names(tail, term_names(left, term_names(right, names)))

def names(scope: C.Scope) -> List<&2, String>:
  match scope:
    case C.Scope{rows}: statement_names(rows, Nil{})

def amount(name: String) -> A.Poly:
  match name:
    case "τ": A.one()
    case "ε": A.atom(A.E{})
    case _: A.atom(A.Variable{name})

def base_log(name: String) -> A.Poly:
  match name:
    case "ε": A.one()
    case "τ": A.zero()
    case _: A.atom(A.LogVariable{name})

def term(reading: Reading, base: String, coord: String) -> A.Poly:
  match reading:
    case Real{}: A.mul(amount(coord), base_log(base))
    case _: amount(coord)

def terms(+reading: Reading, input: List<&2, C.Term>, acc: A.Poly) -> A.Poly:
  match input:
    case Nil{}: acc
    case Con{C.Spin{base, +forward, coord, _}, rest}:
      +value = term(reading, base, coord)
      terms(reading, rest, A.add(acc, Bool.pick(A.Poly, forward, value, A.neg(value))))

def base_error(reading: Reading, +common: String, +base: String, coord: String) -> String:
  match reading common base coord:
    case Real{} _ _ _: ""
    case Circle{} _ "ε" "ε": "epsilon as an amount needs an explicit amount interpretation"
    case Circle{} _ "ε" _: ""
    case Circle{} _ _ _: "circular conversion is defined only for epsilon bases"
    case Amount{} _ _ "ε": "epsilon as an amount needs an explicit amount interpretation"
    case Amount{} _ _ _:
      Bool.pick(String, String.eq(common, base), "",
        "mixed-base amount comparison requires an explicit base conversion")

def term_error(+reading: Reading, +common: String, input: List<&2, C.Term>) -> String:
  match input:
    case Nil{}: ""
    case Con{C.Spin{base, _, coord, _}, rest}:
      C.join("; ", base_error(reading, common, base, coord), term_error(reading, common, rest))

def rows_translate(+reading: Reading, rows: List<&2, C.Statement>) -> List<&2, Row>:
  match rows:
    case Nil{}: Nil{}
    case Con{C.Statement{+line, +left, +right}, rest}:
      Con{Row{C.Statement{line, left, right}, terms(reading, left, A.zero()),
        Bool.pick(Maybe<&2, A.Poly>, List.is_empty(&2, C.Term, right), None{}, Some{terms(reading, right, A.zero())})},
        rows_translate(reading, rest)}

def row_error(+reading: Reading, +left: List<&2, C.Term>, right: List<&2, C.Term>) -> String:
  match left:
    case Nil{}: "equations and observations require terms"
    case Con{C.Spin{+base, _, _, _}, _}:
      term_error(reading, base, List.append(&2, C.Term, left, right))

def scope_error(+reading: Reading, rows: List<&2, C.Statement>) -> String:
  match rows:
    case Nil{}: ""
    case Con{C.Statement{_, left, right}, rest}:
      C.join("\n", row_error(reading, left, right), scope_error(reading, rest))

def translated(error: String, rows: List<&2, Row>) -> Result<&2, &2, String, List<&2, Row>>:
  match error:
    case "": Done{rows}
    case _: Fail{error}

def translate(scope: C.Scope, +reading: Reading) -> Result<&2, &2, String, List<&2, Row>>:
  match scope:
    case C.Scope{+rows}: translated(scope_error(reading, rows), rows_translate(reading, rows))

def base_names_terms(items: List<&2, C.Term>, acc: List<&2, String>) -> List<&2, String>:
  match items:
    case Nil{}: acc
    case Con{C.Spin{base, _, _, _}, rest}: base_names_terms(rest, remember(base, acc))

def base_names(rows: List<&2, C.Statement>, acc: List<&2, String>) -> List<&2, String>:
  match rows:
    case Nil{}: acc
    case Con{C.Statement{_, left, right}, rest}: base_names(rest, base_names_terms(left, base_names_terms(right, acc)))

def binding_named(+name: String, bindings: List<&2, Binding>) -> Bool:
  match bindings:
    case Nil{}: False{}
    case Con{Binding{key, _}, rest}: {String.eq(name, key) || binding_named(name, rest) : Bool}

def filter_inputs(inputs: List<&2, Binding>, +symbols: List<&2, String>) -> List<&2, Binding>:
  match inputs:
    case Nil{}: Nil{}
    case Con{Binding{+key, +value}, rest}:
      +tail = filter_inputs(rest, symbols)
      Bool.pick(List<&2, Binding>, member(key, symbols), Con{Binding{key, value}, tail}, tail)

def filter_domains(domains: List<&2, Domain>, +symbols: List<&2, String>) -> List<&2, Domain>:
  match domains:
    case Nil{}: Nil{}
    case Con{Domain{+key, +value}, rest}:
      +tail = filter_domains(rest, symbols)
      Bool.pick(List<&2, Domain>, member(key, symbols), Con{Domain{key, value}, tail}, tail)

def real_domains(bases: List<&2, String>, domains: List<&2, Domain>) -> List<&2, Domain>:
  match bases:
    case Nil{}: domains
    case Con{name, rest}: Con{Domain{name, "positive"}, real_domains(rest, domains)}

def scope_domains(reading: Reading, scope: C.Scope, domains: List<&2, Domain>) -> List<&2, Domain>:
  match reading scope:
    case Real{} C.Scope{rows}: real_domains(base_names(rows, Nil{}), domains)
    case _ _: domains

def domain_has(+name: String, +predicate: String, domains: List<&2, Domain>) -> Bool:
  match domains:
    case Nil{}: False{}
    case Con{Domain{key, property}, rest}:
      {(String.eq(name, key) && String.eq(property, predicate)) || domain_has(name, predicate, rest) : Bool}

def conflicting(+name: String, +domains: List<&2, Domain>) -> Bool:
  +pos = domain_has(name, "positive", domains)
  +neg = domain_has(name, "negative", domains)
  +up = domain_has(name, "nonnegative", domains)
  +down = domain_has(name, "nonpositive", domains)
  {(pos && (neg || down)) || (neg && up) || (up && down && domain_has(name, "nonzero", domains)) : Bool}

def first_conflict(symbols: List<&2, String>, +domains: List<&2, Domain>) -> String:
  match symbols:
    case Nil{}: ""
    case Con{+name, rest}:
      Bool.pick(String, conflicting(name, domains), name, first_conflict(rest, domains))

def take_log(found: Maybe<&2, A.Poly>, +name: String, value: A.Poly) -> A.Poly:
  match found:
    case None{}: value
    case Some{log}: A.substitute_everywhere(A.LogVariable{name}, log, value)

def apply_binding(binding: Binding, value: A.Poly) -> A.Poly:
  match binding:
    case Binding{_, None{}}: value
    case Binding{+name, Some{+replacement}}: take_log(A.log_value(replacement), name,
      A.substitute_everywhere(A.Variable{name}, replacement, value))

def substitutions(bindings: List<&2, Binding>, value: A.Poly) -> A.Poly:
  match bindings:
    case Nil{}: value
    case Con{binding, rest}: substitutions(rest, apply_binding(binding, value))

def equations(rows: List<&2, Row>, +inputs: List<&2, Binding>) -> List<&2, A.Poly>:
  match rows:
    case Nil{}: Nil{}
    case Con{Row{_, left, Some{right}}, rest}: Con{substitutions(inputs, A.sub(left, right)), equations(rest, inputs)}
    case Con{_, rest}: equations(rest, inputs)

# Signs carry proof of strictness as well as closed half-lines.
type Sign is Data:
  Positive{}
  Negative{}
  Nonnegative{}
  Nonpositive{}
  Nonzero{}
  ZeroSign{}
  Unknown{}

def variable_sign(+name: String, +domains: List<&2, Domain>) -> Sign:
  +nz = domain_has(name, "nonzero", domains)
  +up = domain_has(name, "nonnegative", domains)
  +down = domain_has(name, "nonpositive", domains)
  Bool.pick(Sign, {domain_has(name, "positive", domains) || (up && nz) : Bool}, Positive{},
    Bool.pick(Sign, {domain_has(name, "negative", domains) || (down && nz) : Bool}, Negative{},
      Bool.pick(Sign, {up && down : Bool}, ZeroSign{}, Bool.pick(Sign, up, Nonnegative{},
        Bool.pick(Sign, down, Nonpositive{}, Bool.pick(Sign, nz, Nonzero{}, Unknown{}))))))

def rat_sign(value: A.Rat) -> Sign:
  match value:
    case A.Overflow{}: Unknown{}
    case A.Q{_, 0n, _}: ZeroSign{}
    case A.Q{True{}, _, _}: Negative{}
    case A.Q{False{}, _, _}: Positive{}

def reverse_sign(sign: Sign) -> Sign:
  match sign:
    case Positive{}: Negative{}
    case Negative{}: Positive{}
    case Nonnegative{}: Nonpositive{}
    case Nonpositive{}: Nonnegative{}
    case _: sign

def times_sign(a: Sign, b: Sign) -> Sign:
  match a b:
    case ZeroSign{} _: ZeroSign{}
    case _ ZeroSign{}: ZeroSign{}
    case Positive{} _: b
    case _ Positive{}: a
    case Negative{} _: reverse_sign(b)
    case _ Negative{}: reverse_sign(a)
    case Nonnegative{} Nonnegative{}: Nonnegative{}
    case Nonnegative{} Nonpositive{}: Nonpositive{}
    case Nonpositive{} Nonnegative{}: Nonpositive{}
    case Nonpositive{} Nonpositive{}: Nonnegative{}
    case Nonzero{} Nonzero{}: Nonzero{}
    case _ _: Unknown{}

def plus_sign(a: Sign, b: Sign) -> Sign:
  match a b:
    case ZeroSign{} _: b
    case _ ZeroSign{}: a
    case Positive{} Positive{}: Positive{}
    case Positive{} Nonnegative{}: Positive{}
    case Nonnegative{} Positive{}: Positive{}
    case Nonnegative{} Nonnegative{}: Nonnegative{}
    case Negative{} Negative{}: Negative{}
    case Negative{} Nonpositive{}: Negative{}
    case Nonpositive{} Negative{}: Negative{}
    case Nonpositive{} Nonpositive{}: Nonpositive{}
    case _ _: Unknown{}

def rat_log_sign(value: A.Rat) -> Sign:
  match value:
    case A.Q{False{}, +n, +d}:
      Bool.pick(Sign, Nat.is_gt(n, d), Positive{}, Bool.pick(Sign, Nat.is_lt(n, d), Negative{}, ZeroSign{}))
    case _: Unknown{}

def atom_sign(value: A.Atom, +domains: List<&2, Domain>) -> Sign:
  match value:
    case A.E{}: Positive{}
    case A.Pi{}: Positive{}
    case A.Exp{_, _}: Positive{}
    case A.LogPi{}: Positive{}
    case A.Root{_, _}: Nonnegative{}
    case A.LogConstant{q}: rat_log_sign(q)
    case A.Variable{name}: variable_sign(name, domains)
    case A.Reciprocal{a}: atom_sign(a, domains)
    case _: Unknown{}

def factors_sign(factors: List<&2, A.Atom>, +domains: List<&2, Domain>, acc: Sign) -> Sign:
  match factors:
    case Nil{}: acc
    case Con{factor, rest}: factors_sign(rest, domains, times_sign(acc, atom_sign(factor, domains)))

def poly_sign_go(terms: List<&2, A.Monomial>, +domains: List<&2, Domain>, acc: Sign) -> Sign:
  match terms:
    case Nil{}: acc
    case Con{A.Monomial{q, factors}, rest}:
      poly_sign_go(rest, domains, plus_sign(acc, factors_sign(factors, domains, rat_sign(q))))

def poly_sign(value: A.Poly, domains: List<&2, Domain>) -> Sign:
  match value:
    case A.Poly{terms}: poly_sign_go(terms, domains, ZeroSign{})

type Truth is Data:
  Yes{}
  No{}
  Undecided{}

def property(predicate: String, sign: Sign) -> Truth:
  match predicate sign:
    case "positive" Positive{}: Yes{}
    case "positive" Negative{}: No{}
    case "positive" Nonpositive{}: No{}
    case "positive" ZeroSign{}: No{}
    case "negative" Negative{}: Yes{}
    case "negative" Positive{}: No{}
    case "negative" Nonnegative{}: No{}
    case "negative" ZeroSign{}: No{}
    case "nonnegative" Positive{}: Yes{}
    case "nonnegative" Nonnegative{}: Yes{}
    case "nonnegative" ZeroSign{}: Yes{}
    case "nonnegative" Negative{}: No{}
    case "nonpositive" Negative{}: Yes{}
    case "nonpositive" Nonpositive{}: Yes{}
    case "nonpositive" ZeroSign{}: Yes{}
    case "nonpositive" Positive{}: No{}
    case "nonzero" Positive{}: Yes{}
    case "nonzero" Negative{}: Yes{}
    case "nonzero" Nonzero{}: Yes{}
    case "nonzero" ZeroSign{}: No{}
    case _ _: Undecided{}

def property_operator(predicate: String) -> String:
  match predicate:
    case "positive": " > 0"
    case "negative": " < 0"
    case "nonnegative": " >= 0"
    case "nonpositive": " <= 0"
    case _: " != 0"

type DomainCheck is Data:
  InvalidDomain{message: String}
  Checked{conditions: List<&2, String>}

def checked_condition(result: Truth, +value: A.Poly, +predicate: String, name: String,
                      previous: DomainCheck) -> DomainCheck:
  match result previous:
    case _ InvalidDomain{_}: previous
    case No{} _: InvalidDomain{"Binding " ++ name ++ "=" ++ A.show(value) ++ " violates its " ++ predicate ++ " domain."}
    case Yes{} _: previous
    case Undecided{} Checked{conditions}:
      Checked{Con{A.show(value) ++ property_operator(predicate), conditions}}

def check_value(+name: String, +value: A.Poly, checks: List<&2, Domain>,
                +all: List<&2, Domain>, +acc: DomainCheck) -> DomainCheck:
  match checks:
    case Nil{}: acc
    case Con{Domain{key, +predicate}, rest}:
      check_value(name, value, rest, all,
        Bool.pick(DomainCheck, String.eq(name, key),
          checked_condition(property(predicate, poly_sign(value, all)), value, predicate, name, acc), acc))

def check_bindings(bindings: List<&2, Binding>, +domains: List<&2, Domain>, acc: DomainCheck) -> DomainCheck:
  match bindings:
    case Nil{}: acc
    case Con{Binding{name, Some{value}}, rest}: check_bindings(rest, domains, check_value(name, value, domains, domains, acc))
    case Con{_, rest}: check_bindings(rest, domains, acc)

def known_nonzero(sign: Sign) -> Bool:
  match sign:
    case Positive{}: True{}
    case Negative{}: True{}
    case Nonzero{}: True{}
    case _: False{}

def unknown_atoms(+name: String, +value: A.Poly) -> Bool:
  {A.contains_everywhere(A.Variable{name}, value) || A.contains_everywhere(A.LogVariable{name}, value) : Bool}

def mentions_unknown(+value: A.Poly, names: List<&2, String>) -> Bool:
  match names:
    case Nil{}: False{}
    case Con{name, rest}: {unknown_atoms(name, value) || mentions_unknown(value, rest) : Bool}

type Move is Data:
  NoMove{}
  Eliminate{binding: Binding, conditions: List<&2, String>}

def equation_variable(log: Bool, name: String) -> A.Atom:
  match log:
    case True{}: A.LogVariable{name}
    case False{}: A.Variable{name}

def ensure_inverse(acceptable: Bool, +nonzero: Bool, +log: Bool, name: String, +coefficient: A.Poly,
                   inverse: Maybe<&2, A.Poly>, constant: A.Poly) -> Move:
  match acceptable inverse:
    case True{} Some{value}:
      +root = A.neg(A.mul(constant, value))
      Eliminate{Binding{name, Some{Bool.pick(A.Poly, log, A.exp(root), root)}},
        Bool.pick(List<&2, String>, nonzero, Nil{}, Con{A.show(coefficient) ++ " != 0", Nil{}})}
    case _ _: NoMove{}

def isolate(+log: Bool, +name: String, pieces: A.Poly & A.Poly, unknowns: List<&2, String>,
            domains: List<&2, Domain>) -> Move:
  match pieces:
    case Tuple{+coefficient, +constant}:
      +nonzero = known_nonzero(poly_sign(coefficient, domains))
      +acceptable = {A.valid(coefficient) && A.valid(constant) && Bool.not(unknown_atoms(name, coefficient)) &&
        Bool.not(unknown_atoms(name, constant)) && (nonzero || Bool.not(mentions_unknown(coefficient, unknowns))) : Bool}
      ensure_inverse(acceptable, nonzero, log, name, coefficient, A.invert(coefficient), constant)

def prefer_move(left: Move, right: Move) -> Move:
  match left:
    case NoMove{}: right
    case Eliminate{_, _}: left

def choose_move(left: Move, right: Move) -> Move:
  match left right:
    case Eliminate{_, Nil{}} _: left
    case _ Eliminate{_, Nil{}}: right
    case _ _: prefer_move(left, right)

def move_in_row(log_only: Bool, +name: String, +value: A.Poly, +unknowns: List<&2, String>,
                +domains: List<&2, Domain>) -> Move:
  match log_only:
    case True{}: isolate(True{}, name, A.affine(A.LogVariable{name}, value), unknowns, domains)
    case False{}: choose_move(
      isolate(False{}, name, A.affine(A.Variable{name}, value), unknowns, domains),
      isolate(True{}, name, A.affine(A.LogVariable{name}, value), unknowns, domains))

def row_move(+log_only: Bool, +name: String, values: List<&2, A.Poly>, +unknowns: List<&2, String>,
             +domains: List<&2, Domain>, acc: Move) -> Move:
  match values:
    case Nil{}: acc
    case Con{value, rest}:
      row_move(log_only, name, rest, unknowns, domains,
        choose_move(acc, move_in_row(log_only, name, value, unknowns, domains)))

def variable_move(names: List<&2, String>, +log_only: Bool, +values: List<&2, A.Poly>, +unknowns: List<&2, String>,
                  +domains: List<&2, Domain>, acc: Move) -> Move:
  match names:
    case Nil{}: acc
    case Con{name, rest}:
      variable_move(rest, log_only, values, unknowns, domains, row_move(log_only, name, values, unknowns, domains, acc))

def next_move(names: List<&2, String>, values: List<&2, A.Poly>, unknowns: List<&2, String>,
              domains: List<&2, Domain>, acc: Move) -> Move:
  variable_move(names, False{}, values, unknowns, domains, acc)

def remove_name(+name: String, names: List<&2, String>) -> List<&2, String>:
  match names:
    case Nil{}: Nil{}
    case Con{+key, rest}:
      +tail = remove_name(name, rest)
      Bool.pick(List<&2, String>, String.eq(name, key), tail, Con{key, tail})

def free_names(names: List<&2, String>, +bindings: List<&2, Binding>) -> List<&2, String>:
  match names:
    case Nil{}: Nil{}
    case Con{+key, rest}:
      +tail = free_names(rest, bindings)
      Bool.pick(List<&2, String>, binding_named(key, bindings), tail, Con{key, tail})

def normalize_residual(value: A.Poly) -> A.Poly:
  A.reduce_squares(A.clear_residual(16n, value))

def eliminate_values(+binding: Binding, rows: List<&2, A.Poly>) -> List<&2, A.Poly>:
  match rows:
    case Nil{}: Nil{}
    case Con{value, rest}: Con{normalize_residual(apply_binding(binding, value)), eliminate_values(binding, rest)}

def refine(later: Binding, previous: Binding) -> Binding:
  match previous:
    case Binding{name, Some{value}}: Binding{name, Some{apply_binding(later, value)}}
    case _: previous

def refine_earlier(+binding: Binding, earlier: List<&2, Binding>) -> List<&2, Binding>:
  match earlier:
    case Nil{}: Nil{}
    case Con{previous, rest}: Con{refine(binding, previous), refine_earlier(binding, rest)}

type Elimination is Data:
  Eliminated{remaining: List<&2, String>, values: List<&2, A.Poly>, bindings: List<&2, Binding>,
             conditions: List<&2, String>}

def eliminate(fuel: Nat, +unknowns: List<&2, String>, +values: List<&2, A.Poly>, +domains: List<&2, Domain>,
              +bindings: List<&2, Binding>, +conditions: List<&2, String>, move: Move) -> Elimination:
  match fuel move:
    case 1n+p Eliminate{+binding, new_conditions}:
      +rest = free_names(unknowns, Con{binding, Nil{}})
      +next = eliminate_values(binding, values)
      eliminate(p, rest, next, domains, Con{binding, refine_earlier(binding, bindings)},
        List.append(&2, String, conditions, new_conditions), next_move(rest, next, rest, domains, NoMove{}))
    case _ _: Eliminated{unknowns, values, bindings, conditions}

def circle_match(value: A.Poly) -> Bool:
  A.whole(A.as_rat(value))

def all_zero(values: List<&2, A.Poly>) -> Bool:
  match values:
    case Nil{}: True{}
    case Con{value, rest}: {A.is_zero(value) && all_zero(rest) : Bool}

def circle_residual(row: Row, +inputs: List<&2, Binding>) -> A.Poly:
  match row:
    case Row{_, left, Some{right}}: A.sub(A.endpoint(substitutions(inputs, left)), A.endpoint(substitutions(inputs, right)))
    case _: A.zero()

def raw_circle_residuals(rows: List<&2, Row>, +inputs: List<&2, Binding>) -> List<&2, A.Poly>:
  match rows:
    case Nil{}: Nil{}
    case Con{Row{+statement, +left, Some{+right}}, rest}:
      Con{circle_residual(Row{statement, left, Some{right}}, inputs), raw_circle_residuals(rest, inputs)}
    case Con{_, rest}: raw_circle_residuals(rest, inputs)

def rational_known(value: Maybe<&2, A.Rat>) -> Bool:
  match value:
    case Some{A.Q{_, _, _}}: True{}
    case _: False{}

def circle_disproved(values: List<&2, A.Poly>) -> Bool:
  match values:
    case Nil{}: False{}
    case Con{+value, rest}:
      {((Bool.not(circle_match(value))) && rational_known(A.as_rat(value))) || circle_disproved(rest) : Bool}

def all_windings(values: List<&2, A.Poly>) -> Bool:
  match values:
    case Nil{}: True{}
    case Con{value, rest}: {circle_match(value) && all_windings(rest) : Bool}

def circle_zeros(rows: List<&2, A.Poly>) -> List<&2, A.Poly>:
  match rows:
    case Nil{}: Nil{}
    case Con{_, rest}: Con{A.zero(), circle_zeros(rest)}

def inconsistent(message: String) -> Answer:
  Answer{"inconsistent", Nil{}, Con{message, Nil{}}}

def unresolved(values: List<&2, A.Poly>, message: String) -> Answer:
  Answer{"unresolved", Con{Branch{Nil{}, values, Nil{}}, Nil{}}, Con{message, Nil{}}}

def completion(remaining: List<&2, String>, conditions: List<&2, String>) -> String:
  match remaining conditions:
    case Con{_, _} _: "underdetermined"
    case Nil{} Con{_, _}: "conditional"
    case Nil{} Nil{}: "solved"

def solved_branch(+remaining: List<&2, String>, values: List<&2, A.Poly>, bindings: List<&2, Binding>,
                  +conditions: List<&2, String>) -> Answer:
  Answer{completion(remaining, conditions), Con{Branch{bindings, values, conditions}, Nil{}}, Nil{}}

def circle_solve_at(contradiction: Bool, match_all: Bool, +values: List<&2, A.Poly>, residuals: List<&2, A.Poly>,
                    inputs: List<&2, Binding>, unknowns: List<&2, String>) -> Answer:
  match contradiction match_all:
    case True{} _: inconsistent("the equations imply a contradiction")
    case False{} True{}: solved_branch(unknowns, circle_zeros(values), inputs, Nil{})
    case False{} False{}:
      unresolved(residuals, "circular equations may have infinitely many winding branches; no principal branch is assumed")

def circle_solve(rows: List<&2, Row>, +inputs: List<&2, Binding>, unknowns: List<&2, String>,
                 +values: List<&2, A.Poly>) -> Answer:
  circle_solve_at(circle_disproved(values), all_windings(values), values, raw_circle_residuals(rows, inputs), inputs, unknowns)

def numeric_contradiction(values: List<&2, A.Poly>, +domains: List<&2, Domain>) -> Bool:
  match values:
    case Nil{}: False{}
    case Con{value, rest}:
      {known_nonzero(poly_sign(value, domains)) || numeric_contradiction(rest, domains) : Bool}

def checked_elimination(check: DomainCheck, remaining: List<&2, String>, values: List<&2, A.Poly>,
                        bindings: List<&2, Binding>, +conditions: List<&2, String>) -> Answer:
  match check:
    case InvalidDomain{_}:
      Bool.pick(Answer, List.is_empty(&2, String, conditions),
        inconsistent("the equations imply a contradiction in the stated domains"),
        unresolved(values, "no verified branch remains (rejected by domains)"))
    case Checked{new_conditions}:
      solved_branch(remaining, values, bindings, List.append(&2, String, conditions, new_conditions))

def recheck(+bindings: List<&2, Binding>, equations_left: List<&2, A.Poly>) -> List<&2, A.Poly>:
  match equations_left:
    case Nil{}: Nil{}
    case Con{eq, rest}: Con{normalize_residual(substitutions(bindings, eq)), recheck(bindings, rest)}

def finish_linear(contradiction: Bool, zero: Bool, valid: Bool, +original: List<&2, A.Poly>,
                  elimination: Elimination, +domains: List<&2, Domain>) -> Answer:
  match contradiction zero valid elimination:
    case _ _ False{} _: unresolved(original, "exact arithmetic exceeded its supported range")
    case True{} _ True{} _: inconsistent("the equations imply a contradiction")
    case False{} False{} True{} _:
      unresolved(original, "no verified assignment was found in the native algebra fragment")
    case False{} True{} True{} Eliminated{remaining, values, +bindings, conditions}:
      checked_elimination(check_bindings(bindings, domains, Checked{Nil{}}), remaining, values, bindings, conditions)

def all_valid(values: List<&2, A.Poly>) -> Bool:
  match values:
    case Nil{}: True{}
    case Con{value, rest}: {A.valid(value) && all_valid(rest) : Bool}

def linear_answer(elimination: Elimination, +original: List<&2, A.Poly>, +domains: List<&2, Domain>) -> Answer:
  match elimination:
    case Eliminated{+remaining, +values, +bindings, +conditions}:
      +residuals = recheck(bindings, original)
      # A contradiction derived by division is global only if that division was unconditional.
      finish_linear({List.is_empty(&2, String, conditions) && numeric_contradiction(values, domains) : Bool},
        all_zero(residuals), {all_valid(values) && all_valid(residuals) : Bool}, original,
        Eliminated{remaining, residuals, bindings, conditions}, domains)

type SquareMove is Data:
  NoSquare{}
  SplitSquare{name: String, radicand: A.Poly}

def square_inverse(acceptable: Bool, name: String, constant: A.Poly, inv: Maybe<&2, A.Poly>) -> SquareMove:
  match acceptable inv:
    case True{} Some{value}: SplitSquare{name, A.neg(A.mul(constant, value))}
    case _ _: NoSquare{}

def square_middle(+name: String, parts: A.Poly & A.Poly, +constant: A.Poly,
                  domains: List<&2, Domain>) -> SquareMove:
  match parts:
    case Tuple{+coeff, middle}:
      square_inverse({A.is_zero(middle) && Bool.not(unknown_atoms(name, coeff)) &&
        known_nonzero(poly_sign(coeff, domains)) : Bool}, name, constant, A.invert(coeff))

def square_row(+name: String, parts: A.Poly & A.Poly, domains: List<&2, Domain>) -> SquareMove:
  match parts:
    case Tuple{coeff, +constant}:
      Bool.pick(SquareMove, unknown_atoms(name, constant), NoSquare{},
        square_middle(name, A.affine(A.Variable{name}, coeff), constant, domains))

def first_square(a: SquareMove, b: SquareMove) -> SquareMove:
  match a:
    case NoSquare{}: b
    case _: a

def row_square(+name: String, rows: List<&2, A.Poly>, +domains: List<&2, Domain>, acc: SquareMove) -> SquareMove:
  match rows:
    case Nil{}: acc
    case Con{value, rest}:
      row_square(name, rest, domains, first_square(acc, square_row(name, A.affine(A.Variable{name}, value), domains)))

def square_move(names: List<&2, String>, +values: List<&2, A.Poly>, +domains: List<&2, Domain>,
                acc: SquareMove) -> SquareMove:
  match names:
    case Nil{}: acc
    case Con{name, rest}: square_move(rest, values, domains, row_square(name, values, domains, acc))

def continue_binding(+binding: Binding, +unknowns: List<&2, String>, values: List<&2, A.Poly>,
                     +domains: List<&2, Domain>, bindings: List<&2, Binding>, conditions: List<&2, String>) -> Elimination:
  +rest = free_names(unknowns, Con{binding, Nil{}})
  +next = eliminate_values(binding, values)
  eliminate(List.length(&2, String, rest), rest, next, domains,
    Con{binding, refine_earlier(binding, bindings)}, conditions, next_move(rest, next, rest, domains, NoMove{}))

def branch_square(binding: Binding, unknowns: List<&2, String>, values: List<&2, A.Poly>, original: List<&2, A.Poly>,
                  +domains: List<&2, Domain>, bindings: List<&2, Binding>, conditions: List<&2, String>) -> Answer:
  linear_answer(continue_binding(binding, unknowns, values, domains, bindings, conditions), original, domains)

def verified_status(+status: String) -> Bool:
  {String.eq(status, "solved") || String.eq(status, "conditional") || String.eq(status, "underdetermined") : Bool}

def combined_status(+first: String, +last: String) -> String:
  Bool.pick(String, {String.eq(first, "underdetermined") || String.eq(last, "underdetermined") : Bool}, "underdetermined",
    Bool.pick(String, {String.eq(first, "conditional") || String.eq(last, "conditional") : Bool}, "conditional", "multiple"))

def combine_branches(+a: Answer, +b: Answer) -> Answer:
  match a b:
    case Answer{+first, +sol1, _} Answer{+last, +sol2, _}:
      Bool.pick(Answer, {verified_status(first) && verified_status(last) : Bool},
        Answer{combined_status(first, last), List.append(&2, Branch, sol1, sol2), Nil{}},
        Bool.pick(Answer, String.eq(last, "inconsistent"), a,
          Bool.pick(Answer, String.eq(first, "inconsistent"), b,
            Bool.pick(Answer, String.eq(first, "unresolved"), a, b))))

def root_conditions(proven: Truth, radicand: A.Poly, conditions: List<&2, String>) -> List<&2, String>:
  match proven:
    case Undecided{}: Con{A.show(radicand) ++ " >= 0", conditions}
    case _: conditions

def choose_root_sign(sign: Sign, zero: Bool, +positive: Answer, +negative: Answer) -> Answer:
  match sign zero:
    case _ True{}: positive
    case Positive{} _: positive
    case Nonnegative{} _: positive
    case ZeroSign{} _: positive
    case Negative{} _: negative
    case Nonpositive{} _: negative
    case _ _: combine_branches(negative, positive)

def choose_root(proven: Truth, +sign: Sign, +name: String, +radicand: A.Poly,
                +values: List<&2, A.Poly>, +original: List<&2, A.Poly>, +unknowns: List<&2, String>, +domains: List<&2, Domain>,
                +bindings: List<&2, Binding>, +conditions: List<&2, String>) -> Answer:
  match sign proven:
    case _ No{}:
      Bool.pick(Answer, List.is_empty(&2, String, conditions),
        inconsistent("the equations imply a contradiction"), unresolved(values, "square root has no real branch under the derived conditions"))
    case _ _:
      +root = A.sqrt(radicand)
      +required = root_conditions(proven, radicand, conditions)
      +positive = branch_square(Binding{name, Some{root}}, unknowns, values, original, domains, bindings, required)
      +negative = branch_square(Binding{name, Some{A.neg(root)}}, unknowns, values, original, domains, bindings, required)
      choose_root_sign(sign, A.is_zero(root), positive, negative)

def finish_square(move: SquareMove, +remaining: List<&2, String>, +values: List<&2, A.Poly>,
                  bindings: List<&2, Binding>, conditions: List<&2, String>,
                  original: List<&2, A.Poly>, +domains: List<&2, Domain>) -> Answer:
  match move:
    case NoSquare{}: linear_answer(Eliminated{remaining, values, bindings, conditions}, original, domains)
    case SplitSquare{+name, +radicand}:
      choose_root(property("nonnegative", poly_sign(radicand, domains)), variable_sign(name, domains),
        name, radicand, values, original, remaining, domains, bindings, conditions)

type FactorMove is Data:
  NoFactor{}
  SplitFactor{zero: Binding, index: Nat, quotient: A.Poly}

def factor_parts(log: Bool, +name: String, index: Nat, parts: A.Poly & A.Poly) -> FactorMove:
  match parts:
    case Tuple{+coefficient, remainder}:
      Bool.pick(FactorMove, {A.is_zero(remainder) && A.valid(coefficient) &&
        Bool.not(A.is_zero(coefficient) || unknown_atoms(name, coefficient)) : Bool},
        SplitFactor{Binding{name, Some{Bool.pick(A.Poly, log, A.one(), A.zero())}}, index, coefficient}, NoFactor{})

def prefer_factor(a: FactorMove, b: FactorMove) -> FactorMove:
  match a:
    case NoFactor{}: b
    case _: a

def factors_row(rows: List<&2, A.Poly>, +name: String, +index: Nat, acc: FactorMove) -> FactorMove:
  match rows:
    case Nil{}: acc
    case Con{+value, rest}:
      factors_row(rest, name, (index + 1n : Nat), prefer_factor(acc,
        prefer_factor(factor_parts(True{}, name, index, A.affine(A.LogVariable{name}, value)),
          factor_parts(False{}, name, index, A.affine(A.Variable{name}, value)))))

def factor_move(names: List<&2, String>, +rows: List<&2, A.Poly>, acc: FactorMove) -> FactorMove:
  match names:
    case Nil{}: acc
    case Con{name, rest}: factor_move(rest, rows, factors_row(rows, name, 0n, acc))

def replace_row(index: Nat, value: A.Poly, rows: List<&2, A.Poly>) -> List<&2, A.Poly>:
  match index rows:
    case _ Nil{}: Nil{}
    case 0n Con{_, rest}: Con{value, rest}
    case 1n+p Con{current, rest}: Con{current, replace_row(p, value, rest)}

def factor_branches(move: FactorMove, +remaining: List<&2, String>, +values: List<&2, A.Poly>,
                    +bindings: List<&2, Binding>, +conditions: List<&2, String>,
                    +original: List<&2, A.Poly>, +domains: List<&2, Domain>) -> Answer:
  match move:
    case NoFactor{}: linear_answer(Eliminated{remaining, values, bindings, conditions}, original, domains)
    case SplitFactor{zero, index, quotient}:
      +new = replace_row(index, quotient, values)
      combine_branches(
        branch_square(zero, remaining, values, original, domains, bindings, conditions),
        linear_answer(eliminate(List.length(&2, String, remaining), remaining, new, domains,
          bindings, conditions, next_move(remaining, new, remaining, domains, NoMove{})), original, domains))

def split_remaining(+square: SquareMove, +remaining: List<&2, String>, +values: List<&2, A.Poly>,
                    bindings: List<&2, Binding>, conditions: List<&2, String>,
                    original: List<&2, A.Poly>, domains: List<&2, Domain>) -> Answer:
  match square:
    case NoSquare{}: factor_branches(factor_move(remaining, values, NoFactor{}),
      remaining, values, bindings, conditions, original, domains)
    case _: finish_square(square, remaining, values, bindings, conditions, original, domains)

def finish_solve(elimination: Elimination, original: List<&2, A.Poly>, +domains: List<&2, Domain>) -> Answer:
  match elimination:
    case Eliminated{+remaining, +values, bindings, conditions}:
      split_remaining(square_move(remaining, values, domains, NoSquare{}),
        remaining, values, bindings, conditions, original, domains)

def try_elimination(move: Move, +values: List<&2, A.Poly>, inputs: List<&2, Binding>,
                    +unknowns: List<&2, String>, +domains: List<&2, Domain>) -> Answer:
  finish_solve(eliminate(List.length(&2, String, unknowns), unknowns, values, domains, inputs, Nil{}, move), values, domains)

def retry_elimination(+answer: Answer, +values: List<&2, A.Poly>, inputs: List<&2, Binding>,
                      +unknowns: List<&2, String>, +domains: List<&2, Domain>) -> Answer:
  match answer:
    case Answer{"unresolved", _, _}:
      # Eliminating a base first can retain the ordinary amount needed for
      # square-root splitting and its branch constraint.
      try_elimination(variable_move(unknowns, True{}, values, unknowns, domains, NoMove{}), values, inputs, unknowns, domains)
    case _: answer

def linear_solve(+values: List<&2, A.Poly>, +inputs: List<&2, Binding>, +unknowns: List<&2, String>,
                 +domains: List<&2, Domain>) -> Answer:
  retry_elimination(try_elimination(next_move(unknowns, values, unknowns, domains, NoMove{}), values,
    inputs, unknowns, domains), values, inputs, unknowns, domains)

def solve_checked(check: DomainCheck, reading: Reading, +rows: List<&2, Row>, +inputs: List<&2, Binding>,
                  unknowns: List<&2, String>, domains: List<&2, Domain>) -> Answer:
  match check reading:
    case InvalidDomain{_} _: inconsistent("an input violates its stated domain")
    case Checked{_} Circle{}: circle_solve(rows, inputs, unknowns, equations(rows, inputs))
    case Checked{_} _: linear_solve(equations(rows, inputs), inputs, unknowns, domains)

def solve_rows(result: Result<&2, &2, String, List<&2, Row>>, conflict: String, reading: Reading,
               +inputs: List<&2, Binding>, symbols: List<&2, String>, +domains: List<&2, Domain>) -> Result<&2, &2, String, Answer>:
  match result conflict:
    case Fail{message} _: Fail{message}
    case Done{rows} "" :
      Done{solve_checked(check_bindings(inputs, domains, Checked{Nil{}}), reading, rows, inputs,
        free_names(symbols, inputs), domains)}
    case _ _: Fail{"inconsistent assumptions for " ++ conflict}

def solve_scope(+scope: C.Scope, +reading: Reading, +inputs: List<&2, Binding>, +domains: List<&2, Domain>,
                +symbols: List<&2, String>) -> Result<&2, &2, String, Answer>:
  solve_rows(translate(scope, reading), first_conflict(symbols, domains), reading, inputs, symbols, domains)

def solve(+scope: C.Scope, +reading: Reading, metadata: Metadata) -> Result<&2, &2, String, Answer>:
  match metadata:
    case Metadata{inputs, domains}:
      +symbols = names(scope)
      solve_scope(scope, reading, filter_inputs(inputs, symbols),
        scope_domains(reading, scope, filter_domains(domains, symbols)), symbols)
