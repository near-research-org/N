# Lean 4 generation from the canonical frontend's parsed scopes.
import Base
import ./Canonical.bend as C
import ./ConjectureMarker.bend as Marker
import ./CanonicalAmounts.bend as Amounts
import ./NativeEquality.bend as NativeEq
import ./CanonicalBackchain.bend as Backchain
import ./CanonicalSearch.bend as Search
import ./ScopedAliases.bend as Aliases
import ./CanonicalLemmaSearch.bend as Lemmas

type Reading is Data:
  RealReading{}
  AmountReading{}
  CircleReading{}

type Option is Data:
  Option{key: String, value: String}

type Ode is Data:
  Ode{states: List<&2, String>, slopes: List<&2, String>, results: List<&2, String>, time: String}

type Output is Data:
  Generated{source: String}
  Invalid{message: String}

def reading_name(reading: Reading) -> String:
  match reading:
    case RealReading{}: "real"
    case AmountReading{}: "amount"
    case CircleReading{}: "circle"

def is_real(reading: Reading) -> Bool:
  match reading:
    case RealReading{}: True{}
    case _: False{}

def between(+cp: U32, lo: U32, hi: U32) -> Bool:
  Bool.and((lo <= cp : U32), (cp <= hi : U32))

def ascii_letter(+cp: U32) -> Bool:
  Bool.or(between(cp, 65, 90), between(cp, 97, 122))

def identifier_letter(+cp: U32) -> Bool:
  {ascii_letter(cp) ||
   (between(cp, 945, 969) && Bool.not(U32.is_eq(cp, 955))) ||
   (between(cp, 913, 937) && Bool.not(U32.is_eq(cp, 928)) && Bool.not(U32.is_eq(cp, 930)) && Bool.not(U32.is_eq(cp, 931))) ||
   between(cp, 970, 1019) || between(cp, 7936, 8190) : Bool}

def codepoint(s: String) -> U32:
  match s:
    case SCon{Chr{cp}, _}: cp
    case SNil{}: 0

def ident(+s: String) -> String:
  Bool.pick(String, {Nat.is_eq(String.length(s), 1n) && identifier_letter(codepoint(s)) : Bool}, s, "«" ++ s ++ "»")

def hex_digit(+n: U32) -> String:
  Char.show(Chr{Bool.pick(U32, (n < 10 : U32), (48 + n : U32), (55 + n : U32))})

def hex(digits: Nat, +n: U32) -> String:
  match digits:
    case 0n: ""
    case 1n+k:
      hex(k, (n / 16 : U32)) ++ hex_digit((n % 16 : U32))

def hex_label(+n: U32) -> String:
  hex(Bool.pick(Nat, (n < 65536 : U32), 4n, Bool.pick(Nat, (n < 1048576 : U32), 5n, 6n)), n)

def tag(+name: String) -> String:
  Bool.pick(String, Nat.is_gt(String.length(name), 1n), "word_" ++ name,
    Bool.pick(String, ascii_letter(codepoint(name)), name, "u" ++ hex_label(codepoint(name))))

def reserved(+name: String) -> Bool:
  {String.eq(name, "ε") || String.eq(name, "τ") : Bool}

def add_unreserved(skip: Bool, name: String, names: List<&2, String>) -> List<&2, String>:
  match skip:
    case True{}: names
    case False{}: Con{name, names}

def add_name(+name: String, +names: List<&2, String>) -> List<&2, String>:
  add_unreserved(Bool.or(reserved(name), List.contains(~String, ~String.eq, names, name)), name, names)

def sort_names(names: List<&2, String>) -> List<&2, String>:
  List.sort(~String, ~String.is_le, names)

def collect_amounts(factors: List<&2, String>, names: List<&2, String>) -> List<&2, String>:
  match factors:
    case Nil{}: names
    case Con{factor, rest}: collect_amounts(rest, add_name(factor, names))

def collect_terms(terms: List<&2, C.Term>, bases_only: Bool, names: List<&2, String>) -> List<&2, String>:
  match terms bases_only:
    case Nil{} _: names
    case Con{C.Spin{base, _, _, _}, rest} True{}:
      collect_terms(rest, True{}, add_name(base, names))
    case Con{C.Spin{base, _, amount, _}, rest} False{}:
      collect_terms(rest, False{}, collect_amounts(Amounts.symbols(Amounts.value(amount), Nil{}), add_name(base, names)))

def collect(statements: List<&2, C.Statement>, +bases_only: Bool, names: List<&2, String>) -> List<&2, String>:
  match statements:
    case Nil{}: names
    case Con{C.Statement{_, left, right}, rest}:
      collect(rest, bases_only, collect_terms(left, bases_only, collect_terms(right, bases_only, names)))

def names_text(names: List<&2, String>) -> String:
  match names:
    case Nil{}: ""
    case Con{name, tail}: C.join(" ", ident(name), names_text(tail))

def binders(names: List<&2, String>, implicit: Bool) -> String:
  match names implicit:
    case Nil{} _: ""
    case _ True{}: " {" ++ names_text(names) ++ " : ℝ}"
    case _ False{}: " (" ++ names_text(names) ++ " : ℝ)"

def scalar_of(whole: Bool, epsilon: Bool, amount: String, one: String) -> String:
  match whole epsilon:
    case True{} _: one
    case False{} True{}: "Real.exp 1"
    case False{} False{}: ident(amount)

def scalar_atom(+amount: String, one: String) -> String:
  scalar_of(String.eq(amount, "τ"), String.eq(amount, "ε"), amount, one)

def scalar_expr(expr: Amounts.Expr, +one: String) -> String:
  match expr:
    case Amounts.Symbol{name}: scalar_atom(name, one)
    case Amounts.Numeral{n}: "(" ++ Nat.show(n) ++ " : ℝ)"
    case Amounts.Add{a, b}: "(" ++ scalar_expr(a, one) ++ " + " ++ scalar_expr(b, one) ++ ")"
    case Amounts.Mul{a, b}: "((" ++ scalar_expr(a, one) ++ ") * (" ++ scalar_expr(b, one) ++ "))"
    case Amounts.Inv{value}: "(" ++ scalar_expr(value, one) ++ ")⁻¹"
    case Amounts.Pow{base, exponent}: "((" ++ scalar_expr(base, one) ++ ") ^ (" ++ Nat.show(exponent) ++ " : ℕ))"

def scalar(amount: String, one: String) -> String:
  scalar_expr(Amounts.value(amount), one)

def power_of(forward: Bool, epsilon: Bool, whole: Bool, amount: String) -> String:
  match forward epsilon whole:
    case True{} True{} _: "(Real.exp 1)"
    case True{} False{} _: scalar(amount, "(1 : ℝ)")
    case False{} True{} _: "(-(Real.exp 1))"
    case False{} False{} True{}: "(-((1 : ℝ)))"
    case False{} False{} False{}: "(-" ++ scalar(amount, "(1 : ℝ)") ++ ")"

def real_power(forward: Bool, +amount: String) -> String:
  power_of(forward, String.eq(amount, "ε"), String.eq(amount, "τ"), amount)

def factor_of(epsilon: Bool, base: String, forward: Bool, amount: String) -> String:
  match epsilon:
    case True{}: "Real.exp " ++ real_power(forward, amount)
    case False{}: ident(base) ++ " ^ " ++ real_power(forward, amount)

def real_factor(+base: String, forward: Bool, amount: String) -> String:
  factor_of(String.eq(base, "ε"), base, forward, amount)

def real_product(terms: List<&2, C.Term>) -> String:
  match terms:
    case Nil{}: ""
    case Con{C.Spin{base, forward, amount, _}, rest}:
      C.join(" * ", real_factor(base, forward, amount), real_product(rest))

def log_of(epsilon: Bool, whole: Bool, base: String, amount: String) -> String:
  match epsilon whole:
    case True{} _: scalar(amount, "1")
    case False{} True{}: "Real.log " ++ ident(base)
    case False{} False{}: scalar(amount, "1") ++ " * Real.log " ++ ident(base)

def log_factor(+base: String, +amount: String) -> String:
  log_of(String.eq(base, "ε"), String.eq(amount, "τ"), base, amount)

def accumulated_term(base: String, amount: String, logarithm: Bool) -> String:
  match logarithm:
    case True{}: log_factor(base, amount)
    case False{}: scalar(amount, "1")

def negate(group: Bool, piece: String) -> String:
  match group:
    case True{}: "-(" ++ piece ++ ")"
    case False{}: "-" ++ piece

def negate_with_space(group: Bool, piece: String) -> String:
  match group:
    case True{}: "- (" ++ piece ++ ")"
    case False{}: "- " ++ piece

def signed_part(forward: Bool, first: Bool, +piece: String) -> String:
  match forward first:
    case True{} True{}: piece
    case True{} False{}: " + " ++ piece
    case False{} True{}: negate(String.contains(piece, " "), piece)
    case False{} False{}: " " ++ negate_with_space(String.contains(piece, " "), piece)

def sum(terms: List<&2, C.Term>, +logarithm: Bool, first: Bool) -> String:
  match terms:
    case Nil{}: ""
    case Con{C.Spin{base, forward, amount, _}, rest}:
      signed_part(forward, first, accumulated_term(base, amount, logarithm)) ++ sum(rest, logarithm, False{})

def value(reading: Reading, terms: List<&2, C.Term>) -> String:
  match reading:
    case RealReading{}: real_product(terms)
    case AmountReading{}: "(" ++ sum(terms, False{}, True{}) ++ " : ℝ)"
    case CircleReading{}: "Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((" ++ sum(terms, False{}, True{}) ++ " : ℝ) : ℂ))"

def source_terms(terms: List<&2, C.Term>) -> String:
  match terms:
    case Nil{}: ""
    case Con{C.Spin{+base, forward, +amount, unit}, rest}:
      +gap = Bool.pick(String, {Nat.is_gt(String.length(base), 1n) || Nat.is_gt(String.length(amount), 1n) : Bool}, " ", "")
      C.join(" ", base ++ gap ++ Bool.pick(String, forward, "↑", "↓") ++ gap ++
        Bool.pick(String, unit, "(" ++ amount ++ "·τ)", amount), source_terms(rest))

def source_line(left: List<&2, C.Term>, right: List<&2, C.Term>) -> String:
  C.join(" ≅ ", source_terms(left), source_terms(right))

def source_lines(statements: List<&2, C.Statement>) -> String:
  match statements:
    case Nil{}: ""
    case Con{C.Statement{_, left, right}, rest}:
      source_line(left, right) ++ "\n" ++ source_lines(rest)

def comparisons(statements: List<&2, C.Statement>) -> List<&2, C.Statement>:
  match statements:
    case Nil{}: Nil{}
    case Con{C.Statement{_, _, Nil{}}, rest}: comparisons(rest)
    case Con{statement, rest}: Con{statement, comparisons(rest)}

def fields(statements: List<&2, C.Statement>, +reading: Reading) -> String:
  match statements:
    case Nil{}: ""
    case Con{C.Statement{line, left, right}, rest}:
      "  line" ++ Nat.show(line) ++ " : " ++ value(reading, left) ++ " = " ++ value(reading, right) ++ "\n" ++ fields(rest, reading)

def amount_goal(left: List<&2, C.Term>, right: List<&2, C.Term>) -> String:
  "(" ++ sum(left, True{}, True{}) ++ " : ℝ) = " ++ sum(right, True{}, True{})

def amount_goals(statements: List<&2, C.Statement>) -> String:
  match statements:
    case Nil{}: ""
    case Con{C.Statement{_, left, right}, Nil{}}:
      "    (" ++ amount_goal(left, right) ++ ") := by\n"
    case Con{C.Statement{_, left, right}, rest}:
      "    (" ++ amount_goal(left, right) ++ ") ∧\n" ++ amount_goals(rest)

def holes(statements: List<&2, C.Statement>) -> String:
  match statements:
    case Nil{}: ""
    case Con{_, rest}: C.join(", ", "?_", holes(rest))

def base_lemmas(names: List<&2, String>, +prefix: String) -> String:
  match names:
    case Nil{}: ""
    case Con{name, rest}:
      "Real.rpow_def_of_pos " ++ prefix ++ "pos_" ++ tag(name) ++ ", " ++ base_lemmas(rest, prefix)

def amount_proofs(statements: List<&2, C.Statement>, +bullet: String, +pad: String) -> String:
  match statements:
    case Nil{}: ""
    case Con{C.Statement{line, left, right}, rest}:
      bullet ++ "have hline := hS.line" ++ Nat.show(line) ++ "\n" ++
      pad ++ "simp only [" ++ base_lemmas(sort_names(collect_terms(left, True{}, collect_terms(right, True{}, Nil{}))), "hS.") ++
      "← Real.exp_add, Real.exp_eq_exp] at hline\n" ++
      pad ++ "linear_combination hline\n" ++ amount_proofs(rest, bullet, pad)

def amount_body(+statements: List<&2, C.Statement>) -> String:
  match statements:
    case Nil{}: ""
    case Con{C.Statement{_, left, right}, Nil{}}:
      "    " ++ amount_goal(left, right) ++ " := by\n" ++ amount_proofs(statements, "  ", "  ")
    case _:
      amount_goals(statements) ++ "  refine ⟨" ++ holes(statements) ++ "⟩\n" ++ amount_proofs(statements, "  · ", "    ")

def amount_theorem(reading: Reading, +name: String, +names: List<&2, String>, statements: List<&2, C.Statement>) -> String:
  match reading statements:
    case RealReading{} Con{_, _}:
      "theorem " ++ name ++ ".amounts" ++ binders(names, True{}) ++ "\n" ++
      "    (hS : " ++ C.join(" ", name, names_text(names)) ++ ") :\n" ++ amount_body(statements) ++ "\n"
    case _ _: ""

def value_type(reading: Reading) -> String:
  match reading:
    case CircleReading{}: "ℂ"
    case _: "ℝ"

# On the positive-count reading, each given represents its index plus one.
# After canceling opposite turns, the remaining forward symbols supply their
# indices and one unit each. Only emit a total Nat value when its minimum
# represented count is positive.
def local_amount(+x: String) -> Bool:
  {Nat.is_eq(String.length(x), 1n) && Bool.not(reserved(x)) : Bool}

def count_value(terms: List<&2, C.Term>, +forward: Nat, +reverse: Nat, variables: String) -> Maybe<&2, String>:
  match terms:
    case Nil{}:
      Bool.pick(Maybe<&2, String>, Nat.is_gt(forward, reverse),
        Some{C.join(" + ", variables, Nat.show(Nat.sub(forward, 1n+reverse)))}, None{})
    case Con{C.Spin{"ε", True{}, "τ", False{}}, rest}: count_value(rest, 1n+forward, reverse, variables)
    case Con{C.Spin{"ε", False{}, "τ", False{}}, rest}: count_value(rest, forward, 1n+reverse, variables)
    case Con{C.Spin{"ε", True{}, +x, False{}}, rest}:
      Bool.pick(Maybe<&2, String>, local_amount(x),
        count_value(rest, 1n+forward, reverse, C.join(" + ", variables, ident(x))), None{})
    case _: None{}

def count_observation(value: Maybe<&2, String>, name: String, +names: String) -> String:
  match value:
    case Some{result}: "def " ++ name ++ Bool.pick(String, String.is_empty(names), "", " (" ++ names ++ " : Nat)") ++
      " : Nat := " ++ result ++ "\n\n"
    case None{}: ""

def signed_count(valid: Bool, direct: Maybe<&2, String>, left: List<&2, C.Term>) -> Maybe<&2, String>:
  match valid direct:
    case True{} Some{value}: Some{value}
    case True{} None{}: count_value(Search.balance(left, Nil{}), 0n, 0n, "")
    case False{} _: None{}

# Seed observation, successor comparison, next-state comparison. These are
# independent roles even when their current scalar values happen to coincide.
def closed_seed(terms: List<&2, C.Term>) -> Bool:
  match terms:
    case Nil{}: True{}
    case Con{C.Spin{"ε", _, "τ", False{}}, rest}: closed_seed(rest)
    case _: False{}

def scalar_state(terms: List<&2, C.Term>) -> Bool:
  match terms:
    case Nil{}: True{}
    case Con{C.Spin{"ε", _, +x, False{}}, rest}: {(String.eq(x, "τ") || local_amount(x)) && scalar_state(rest) : Bool}
    case _: False{}

def without_counts(names: List<&2, String>, +index: String, +next: String) -> List<&2, String>:
  match names:
    case Nil{}: Nil{}
    case Con{+x, rest}:
      +tail = without_counts(rest, index, next)
      Bool.pick(List<&2, String>, {String.eq(x, index) || String.eq(x, next) : Bool}, tail, Con{x, tail})

def state_input(names: List<&2, String>, result: String) -> Maybe<&2, String>:
  match names:
    case Nil{}: Some{""}
    case Con{+x, Nil{}}: Bool.pick(Maybe<&2, String>, Bool.not(String.eq(x, result)), Some{x}, None{})
    case _: None{}

def successor_pair(+x: String, +y: String) -> Bool:
  {local_amount(x) && local_amount(y) && Bool.not(String.eq(x, y)) : Bool}

def successor_line(line: C.Statement) -> Bool:
  match line:
    case C.Statement{_, Con{C.Spin{"ε", True{}, x, False{}}, Con{C.Spin{"ε", True{}, "τ", False{}}, Nil{}}},
        Con{C.Spin{"ε", True{}, y, False{}}, Nil{}}}: successor_pair(x, y)
    case C.Statement{_, Con{C.Spin{"ε", True{}, "τ", False{}}, Con{C.Spin{"ε", True{}, x, False{}}, Nil{}}},
        Con{C.Spin{"ε", True{}, y, False{}}, Nil{}}}: successor_pair(x, y)
    case _: False{}

def count_construction(lines: List<&2, C.Statement>) -> Bool:
  match lines:
    case Con{line, Nil{}}: successor_line(line)
    case Con{C.Statement{_, _, Nil{}}, Con{line, Con{_, Nil{}}}}: successor_line(line)
    case _: False{}

def recursor(enabled: Bool, +scope: String) -> String:
  match enabled:
    case False{}: ""
    case True{}:
      +name = scope ++ ".recurse"
      "def " ++ name ++ ".{v} (State : Nat → Sort v) (start : State 0) " ++
      "(step : ∀ n, State n → State n.succ) : (n : Nat) → State n\n" ++
      "  | 0 => start\n  | n + 1 => step n (" ++ name ++ " State start step n)\n\n" ++
      "theorem " ++ name ++ "_zero.{v} (State : Nat → Sort v) (start : State 0) " ++
      "(step : ∀ n, State n → State n.succ) : " ++ name ++ " State start step 0 = start := rfl\n" ++
      "theorem " ++ name ++ "_succ.{v} (State : Nat → Sort v) (start : State 0) " ++
      "(step : ∀ n, State n → State n.succ) (n : Nat) : " ++ name ++ " State start step n.succ = " ++
      "step n (" ++ name ++ " State start step n) := rfl\n\n"

def recurrence_value(+scope: String, +name: String, +domain: String, +initial: String, transition: String,
                     bindings: String) -> String:
  "def " ++ name ++ "Step (nIndex : Nat) (nPrevious : " ++ domain ++ ") : " ++ domain ++ " :=\n" ++
    bindings ++ "  " ++ transition ++ "\n\n" ++
    "def " ++ name ++ " (nIndex : Nat) : " ++ domain ++ " :=\n  " ++ scope ++ ".recurse (fun _ => " ++ domain ++
    ") (" ++ initial ++ ") " ++ name ++ "Step nIndex\n\n" ++
    "@[simp] theorem " ++ name ++ "_zero : " ++ name ++ " 0 = " ++ initial ++ " := rfl\n" ++
    "theorem " ++ name ++ "_succ (n : Nat) : " ++ name ++ " n.succ = " ++ name ++ "Step n (" ++ name ++ " n) := rfl\n\n" ++
    "theorem " ++ name ++ "_induction (P : Nat → " ++ domain ++ " → Prop)\n" ++
    "    (base : P 0 (" ++ initial ++ "))\n" ++
    "    (step : ∀ n previous, P n previous → P n.succ (" ++ name ++ "Step n previous))\n" ++
    "    (n : Nat) : P n (" ++ name ++ " n) := by\n" ++
    "  induction n with\n  | zero => exact base\n  | succ n ih => exact step n _ ih\n\n"

def natural_recurrence(seed: Maybe<&2, String>, step: Maybe<&2, String>, +name: String, bindings: String) -> String:
  match seed step:
    case Some{x} Some{y}: recurrence_value(name, name ++ ".recCount", "Nat", x, y, bindings)
    case _ _: ""

def recurrence_with_state(state: Maybe<&2, String>, +index: String, +next: String, +seed: List<&2, C.Term>,
                          +step: List<&2, C.Term>, +name: String) -> String:
  match state:
    case Some{+previous}:
      +old = Bool.pick(String, String.is_empty(previous), "", "  let " ++ ident(previous) ++ " := nPrevious\n")
      +real = "  let " ++ ident(index) ++ " : ℝ := (nIndex : ℝ) + 1\n  let " ++ ident(next) ++ " := " ++ ident(index) ++ " + 1\n" ++ old
      +counts = "  let " ++ ident(index) ++ " := nIndex\n  let " ++ ident(next) ++ " := nIndex + 1\n" ++ old
      recurrence_value(name, name ++ ".recAmount", "ℝ", value(AmountReading{}, seed), value(AmountReading{}, step), real) ++
        natural_recurrence(signed_count(True{}, count_value(seed, 0n, 0n, ""), seed),
          signed_count(True{}, count_value(step, 0n, 0n, ""), step), name, counts)
    case None{}: ""

def recurrence_role_checks(valid: Bool, +index: String, +next: String, result: String,
                           seed: List<&2, C.Term>, +step: List<&2, C.Term>, name: String) -> String:
  match valid:
    case True{}: recurrence_with_state(state_input(without_counts(collect_terms(step, False{}, Nil{}), index, next), result), index, next, seed, step, name)
    case False{}: ""

def recurrence_pair(+index: String, +next: String, +result: String, +seed: List<&2, C.Term>,
                    +step: List<&2, C.Term>, name: String) -> String:
  recurrence_role_checks({closed_seed(seed) && scalar_state(step) && local_amount(index) && local_amount(next) &&
    local_amount(result) && Bool.not(String.eq(index, next)) && Bool.not(String.eq(index, result)) &&
    Bool.not(String.eq(next, result)) : Bool}, index, next, result, seed, step, name)

# In a product recurrence the stored factors each carry a reference unit.
# Match the base definition and both correction terms before decoding.
def product_index(+x: String, +index: String, next: String) -> String:
  Bool.pick(String, String.eq(x, index), "nIndex",
    Bool.pick(String, String.eq(x, next), "(nIndex + 1)", "nPrevious"))

def product_arguments(names: List<&2, String>, +index: String, +next: String, +base: String, +result: String) -> String:
  match names:
    case Nil{}: ""
    case Con{+x, rest}:
      +arg = Bool.pick(String, String.eq(x, base), "baseValue",
        Bool.pick(String, String.eq(x, result), "out",
          "(" ++ product_index(x, index, next) ++ " + 1 : ℝ)"))
      C.join(" ", arg, product_arguments(rest, index, next, base, result))

def product_graph(reading: Reading, +scope: String, args: String) -> String:
  match reading:
    case RealReading{}:
      "theorem " ++ scope ++ ".recCountStep_of_scope (nIndex nPrevious : Nat) (baseValue out : ℝ)\n" ++
      "    (h : " ++ scope ++ " " ++ args ++ ") : out = (" ++ scope ++ ".recCountStep nIndex nPrevious : ℝ) + 1 := by\n" ++
      "  obtain ⟨_, hbase, hstep⟩ := " ++ scope ++ ".amounts h\n" ++
      "  rw [← hbase] at hstep\n" ++
      "  unfold " ++ scope ++ ".recCountStep\n  push_cast at *\n  linarith only [hstep]\n\n"
    case _: ""

def finish_product(valid: Bool, state: Maybe<&2, String>, seed: Maybe<&2, String>, args: String,
                   transition: String, +scope: String, reading: Reading) -> String:
  match valid state seed:
    case True{} Some{_} Some{initial}:
      recursor(True{}, scope) ++ recurrence_value(scope, scope ++ ".recCount", "Nat", initial, transition, "") ++
        product_graph(reading, scope, args)
    case _ _ _: ""

def product_recurrence(+seed: List<&2, C.Term>, +index: String, +next: String, +left: String, +right: String,
                       +base: String, +result: String, +scope: String, reading: Reading) -> String:
  +factors = add_name(left, add_name(right, Nil{}))
  +inputs = add_name(index, add_name(next, factors))
  +valid = {closed_seed(seed) && successor_pair(index, next) && local_amount(left) &&
    local_amount(right) && local_amount(base) && local_amount(result) && Bool.not(String.eq(base, result)) &&
    Bool.not(List.contains(~String, ~String.eq, inputs, base)) && Bool.not(List.contains(~String, ~String.eq, inputs, result)) : Bool}
  finish_product(valid, state_input(without_counts(factors, index, next), result),
    signed_count(True{}, count_value(seed, 0n, 0n, ""), seed),
    product_arguments(sort_names(add_name(base, add_name(result, inputs))), index, next, base, result),
    product_index(left, index, next) ++ " * " ++ product_index(right, index, next), scope, reading)

def product_step(lines: List<&2, C.Statement>, +seed: List<&2, C.Term>, +index: String, +next: String,
                 +scope: String, +reading: Reading) -> String:
  match lines:
    case Con{C.Statement{_, [C.Spin{"ε", True{}, +left, False{}}], [C.Spin{+base, True{}, "τ", False{}}]},
      Con{C.Statement{_, Con{C.Spin{step_base, True{}, +right, False{}}, correction},
        [C.Spin{"ε", True{}, result, False{}}]}, Nil{}}}:
      +expected = "ε↓" ++ left ++ " ε↓" ++ right ++ " ε↑τ ε↑τ"
      Bool.pick(String, {String.eq(base, step_base) && String.eq(source_terms(correction), expected) : Bool},
        product_recurrence(seed, index, next, left, right, base, result, scope, reading), "")
    case _: ""

def recurrence_step(+lines: List<&2, C.Statement>, +seed: List<&2, C.Term>, +index: String, +next: String,
                    +scope: String, +reading: Reading) -> String:
  match lines:
    case Con{C.Statement{_, step, [C.Spin{"ε", True{}, result, False{}}]}, Nil{}}:
      recurrence_pair(index, next, result, seed, step, scope)
    case _: product_step(lines, seed, index, next, scope, reading)

def recursion_scope(statements: List<&2, C.Statement>, name: String, reading: Reading) -> String:
  match statements:
    case Con{C.Statement{_, seed, Nil{}}, Con{C.Statement{_,
      [C.Spin{"ε", True{}, x, False{}}, C.Spin{"ε", True{}, "τ", False{}}],
      [C.Spin{"ε", True{}, next, False{}}]}, lines}}: recurrence_step(lines, seed, x, next, name, reading)
    case Con{C.Statement{_, seed, Nil{}}, Con{C.Statement{_,
      [C.Spin{"ε", True{}, "τ", False{}}, C.Spin{"ε", True{}, x, False{}}],
      [C.Spin{"ε", True{}, next, False{}}]}, lines}}: recurrence_step(lines, seed, x, next, name, reading)
    case _: ""

def observations(statements: List<&2, C.Statement>, +name: String, +index: Nat, +reading: Reading) -> String:
  match statements:
    case Nil{}: ""
    case Con{C.Statement{_, +left, Nil{}}, rest}:
      "def " ++ name ++ ".value" ++ Nat.show(index) ++ binders(sort_names(collect_terms(left, False{}, Nil{})), False{}) ++
      " : " ++ value_type(reading) ++ " :=\n  " ++ value(reading, left) ++ "\n\n" ++
      Bool.pick(String, Search.epsilon_terms(left), "def " ++ name ++ ".amountValue" ++ Nat.show(index) ++
        binders(sort_names(collect_terms(left, False{}, Nil{})), False{}) ++ " : ℝ :=\n  " ++ value(AmountReading{}, left) ++ "\n\n", "") ++
      count_observation(signed_count(Search.epsilon_terms(left), count_value(left, 0n, 0n, ""), left),
        name ++ ".countValue" ++ Nat.show(index), names_text(sort_names(collect_terms(left, False{}, Nil{})))) ++
      observations(rest, name, 1n+index, reading)
    case Con{_, rest}: observations(rest, name, index, reading)

def matches(+key: String, +name: String, options: List<&2, Option>) -> Bool:
  match options:
    case Nil{}: False{}
    case Con{Option{k, v}, rest}:
      {(String.eq(k, key) && String.eq(v, name)) || matches(key, name, rest) : Bool}

def setting(+key: String, options: List<&2, Option>, default: String) -> String:
  match options:
    case Nil{}: default
    case Con{Option{k, value}, rest}: Bool.pick(String, String.eq(k, key), value, setting(key, rest, default))

def keep_name(keep: Bool, name: String, rest: List<&2, String>) -> List<&2, String>:
  match keep:
    case True{}: Con{name, rest}
    case False{}: rest

def option_names(+key: String, options: List<&2, Option>) -> List<&2, String>:
  match options:
    case Nil{}: Nil{}
    case Con{Option{k, value}, rest}:
      keep_name(String.eq(k, key), value, option_names(key, rest))

def ode_settings(+options: List<&2, Option>) -> Ode:
  Ode{option_names("--ode-state", options), option_names("--ode-slope", options),
    option_names("--then", options), setting("--ode-time", options, "")}

def filter_names(names: List<&2, String>, +options: List<&2, Option>, +free: Bool) -> List<&2, String>:
  match names:
    case Nil{}: Nil{}
    case Con{+name, rest}:
      keep_name(Bool.pick(Bool, free, matches("--input", name, options), Bool.not(matches("--input", name, options))),
        name, filter_names(rest, options, free))

def ordinary_domains() -> List<&2, String>:
  ["--positive", "--nonnegative", "--negative", "--nonpositive", "--nonzero", "--natural", "--prime"]

def domain_field(+domain: String, +name: String) -> String:
  match domain:
    case "--positive": "  pos_" ++ tag(name) ++ " : 0 < " ++ ident(name) ++ "\n"
    case "--nonnegative": "  dom_" ++ tag(name) ++ "_nonnegative : 0 ≤ " ++ ident(name) ++ "\n"
    case "--negative": "  dom_" ++ tag(name) ++ "_negative : " ++ ident(name) ++ " < 0\n"
    case "--nonpositive": "  dom_" ++ tag(name) ++ "_nonpositive : " ++ ident(name) ++ " ≤ 0\n"
    case "--nonzero": "  dom_" ++ tag(name) ++ "_nonzero : " ++ ident(name) ++ " ≠ 0\n"
    case "--natural": "  dom_" ++ tag(name) ++ "_natural : ∃ nat : ℕ, " ++ ident(name) ++ " = (nat : ℝ)\n"
    case "--prime": "  dom_" ++ tag(name) ++ "_prime : ∃ nat : ℕ, Nat.Prime nat ∧ " ++ ident(name) ++ " = (nat : ℝ)\n"
    case _: ""

def domain_fields(domains: List<&2, String>, +name: String, +options: List<&2, Option>) -> String:
  match domains:
    case Nil{}: ""
    case Con{+domain, rest}:
      Bool.pick(String, matches(domain, name, options), domain_field(domain, name), "") ++
      domain_fields(rest, name, options)

def binding_value(+target: String, options: List<&2, Option>) -> String:
  match options:
    case Nil{}: ""
    case Con{Option{+key, value}, rest}:
      Bool.pick(String, String.eq(key, "--bind=" ++ target), value, binding_value(target, rest))

def bound_number(raw: String) -> String:
  match raw:
    case "e": "Real.exp 1"
    case "pi": "Real.pi"
    case _: "(" ++ raw ++ " : ℝ)"

def binding_field(empty: Bool, +name: String, raw: String) -> String:
  match empty:
    case True{}: ""
    case False{}: "  bind_" ++ tag(name) ++ " : " ++ ident(name) ++ " = " ++ bound_number(raw) ++ "\n"

def metadata_fields(names: List<&2, String>, +options: List<&2, Option>) -> String:
  match names:
    case Nil{}: ""
    case Con{+name, rest}:
      domain_fields(ordinary_domains(), name, options) ++
      binding_field(String.is_empty(binding_value(name, options)), name, binding_value(name, options)) ++
      metadata_fields(rest, options)

def default_positivity(bases: List<&2, String>, +options: List<&2, Option>) -> String:
  match bases:
    case Nil{}: ""
    case Con{+base, rest}:
      Bool.pick(String, matches("--positive", base, options), "", domain_field("--positive", base)) ++
      default_positivity(rest, options)

def scope_positivity(prove: Bool, +reading: Reading, +names: List<&2, String>,
                     +bases: List<&2, String>, options: List<&2, Option>) -> String:
  match prove reading:
    case True{} _: default_positivity(names, options)
    case False{} RealReading{}: default_positivity(bases, options)
    case _ _: ""

def existential(hidden: List<&2, String>, applied: String) -> String:
  match hidden:
    case Nil{}: " " ++ applied
    case _: "\n  ∃ " ++ names_text(hidden) ++ " : ℝ, " ++ applied

def structure_text(empty: Bool, +name: String, +names: List<&2, String>, facts: String, +options: List<&2, Option>) -> String:
  match empty:
    case True{}: ""
    case False{}:
      "structure " ++ name ++ binders(names, False{}) ++ " : Prop where\n" ++ facts ++ "\n" ++
      "def " ++ name ++ ".Consistent" ++ binders(filter_names(names, options, True{}), False{}) ++ " : Prop :=" ++
      existential(filter_names(names, options, False{}), C.join(" ", name, names_text(names))) ++ "\n\n"

# --then selects returned names. The other non-input names remain witnesses
# inside the graph, so uniqueness is required only of the selected tuple.
def returned_names(options: List<&2, Option>, +names: List<&2, String>) -> List<&2, String>:
  match options:
    case Nil{}: Nil{}
    case Con{Option{key, +value}, rest}:
      keep_name({String.eq(key, "--then") && List.contains(~String, ~String.eq, names, value) : Bool},
        value, returned_names(rest, names))

def internal_names(names: List<&2, String>, +options: List<&2, Option>) -> List<&2, String>:
  match names:
    case Nil{}: Nil{}
    case Con{+name, rest}:
      keep_name(Bool.not({matches("--input", name, options) || matches("--then", name, options) : Bool}),
        name, internal_names(rest, options))

def result_type(results: List<&2, String>) -> String:
  match results:
    case Nil{}: ""
    case Con{_, rest}: C.join(" × ", "ℝ", result_type(rest))

def without_inputs(names: List<&2, String>, +varying: List<&2, String>) -> List<&2, String>:
  match names:
    case Nil{}: Nil{}
    case Con{+name, rest}:
      keep_name(Bool.not(List.contains(~String, ~String.eq, varying, name)), name, without_inputs(rest, varying))

def without_input(names: List<&2, String>, varying: String) -> List<&2, String>:
  without_inputs(names, [varying])

def substitute_input(inputs: List<&2, String>, +varying: String, +replacement: String) -> String:
  match inputs:
    case Nil{}: ""
    case Con{+name, rest}:
      C.join(" ", Bool.pick(String, String.eq(name, varying), replacement, ident(name)),
        substitute_input(rest, varying, replacement))

def contains_inputs(+names: List<&2, String>, required: String, +optional: String) -> Bool:
  {List.contains(~String, ~String.eq, names, required) &&
    (String.is_empty(optional) || List.contains(~String, ~String.eq, names, optional)) : Bool}

def substitute_input(inputs: List<&2, String>, +varying: String, +replacement: String) -> String:
  match inputs:
    case Nil{}: ""
    case Con{+name, rest}:
      C.join(" ", Bool.pick(String, String.eq(name, varying), replacement, ident(name)),
        substitute_input(rest, varying, replacement))

# The family agrees with the uniquely determined result throughout the
# approach. The graph may be undefined at the boundary or elsewhere.
def limit_text(enabled: Bool, +name: String, +inputs: List<&2, String>, +type_text: String, +varying: String) -> String:
  match enabled:
    case False{}: ""
    case True{}:
      +fixed = without_input(inputs, varying)
      +limit = C.join(" ", name ++ ".Limit", names_text(fixed))
      +approach : String = "𝓝[>] (0 : ℝ)"
      "open Filter Topology in\n" ++
      "def " ++ name ++ ".Limit" ++ binders(fixed, False{}) ++ " (target : " ++ type_text ++ ") : Prop :=\n" ++
      "  ∃ family : ℝ → " ++ type_text ++ ",\n" ++
      "    (∀ᶠ " ++ ident(varying) ++ " in " ++ approach ++ ",\n" ++
      "      " ++ C.join(" ", name ++ ".Determines", names_text(inputs)) ++ " ∧\n" ++
      "      " ++ C.join(" ", name ++ ".Graph", names_text(inputs)) ++ " (family " ++ ident(varying) ++ ")) ∧\n" ++
      "    Tendsto family (" ++ approach ++ ") (𝓝 target)\n\n" ++
      "open Filter Topology in\n" ++
      "theorem " ++ name ++ ".limit_unique" ++ binders(fixed, False{}) ++
        " {leftLimit rightLimit : " ++ type_text ++ "}\n" ++
      "    (leftProof : " ++ limit ++ " leftLimit) (rightProof : " ++ limit ++ " rightLimit) :\n" ++
      "    leftLimit = rightLimit := by\n" ++
      "  obtain ⟨firstFamily, firstGraph, firstLimit⟩ := leftProof\n" ++
      "  obtain ⟨secondFamily, secondGraph, secondLimit⟩ := rightProof\n" ++
      "  have same : firstFamily =ᶠ[" ++ approach ++ "] secondFamily := by\n" ++
      "    filter_upwards [firstGraph, secondGraph] with " ++ ident(varying) ++ " firstFacts secondFacts\n" ++
      "    exact firstFacts.1.unique firstFacts.2 secondFacts.2\n" ++
      "  exact tendsto_nhds_unique_of_eventuallyEq firstLimit secondLimit same\n\n"

# Derivatives use a full neighborhood, including the point of evaluation.
def derivative_text(enabled: Bool, +name: String, +inputs: List<&2, String>, +type_text: String, +varying: String) -> String:
  match enabled:
    case False{}: ""
    case True{}:
      +point = ident(varying)
      +arguments = substitute_input(inputs, varying, "nearby")
      +derivative = C.join(" ", name ++ ".HasDerivative", names_text(inputs))
      "open Filter Topology in\n" ++
      "def " ++ name ++ ".HasDerivative" ++ binders(inputs, False{}) ++ " (slope : " ++ type_text ++ ") : Prop :=\n" ++
      "  ∃ family : ℝ → " ++ type_text ++ ",\n" ++
      "    (∀ᶠ nearby in 𝓝 " ++ point ++ ",\n" ++
      "      " ++ C.join(" ", name ++ ".Determines", arguments) ++ " ∧\n" ++
      "      " ++ C.join(" ", name ++ ".Graph", arguments) ++ " (family nearby)) ∧\n" ++
      "    HasDerivAt family slope " ++ point ++ "\n\n" ++
      "open Filter Topology in\n" ++
      "theorem " ++ name ++ ".derivative_unique" ++ binders(inputs, False{}) ++
        " {firstSlope secondSlope : " ++ type_text ++ "}\n" ++
      "    (firstProof : " ++ derivative ++ " firstSlope) (secondProof : " ++ derivative ++ " secondSlope) :\n" ++
      "    firstSlope = secondSlope := by\n" ++
      "  obtain ⟨firstFamily, firstGraph, firstDerivative⟩ := firstProof\n" ++
      "  obtain ⟨secondFamily, secondGraph, secondDerivative⟩ := secondProof\n" ++
      "  have same : firstFamily =ᶠ[𝓝 " ++ point ++ "] secondFamily := by\n" ++
      "    filter_upwards [firstGraph, secondGraph] with nearby firstFacts secondFacts\n" ++
      "    exact firstFacts.1.unique firstFacts.2 secondFacts.2\n" ++
      "  exact firstDerivative.unique (secondDerivative.congr_of_eventuallyEq same)\n\n"

# Agree almost everywhere on the integration interval and require actual integrability.
def integral_text(enabled: Bool, +name: String, +inputs: List<&2, String>, +type_text: String, +varying: String) -> String:
  match enabled:
    case False{}: ""
    case True{}:
      +fixed = without_input(inputs, varying)
      +arguments = substitute_input(inputs, varying, "point")
      +integral = C.join(" ", name ++ ".Integral", names_text(fixed))
      +measure : String = "volume.restrict (Set.uIoc start finish)"
      "open MeasureTheory in\n" ++
      "def " ++ name ++ ".Integral" ++ binders(fixed, False{}) ++
        " (start finish : ℝ) (total : " ++ type_text ++ ") : Prop :=\n" ++
      "  ∃ family : ℝ → " ++ type_text ++ ",\n" ++
      "    (∀ᵐ point ∂" ++ measure ++ ",\n" ++
      "      " ++ C.join(" ", name ++ ".Determines", arguments) ++ " ∧\n" ++
      "      " ++ C.join(" ", name ++ ".Graph", arguments) ++ " (family point)) ∧\n" ++
      "    IntervalIntegrable family volume start finish ∧\n" ++
      "    (∫ point in start..finish, family point) = total\n\n" ++
      "open MeasureTheory in\n" ++
      "theorem " ++ name ++ ".integral_unique" ++ binders(fixed, False{}) ++
        " (start finish : ℝ) {firstTotal secondTotal : " ++ type_text ++ "}\n" ++
      "    (firstProof : " ++ integral ++ " start finish firstTotal)\n" ++
      "    (secondProof : " ++ integral ++ " start finish secondTotal) : firstTotal = secondTotal := by\n" ++
      "  obtain ⟨firstFamily, firstGraph, _, rfl⟩ := firstProof\n" ++
      "  obtain ⟨secondFamily, secondGraph, _, rfl⟩ := secondProof\n" ++
      "  apply intervalIntegral.integral_congr_ae_restrict\n" ++
      "  filter_upwards [firstGraph, secondGraph] with point firstFacts secondFacts\n" ++
      "  exact firstFacts.1.unique firstFacts.2 secondFacts.2\n\n"

def ode_arguments(inputs: List<&2, String>, +state: String, +time: String) -> String:
  match inputs:
    case Nil{}: ""
    case Con{+name, rest}:
      +argument = Bool.pick(String, String.eq(name, state), "(trajectory point)",
        Bool.pick(String, String.eq(name, time), "point", ident(name)))
      C.join(" ", argument, ode_arguments(rest, state, time))

def ode_text(enabled: Bool, +name: String, +inputs: List<&2, String>, +state: String, +time: String) -> String:
  match enabled:
    case False{}: ""
    case True{}:
      +fixed = without_input(without_input(inputs, state), time)
      +arguments = ode_arguments(inputs, state, time)
      "def " ++ name ++ ".SolvesODE" ++ binders(fixed, False{}) ++
        " (times : Set ℝ) (trajectory : ℝ → ℝ) : Prop :=\n" ++
      "  ∀ point ∈ times, ∃ slope : ℝ,\n" ++
      "    " ++ C.join(" ", name ++ ".Determines", arguments) ++ " ∧\n" ++
      "    " ++ C.join(" ", name ++ ".Graph", arguments) ++ " slope ∧\n" ++
      "    HasDerivAt trajectory slope point\n\n" ++
      "def " ++ name ++ ".SolvesIVP" ++ binders(fixed, False{}) ++
        " (times : Set ℝ) (initialTime initialState : ℝ) (trajectory : ℝ → ℝ) : Prop :=\n" ++
      "  initialTime ∈ times ∧ trajectory initialTime = initialState ∧\n" ++
      "  " ++ C.join(" ", name ++ ".SolvesODE", names_text(fixed)) ++ " times trajectory\n\n"

def tuple_names(results: List<&2, String>) -> String:
  match results:
    case Nil{}: ""
    case Con{name, rest}: C.join(", ", ident(name), tuple_names(rest))

def singleton_name(names: List<&2, String>) -> String:
  match names:
    case Con{name, Nil{}}: name
    case _: ""

def unpack_tuple(names: List<&2, String>, value: String, indent: String) -> String:
  match names:
    case Con{_, Con{_, _}}: indent ++ "let (" ++ tuple_names(names) ++ ") := " ++ value ++ "\n"
    case _: ""

def assignment_predicate(+name: String, +names: List<&2, String>) -> String:
  match names:
    case Nil{}: "  " ++ name ++ "\n\n"
    case Con{_, Nil{}}: "  " ++ name ++ " assignment\n\n"
    case _:
      "  let (" ++ tuple_names(names) ++ ") := assignment\n" ++
      "  " ++ name ++ " " ++ names_text(names) ++ "\n\n"

def relation_text(empty: Bool, +name: String, +names: List<&2, String>) -> String:
  match empty:
    case True{}: ""
    case False{}:
      +no_names = List.is_empty(&2, String, names)
      Bool.pick(String, no_names, "", "/-- Coordinate order is " ++ tuple_names(names) ++ ". -/\n") ++
      "abbrev " ++ name ++ ".Assignment := " ++ Bool.pick(String, no_names, "Unit", result_type(names)) ++ "\n\n" ++
      "def " ++ name ++ ".Holds (assignment : " ++ name ++ ".Assignment) : Prop :=\n" ++
      assignment_predicate(name, names) ++
      "def " ++ name ++ ".view {Input Output Witness : Type*}\n" ++
      "    (assemble : Input → Output → Witness → " ++ name ++ ".Assignment) : Input → Output → Prop :=\n" ++
      "  fun given result => ∃ witness, " ++ name ++ ".Holds (assemble given result witness)\n\n"

def second_derivative_text(+name: String, +point_binder: String, +domain: String, +linear: String,
                           +fixed_arguments: String) -> String:
  +curvature : String = "(" ++ domain ++ ") →L[ℝ] (" ++ linear ++ ")"
  +first = C.join(" ", name ++ ".HasDerivative", fixed_arguments)
  +second = C.join(" ", name ++ ".HasSecondDerivative", fixed_arguments)
  +first_unique = C.join(" ", name ++ ".derivative_unique", fixed_arguments)
  "open Filter Topology in\n" ++
  "def " ++ name ++ ".HasSecondDerivative" ++ point_binder ++ " (curvature : " ++ curvature ++ ") : Prop :=\n" ++
  "  ∃ jacobian : (" ++ domain ++ ") → (" ++ linear ++ "),\n" ++
  "    (∀ᶠ nearby in 𝓝 point, " ++ first ++ " nearby (jacobian nearby)) ∧\n" ++
  "    HasFDerivAt jacobian curvature point\n\n" ++
  "open Filter Topology in\n" ++
  "theorem " ++ name ++ ".second_derivative_unique" ++ point_binder ++
    " {firstMap secondMap : " ++ curvature ++ "}\n" ++
  "    (firstProof : " ++ second ++ " point firstMap) (secondProof : " ++ second ++ " point secondMap) :\n" ++
  "    firstMap = secondMap := by\n" ++
  "  obtain ⟨firstFamily, firstAgreement, firstDerivative⟩ := firstProof\n" ++
  "  obtain ⟨secondFamily, secondAgreement, secondDerivative⟩ := secondProof\n" ++
  "  have same : firstFamily =ᶠ[𝓝 point] secondFamily := by\n" ++
  "    filter_upwards [firstAgreement, secondAgreement] with nearby firstFacts secondFacts\n" ++
  "    exact " ++ first_unique ++ " nearby firstFacts secondFacts\n" ++
  "  exact firstDerivative.unique (secondDerivative.congr_of_eventuallyEq same)\n\n"

def joint_derivative_text(enabled: Bool, +name: String, +inputs: List<&2, String>,
                          +type_text: String, +coordinates: List<&2, String>) -> String:
  match enabled:
    case False{}: ""
    case True{}:
      +fixed = without_inputs(inputs, coordinates)
      +domain = result_type(coordinates)
      +linear : String = "(" ++ domain ++ ") →L[ℝ] (" ++ type_text ++ ")"
      +arguments = names_text(inputs)
      +fixed_arguments = names_text(fixed)
      +derivative = C.join(" ", name ++ ".HasDerivative", fixed_arguments)
      +point_binder : String = binders(fixed, False{}) ++ " (point : " ++ domain ++ ")"
      "open Filter Topology in\n" ++
      "def " ++ name ++ ".HasDerivative" ++ point_binder ++ " (slope : " ++ linear ++ ") : Prop :=\n" ++
      "  ∃ family : (" ++ domain ++ ") → " ++ type_text ++ ",\n" ++
      "    (∀ᶠ nearby in 𝓝 point,\n" ++
      unpack_tuple(coordinates, "nearby", "      ") ++
      "      " ++ C.join(" ", name ++ ".Determines", arguments) ++ " ∧\n" ++
      "      " ++ C.join(" ", name ++ ".Graph", arguments) ++ " (family nearby)) ∧\n" ++
      "    HasFDerivAt family slope point\n\n" ++
      "open Filter Topology in\n" ++
      "theorem " ++ name ++ ".derivative_unique" ++ point_binder ++
        " {firstSlope secondSlope : " ++ linear ++ "}\n" ++
      "    (firstProof : " ++ derivative ++ " point firstSlope) (secondProof : " ++ derivative ++ " point secondSlope) :\n" ++
      "    firstSlope = secondSlope := by\n" ++
      "  obtain ⟨firstFamily, firstGraph, firstDerivative⟩ := firstProof\n" ++
      "  obtain ⟨secondFamily, secondGraph, secondDerivative⟩ := secondProof\n" ++
      "  have same : firstFamily =ᶠ[𝓝 point] secondFamily := by\n" ++
      "    filter_upwards [firstGraph, secondGraph] with nearby firstFacts secondFacts\n" ++
      "    rcases nearby with ⟨" ++ tuple_names(coordinates) ++ "⟩\n" ++
      "    exact firstFacts.1.unique firstFacts.2 secondFacts.2\n" ++
      "  exact firstDerivative.unique (secondDerivative.congr_of_eventuallyEq same)\n\n" ++
      second_derivative_text(name, point_binder, domain, linear, fixed_arguments)

def ode_arguments(inputs: List<&2, String>, +state: String, +slope: String, +time: String) -> String:
  match inputs:
    case Nil{}: ""
    case Con{+name, rest}:
      +argument = Bool.pick(String, String.eq(name, state), "(trajectory point)",
        Bool.pick(String, String.eq(name, slope), "slope",
          Bool.pick(String, String.eq(name, time), "point", ident(name))))
      C.join(" ", argument, ode_arguments(rest, state, slope, time))

def ode_fixed_inputs(inputs: List<&2, String>, +states: List<&2, String>, +slopes: List<&2, String>, +time: String) -> List<&2, String>:
  match inputs:
    case Nil{}: Nil{}
    case Con{+name, rest}:
      keep_name(Bool.not({String.eq(name, time) || List.contains(~String, ~String.eq, states, name) ||
        List.contains(~String, ~String.eq, slopes, name) : Bool}),
        name, ode_fixed_inputs(rest, states, slopes, time))

def ode_constraint(explicit: Bool, +name: String, +arguments: String) -> String:
  match explicit:
    case True{}:
      "    " ++ C.join(" ", name ++ ".Determines", arguments) ++ " ∧\n" ++
      "    " ++ C.join(" ", name ++ ".Graph", arguments) ++ " slope ∧\n"
    case False{}: "    " ++ C.join(" ", name ++ ".Consistent", arguments) ++ " ∧\n"

def ode_text(enabled: Bool, +name: String, +inputs: List<&2, String>, ode: Ode) -> String:
  match enabled ode:
    case False{} _: ""
    case True{} Ode{+states, +slopes, _, +time}:
      +explicit = List.is_empty(&2, String, slopes)
      +type_text = Bool.pick(String, explicit, result_type(states), result_type(slopes))
      +fixed = ode_fixed_inputs(inputs, states, slopes, time)
      +arguments = ode_arguments(inputs, singleton_name(states), singleton_name(slopes), time)
      "def " ++ name ++ ".SolvesODE" ++ binders(fixed, False{}) ++
        " (times : Set ℝ) (trajectory : ℝ → " ++ type_text ++ ") : Prop :=\n" ++
      "  ∀ point ∈ times, ∃ slope : " ++ type_text ++ ",\n" ++
      unpack_tuple(states, "trajectory point", "    ") ++
      unpack_tuple(slopes, "slope", "    ") ++
      ode_constraint(explicit, name, arguments) ++
      "    HasDerivAt trajectory slope point\n\n" ++
      "def " ++ name ++ ".SolvesIVP" ++ binders(fixed, False{}) ++
        " (times : Set ℝ) (initialTime : ℝ) (initialState : " ++ type_text ++
        ") (trajectory : ℝ → " ++ type_text ++ ") : Prop :=\n" ++
      "  initialTime ∈ times ∧ trajectory initialTime = initialState ∧\n" ++
      "  " ++ C.join(" ", name ++ ".SolvesODE", names_text(fixed)) ++ " times trajectory\n\n"

def ode_active(states: List<&2, String>, slopes: List<&2, String>) -> Bool:
  Bool.not({List.is_empty(&2, String, states) && List.is_empty(&2, String, slopes) : Bool})

def contains_all(+names: List<&2, String>, required: List<&2, String>) -> Bool:
  match required:
    case Nil{}: True{}
    case Con{name, rest}:
      {List.contains(~String, ~String.eq, names, name) && contains_all(names, rest) : Bool}

def derivatives_text(name: String, +inputs: List<&2, String>, type_text: String,
                     +coordinates: List<&2, String>) -> String:
  match coordinates:
    case Nil{}: ""
    case Con{+coordinate, Nil{}}:
      derivative_text(List.contains(~String, ~String.eq, inputs, coordinate), name, inputs, type_text, coordinate)
    case _:
      joint_derivative_text(contains_all(inputs, coordinates), name, inputs, type_text, coordinates)

def ode_scope_matches(+names: List<&2, String>, statements: List<&2, C.Statement>, ode: Ode) -> Bool:
  match ode:
    case Ode{+states, +slopes, results, +time}:
      {ode_active(states, slopes) && contains_all(names, states) && contains_all(names, slopes) &&
        contains_all(names, results) &&
        (String.is_empty(time) || List.contains(~String, ~String.eq, names, time)) &&
        Bool.not(List.is_empty(&2, C.Statement, comparisons(statements))) : Bool}

def unpack_result(results: List<&2, String>) -> String:
  match results:
    case Nil{}: ""
    case Con{name, Nil{}}: "  let " ++ ident(name) ++ " := result\n"
    case _: "  let (" ++ tuple_names(results) ++ ") := result\n"

def proof_output(+name: String, +inputs: List<&2, String>, +type_text: String) -> String:
  +graph = C.join(" ", name ++ ".Graph", names_text(inputs))
  +determines = C.join(" ", name ++ ".Determines", names_text(inputs))
  +output = C.join(" ", name ++ ".output", names_text(inputs))
  "def " ++ name ++ ".output" ++ binders(inputs, False{}) ++
    " (proof : " ++ determines ++ ") : " ++ type_text ++ " :=\n" ++
    "  Classical.choose proof.exists\n\n" ++
  "theorem " ++ name ++ ".output_spec" ++ binders(inputs, False{}) ++
    " (proof : " ++ determines ++ ") :\n  " ++ graph ++ " (" ++ output ++ " proof) :=\n" ++
    "  Classical.choose_spec proof.exists\n\n"

def function_text(+name: String, +names: List<&2, String>, +options: List<&2, Option>,
                  +results: List<&2, String>) -> String:
  match results:
    case Nil{}: ""
    case _:
      +inputs = filter_names(names, options, True{})
      +type_text = result_type(results)
      +varying = setting("--shrink", options, "")
      +integrated = setting("--integrate", options, "")
      +state = setting("--ode-state", options, "")
      +time = setting("--ode-time", options, "")
      "def " ++ name ++ ".Graph" ++ binders(inputs, False{}) ++
      " (result : " ++ type_text ++ ") : Prop :=\n" ++ unpack_result(results) ++
      "  " ++ String.trim(existential(internal_names(names, options),
        C.join(" ", name, names_text(names)))) ++ "\n\n" ++
      "def " ++ name ++ ".Determines" ++ binders(inputs, False{}) ++ " : Prop :=\n" ++
      "  ∃! result : " ++ type_text ++ ", " ++ C.join(" ", name ++ ".Graph", names_text(inputs)) ++
        " result\n\n" ++ proof_output(name, inputs, type_text) ++
      limit_text(List.contains(~String, ~String.eq, inputs, varying), name, inputs, type_text, varying) ++
      derivatives_text(name, inputs, type_text, option_names("--differentiate", options)) ++
      integral_text(List.contains(~String, ~String.eq, inputs, integrated), name, inputs, type_text, integrated)

# Proof mode treats the earlier comparisons as hypotheses and the final one
# as a goal. Bend can select a rewrite before emitting the checked certificate.
def proof_assumptions(lines: List<&2, String>) -> String:
  match lines:
    case Nil{}: ""
    case Con{line, rest}:
      +body = String.trim(line)
      Bool.pick(String, String.is_empty(body), "", "\n    (" ++ body ++ ")") ++ proof_assumptions(rest)

def proof_normalize(reading: Reading, bases: List<&2, String>) -> String:
  match reading:
    case RealReading{}:
      "  try simp only [" ++ base_lemmas(bases, "") ++ "← Real.exp_add, Real.exp_eq_exp, one_mul, mul_one] at *\n"
    case _: ""

def replay_search(steps: List<&2, Search.Step>) -> String:
  match steps:
    case Nil{}: ""
    case Con{Search.Step{number, +reverse, left, right}, rest}:
      +line = "line" ++ Nat.show(number)
      "    -- N selected " ++ line ++ " (" ++ Bool.pick(String, reverse, "reverse", "forward") ++ ")\n" ++
      "    -- Intermediate N goal: " ++ source_line(left, right) ++ "\n" ++
      "    rewrite [" ++ Bool.pick(String, reverse, "← ", "") ++ line ++ "]\n" ++
      replay_search(rest)

def proof_steps(plan: Search.Plan) -> String:
  match plan:
    case Search.Solved{steps}: "  all_goals\n" ++ replay_search(steps) ++ "    ring\n\n"
    case Search.Unresolved{}:
      "  all_goals try subst_vars\n" ++
      "  all_goals first | assumption | rfl | (ring; done) | (grobner; done) | nlinarith\n\n"

def declaration_name(name: String, line: Nat) -> String:
  name ++ ".proves_line" ++ Nat.show(line)

def theorem_declaration(name: String, names: List<&2, String>, assumptions: String,
                        proposition: String, body: String) -> String:
  "set_option linter.unreachableTactic false in\n" ++
  "set_option linter.unusedTactic false in\n" ++
  "theorem " ++ name ++ binders(names, True{}) ++
  proof_assumptions(String.split(assumptions, '\n')) ++ " :\n    " ++
  proposition ++ " := by\n" ++ body

def proof_declaration(name: String, names: List<&2, String>, +reading: Reading,
                      assumptions: String, goal: C.Statement, body: String) -> String:
  match goal:
    case C.Statement{line, left, right}:
      theorem_declaration(declaration_name(name, line), names, assumptions,
        value(reading, left) ++ " = " ++ value(reading, right), body)

def substituted_args(names: List<&2, String>, +bindings: List<&2, Lemmas.Binding>) -> String:
  match names:
    case Nil{}: ""
    case Con{formal, rest}:
      " (" ++ scalar(Lemmas.lookup(bindings, formal), "(1 : ℝ)") ++ ")" ++ substituted_args(rest, bindings)

def oriented(reverse: Bool, term: String) -> String:
  match reverse:
    case True{}: "(Eq.symm " ++ term ++ ")"
    case False{}: term

def oriented_comparison(reverse: Bool, term: String) -> String:
  match reverse:
    case True{}: "(" ++ term ++ ").symm"
    case False{}: term

def evidence_args(evidence: List<&2, Lemmas.Use>) -> String:
  match evidence:
    case Nil{}: ""
    case Con{Lemmas.Use{line, reverse}, rest}:
      " " ++ oriented(reverse, "line" ++ Nat.show(line)) ++ evidence_args(rest)

def printable_filename(source: String) -> String:
  match source:
    case SNil{}: ""
    case SCon{Chr{+cp}, rest}:
      Char.show(Chr{Bool.pick(U32, between(cp, 32, 126), cp, 95)}) ++ printable_filename(rest)

def positive_scalar(expr: Amounts.Expr) -> String:
  match expr:
    case Amounts.Symbol{"τ"}: "(show (0 : ℝ) < 1 from one_pos)"
    case Amounts.Symbol{"ε"}: "(Real.exp_pos 1)"
    case Amounts.Symbol{name}: "pos_" ++ tag(name)
    case _: "(show (0 : ℝ) < " ++ scalar_expr(expr, "(1 : ℝ)") ++ " from by positivity)"

def positive_evidence(actual: String) -> String:
  positive_scalar(Amounts.value(actual))

def positive_argument(formal: String, bindings: List<&2, Lemmas.Binding>) -> String:
  positive_evidence(Lemmas.lookup(bindings, formal))

def substituted_domains(names: List<&2, String>, +bindings: List<&2, Lemmas.Binding>) -> String:
  match names:
    case Nil{}: ""
    case Con{formal, rest}: " " ++ positive_argument(formal, bindings) ++ substituted_domains(rest, bindings)

def import_power_rules(args: List<&2, Lemmas.Argument>, +bindings: List<&2, Lemmas.Binding>) -> String:
  match args:
    case Nil{}: ""
    case Con{Lemmas.Positive{formal}, rest}:
      ", Real.rpow_add " ++ positive_argument(formal, bindings) ++ import_power_rules(rest, bindings)
    case Con{_, rest}: import_power_rules(rest, bindings)

def order_normalization() -> String:
  "not_lt, not_le, ← le_iff_lt_or_eq, ← le_iff_lt_or_eq', ← le_iff_eq_or_lt, ← le_iff_eq_or_lt', ← ne_iff_lt_or_gt"

def import_normalization(args: List<&2, Lemmas.Argument>, bindings: List<&2, Lemmas.Binding>,
                         products: Bool) -> String:
  "[" ++ order_normalization() ++ ", sub_eq_add_neg, neg_add, neg_neg, add_assoc, mul_assoc, add_neg_cancel, neg_add_cancel, add_neg_cancel_left, neg_add_cancel_left, add_zero, zero_add, pow_zero, pow_one, div_eq_mul_inv, one_mul, mul_one, Real.exp_add" ++
    Bool.pick(String, products, ", inv_neg, add_mul, mul_add, neg_mul, mul_neg, inv_one, mul_zero, zero_mul, add_comm, add_left_comm", "") ++
    import_power_rules(args, bindings) ++ "]"

def external_arguments(args: List<&2, Lemmas.Argument>, +evidence: List<&2, Lemmas.Use>,
                       +bindings: List<&2, Lemmas.Binding>, +normalization: String, head: String) -> String:
  match args evidence:
    case Nil{} _: head
    case Con{Lemmas.RealType{}, rest} _: external_arguments(rest, evidence, bindings, normalization, head ++ " ℝ")
    case Con{Lemmas.Instance{}, rest} _: external_arguments(rest, evidence, bindings, normalization, head ++ " (inferInstance)")
    case Con{Lemmas.Variable{formal}, rest} _:
      external_arguments(rest, evidence, bindings, normalization, head ++ " (" ++ scalar(Lemmas.lookup(bindings, formal), "(1 : ℝ)") ++ ")")
    case Con{Lemmas.Positive{formal}, rest} _:
      external_arguments(rest, evidence, bindings, normalization, head ++ " " ++ positive_argument(formal, bindings))
    case Con{Lemmas.Project{selector}, rest} _:
      external_arguments(rest, evidence, bindings, normalization, "(" ++ head ++ ")." ++ selector)
    case Con{Lemmas.Premise{}, rest} Con{Lemmas.Use{line, reverse}, tail}:
      external_arguments(rest, tail, bindings, normalization, head ++ " (by simpa only " ++ normalization ++
        " using " ++ oriented_comparison(reverse, "line" ++ Nat.show(line)) ++ ")")
    case Con{Lemmas.Premise{}, _} Nil{}: head ++ " invalid_import_premise"

def quoted_name(parts: List<&2, String>) -> String:
  match parts:
    case Nil{}: ""
    case Con{part, rest}: C.join(".", "«" ++ part ++ "»", quoted_name(rest))

def mathlib_tactic(+indent: String, +theorem_name: String, +args: List<&2, Lemmas.Argument>, reverse: Bool,
                   +bindings: List<&2, Lemmas.Binding>, evidence: List<&2, Lemmas.Use>, +products: Bool) -> String:
  +actuals = Bool.pick(List<&2, Lemmas.Binding>, Lemmas.conjunct_projection(args), Lemmas.complete_component(args, bindings), bindings)
  +normalization = import_normalization(args, actuals, products)
  +head = "@_root_." ++ quoted_name(String.split(theorem_name, '.'))
  +application = oriented_comparison(reverse, "(" ++ external_arguments(args, evidence, actuals, normalization, head) ++ ")")
  +simplify = "simpa only " ++ normalization ++ " using " ++ application
  indent ++ "-- N applied Lean theorem " ++ theorem_name ++ "\n" ++ indent ++
    Bool.pick(String, products, "first\n" ++ indent ++ "| exact " ++ application ++ "\n" ++
      indent ++ "| (convert " ++ application ++ " using 1 <;> (ring; done))\n" ++ indent ++ "| " ++ simplify, simplify) ++ "\n\n"

def ordinary_comparison(relation: Lemmas.Relation, a: String, b: String) -> String:
  match relation:
    case Lemmas.Equal{}: a ++ " = " ++ b
    case Lemmas.Strict{}: a ++ " < " ++ b
    case Lemmas.Weak{}: a ++ " ≤ " ++ b
    case Lemmas.Apart{}: a ++ " ≠ " ++ b
    case Lemmas.NotStrict{}: "¬ (" ++ a ++ " < " ++ b ++ ")"
    case Lemmas.NotWeak{}: "¬ (" ++ a ++ " ≤ " ++ b ++ ")"

def comparison_value(comparison: Lemmas.Comparison, +reading: Reading) -> String:
  match comparison:
    case Lemmas.Comparison{relation, C.Statement{_, left, right}}:
      ordinary_comparison(relation, value(reading, left), value(reading, right))
    case Lemmas.Either{_, p, q}: "(" ++ comparison_value(p, reading) ++ " ∨ " ++ comparison_value(q, reading) ++ ")"

def chain_steps(steps: List<&2, Backchain.Step>, +reading: Reading, +indent: String) -> String:
  match steps:
    case Nil{}: ""
    case Con{Backchain.Step{line, Backchain.Rule{+goal, name, args, reverse, bindings, premises}, evidence}, rest}:
      indent ++ "have line" ++ Nat.show(line) ++ " : " ++ comparison_value(goal, reading) ++ " := by\n" ++
        mathlib_tactic(indent ++ "  ", name, args, reverse, bindings, evidence,
          Lemmas.sequent_product(Lemmas.Sequent{premises, goal})) ++ chain_steps(rest, reading, indent)

def chain_tactics(proof: Backchain.Proof, reading: Reading, +indent: String) -> String:
  match proof:
    case Backchain.Proof{steps, Lemmas.Use{line, reverse}}:
      chain_steps(steps, reading, indent) ++ indent ++
        "simpa only [" ++ order_normalization() ++ ", div_eq_mul_inv, one_mul, mul_one] using " ++
        oriented_comparison(reverse, "line" ++ Nat.show(line)) ++ "\n\n"

def render_application(application: Lemmas.Application, +name: String, +names: List<&2, String>,
                       +reading: Reading, assumptions: String, goal: C.Statement) -> String:
  match application:
    case Lemmas.Application{Lemmas.NativeProof{source, +facts, C.Statement{+line, left, right}, steps}, reverse, +bindings, evidence}:
      +provider = name ++ ".Imported"
      +target = {C.Statement{line, left, right} : C.Statement}
      +formals = sort_names(collect(Con{target, facts}, False{}, Nil{}))
      proof_declaration(provider, formals, reading,
        default_positivity(formals, Nil{}) ++ fields(facts, reading), target,
        proof_normalize(reading, Nil{}) ++ proof_steps(Search.Solved{steps})) ++
      proof_declaration(name, names, reading, assumptions, goal,
        "  -- N applied " ++ printable_filename(source) ++ "\n  exact " ++
        oriented(reverse, "(@" ++ declaration_name(provider, line) ++
          substituted_args(formals, bindings) ++ substituted_domains(formals, bindings) ++ evidence_args(evidence) ++ ")") ++ "\n\n")
    case Lemmas.Application{Lemmas.LeanApplication{theorem_name, args}, reverse, bindings, evidence}:
      proof_declaration(name, names, reading, assumptions, goal,
        mathlib_tactic("  ", theorem_name, args, reverse, bindings, evidence, False{}))

def found_chain(found: Maybe<&2, Backchain.Proof>, +name: String, +names: List<&2, String>,
                bases: List<&2, String>, +reading: Reading, +assumptions: String, goal: C.Statement) -> String:
  match found:
    case Some{proof}: proof_declaration(name, names, reading, assumptions, goal, chain_tactics(proof, reading, "  "))
    case None{}: proof_declaration(name, names, reading, assumptions, goal,
      proof_normalize(reading, bases) ++ proof_steps(Search.Unresolved{}))

def render_native_plan(plan: Search.Plan, +name: String, +names: List<&2, String>,
                       bases: List<&2, String>, +reading: Reading, assumptions: String,
                       premises: List<&2, Lemmas.Comparison>, +goal: C.Statement, library: List<&2, Lemmas.Candidate>) -> String:
  match plan:
    case Search.Solved{steps}:
      proof_declaration(name, names, reading, assumptions, goal,
        proof_normalize(reading, bases) ++ proof_steps(Search.Solved{steps}))
    case Search.Unresolved{}:
      found_chain(Backchain.prove(library, Lemmas.Comparison{Lemmas.Equal{}, goal}, premises, String.eq(reading_name(reading), "amount")),
        name, names, bases, reading, assumptions, goal)

def render_local_search(aliases: String, +name: String, +names: List<&2, String>,
                        bases: List<&2, String>, +reading: Reading, assumptions: String,
                        +premises: List<&2, Lemmas.Comparison>, +goal: C.Statement,
                        library: List<&2, Lemmas.Candidate>) -> String:
  match aliases goal:
    case SNil{} C.Statement{line, +left, +right}:
      render_native_plan(Search.plan(Lemmas.equalities(premises), left, right), name, names,
        bases, reading, assumptions, premises, C.Statement{line, left, right}, library)
    case _ _:
      proof_declaration(name, names, reading, assumptions, goal, proof_normalize(reading, bases) ++ aliases)

def render_search(application: Maybe<&2, Lemmas.Application>, +name: String, names: List<&2, String>,
                  bases: List<&2, String>, +reading: Reading, assumptions: String,
                  sequent: Lemmas.Sequent, library: List<&2, Lemmas.Candidate>) -> String:
  match application sequent:
    case Some{matched} Lemmas.Sequent{_, Lemmas.Comparison{Lemmas.Equal{}, goal}}:
      render_application(matched, name, names, reading, assumptions, goal)
    case None{} Lemmas.Sequent{+premises, Lemmas.Comparison{Lemmas.Equal{}, +goal}}:
      render_local_search(Aliases.plan(is_real(reading), name, Lemmas.equalities(premises), goal),
        name, names, bases, reading, assumptions, premises, goal, library)
    case _ _: ""

def needs_lemma(goal: C.Statement) -> Bool:
  match goal:
    case C.Statement{_, +left, +right}:
      {Bool.not(Search.epsilon_terms(left) && Search.epsilon_terms(right) &&
        List.is_empty(&2, C.Term, Search.residual(left, right))) : Bool}

def choose_proof(application: Maybe<&2, Lemmas.Sequent>, name: String, names: List<&2, String>,
                 bases: List<&2, String>, +reading: Reading, metadata: String,
                +library: List<&2, Lemmas.Candidate>) -> String:
  match application:
    case None{}: ""
    case Some{Lemmas.Sequent{+premises, Lemmas.Comparison{Lemmas.Equal{}, +goal}}}:
      +comparison = {Lemmas.Comparison{Lemmas.Equal{}, goal} : Lemmas.Comparison}
      render_search(Lemmas.find(Bool.pick(List<&2, Lemmas.Candidate>, needs_lemma(goal), library, Nil{}),
        None{}, comparison, premises, String.eq(reading_name(reading), "amount")),
        name, names, bases, reading, metadata ++ fields(Lemmas.statements(premises), reading), Lemmas.Sequent{premises, comparison}, library)
    case _: ""

def proof_text(enabled: Bool, statements: List<&2, C.Statement>, name: String,
               +reading: Reading, +options: List<&2, Option>, library: List<&2, Lemmas.Candidate>) -> String:
  match enabled:
    case False{}: ""
    case True{}:
      +lines = comparisons(statements)
      +names = sort_names(collect(lines, False{}, Nil{}))
      +bases = sort_names(collect(lines, True{}, Nil{}))
      choose_proof(Lemmas.collect(lines), name, names, bases, reading,
        default_positivity(names, options) ++ metadata_fields(names, options), library)

def source_literal(statements: List<&2, C.Statement>) -> String:
  match statements:
    case Nil{}: ""
    case Con{C.Statement{_, left, right}, rest}:
      C.join("\\n", source_line(left, right), source_literal(rest))

def source_abbrev(empty: Bool, name: String, statements: List<&2, C.Statement>) -> String:
  match empty:
    case True{}: "abbrev " ++ name ++ ".source : String := \"" ++ source_literal(statements) ++ "\"\n\n"
    case False{}: ""

def scope_body(+statements: List<&2, C.Statement>, +index: Nat, +reading: Reading, +options: List<&2, Option>, +names: List<&2, String>, +facts: String, prove: Bool, library: List<&2, Lemmas.Candidate>) -> String:
  +name = "Scope" ++ Nat.show(index)
  +ode = ode_settings(options)
  "/-- Scope " ++ Nat.show(index) ++ " (" ++ reading_name(reading) ++ " reading).\n\n```text\n" ++
  source_lines(statements) ++ "```\n-/\n" ++
  source_abbrev(String.is_empty(facts), name, statements) ++
  structure_text(String.is_empty(facts), name, names, facts, options) ++
  relation_text(String.is_empty(facts), name, names) ++
  amount_theorem(reading, name, names, comparisons(statements)) ++
  NativeEq.universal(NativeEq.edges(statements), name, names_text(names)) ++
  proof_text(prove, statements, name, reading, options, library) ++
  function_text(name, names, options, returned_names(options, names)) ++
  ode_text(ode_scope_matches(names, statements, ode), name, filter_names(names, options, True{}), ode) ++
  recursor(count_construction(statements), name) ++ recursion_scope(statements, name, reading) ++ observations(statements, name, 1n, reading) ++ "\n"

def scope_text(+statements: List<&2, C.Statement>, index: Nat, +reading: Reading, +options: List<&2, Option>, +prove: Bool, library: List<&2, Lemmas.Candidate>) -> String:
  +names = sort_names(collect(statements, False{}, Nil{}))
  scope_body(statements, index, reading, options, names,
    scope_positivity(prove, reading, names, sort_names(collect(statements, True{}, Nil{})), options) ++
    metadata_fields(names, options) ++ fields(comparisons(statements), reading), prove, library)

def term_valid(reading: Reading, common: String, base: String, amount: String) -> Bool:
  match reading:
    case RealReading{}: Bool.not(String.eq(base, "τ"))
    case AmountReading{}: Bool.and(String.eq(common, base), Bool.not(String.eq(amount, "ε")))
    case CircleReading{}: Bool.and(String.eq(base, "ε"), Bool.not(String.eq(amount, "ε")))

def terms_valid(terms: List<&2, C.Term>, +reading: Reading, +common: String) -> Bool:
  match terms:
    case Nil{}: True{}
    case Con{C.Spin{base, _, amount, _}, rest}:
      Bool.and(term_valid(reading, common, base, amount), terms_valid(rest, reading, common))

def check_statement(left: List<&2, C.Term>, right: List<&2, C.Term>, +reading: Reading) -> Bool:
  match left:
    case Nil{}: False{}
    case Con{C.Spin{+base, _, _, _}, _}:
      Bool.and(terms_valid(left, reading, base), terms_valid(right, reading, base))

def validate_statements(statements: List<&2, C.Statement>, +reading: Reading) -> String:
  match statements:
    case Nil{}: ""
    case Con{C.Statement{line, left, right}, rest}:
      Bool.pick(String, check_statement(left, right, reading), validate_statements(rest, reading),
        "line " ++ Nat.show(line) ++ " has no " ++ reading_name(reading) ++ " interpretation")

def selected(+index: Nat, +selection: String) -> Bool:
  {String.is_empty(selection) || String.eq(Nat.show(index), selection) : Bool}

def scopes_text(scopes: List<&2, C.Scope>, +index: Nat, +selection: String, +reading: Reading, +options: List<&2, Option>, +goals: Marker.Goals, +library: List<&2, Lemmas.Candidate>) -> String:
  match scopes:
    case Nil{}: ""
    case Con{C.Scope{statements}, rest}:
      Bool.pick(String, selected(index, selection), scope_text(statements, index, reading, options, Marker.includes(goals, index), library), "") ++
      scopes_text(rest, 1n+index, selection, reading, options, goals, library)

def validate_scopes(scopes: List<&2, C.Scope>, +index: Nat, +selection: String, +reading: Reading) -> String:
  match scopes:
    case Nil{}: ""
    case Con{C.Scope{statements}, rest}:
      C.join("\n", Bool.pick(String, selected(index, selection), validate_statements(statements, reading), ""),
        validate_scopes(rest, 1n+index, selection, reading))

def collect_scopes(scopes: List<&2, C.Scope>, +index: Nat, +selection: String, +names: List<&2, String>) -> List<&2, String>:
  match scopes:
    case Nil{}: names
    case Con{C.Scope{statements}, rest}:
      collect_scopes(rest, 1n+index, selection,
        Bool.pick(List<&2, String>, selected(index, selection), collect(statements, False{}, names), names))

def identifier_chars(chars: String) -> Bool:
  match chars:
    case SNil{}: True{}
    case SCon{Chr{+cp}, rest}:
      {(ascii_letter(cp) || between(cp, 48, 57) || U32.is_eq(cp, 95)) && identifier_chars(rest) : Bool}

def lean_keywords() -> List<&2, String>:
  ["abbrev", "at", "axiom", "by", "class", "def", "deriving", "do", "else", "end", "example", "extends", "export",
   "from", "fun", "have", "if", "import", "in", "inductive", "instance", "lemma", "let", "match", "mutual",
   "namespace", "noncomputable", "notation", "open", "partial", "private", "protected", "section",
   "set_option", "show", "structure", "then", "theorem", "universe", "unsafe", "variable", "where",
   "with", "Prop", "Sort", "Type"]

def namespace_valid(parts: List<&2, String>) -> Bool:
  match parts:
    case Nil{}: True{}
    case Con{+part, rest}:
      {ascii_letter(codepoint(part)) && identifier_chars(part) &&
       Bool.not(List.contains(~String, ~String.eq, lean_keywords(), part)) && namespace_valid(rest) : Bool}

def capitalize(+first: Bool, +cp: U32) -> U32:
  Bool.pick(U32, Bool.and(first, between(cp, 97, 122)), (cp - 32 : U32),
    Bool.pick(U32, Bool.and(Bool.not(first), between(cp, 65, 90)), (cp + 32 : U32), cp))

def namespace_prepend(keep: Bool, cp: U32, tail: String) -> String:
  match keep:
    case True{}: SCon{Chr{cp}, tail}
    case False{}: tail

def namespace_stem(stem: String, +first: Bool) -> String:
  match stem:
    case SNil{}: ""
    case SCon{Chr{+cp}, rest}:
      +keep = Bool.or(ascii_letter(cp), between(cp, 48, 57))
      namespace_prepend(keep, capitalize(first, cp), namespace_stem(rest, Bool.not(keep)))

def filename(parts: List<&2, String>) -> String:
  match parts:
    case Nil{}: ""
    case Con{part, Nil{}}: part
    case Con{_, rest}: filename(rest)

def stem_parts(parts: List<&2, String>) -> String:
  match parts:
    case Nil{}: ""
    case Con{part, Nil{}}: part
    case Con{part, Con{_, Nil{}}}: part
    case Con{part, rest}: part ++ "." ++ stem_parts(rest)

def stem_namespace(+stem: String) -> String:
  Bool.pick(String, ascii_letter(codepoint(stem)), stem, "Source" ++ stem)

def path_namespace(path: String) -> String:
  stem_namespace(namespace_stem(stem_parts(String.split(filename(String.split(path, '/')), '.')), True{}))

def full_namespace(+name: String) -> String:
  Bool.pick(String, Bool.or(String.eq(name, "NCanonical"), String.starts_with(name, "NCanonical.")),
    name, "NCanonical." ++ name)

def binding_digits(raw: String) -> Bool:
  match raw:
    case SNil{}: True{}
    case SCon{Chr{cp}, rest}: Bool.and(between(cp, 48, 57), binding_digits(rest))

def nonempty_digits(+raw: String) -> Bool:
  Bool.and(Bool.not(String.is_empty(raw)), binding_digits(raw))

def signed_digits(raw: String) -> Bool:
  match raw:
    case SCon{Chr{45}, rest}: nonempty_digits(rest)
    case _: nonempty_digits(raw)

def has_nonzero_digit(raw: String) -> Bool:
  match raw:
    case SNil{}: False{}
    case SCon{Chr{cp}, rest}: Bool.or(Bool.not(U32.is_eq(cp, 48)), has_nonzero_digit(rest))

def numeric_parts(parts: List<&2, String>) -> Bool:
  match parts:
    case Con{numerator, Nil{}}: signed_digits(numerator)
    case Con{numerator, Con{+denominator, Nil{}}}:
      {signed_digits(numerator) && nonempty_digits(denominator) && has_nonzero_digit(denominator) : Bool}
    case _: False{}

def binding_valid(+raw: String) -> Bool:
  {String.eq(raw, "e") || String.eq(raw, "pi") || numeric_parts(String.split(raw, '/')) : Bool}

def binding_args(parts: List<&2, String>) -> List<&2, String>:
  match parts:
    case Con{part, Nil{}}: [part]
    case Con{numerator, Con{denominator, Nil{}}}: [numerator ++ " / " ++ denominator]
    case _: Nil{}

def parse_binding_option(parts: List<&2, String>) -> Option:
  match parts:
    case Con{name, Con{value, Nil{}}}: Option{"--bind=" ++ name, value}
    case _: Option{"invalid", "--bind requires NAME=NUMBER"}

def parse_option(+flag: String, +value: String) -> Option:
  Bool.pick(Option, String.eq(flag, "--bind"), parse_binding_option(String.split(value, '=')), Option{flag, value})

def literal_numeric(+value: String) -> String:
  Bool.pick(String, String.contains(value, "/"), String.join(binding_args(String.split(value, '/')), ""), value)

def normalize_options(options: List<&2, Option>) -> List<&2, Option>:
  match options:
    case Nil{}: Nil{}
    case Con{Option{+key, +value}, rest}:
      Con{Option{key, Bool.pick(String, String.starts_with(key, "--bind="), literal_numeric(value), value)}, normalize_options(rest)}

def parse_options(args: List<String>) -> List<&2, Option>:
  match args:
    case Nil{}: Nil{}
    case Con{flag, Nil{}}: [Option{"invalid", "missing value for " ++ flag}]
    case Con{flag, Con{value, rest}}: Con{parse_option(flag, value), parse_options(rest)}

def valid_binding(parts: List<&2, String>, value: String, names: List<&2, String>, options: List<&2, Option>) -> String:
  match parts:
    case Con{_, Con{+name, Nil{}}}:
      Bool.pick(String, {List.contains(~String, ~String.eq, names, name) && binding_valid(value)
        && Bool.not(matches("--input", name, options)) : Bool}, "", "invalid binding or free input: " ++ name)
    case _: "invalid binding"

def check_option(scalar: Bool, invalid: Bool, binding: Bool, metadata: Bool, +key: String, +value: String,
                 names: List<&2, String>, options: List<&2, Option>) -> String:
  match scalar invalid binding metadata:
    case True{} _ _ _: ""
    case False{} True{} _ _: value
    case False{} False{} True{} _: valid_binding(String.split(key, '='), value, names, options)
    case False{} False{} False{} True{}:
      Bool.pick(String, List.contains(~String, ~String.eq, names, value), "", "metadata names not found in the selected scopes: " ++ value)
    case _ _ _ _: "unknown Lean option: " ++ key

def varying_options() -> List<&2, String>:
  ["--shrink", "--differentiate", "--integrate"]

def ode_coordinate_role(+key: String) -> Bool:
  Bool.or(String.eq(key, "--ode-state"), String.eq(key, "--ode-slope"))

def repeated_input_role(+key: String) -> Bool:
  Bool.or(ode_coordinate_role(key), String.eq(key, "--differentiate"))

def input_role(+key: String) -> Bool:
  {List.contains(~String, ~String.eq, varying_options(), key) ||
    repeated_input_role(key) || String.eq(key, "--ode-time") : Bool}

def option_error(+key: String, value: String, names: List<&2, String>, options: List<&2, Option>) -> String:
  check_option({String.eq(key, "--scope") || String.eq(key, "--namespace") || String.eq(key, "--interpretation") : Bool},
    String.eq(key, "invalid"), String.starts_with(key, "--bind="),
    {String.eq(key, "--input") || String.eq(key, "--then") || input_role(key) ||
      List.contains(~String, ~String.eq, ordinary_domains(), key) : Bool},
    key, value, names, options)

def result_option_error(invalid: Bool, duplicate: Bool, name: String) -> String:
  match invalid duplicate:
    case True{} _: "a symbol cannot be both an input and a result: " ++ name
    case False{} True{}: "duplicate --then result: " ++ name
    case False{} False{}: ""

def check_result_option(is_result: Bool, +name: String, options: List<&2, Option>,
                        rest: List<&2, Option>) -> String:
  match is_result:
    case True{}: result_option_error(matches("--input", name, options), matches("--then", name, rest), name)
    case False{}: ""

def repeated_input_error(repeated: Bool, +key: String, +name: String, +rest: List<&2, Option>) -> String:
  match repeated:
    case True{}: Bool.pick(String, matches(key, name, rest), "duplicate " ++ key ++ " input: " ++ name, "")
    case False{}:
      Bool.pick(String, String.is_empty(setting(key, rest, "")), "", "only one " ++ key ++ " input is allowed")

def check_input_role(enabled: Bool, +key: String, +name: String, +options: List<&2, Option>,
                     rest: List<&2, Option>) -> String:
  match enabled:
    case False{}: ""
    case True{}:
      +overlap = {(ode_coordinate_role(key) && matches("--ode-time", name, options)) ||
        (String.eq(key, "--ode-state") && matches("--ode-slope", name, options)) : Bool}
      C.join("\n", Bool.pick(String, matches("--input", name, options), "", key ++ " requires a given --input: " ++ name),
        C.join("\n", repeated_input_error(repeated_input_role(key), key, name, rest),
          Bool.pick(String, overlap, "ODE state, slope, and time must be distinct inputs: " ++ name, "")))

def option_errors(options: List<&2, Option>, +names: List<&2, String>, +all: List<&2, Option>) -> String:
  match options:
    case Nil{}: ""
    case Con{Option{+key, +value}, +rest}:
      C.join("\n", option_error(key, value, names, all),
        C.join("\n", check_result_option(String.eq(key, "--then"), value, all, rest),
          C.join("\n", check_input_role(input_role(key), key, value, all, rest),
            option_errors(rest, names, all))))

def finish(error: Bool, message: String, +namespace: String, body: String) -> Output:
  match error:
    case True{}: Invalid{message}
    case False{}:
      Generated{"import Mathlib\n\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n\n" ++
        "noncomputable section\n\nnamespace " ++ namespace ++ "\n\n" ++ body ++ "end " ++ namespace ++ "\n\nend\n"}

def finalize(empty: Bool, message: String, +namespace: String, +body: String) -> Output:
  match empty:
    case True{}:
      finish(String.is_empty(body), "scope index does not select a scope", namespace, body)
    case False{}:
      Invalid{message}

def finalize_message(+message: String, namespace: String, body: String) -> Output:
  finalize(String.is_empty(message), message, namespace, body)

def check_result_scope(selected: Bool, empty: Bool, result_empty: Bool, index: Nat) -> String:
  match selected empty result_empty:
    case True{} True{} False{}: "--then requires a comparison in scope " ++ Nat.show(index)
    case _ _ _: ""

def validate_result_scopes(scopes: List<&2, C.Scope>, +index: Nat, +selection: String,
                           +options: List<&2, Option>) -> String:
  match scopes:
    case Nil{}: ""
    case Con{C.Scope{+statements}, rest}:
      C.join("\n", check_result_scope(selected(index, selection),
        List.is_empty(&2, C.Statement, comparisons(statements)),
        List.is_empty(&2, String, returned_names(options, collect(statements, False{}, Nil{}))), index),
        validate_result_scopes(rest, 1n+index, selection, options))

def has_varying_scope(scopes: List<&2, C.Scope>, +index: Nat, +selection: String,
                    +options: List<&2, Option>, +varying: List<&2, String>) -> Bool:
  match scopes:
    case Nil{}: False{}
    case Con{C.Scope{statements}, rest}:
      +names = collect(statements, False{}, Nil{})
      {(selected(index, selection) && contains_all(names, varying) &&
        Bool.not(List.is_empty(&2, String, returned_names(options, names)))) ||
        has_varying_scope(rest, 1n+index, selection, options, varying, second) : Bool}

def validate_varying_scope(+scopes: List<&2, C.Scope>, selection: String, +options: List<&2, Option>, +key: String) -> String:
  +varying = option_names(key, options)
  Bool.pick(String, {List.is_empty(&2, String, varying) || has_varying_scope(scopes, 1n, selection, options, varying) : Bool},
    "", key ++ " requires a selected scope containing both the given inputs and a --then result")

def validate_varying_scopes(+scopes: List<&2, C.Scope>, +selection: String, +options: List<&2, Option>,
                           keys: List<&2, String>) -> String:
  match keys:
    case Nil{}: ""
    case Con{key, rest}:
      C.join("\n", validate_varying_scope(scopes, selection, options, key),
        validate_varying_scopes(scopes, selection, options, rest))

def has_ode_scope(scopes: List<&2, C.Scope>, +index: Nat, +selection: String, +ode: Ode) -> Bool:
  match scopes:
    case Nil{}: False{}
    case Con{C.Scope{+statements}, rest}:
      {(selected(index, selection) && ode_scope_matches(collect(statements, False{}, Nil{}), statements, ode)) ||
        has_ode_scope(rest, 1n+index, selection, ode) : Bool}

def ode_arity_error(explicit: Bool, +states: Nat, slopes: Nat, +results: Nat) -> String:
  match explicit:
    case True{}: Bool.pick(String, Nat.is_eq(states, results), "", "ODEs require one --then slope per --ode-state")
    case False{}:
      C.join("\n", Bool.pick(String, Nat.is_eq(results, 0n), "", "--ode-slope and --then cannot be combined"),
        Bool.pick(String, {Nat.is_eq(states, 0n) || Nat.is_eq(states, slopes) : Bool}, "",
          "implicit ODEs require one --ode-slope per --ode-state when states are specified"))

def validate_ode(active: Bool, scopes: List<&2, C.Scope>, selection: String, +ode: Ode) -> String:
  match active ode:
    case False{} Ode{_, _, _, time}:
      Bool.pick(String, String.is_empty(time), "", "--ode-time requires --ode-state or --ode-slope")
    case True{} Ode{states, +slopes, results, _}:
      C.join("\n", ode_arity_error(List.is_empty(&2, String, slopes), List.length(&2, String, states),
        List.length(&2, String, slopes), List.length(&2, String, results)),
        Bool.pick(String, has_ode_scope(scopes, 1n, selection, ode), "",
          "ODEs require a selected scope with a comparison and all specified state, slope, and time names"))

def ode_errors(scopes: List<&2, C.Scope>, selection: String, +ode: Ode) -> String:
  match ode:
    case Ode{states, slopes, _, _}: validate_ode(ode_active(states, slopes), scopes, selection, ode)

def scope_proof_error(check: Bool, reading: Reading, statements: List<&2, C.Statement>, index: Nat) -> String:
  match check reading:
    case False{} _: ""
    case True{} CircleReading{}: "a conjecture requires the real or amount interpretation"
    case True{} _: Bool.pick(String, List.is_empty(&2, C.Statement, comparisons(statements)),
      "a conjecture requires a comparison in scope " ++ Nat.show(index), "")

def check_proof_scopes(scopes: List<&2, C.Scope>, +index: Nat, +selection: String, +goals: Marker.Goals, +reading: Reading) -> String:
  match scopes:
    case Nil{}: ""
    case Con{C.Scope{statements}, rest}:
      C.join("\n", scope_proof_error({Marker.includes(goals, index) && selected(index, selection) : Bool},
        reading, statements, index), check_proof_scopes(rest, 1n+index, selection, goals, reading))

def emit_reading(+scopes: List<&2, C.Scope>, +namespace: String, +selection: String, +reading: Reading, +options: List<&2, Option>, +goals: Marker.Goals, library: List<&2, Lemmas.Candidate>) -> Output:
  +names = collect_scopes(scopes, 1n, selection, Nil{})
  finalize_message(C.join("\n", validate_scopes(scopes, 1n, selection, reading),
    C.join("\n", option_errors(options, names, options),
      C.join("\n", validate_result_scopes(scopes, 1n, selection, options),
        C.join("\n", validate_varying_scopes(scopes, selection, options, varying_options()),
          C.join("\n", ode_errors(scopes, selection, ode_settings(options)),
            check_proof_scopes(scopes, 1n, selection, goals, reading)))))),
    full_namespace(namespace), scopes_text(scopes, 1n, selection, reading, normalize_options(options), goals, library))

def emit_valid_namespace(valid: Bool, +scopes: List<&2, C.Scope>, +namespace: String, +options: List<&2, Option>, mode: String, +goals: Marker.Goals, library: List<&2, Lemmas.Candidate>) -> Output:
  match valid mode:
    case False{} _: Invalid{"the namespace must be a dotted ASCII identifier that Lean accepts"}
    case True{} "real": emit_reading(scopes, namespace, setting("--scope", options, ""), RealReading{}, options, goals, library)
    case True{} "amount": emit_reading(scopes, namespace, setting("--scope", options, ""), AmountReading{}, options, goals, library)
    case True{} "circle": emit_reading(scopes, namespace, setting("--scope", options, ""), CircleReading{}, options, goals, library)
    case _ _: Invalid{"choose a Lean interpretation: real, amount or circle"}

def emit_options(+scopes: List<&2, C.Scope>, +namespace: String, +options: List<&2, Option>, goals: Marker.Goals, library: List<&2, Lemmas.Candidate>) -> Output:
  emit_valid_namespace(namespace_valid(String.split(namespace, '.')), scopes, namespace, options,
    setting("--interpretation", options, "real"), goals, library)

def emit_parsed(scopes: List<&2, C.Scope>, +path: String, +options: List<&2, Option>, goals: Marker.Goals, library: List<&2, Lemmas.Candidate>) -> Output:
  emit_options(scopes, setting("--namespace", options, path_namespace(path)), options, goals, library)
