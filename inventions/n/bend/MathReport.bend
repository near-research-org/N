import Base
import ./Canonical.bend as C
import ./CanonicalAmounts.bend as Amounts
import ./CanonicalWords.bend as Words
import ./CanonicalMath.bend as M
import ./MathAlgebra.bend as A

type Options is Data:
  Options{solve: Bool, reading: M.Reading, scope: Nat, output: Maybe<&2, String>, metadata: M.Metadata}

type Report is Data:
  Report{ok: Bool, text: String}

def hex_digit(+n: U32) -> String:
  Char.show(Chr{Bool.pick(U32, U32.is_lt(n, 10), U32.add(48, n), U32.add(87, n))})

def escaped_char(+cp: U32) -> String:
  Bool.pick(String, {U32.is_eq(cp, 34) || U32.is_eq(cp, 92) || U32.is_lt(cp, 32) : Bool},
    "\\u00" ++ hex_digit(U32.div(cp, 16)) ++ hex_digit(U32.mod(cp, 16)), Char.show(Chr{cp}))

def escape_json(input: String) -> String:
  match input:
    case SNil{}: ""
    case SCon{Chr{cp}, rest}: escaped_char(cp) ++ escape_json(rest)

def quote(text: String) -> String:
  "\"" ++ escape_json(text) ++ "\""

def array(text: String) -> String:
  "[" ++ text ++ "]"

def object(text: String) -> String:
  "{" ++ text ++ "}"

def field(name: String, value: String) -> String:
  quote(name) ++ ":" ++ value

def render_side(terms: List<&2, C.Term>) -> String:
  match terms:
    case Nil{}: ""
    case Con{C.Spin{+base, forward, +coord, unit}, rest}:
      +gap = Bool.pick(String, {Words.long_name(base) || Words.long_name(coord) : Bool}, " ", "")
      +printed = Bool.pick(String, unit, "(" ++ coord ++ "·τ)", coord)
      C.join(" ", base ++ gap ++ Bool.pick(String, forward, "↑", "↓") ++ gap ++ printed, render_side(rest))

def render_statement(stmt: C.Statement) -> String:
  match stmt:
    case C.Statement{_, left, right}: C.join(" ≅ ", render_side(left), render_side(right))

def observation(reading: M.Reading, value: A.Poly) -> A.Poly:
  match reading:
    case M.Real{}: A.exp(value)
    case M.Amount{}: value
    case M.Circle{}: A.endpoint(value)

def rendered_any(reading: M.Reading, +left: A.Poly, right: Maybe<&2, A.Poly>) -> String:
  match reading right:
    case _ None{}: field("value", quote(A.show(observation(reading, left))))
    case M.Circle{} Some{+value}:
      field("residual_equals_zero", quote(A.show(Bool.pick(A.Poly, M.circle_match(A.sub(left, value)), A.zero(),
        A.sub(A.endpoint(left), A.endpoint(value))))))
    case _ Some{value}: field("residual_equals_zero", quote(A.show(A.sub(left, value))))

def apply_maybe(inputs: List<&2, M.Binding>, value: Maybe<&2, A.Poly>) -> Maybe<&2, A.Poly>:
  match value:
    case Some{v}: Some{M.substitutions(inputs, v)}
    case None{}: None{}

def report_rows(+reading: M.Reading, +inputs: List<&2, M.Binding>, rows: List<&2, M.Row>) -> String:
  match rows:
    case Nil{}: ""
    case Con{M.Row{C.Statement{line, +left, +right}, lhs, rhs}, rest}:
      +header = field("line", Nat.show(line)) ++ "," ++ field("statement", quote(render_statement(C.Statement{0n, left, right})))
      C.join(",", object(header ++ "," ++ rendered_any(reading, M.substitutions(inputs, lhs),
        apply_maybe(inputs, rhs))), report_rows(reading, inputs, rest))

def domain_field(holds: M.Truth, name: String, rest: String) -> String:
  match holds:
    case M.Yes{}: C.join(",", field(name, "true"), rest)
    case _: rest

def domain_fields(+sign: M.Sign, props: List<&2, String>) -> String:
  match props:
    case Nil{}: ""
    case Con{+name, rest}: domain_field(M.property(name, sign), name, domain_fields(sign, rest))

def report_symbols(symbols: List<&2, String>, +domains: List<&2, M.Domain>) -> String:
  match symbols:
    case Nil{}: ""
    case Con{+name, rest}:
      C.join(",", field(name, object(C.join(",", field("real", "true"),
        domain_fields(M.variable_sign(name, domains), ["positive", "negative", "nonnegative", "nonpositive", "nonzero"])))),
        report_symbols(rest, domains))

def binding_json(+name: String, value: Maybe<&2, A.Poly>, symbolic: Bool) -> String:
  match value symbolic:
    case Some{v} _: quote(A.show(v))
    case None{} True{}: quote(name)
    case None{} False{}: "null"

def report_bindings(+symbolic: Bool, bindings: List<&2, M.Binding>) -> String:
  match bindings:
    case Nil{}: ""
    case Con{M.Binding{+name, value}, rest}: C.join(",", field(name, binding_json(name, value, symbolic)),
      report_bindings(symbolic, rest))

def report_list(values: List<&2, String>) -> String:
  match values:
    case Nil{}: ""
    case Con{value, rest}: C.join(",", quote(value), report_list(rest))

def report_residuals(values: List<&2, A.Poly>) -> String:
  match values:
    case Nil{}: ""
    case Con{value, rest}: C.join(",", quote(A.show(value)), report_residuals(rest))

def branch_fields(which: Nat, bindings: List<&2, M.Binding>, residuals: List<&2, A.Poly>, conditions: List<&2, String>) -> String:
  match which:
    case 0n: object(report_bindings(True{}, bindings))
    case 1n: array(report_residuals(residuals))
    case _: array(report_list(conditions))

def report_branches(+which: Nat, branches: List<&2, M.Branch>) -> String:
  match branches:
    case Nil{}: ""
    case Con{M.Branch{bindings, residuals, conditions}, rest}:
      C.join(",", branch_fields(which, bindings, residuals, conditions), report_branches(which, rest))

def result_report(answer: M.Answer, prefix: String) -> Report:
  match answer:
    case M.Answer{+status, +branches, diagnostics}:
      Report{{String.eq(status, "solved") || String.eq(status, "multiple") : Bool},
        object(prefix ++ "," ++ field("status", quote(status)) ++ "," ++
          field("solutions", array(Bool.pick(String, String.eq(status, "unresolved"), "", report_branches(0n, branches)))) ++ "," ++
          field("residuals", array(report_branches(1n, branches))) ++ "," ++
          field("conditions", array(Bool.pick(String, String.eq(status, "unresolved"), "", report_branches(2n, branches)))) ++ "," ++
          field("diagnostics", array(report_list(diagnostics))))}

def explain_report(check: M.DomainCheck, prefix: String) -> Result<&2, &2, String, Report>:
  match check:
    case M.InvalidDomain{message}: Fail{message}
    case M.Checked{_}: Done{Report{True{}, object(prefix ++ "," ++ field("status", quote("translated")))}}

def report_scope_at(solve_requested: Bool, translated: Result<&2, &2, String, List<&2, M.Row>>, conflict: String,
                    number: Nat, +reading: M.Reading, +inputs: List<&2, M.Binding>, +symbols: List<&2, String>,
                    +domains: List<&2, M.Domain>) -> Result<&2, &2, String, Report>:
  match solve_requested translated conflict:
    case _ Fail{message} _: Fail{message}
    case True{} Done{+rows} "":
      +prefix = field("scope", Nat.show(number)) ++ "," ++ field("symbols", object(report_symbols(symbols, domains))) ++ "," ++
        field("inputs", object(report_bindings(False{}, inputs))) ++ "," ++
        field("statements", array(report_rows(reading, Nil{}, rows)))
      Done{result_report(M.solve_checked(M.check_bindings(inputs, domains, M.Checked{Nil{}}),
        reading, rows, inputs, M.free_names(symbols, inputs), domains), prefix)}
    case False{} Done{rows} "":
      +prefix = field("scope", Nat.show(number)) ++ "," ++ field("symbols", object(report_symbols(symbols, domains))) ++ "," ++
        field("inputs", object(report_bindings(False{}, inputs))) ++ "," ++
        field("statements", array(report_rows(reading, inputs, rows)))
      explain_report(M.check_bindings(inputs, domains, M.Checked{Nil{}}), prefix)
    case _ _ _: Fail{"inconsistent assumptions for " ++ conflict}

def report_scope(solve: Bool, +reading: M.Reading, number: Nat, +scope: C.Scope,
                 inputs: List<&2, M.Binding>, domains: List<&2, M.Domain>) -> Result<&2, &2, String, Report>:
  +symbols = M.names(scope)
  +local = M.scope_domains(reading, scope, M.filter_domains(domains, symbols))
  report_scope_at(solve, M.translate(scope, reading), M.first_conflict(symbols, local), number, reading,
    M.filter_inputs(inputs, symbols), symbols, local)

def combined(first: Result<&2, &2, String, Report>, last: Result<&2, &2, String, Report>) -> Result<&2, &2, String, Report>:
  match first last:
    case Fail{message} _: Fail{message}
    case _ Fail{message}: Fail{message}
    case Done{Report{a, one}} Done{Report{b, two}}:
      Done{Report{{a && b : Bool}, C.join(",", one, two)}}

def selected(+choice: Nat, +index: Nat) -> Bool:
  {Nat.is_eq(choice, 0n) || Nat.is_eq(choice, index) : Bool}

def skip_report(run: Bool, solve: Bool, reading: M.Reading, index: Nat, scope: C.Scope,
                inputs: List<&2, M.Binding>, domains: List<&2, M.Domain>) -> Result<&2, &2, String, Report>:
  match run:
    case True{}: report_scope(solve, reading, index, scope, inputs, domains)
    case False{}: Done{Report{True{}, ""}}

def scopes_report(scopes: List<&2, C.Scope>, +choose: Nat, +index: Nat, +solve: Bool,
                  +reading: M.Reading, +inputs: List<&2, M.Binding>, +domains: List<&2, M.Domain>) -> Result<&2, &2, String, Report>:
  match scopes:
    case Nil{}: Done{Report{True{}, ""}}
    case Con{scope, rest}:
      combined(skip_report(selected(choose, index), solve, reading, index, scope, inputs, domains),
        scopes_report(rest, choose, (index + 1n : Nat), solve, reading, inputs, domains))

def remember_all(names: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match names:
    case Nil{}: acc
    case Con{name, rest}: remember_all(rest, M.remember(name, acc))

def names_in_scopes(scopes: List<&2, C.Scope>, +choose: Nat, +index: Nat, +acc: List<&2, String>) -> List<&2, String>:
  match scopes:
    case Nil{}: acc
    case Con{scope, rest}:
      names_in_scopes(rest, choose, (index + 1n : Nat),
        Bool.pick(List<&2, String>, selected(choose, index), remember_all(M.names(scope), acc), acc))

def unknown_inputs(inputs: List<&2, M.Binding>, +names: List<&2, String>) -> String:
  match inputs:
    case Nil{}: ""
    case Con{M.Binding{+name, _}, rest}:
      C.join(", ", Bool.pick(String, M.member(name, names), "", name), unknown_inputs(rest, names))

def unknown_domains(domains: List<&2, M.Domain>, +names: List<&2, String>) -> String:
  match domains:
    case Nil{}: ""
    case Con{M.Domain{+name, _}, rest}:
      C.join(", ", Bool.pick(String, M.member(name, names), "", name), unknown_domains(rest, names))

def document_header(result: Result<&2, &2, String, Report>, reading: M.Reading) -> Result<&2, &2, String, Report>:
  match result:
    case Fail{message}: Fail{message}
    case Done{Report{ok, scopes}}:
      Done{Report{ok, object(field("interpretation", quote(M.reading_name(reading))) ++ "," ++
        "\"units\":{\"reference_whole\":1,\"radians_per_whole\":\"2*pi\"}," ++ field("scopes", array(scopes))) ++ "\n"}}

def checked_document(valid: Bool, unknowns: String, +scopes: List<&2, C.Scope>, choose: Nat, solve: Bool,
                     +reading: M.Reading, inputs: List<&2, M.Binding>, domains: List<&2, M.Domain>) -> Result<&2, &2, String, Report>:
  match valid unknowns:
    case False{} _: Fail{"Scope index must be between 1 and " ++ Nat.show(List.length(&2, C.Scope, scopes)) ++ "."}
    case True{} "":
      document_header(scopes_report(scopes, choose, 1n, solve, reading, inputs, domains), reading)
    case True{} _: Fail{"Metadata names not found in the selected scopes: " ++ unknowns}

def report(+scopes: List<&2, C.Scope>, options: Options) -> Result<&2, &2, String, Report>:
  match options:
    case Options{solve, reading, +choose, _, M.Metadata{+inputs, +domains}}:
      +scope_names = names_in_scopes(scopes, choose, 1n, Nil{})
      checked_document(Nat.is_le(choose, List.length(&2, C.Scope, scopes)),
        C.join(", ", unknown_inputs(inputs, scope_names), unknown_domains(domains, scope_names)),
        scopes, choose, solve, reading, inputs, domains)

def initial(solve: Bool) -> Options:
  Options{solve, M.Real{}, 0n, None{}, M.Metadata{Nil{}, Nil{}}}

def valid_name(+name: String) -> Bool:
  {Words.valid_name(name) && Bool.not(String.eq(name, "τ")) && Bool.not(String.eq(name, "ε")) : Bool}

def add_input_valid(valid: Bool, duplicate: Bool, +name: String, value: Maybe<&2, A.Poly>,
                    opt: Options) -> Result<&2, &2, String, Options>:
  match valid duplicate opt:
    case False{} _ _: Fail{"Use a variable letter or a word name; ε and τ are reserved."}
    case True{} True{} _: Fail{"Duplicate or conflicting input: " ++ name}
    case True{} False{} Options{s, r, i, o, M.Metadata{inputs, domains}}:
      Done{Options{s, r, i, o, M.Metadata{Con{M.Binding{name, value}, inputs}, domains}}}

def add_input(+name: String, value: Maybe<&2, A.Poly>, +opt: Options) -> Result<&2, &2, String, Options>:
  match opt:
    case Options{_, _, _, _, M.Metadata{inputs, _}}:
      add_input_valid(valid_name(name), M.binding_named(name, inputs), name, value, opt)

def binding_valid(name: String, value: Maybe<&2, A.Poly>, opt: Options) -> Result<&2, &2, String, Options>:
  match value:
    case Some{item}: add_input(name, Some{item}, opt)
    case None{}: Fail{"Bindings accept supported exact numbers, fractions, e, or pi, with a nonzero denominator."}

def add_binding(fields: List<&2, String>, opt: Options) -> Result<&2, &2, String, Options>:
  match fields:
    case Con{name, Con{value, Nil{}}}: binding_valid(name, A.parse_value(value), opt)
    case _: Fail{"A binding must have the form B=2 or h=1/2."}

def set_reading(reading: M.Reading, opt: Options) -> Result<&2, &2, String, Options>:
  match opt:
    case Options{s, _, i, o, m}: Done{Options{s, reading, i, o, m}}

def set_scope(value: Maybe<&2, Nat>, opt: Options) -> Result<&2, &2, String, Options>:
  match value opt:
    case Some{1n+p} Options{s, r, _, o, m}: Done{Options{s, r, 1n+p, o, m}}
    case _ _: Fail{"Scope index must be a positive integer."}

def set_output(path: String, opt: Options) -> Result<&2, &2, String, Options>:
  match opt:
    case Options{s, r, i, _, m}: Done{Options{s, r, i, Some{path}, m}}

def add_domain(valid: Bool, name: String, predicate: String, opt: Options) -> Result<&2, &2, String, Options>:
  match valid opt:
    case True{} Options{s, r, i, o, M.Metadata{inputs, domains}}:
      Done{Options{s, r, i, o, M.Metadata{inputs, Con{M.Domain{name, predicate}, domains}}}}
    case False{} _: Fail{"Use a variable letter or a word name; ε and τ are reserved."}

def option(key: String, +value: String, opt: Options) -> Result<&2, &2, String, Options>:
  match key value:
    case "--interpretation" "real": set_reading(M.Real{}, opt)
    case "--interpretation" "amount": set_reading(M.Amount{}, opt)
    case "--interpretation" "circle": set_reading(M.Circle{}, opt)
    case "--interpretation" _: Fail{"Interpretation must be real, amount, or circle."}
    case "--scope" _: set_scope(A.digits(value), opt)
    case "--input" _: add_input(value, None{}, opt)
    case "--bind" _: add_binding(String.split(value, '='), opt)
    case "--positive" _: add_domain(valid_name(value), value, "positive", opt)
    case "--negative" _: add_domain(valid_name(value), value, "negative", opt)
    case "--nonnegative" _: add_domain(valid_name(value), value, "nonnegative", opt)
    case "--nonpositive" _: add_domain(valid_name(value), value, "nonpositive", opt)
    case "--nonzero" _: add_domain(valid_name(value), value, "nonzero", opt)
    case "-o" _: set_output(value, opt)
    case "--output" _: set_output(value, opt)
    case _ _: Fail{"Unknown math option: " ++ key}

def parse(args: List<String>, result: Result<&2, &2, String, Options>) -> Result<&2, &2, String, Options>:
  match args result:
    case _ Fail{message}: Fail{message}
    case Nil{} Done{opt}: Done{opt}
    case Con{key, Con{value, rest}} Done{opt}: parse(rest, option(key, value, opt))
    case Con{key, Nil{}} _: Fail{"Missing argument for " ++ key}
