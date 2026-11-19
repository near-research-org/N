# Automatic resolution for closed N amount definitions.
import Base
import ./ConjectureMarker.bend as Marker
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./Canonical.bend as C
import ./CanonicalLean.bend as L
import ./CanonicalWords.bend as Words

type Turn is Data:
  Turn{amount: String, forward: Bool}

type Definition is Data:
  Definition{file: String, name: String, given: List<&2, Turn>, copies: Nat}

type Side is Data:
  Side{turns: List<&2, Turn>}
  BadSide{}

def closed_turns(terms: List<&2, C.Term>, reversed: List<&2, Turn>) -> Side:
  match terms:
    case Nil{}: Side{List.reverse(&2, Turn, reversed)}
    case Con{C.Spin{"ε", forward, amount, False{}}, rest}:
      closed_turns(rest, Con{Turn{amount, forward}, reversed})
    case _: BadSide{}

def is_repeat(turn: Turn, name: String) -> Bool:
  match turn:
    case Turn{amount, forward}: Bool.and(forward, String.eq(amount, name))

def all_repeat(turns: List<&2, Turn>, +name: String) -> Bool:
  match turns:
    case Nil{}: True{}
    case Con{turn, rest}: Bool.and(is_repeat(turn, name), all_repeat(rest, name))

def closed_inputs(turns: List<&2, Turn>) -> Bool:
  match turns:
    case Nil{}: True{}
    case Con{Turn{+name, _}, rest}:
      {(String.eq(name, "τ") || Words.long_name(name)) && closed_inputs(rest) : Bool}

def new_definition(valid: Bool, file: String, name: String, left: List<&2, Turn>,
                   count: Nat) -> Maybe<&2, Definition>:
  match valid:
    case True{}: Some{Definition{file, name, left, count}}
    case False{}: None{}

def comparison(left: Side, right: Side, file: String) -> Maybe<&2, Definition>:
  match left right:
    case Side{Con{+first, +rest}} Side{Con{Turn{+name, forward}, +more}}:
      new_definition({Words.long_name(name) && Bool.not(Words.qualified_name(name)) && forward && all_repeat(more, name)
        && closed_inputs(Con{first, rest}) : Bool}, file, name, Con{first, rest}, 1n+List.length(&2, Turn, more))
    case _ _: None{}

def statement_definition(statement: C.Statement, file: String) -> Maybe<&2, Definition>:
  match statement:
    case C.Statement{_, left, right}: comparison(closed_turns(left, Nil{}), closed_turns(right, Nil{}), file)

def single_definition(scopes: List<&2, C.Scope>, file: String) -> Maybe<&2, Definition>:
  match scopes:
    case Con{C.Scope{Con{statement, Nil{}}}, Nil{}}: statement_definition(statement, file)
    case _: None{}

def keep_export(keep: Bool, defn: Definition, exports: List<&2, Definition>) -> List<&2, Definition>:
  match keep:
    case True{}: Con{defn, exports}
    case False{}: exports

def add_export(candidate: Maybe<&2, Definition>, seen: List<&2, String>, exports: List<&2, Definition>) -> List<&2, Definition>:
  match candidate:
    case None{}: exports
    case Some{+defn}:
      match defn:
        case Definition{_, name, _, _}: keep_export(Bool.not(List.contains(~String, ~String.eq, seen, name)), defn, exports)

def names_in(terms: List<&2, C.Term>, seen: List<&2, String>) -> List<&2, String>:
  L.collect_terms(terms, False{}, seen)

def export_lines(statements: List<&2, C.Statement>, +file: String, +seen: List<&2, String>,
                 exports: List<&2, Definition>) -> List<&2, Definition>:
  match statements:
    case Nil{}: exports
    case Con{+stmt, rest}:
      match stmt:
        case C.Statement{_, left, right}: export_lines(rest, file, names_in(right, names_in(left, seen)),
          add_export(statement_definition(stmt, file), seen, exports))

def export_scopes(scopes: List<&2, C.Scope>, +file: String, exports: List<&2, Definition>) -> List<&2, Definition>:
  match scopes:
    case Nil{}: exports
    case Con{C.Scope{statements}, rest}: export_scopes(rest, file, export_lines(statements, file, Nil{}, exports))

def collect_exports(parsed: C.Compilation, goals: Marker.Goals, file: String, exports: List<&2, Definition>) -> List<&2, Definition>:
  match parsed:
    case C.Rejected{_}: exports
    case C.Compiled{scopes, _, _}: export_scopes(Marker.select_scopes(scopes, goals, False{}, 1n), file, exports)

def decoded_exports(+decoded: C.UTFState, file: String, exports: List<&2, Definition>) -> List<&2, Definition>:
  collect_exports(Words.compile(Marker.normalize(decoded)), Marker.decoded_goals("", decoded), file, exports)

def read_exports(raw: Bytes.Bytes, file: String, exports: List<&2, Definition>) -> List<&2, Definition>:
  decoded_exports(C.utf_go(Bytes.to_string(raw), C.UTF{True{}, 0, 0, 0, ""}), file, exports)

def escaped_char(+cp: U32, tail: String) -> String:
  Bool.pick(String, {U32.is_eq(cp, 34) || U32.is_eq(cp, 92) || U32.is_lt(cp, 32) : Bool},
    "\\u" ++ L.hex(4n, cp), Char.show(Chr{cp})) ++ tail

def escape_json(input: String) -> String:
  match input:
    case SNil{}: ""
    case SCon{Chr{cp}, rest}: escaped_char(cp, escape_json(rest))

def amount_ref(+name: String) -> String:
  Bool.pick(String, String.eq(name, "τ"), "(1 : ℝ)", "«NAmount." ++ name ++ "»")

def amount(turn: Turn) -> String:
  match turn:
    case Turn{name, forward}: Bool.pick(String, forward, "", "-") ++ amount_ref(name)

def sum_amounts(turns: List<&2, Turn>) -> String:
  match turns:
    case Nil{}: ""
    case Con{turn, rest}: C.join(" + ", amount(turn), sum_amounts(rest))

def spin_product(turns: List<&2, Turn>) -> String:
  match turns:
    case Nil{}: ""
    case Con{turn, rest}: C.join(" * ", "Real.exp (" ++ amount(turn) ++ ")", spin_product(rest))

def copies_of(count: Nat, +name: String) -> List<&2, Turn>:
  match count:
    case 0n: Nil{}
    case 1n+n: Con{Turn{name, True{}}, copies_of(n, name)}

def emit(definition: Definition) -> String:
  match definition:
    case Definition{file, +name, +turns, +copies}:
      +var = amount_ref(name)
      +lhs = "(" ++ sum_amounts(turns) ++ ")"
      +rhs = "(" ++ Nat.show(copies) ++ " : ℝ) * " ++ var
      +theorem = "«NAmount.eq." ++ name ++ "»"
      "-- " ++ escape_json(file) ++ " defines " ++ name ++ "\n" ++
      "noncomputable def " ++ var ++ " : ℝ := " ++ lhs ++ " / (" ++ Nat.show(copies) ++ " : ℝ)\n" ++
      "theorem " ++ theorem ++ " : " ++ lhs ++ " = " ++ rhs ++ " := by\n" ++
      "  unfold " ++ var ++ "\n  ring\n" ++
      "theorem «NAmount.spin." ++ name ++ "» : " ++ spin_product(turns) ++ " = " ++ spin_product(copies_of(copies, name)) ++ " := by\n" ++
      "  simp only [← Real.exp_add, Real.exp_eq_exp]\n" ++
      "  linear_combination " ++ theorem ++ "\n\n"

type Task is Data:
  Resolve{name: String}
  Prove{definition: Definition}

def schedule(turns: List<&2, Turn>, queue: List<&2, Task>) -> List<&2, Task>:
  match turns:
    case Nil{}: queue
    case Con{Turn{name, _}, rest}: Con{Resolve{name}, schedule(rest, queue)}

def has_name(definition: Definition, name: String) -> Bool:
  match definition:
    case Definition{_, own, _, _}: String.eq(own, name)

def add_candidate(matches: Bool, candidate: Definition, rest: List<&2, Definition>) -> List<&2, Definition>:
  match matches:
    case True{}: Con{candidate, rest}
    case False{}: rest

def candidates(library: List<&2, Definition>, +name: String) -> List<&2, Definition>:
  match library:
    case Nil{}: Nil{}
    case Con{+candidate, rest}: add_candidate(has_name(candidate, name), candidate, candidates(rest, name))

# The module resolver supplies exact bindings in a private build directory.
# Keep ordinary sibling discovery for all names outside that scope.
def visible_row(fields: List<&2, String>, +name: String, +file: String, fallback: Bool) -> Bool:
  match fields:
    case Con{alias, Con{origin, Nil{}}}: Bool.pick(Bool, String.eq(name, alias), String.eq(file, origin), fallback)
    case Con{alias, Con{_, Con{_, _}}}: {Bool.not(String.eq(name, alias)) && fallback : Bool}
    case _: fallback

def visible_in(bindings: List<&2, String>, +name: String, +file: String) -> Bool:
  match bindings:
    case Nil{}: True{}
    case Con{binding, rest}:
      visible_row(String.split(binding, '\t'), name, file, visible_in(rest, name, file))

def visible(defn: Definition, +bindings: List<&2, String>) -> Bool:
  match defn:
    case Definition{file, name, _, _}: visible_in(bindings, name, file)

# A staged package export can be available under more than one spelling.
# Module-relative inputs are resolved before a declaration enters the library.
def binding_value(fields: List<&2, String>, name: String, fallback: String) -> String:
  match fields:
    case Con{local, Con{key, Nil{}}}: Bool.pick(String, String.eq(local, name), key, fallback)
    case _: fallback

def binding_input(+name: String, bindings: List<&2, String>) -> String:
  match bindings:
    case Nil{}: name
    case Con{binding, rest}:
      binding_value(String.split(binding, '='), name, binding_input(name, rest))

def bind_inputs(turns: List<&2, Turn>, +bindings: List<&2, String>) -> List<&2, Turn>:
  match turns:
    case Nil{}: Nil{}
    case Con{Turn{name, forward}, rest}: Con{Turn{binding_input(name, bindings), forward}, bind_inputs(rest, bindings)}

def project_row(fields: List<&2, String>, +file: String, +name: String, turns: List<&2, Turn>, copies: Nat,
                tail: List<&2, Definition>) -> List<&2, Definition>:
  match fields:
    case Con{alias, Con{origin, Con{label, rewrites}}}:
      add_candidate({String.eq(file, origin) && String.eq(name, label) : Bool},
        Definition{file, alias, bind_inputs(turns, rewrites), copies}, tail)
    case _: tail

def project_rows(rows: List<&2, String>, +file: String, +name: String, +turns: List<&2, Turn>, +copies: Nat)
    -> List<&2, Definition>:
  match rows:
    case Nil{}: Nil{}
    case Con{row, rest}:
      project_row(String.split(row, '\t'), file, name, turns, copies, project_rows(rest, file, name, turns, copies))

def projected_or_local(projected: List<&2, Definition>, fallback: Definition, visible: Bool) -> List<&2, Definition>:
  match projected:
    case Nil{}: add_candidate(visible, fallback, Nil{})
    case Con{first, rest}: Con{first, rest}

def project(definition: Definition, +bindings: List<&2, String>) -> List<&2, Definition>:
  match definition:
    case Definition{+file, +name, +turns, +copies}:
      projected_or_local(project_rows(bindings, file, name, turns, copies), Definition{file, name, turns, copies},
        visible_in(bindings, name, file))

def files(defs: List<&2, Definition>) -> String:
  match defs:
    case Nil{}: ""
    case Con{Definition{file, _, _, _}, rest}: C.join(", ", file, files(rest))

type Plan is Data:
  Plan{queue: List<&2, Task>, active: List<&2, String>, done: List<&2, String>, linked: List<&2, Definition>}
  Rejected{message: String}

def push(+defn: Definition, queue: List<&2, Task>, active: List<&2, String>,
         done: List<&2, String>, linked: List<&2, Definition>) -> Plan:
  match defn:
    case Definition{_, name, turns, _}:
      Plan{schedule(turns, Con{Prove{defn}, queue}), Con{name, active}, done, linked}

def choose(defs: List<&2, Definition>, +name: String, queue: List<&2, Task>, active: List<&2, String>,
           done: List<&2, String>, linked: List<&2, Definition>) -> Plan:
  match defs:
    case Nil{}: Rejected{"unresolved N amount '" ++ name ++ "'"}
    case Con{candidate, Nil{}}: push(candidate, queue, active, done, linked)
    case _: Rejected{"ambiguous N amount '" ++ name ++ "' in " ++ files(defs)}

def resolve(known: Bool, cyclic: Bool, +name: String, library: List<&2, Definition>,
            rest: List<&2, Task>, active: List<&2, String>, done: List<&2, String>, linked: List<&2, Definition>) -> Plan:
  match known cyclic:
    case True{} _: Plan{rest, active, done, linked}
    case False{} True{}: Rejected{"cyclic N amount definition at '" ++ name ++ "'"}
    case False{} False{}: choose(candidates(library, name), name, rest, active, done, linked)

def build(fuel: Nat, plan: Plan, +library: List<&2, Definition>) -> Result<&2, &2, String, List<&2, Definition>>:
  match fuel plan:
    case _ Rejected{message}: Fail{message}
    case _ Plan{Nil{}, _, _, linked}: Done{List.reverse(&2, Definition, linked)}
    case 0n _: Fail{"automatic N imports exceeded the build limit"}
    case 1n+remaining Plan{Con{Resolve{+name}, rest}, +active, +done, linked}:
      build(remaining, resolve({String.eq(name, "τ") || List.contains(~String, ~String.eq, done, name) : Bool},
        List.contains(~String, ~String.eq, active, name), name, library, rest, active, done, linked), library)
    case 1n+remaining Plan{Con{Prove{+defn}, rest}, Con{name, active}, done, linked}:
      build(remaining, Plan{rest, active, Con{name, done}, Con{defn, linked}}, library)
    case _ _: Fail{"invalid automatic import plan"}

def link(root: Definition, library: List<&2, Definition>) -> Result<&2, &2, String, List<&2, Definition>>:
  build(4096n, push(root, Nil{}, Nil{}, Nil{}, Nil{}), library)

def lean_blocks(definitions: List<&2, Definition>) -> String:
  match definitions:
    case Nil{}: ""
    case Con{definition, rest}: emit(definition) ++ lean_blocks(rest)

def lean_source(+namespace: String, definitions: List<&2, Definition>) -> String:
  "-- N linked amount definitions\nimport Mathlib\n\n" ++
  Bool.pick(String, String.is_empty(namespace), "", "namespace " ++ namespace ++ "\n\n") ++
  lean_blocks(definitions) ++
  Bool.pick(String, String.is_empty(namespace), "", "end " ++ namespace ++ "\n")

def spins(turns: List<&2, Turn>) -> List<&2, C.Term>:
  match turns:
    case Nil{}: Nil{}
    case Con{Turn{name, forward}, rest}: Con{C.Spin{"ε", forward, name, False{}}, spins(rest)}

def statements(definitions: List<&2, Definition>, +line: Nat) -> List<&2, C.Statement>:
  match definitions:
    case Nil{}: Nil{}
    case Con{Definition{_, name, left, copies}, rest}:
      Con{C.Statement{line, spins(left), spins(copies_of(copies, name))}, statements(rest, 1n+line)}

def sources(definitions: List<&2, Definition>) -> String:
  match definitions:
    case Nil{}: ""
    case Con{Definition{file, name, _, _}, rest}:
      C.join(",", "{\"file\":\"" ++ escape_json(file) ++ "\",\"amount\":\"" ++ name ++ "\"}", sources(rest))

def document_json(+definitions: List<&2, Definition>) -> String:
  "{\"version\":1,\"scopes\":[" ++ C.scopes_json([C.Scope{statements(definitions, 1n)}]) ++
  "],\"sources\":[" ++ sources(definitions) ++ "]}\n"

# A word introduced on a right side is local. A first use on the left
# requests a definition. Compact symbols keep the original scope rules.
def requested_names(names: List<&2, String>, +seen: List<&2, String>, +requested: List<&2, String>) -> List<&2, String>:
  match names:
    case Nil{}: requested
    case Con{+name, rest}:
      requested_names(rest, seen, Bool.pick(List<&2, String>,
        {Words.long_name(name) && Bool.not(List.contains(~String, ~String.eq, seen, name)) : Bool},
        L.add_name(name, requested), requested))

def qualified_requests(names: List<&2, String>, +requested: List<&2, String>) -> List<&2, String>:
  match names:
    case Nil{}: requested
    case Con{+name, rest}: qualified_requests(rest,
      Bool.pick(List<&2, String>, Words.qualified_name(name), L.add_name(name, requested), requested))

def requested_lines(statements: List<&2, C.Statement>, +seen: List<&2, String>,
                    requested: List<&2, String>) -> List<&2, String>:
  match statements:
    case Nil{}: requested
    case Con{C.Statement{_, +left, +right}, rest}:
      requested_lines(rest, names_in(right, names_in(left, seen)),
        requested_names(names_in(left, Nil{}), seen, qualified_requests(names_in(right, Nil{}), requested)))

def requested_scopes(scopes: List<&2, C.Scope>, requested: List<&2, String>) -> List<&2, String>:
  match scopes:
    case Nil{}: requested
    case Con{C.Scope{statements}, rest}: requested_scopes(rest, requested_lines(statements, Nil{}, requested))

def resolve_tasks(names: List<&2, String>) -> List<&2, Task>:
  match names:
    case Nil{}: Nil{}
    case Con{name, rest}: Con{Resolve{name}, resolve_tasks(rest)}

def link_names(names: List<&2, String>, library: List<&2, Definition>) -> Result<&2, &2, String, List<&2, Definition>>:
  build(4096n, Plan{resolve_tasks(names), Nil{}, Nil{}, Nil{}}, library)

def first_line(statements: List<&2, C.Statement>) -> Nat:
  match statements:
    case Nil{}: 1n
    case Con{C.Statement{line, _, _}, _}: line

def shift_statements(statements: List<&2, C.Statement>, +offset: Nat) -> List<&2, C.Statement>:
  match statements:
    case Nil{}: Nil{}
    case Con{C.Statement{line, left, right}, rest}:
      Con{C.Statement{(line + offset : Nat), left, right}, shift_statements(rest, offset)}

type LinkedScopes is Data:
  LinkedScopes{scopes: List<&2, C.Scope>, added_lines: Nat}

def extend_scopes(result: Result<&2, &2, String, List<&2, Definition>>, +body: List<&2, C.Statement>,
                  scopes: List<&2, C.Scope>, +offset: Nat) -> Result<&2, &2, String, LinkedScopes>:
  match result:
    case Fail{message}: Fail{message}
    case Done{+defs}:
      +next = (offset + List.length(&2, Definition, defs) : Nat)
      +linked = List.append(&2, C.Statement, statements(defs, (first_line(body) + offset : Nat)), shift_statements(body, next))
      Done{LinkedScopes{Con{C.Scope{linked}, scopes}, next}}

def link_scopes(scopes: List<&2, C.Scope>, +library: List<&2, Definition>,
                pending: Result<&2, &2, String, LinkedScopes>) -> Result<&2, &2, String, List<&2, C.Scope>>:
  match scopes pending:
    case _ Fail{message}: Fail{message}
    case Nil{} Done{LinkedScopes{linked, _}}: Done{List.reverse(&2, C.Scope, linked)}
    case Con{C.Scope{+body}, rest} Done{LinkedScopes{linked, offset}}:
      link_scopes(rest, library, extend_scopes(link_names(requested_lines(body, Nil{}, Nil{}), library),
        body, linked, offset))

def link_document(scopes: List<&2, C.Scope>, library: List<&2, Definition>) -> Result<&2, &2, String, List<&2, C.Scope>>:
  link_scopes(scopes, library, Done{LinkedScopes{Nil{}, 0n}})

def scope_json(scopes: List<&2, C.Scope>, definitions: List<&2, Definition>) -> String:
  "{\"version\":1,\"scopes\":[" ++ C.scopes_json(scopes) ++ "],\"imports\":[" ++ sources(definitions) ++ "]}\n"
