# Automatic resolution for closed N amount definitions.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./Canonical.bend as C
import ./CanonicalLean.bend as L
import ./UnicodeLetters.bend as Letters

type Turn is Data:
  Turn{amount: String, forward: Bool}

type Definition is Data:
  Definition{file: String, name: String, given: List<&2, Turn>, copies: Nat}

type Side is Data:
  Side{turns: List<&2, Turn>}
  BadSide{}

def word_tail(name: String) -> Bool:
  match name:
    case SNil{}: True{}
    case SCon{Chr{+cp}, rest}:
      {(L.ascii_letter(cp) || L.between(cp, 48, 57) || U32.is_eq(cp, 95)) && word_tail(rest) : Bool}

def word_name(name: String) -> Bool:
  match name:
    case SCon{Chr{cp}, rest}: Bool.and(L.ascii_letter(cp), word_tail(rest))
    case SNil{}: False{}

def long_name(name: String) -> Bool:
  Nat.is_gt(String.length(name), 1n)

def valid_amount(+name: String) -> Bool:
  match name:
    case "ε": False{}
    case SCon{Chr{cp}, SNil{}}: Letters.is_letter(cp)
    case _: word_name(name)

def delimit(+cp: U32, +tail: String) -> String:
  +ch = Char.show(Chr{cp})
  +line_space = {U32.is_eq(cp, 9) || U32.is_eq(cp, 10) || U32.is_eq(cp, 13) : Bool}
  +symbol = {U32.is_eq(cp, 949) || U32.is_eq(cp, 8593) || U32.is_eq(cp, 8595) : Bool}
  Bool.pick(String, line_space, " " ++ tail,
    Bool.pick(String, symbol, " " ++ ch ++ " " ++ tail, ch ++ tail))

def separate(input: String) -> String:
  match input:
    case SNil{}: ""
    case SCon{Chr{cp}, rest}: delimit(cp, separate(rest))

def read_side(tokens: List<&2, String>, reversed: List<&2, Turn>, valid: Bool) -> Side:
  match tokens valid:
    case _ False{}: BadSide{}
    case Nil{} True{}: Side{List.reverse(&2, Turn, reversed)}
    case Con{"ε", Con{+arrow, Con{+name, rest}}} True{}:
      read_side(rest, Con{Turn{name, String.eq(arrow, "↑")}, reversed},
        {valid_amount(name) && (String.eq(arrow, "↑") || String.eq(arrow, "↓")) : Bool})
    case _ _: BadSide{}

def parse_side(text: String) -> Side:
  read_side(List.filter(~String, ~(s => Bool.not(String.is_empty(s))), String.split(separate(text), ' ')), Nil{}, True{})

def is_repeat(turn: Turn, name: String) -> Bool:
  match turn:
    case Turn{amount, forward}: Bool.and(forward, String.eq(amount, name))

def all_repeat(turns: List<&2, Turn>, +name: String) -> Bool:
  match turns:
    case Nil{}: True{}
    case Con{turn, rest}: Bool.and(is_repeat(turn, name), all_repeat(rest, name))

def new_definition(valid: Bool, file: String, name: String, left: List<&2, Turn>,
                   count: Nat) -> Result<&2, &2, String, Definition>:
  match valid:
    case True{}: Done{Definition{file, name, left, count}}
    case False{}: Fail{file ++ ": expected one new amount on the right, with forward spins"}

def comparison(left: Side, right: Side, file: String) -> Result<&2, &2, String, Definition>:
  match left right:
    case Side{Con{first, rest}} Side{Con{Turn{+name, forward}, +more}}:
      new_definition({forward && Bool.not(String.eq(name, "τ")) &&
        all_repeat(more, name) : Bool},
        file, name, Con{first, rest}, 1n+List.length(&2, Turn, more))
    case _ _: Fail{file ++ ": expected nonempty sides made of ε spins"}

def parse_parts(parts: List<&2, String>, file: String) -> Result<&2, &2, String, Definition>:
  match parts:
    case Con{left, Con{right, Nil{}}}: comparison(parse_side(left), parse_side(right), file)
    case _: Fail{file ++ ": expected a single ≅ comparison"}

def parse_line(lines: List<&2, String>, file: String) -> Result<&2, &2, String, Definition>:
  match lines:
    case Con{line, Nil{}}: parse_parts(String.split(line, '≅'), file)
    case _: Fail{file ++ ": a named amount definition needs one comparison on one line"}

def parse_utf(decoded: C.UTFState, file: String) -> Result<&2, &2, String, Definition>:
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}: parse_line(List.filter(~String, ~(s => Bool.not(String.is_empty(String.trim(s)))),
        String.lines(String.reverse(reversed))), file)
    case _: Fail{file ++ ": input is not valid UTF-8"}

def parse(raw: Bytes.Bytes, file: String) -> Result<&2, &2, String, Definition>:
  parse_utf(C.utf_go(Bytes.to_string(raw), C.UTF{True{}, 0, 0, 0, ""}), file)

def words_in(turns: List<&2, Turn>) -> Bool:
  match turns:
    case Nil{}: False{}
    case Con{Turn{name, _}, rest}: Bool.or(long_name(name), words_in(rest))

def uses_words(definition: Definition) -> Bool:
  match definition:
    case Definition{_, name, left, _}: Bool.or(long_name(name), words_in(left))

def exports_word(definition: Definition) -> Bool:
  match definition:
    case Definition{_, name, _, _}: long_name(name)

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
