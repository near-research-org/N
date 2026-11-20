# Read the elaborated terms attached to a typed N equality scope.
import Base
import ./CanonicalWords.bend as Words
import ./CanonicalAmounts.bend as Amounts

type Scope is Data:
  Comparison{source: String, proof_name: String, origin: String, levels: String, nodes: String, statement: String}

type Stack is Data:
  Stack{values: List<&2, String>}
  Invalid{}

def apply_node(+constructor: String, arity: Nat, stack: Stack, args: List<&2, String>) -> Stack:
  match arity stack:
    case 0n Stack{rest}:
      Stack{Con{"(" ++ constructor ++ String.join(args, "") ++ ")", rest}}
    case 1n+remaining Stack{Con{value, rest}}:
      apply_node(constructor, remaining, Stack{rest}, Con{" " ++ value, args})
    case _ _: Invalid{}

def digits(text: String) -> Bool:
  match text:
    case SNil{}: True{}
    case SCon{Chr{+cp}, rest}: {(48 <= cp : U32) && (cp <= 57 : U32) && digits(rest) : Bool}

def nonempty_digits(+text: String) -> Bool:
  {Bool.not(String.is_empty(text)) && digits(text) : Bool}

def text_chars(codes: List<&2, String>) -> Bool:
  match codes:
    case Nil{}: True{}
    case Con{cp, tail}: {nonempty_digits(cp) && text_chars(tail) : Bool}

def show_char(cp: String) -> String:
  "(Char.ofNat " ++ cp ++ ")"

def show_chars(codes: List<&2, String>) -> List<&2, String>:
  match codes:
    case Nil{}: Nil{}
    case Con{cp, rest}: Con{show_char(cp), show_chars(rest)}

def text_value(valid: Bool, values: List<&2, String>, stack: Stack) -> Stack:
  match valid stack:
    case True{} Stack{rest}:
      Stack{Con{"(String.ofList [" ++ String.join(show_chars(values), ", ") ++ "])", rest}}
    case _ _: Invalid{}

def text_token(+codes: String, stack: Stack) -> Stack:
  +values = Bool.pick(List<&2, String>, String.is_empty(codes), Nil{}, String.split(codes, ','))
  text_value(text_chars(values), values, stack)

def number_token(valid: Bool, value: String, stack: Stack) -> Stack:
  match valid stack:
    case True{} Stack{rest}: Stack{Con{value, rest}}
    case _ _: Invalid{}

# Constructor opcodes A through Z and [ match TypedExtract.lean.
type Operation is Data:
  Operation{target: String, arity: Nat}

def constructors() -> List<&2, Operation>:
  [
    Operation{"Lean.Name.anonymous", 0n},
    Operation{"Lean.Name.str", 2n},
    Operation{"Lean.Name.num", 2n},
    Operation{"Lean.Level.zero", 0n},
    Operation{"Lean.Level.succ", 1n},
    Operation{"Lean.Level.max", 2n},
    Operation{"Lean.Level.imax", 2n},
    Operation{"Lean.Level.param", 1n},
    Operation{"List.nil", 0n},
    Operation{"List.cons", 2n},
    Operation{"Lean.BinderInfo.default", 0n},
    Operation{"Lean.BinderInfo.implicit", 0n},
    Operation{"Lean.BinderInfo.strictImplicit", 0n},
    Operation{"Lean.BinderInfo.instImplicit", 0n},
    Operation{"true", 0n},
    Operation{"false", 0n},
    Operation{"Lean.Expr.bvar", 1n},
    Operation{"Lean.Expr.sort", 1n},
    Operation{"Lean.Expr.const", 2n},
    Operation{"Lean.Expr.app", 2n},
    Operation{"nEquality", 4n},
    Operation{"Lean.Expr.lam", 4n},
    Operation{"Lean.Expr.forallE", 4n},
    Operation{"Lean.Expr.letE", 5n},
    Operation{"Lean.mkNatLit", 1n},
    Operation{"Lean.mkStrLit", 1n},
    Operation{"Lean.Expr.proj", 3n}
  ]

def constructor_at(ops: List<&2, Operation>, index: U32, stack: Stack) -> Stack:
  match ops index:
    case Con{Operation{name, arity}, _} 0: apply_node(name, arity, stack, Nil{})
    case Con{_, rest} _:
      constructor_at(rest, (index - 1 : U32), stack)
    case _ _: Invalid{}

def constructor(+code: U32, stack: Stack) -> Stack:
  constructor_at(constructors(), (code - 65 : U32), stack)

def reference(index: Maybe<&2, Nat>, limit: Nat, stack: Stack) -> Stack:
  match index:
    case Some{+n}: number_token(Nat.is_lt(n, limit), "node" ++ Nat.show(n), stack)
    case None{}: Invalid{}

def read_token(token: String, stack: Stack, limit: Nat) -> Stack:
  match token:
    case SCon{Chr{35}, SCon{first, rest}}: reference(Amounts.decimal(SCon{first, rest}, Some{0n}), limit, stack)
    case "l": apply_node("nExists", 5n, stack, Nil{})
    case "j": apply_node("nConjunction", 2n, stack, Nil{})
    case "k": apply_node("nDisjunction", 2n, stack, Nil{})
    case "i": apply_node("nEquivalence", 2n, stack, Nil{})
    case SCon{Chr{110}, +number}: number_token(nonempty_digits(number), number, stack)
    case SCon{Chr{115}, codes}: text_token(codes, stack)
    case SCon{Chr{code}, SNil{}}: constructor(code, stack)
    case _: Invalid{}

def read_program(tokens: List<&2, String>, +stack: Stack, +limit: Nat) -> Stack:
  match tokens:
    case Nil{}: stack
    case Con{token, rest}: read_program(rest, read_token(token, stack, limit), limit)

def comparison_text(valid: Bool, equivalence: Bool, +left: String, +right: String) -> Maybe<&2, String>:
  match valid:
    case False{}: None{}
    case True{}: Some{"ε ↑ " ++ left ++ " ≅ ε ↑ " ++ right ++ "\n" ++
      Bool.pick(String, equivalence, "\nε ↑ " ++ right ++ " ≅ ε ↑ " ++ left ++ "\n", "")}

def checked_line(equivalence: Bool, +left: String, +right: String) -> Maybe<&2, String>:
  comparison_text({Words.word_name(left) && Words.word_name(right) && Bool.not(String.eq(left, right)) : Bool},
    equivalence, left, right)

def contradiction(candidate: Maybe<&2, String>) -> Maybe<&2, String>:
  match candidate:
    case Some{given}: Some{given ++ "ε ↑ Contradiction ≅ ε ↑ False\n"}
    case None{}: None{}

def order_label(mark: String) -> String:
  match mark:
    case "lt": "Less"
    case "le": "LessOrEqual"
    case "gt": "Greater"
    case "ge": "GreaterOrEqual"
    case _: ""

def ordered(+mark: String, +left: String, +right: String) -> Maybe<&2, String>:
  +label = order_label(mark)
  comparison_text({Bool.not(String.is_empty(label)) && Words.word_name(left) && Words.word_name(right) : Bool},
    False{}, label ++ "_" ++ left ++ "_" ++ right, "Holds")

def assertion(kind: String, left: String, right: String) -> Maybe<&2, String>:
  match kind:
    case "e": checked_line(False{}, left, right)
    case "i": checked_line(True{}, left, right)
    case mark: ordered(mark, left, right)

def leaf(fields: List<&2, String>) -> Maybe<&2, String>:
  match fields:
    case Con{"n", Con{kind, Con{x, Con{y, Nil{}}}}}: contradiction(assertion(kind, x, y))
    case Con{kind, Con{x, Con{y, Nil{}}}}: assertion(kind, x, y)
    case _: None{}

def combine(first: Maybe<&2, String>, rest: Maybe<&2, String>) -> Maybe<&2, String>:
  match first rest:
    case Some{x} Some{y}: Some{x ++ "\n" ++ y}
    case _ _: None{}

def compound(leaves: List<&2, String>) -> Maybe<&2, String>:
  match leaves:
    case Con{first, Nil{}}: leaf(String.split(first, ','))
    case Con{first, rest}: combine(leaf(String.split(first, ',')), compound(rest))
    case _: None{}

def scope_from_stack(source: Maybe<&2, String>, proof_name: String, stack: Stack, nodes: String) -> Maybe<&2, Scope>:
  match source stack:
    case Some{text} Stack{Con{statement, Con{levels, Con{origin, Nil{}}}}}:
      Some{Comparison{text, proof_name, origin, levels, nodes, statement}}
    case _ _: None{}

def repeats_operand(reversed: List<&2, String>) -> Bool:
  match reversed:
    case Con{"U", Con{a, Con{b, Con{"#0", _}}}}: String.eq(a, b)
    case _: False{}

def atomic_line(iff: Bool, +left: String, +right: String, +tokens: List<&2, String>) -> Maybe<&2, String>:
  # A shared caption may represent both sides when the packed equality
  # actually references the very same stored operand twice.
  +root = String.join(tokens, " ")
  +same_operand = {String.starts_with(root, "A I ") && repeats_operand(List.reverse(&2, String, tokens)) : Bool}
  comparison_text({Words.word_name(left) && Words.word_name(right) &&
    (Bool.not(String.eq(left, right)) || same_operand) : Bool}, iff, left, right)

def assemble(left: String, right: String, +tokens: List<&2, String>, stack: Stack, nodes: String) -> Maybe<&2, Scope>:
  match right:
    case "order": scope_from_stack(leaf(String.split(left, ',')), "proves_order", stack, nodes)
    case "contradiction": scope_from_stack(leaf(String.split(left, ',')), "proves_contradiction", stack, nodes)
    case "exists": scope_from_stack(compound(String.split(left, ';')), "proves_exists", stack, nodes)
    case "and": scope_from_stack(compound(String.split(left, ';')), "proves_and", stack, nodes)
    case "or": scope_from_stack(compound(String.split(left, ';')), "proves_or", stack, nodes)
    case _:
      +iff = List.contains(~String, ~String.eq, tokens, "i")
      scope_from_stack(atomic_line(iff, left, right, tokens), Bool.pick(String, iff, "proves_iff", "proves_equality"), stack, nodes)

# Packed rows intern repeated Lean subterms. Emit each once, and allow a
# reference only to a preceding node in this row.
def node_line(result: Stack, index: Nat, lines: List<&2, String>) -> Maybe<&2, List<&2, String>>:
  match result:
    case Stack{Con{expr, Nil{}}}: Some{Con{"  let node" ++ Nat.show(index) ++ " : Expr := " ++ expr ++ "\n", lines}}
    case _: None{}

def packed_nodes(rows: List<&2, String>, +index: Nat, nodes: Maybe<&2, List<&2, String>>,
                 left: String, right: String) -> Maybe<&2, Scope>:
  match rows nodes:
    case Con{root, Nil{}} Some{lines}:
      +tokens = String.split(root, ' ')
      assemble(left, right, tokens, read_program(tokens, Stack{Nil{}}, index),
        String.join(List.reverse(&2, String, lines), ""))
    case Con{node, rest} Some{lines}:
      packed_nodes(rest, 1n+index, node_line(read_program(String.split(node, ' '), Stack{Nil{}}, index), index, lines),
        left, right)
    case _ _: None{}

def read_program_scope(left: String, right: String, +program: String) -> Maybe<&2, Scope>:
  match program:
    case SCon{Chr{126}, packed}: packed_nodes(String.split(packed, '|'), 0n, Some{Nil{}}, left, right)
    case _:
      +tokens = String.split(program, ' ')
      assemble(left, right, tokens, read_program(tokens, Stack{Nil{}}, 0n), "")

def read(fields: List<&2, String>) -> Maybe<&2, Scope>:
  match fields:
    case Con{_, Con{"typed", Con{left, Con{right, Con{program, _}}}}}: read_program_scope(left, right, program)
    case _: None{}

def scope_source(scope: Scope) -> String:
  match scope:
    case Comparison{text, _, _, _, _, _}: text

def declarations(scope: Scope, with_proof: Bool) -> String:
  match scope:
    case Comparison{_, proof_name, origin, levels, nodes, statement}:
      "open Lean Elab Command in\n" ++
      "set_option maxRecDepth 8192 in\n" ++
      "set_option maxHeartbeats 8000000 in\n" ++
      "run_cmd do\n" ++
      "  let origin : Name := " ++ origin ++ "\n" ++
      "  let levels : List Name := " ++ levels ++ "\n" ++
      "  let nEquality (u : Level) := mkApp3 (mkConst ``Eq [u])\n" ++
      "  let nEquivalence := mkApp2 (mkConst ``Iff)\n" ++
      "  let nConjunction := mkApp2 (mkConst ``And)\n" ++
      "  let nExists (u : Level) (n : Name) (d b : Expr) (i : BinderInfo) := mkApp2 (mkConst ``Exists [u]) d (.lam n d b i)\n" ++
      "  let nDisjunction := mkApp2 (mkConst ``Or)\n" ++
      nodes ++ "  let statement : Expr := " ++ statement ++ "\n" ++
      "  let here ← getCurrNamespace\n" ++
      "  liftTermElabM do\n" ++
      "    unless ← Meta.isProp statement do\n" ++
      "      throwError \"Expected a proposition in the N scope\"\n" ++
      "    addDecl (.defnDecl {\n" ++
      "      name := here ++ `Scope1.statement, levelParams := levels,\n" ++
      "      type := mkSort .zero, value := statement, hints := .abbrev, safety := .safe\n" ++
      "    })\n" ++
      "    if let .str _ \"eq_def\" := origin then executeReservedNameAction origin\n" ++
      "    if (← getEnv).contains origin then\n" ++
      "      let proof := mkConst origin (levels.map Level.param)\n" ++
      "      if (← Meta.inferType proof) == mkSort .zero then\n" ++
      "        unless ← Meta.isDefEq proof statement do\n" ++
      "          throwError \"The reconstructed N scope differs from {origin}\"\n" ++
      "        return\n" ++
      "      unless ← Meta.isDefEq (← Meta.inferType proof) statement do\n" ++
      "        throwError \"The reconstructed N scope differs from {origin}\"\n" ++
      Bool.pick(String, with_proof,
        "      addDecl (.thmDecl {\n" ++
        "        name := here ++ `Scope1." ++ proof_name ++ ", levelParams := levels,\n" ++
        "        type := statement, value := proof\n" ++
        "      })\n\n", "")
