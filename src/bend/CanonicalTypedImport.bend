# Read the elaborated terms attached to a typed N equality scope.
import Base
import ./CanonicalWords.bend as Words

type Scope is Data:
  Equality{left: String, right: String, origin: String, levels: String, statement: String}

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

def read_token(token: String, stack: Stack) -> Stack:
  match token:
    case SCon{Chr{110}, +number}: number_token(nonempty_digits(number), number, stack)
    case SCon{Chr{115}, codes}: text_token(codes, stack)
    case SCon{Chr{code}, SNil{}}: constructor(code, stack)
    case _: Invalid{}

def read_program(tokens: List<&2, String>, +stack: Stack) -> Stack:
  match tokens:
    case Nil{}: stack
    case Con{token, rest}: read_program(rest, read_token(token, stack))

def scope_from_stack(valid: Bool, stack: Stack, left: String, right: String) -> Maybe<&2, Scope>:
  match valid stack:
    case True{} Stack{Con{statement, Con{levels, Con{origin, Nil{}}}}}:
      Some{Equality{left, right, origin, levels, statement}}
    case _ _: None{}

def read(fields: List<&2, String>) -> Maybe<&2, Scope>:
  match fields:
    case Con{_, Con{"typed", Con{+left, Con{+right, Con{program, Nil{}}}}}}:
      scope_from_stack({Words.word_name(left) && Words.word_name(right) && Bool.not(String.eq(left, right)) : Bool},
        read_program(String.split(program, ' '), Stack{Nil{}}), left, right)
    case _: None{}

def scope_source(scope: Scope) -> String:
  match scope:
    case Equality{left, right, _, _, _}: "ε ↑ " ++ left ++ " ≅ ε ↑ " ++ right ++ "\n"

def declarations(scope: Scope, with_proof: Bool) -> String:
  match scope:
    case Equality{_, _, origin, levels, statement}:
      "open Lean Elab Command in\n" ++
      "set_option maxRecDepth 8192 in\n" ++
      "set_option maxHeartbeats 8000000 in\n" ++
      "run_cmd do\n" ++
      "  let origin : Name := " ++ origin ++ "\n" ++
      "  let levels : List Name := " ++ levels ++ "\n" ++
      "  let nEquality (u : Level) := mkApp3 (mkConst ``Eq [u])\n" ++
      "  let statement : Expr := " ++ statement ++ "\n" ++
      "  let here ← getCurrNamespace\n" ++
      "  liftTermElabM do\n" ++
      "    unless ← Meta.isProp statement do\n" ++
      "      throwError \"Expected a proposition in the N scope\"\n" ++
      "    addDecl (.defnDecl {\n" ++
      "      name := here ++ `Scope1.statement, levelParams := levels,\n" ++
      "      type := mkSort .zero, value := statement, hints := .abbrev, safety := .safe\n" ++
      "    })\n" ++
      "    if (← getEnv).contains origin then\n" ++
      "      let proof := mkConst origin (levels.map Level.param)\n" ++
      "      unless ← Meta.isDefEq (← Meta.inferType proof) statement do\n" ++
      "        throwError \"The reconstructed N scope differs from {origin}\"\n" ++
      "      addDecl (.thmDecl {\n" ++
      "        name := here ++ `Scope1.proves_equality, levelParams := levels,\n" ++
      "        type := statement, value := proof\n" ++
      "      })\n\n"
