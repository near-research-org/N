# Experimental typed proof files. Ordinary canonical N scopes keep their grammar.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./Canonical.bend as C
import ./CanonicalLean.bend as L

type Document is Data:
  Document{imports: List<&2, String>, source: String}


def identifier_tail(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{Chr{+cp}, rest}:
      {(L.ascii_letter(cp) || L.between(cp, 48, 57) || U32.is_eq(cp, 95)) && identifier_tail(rest) : Bool}

def identifier(s: String) -> Bool:
  match s:
    case SCon{Chr{cp}, rest}: Bool.and(L.ascii_letter(cp), identifier_tail(rest))
    case SNil{}: False{}

def char_text(cp: U32) -> String:
  SCon{Chr{cp}, SNil{}}


def separate(+cp: U32, +rest: String) -> String:
  +char = char_text(cp)
  Bool.pick(String, {U32.is_eq(cp, 40) || U32.is_eq(cp, 41) : Bool}, " " ++ char ++ " " ++ rest,
    Bool.pick(String, {U32.is_eq(cp, 9) || U32.is_eq(cp, 13) : Bool}, " " ++ rest, char ++ rest))

def space_parentheses(s: String) -> String:
  match s:
    case SNil{}: ""
    case SCon{Chr{cp}, rest}: separate(cp, space_parentheses(rest))

def skip_empty(tokens: List<&2, String>) -> List<&2, String>:
  match tokens:
    case Nil{}: Nil{}
    case Con{SNil{}, rest}: skip_empty(rest)
    case Con{word, rest}: Con{word, skip_empty(rest)}

def words(raw: String) -> List<&2, String>:
  skip_empty(String.split(space_parentheses(raw), ' '))

def exists_name(names: List<&2, String>, n: String) -> Bool:
  List.contains(~String, ~String.eq, names, n)

# The compiler exposes a small typed vocabulary. Lean elaborates arguments and
# keeps responsibility for checking all proof terms and theorem applications.
def library_atom(s: String) -> String:
  match s:
    case "natural": "Nat"
    case "point": "NProofTerms.Point"
    case "map": "NProofTerms.Map"
    case "linear": "NProofTerms.Linear"
    case "τ": "(1 : ℝ)"
    case "≅": "Eq"
    case "compose": "Function.comp"
    case "derivative": "HasFDerivAt"
    case "differentiate": "(fderiv ℝ)"
    case "as_linear": "ContinuousLinearMap.toLinearMap"
    case "matrix": "NProofTerms.matrix"
    case "det": "Matrix.det"
    case "multiply": "HMul.hMul"
    case "derivative_comp": "HasFDerivAt.comp"
    case "derivative_value": "HasFDerivAt.fderiv"
    case "as_linear_comp": "ContinuousLinearMap.toLinearMap_comp"
    case "matrix_comp": "NProofTerms.matrix_comp"
    case "det_mul": "Matrix.det_mul"
    case "one_mul": "one_mul"
    case _: ""

def qualified(parts: List<&2, String>, imports: List<&2, String>) -> String:
  match parts:
    case Con{+module, Con{+name, Nil{}}}:
      Bool.pick(String, Bool.and(exists_name(imports, module), identifier(name)), "NProof.m_" ++ module ++ ".n_" ++ name, "")
    case _: ""

def atom(+s: String, +locals: List<&2, String>, imports: List<&2, String>) -> String:
  +known = library_atom(s)
  Bool.pick(String, exists_name(locals, s), "v_" ++ s,
    Bool.pick(String, String.is_empty(known), qualified(String.split(s, '.'), imports), known))

type Expression is Data:
  Expression{text: String, tail: List<&2, String>}

def atom_result(token: String, +name: String, rest: List<&2, String>) -> Result<&2, &2, String, Expression>:
  match name:
    case SNil{}: Fail{"unknown or out-of-scope name '" ++ token ++ "'"}
    case _: Done{Expression{name, rest}}

def group_finish(error: String, body: String, rest: List<&2, String>) -> Result<&2, &2, String, Expression>:
  match error:
    case SNil{}: Done{Expression{body ++ ")", rest}}
    case _: Fail{"unknown or out-of-scope name '" ++ error ++ "'"}

def group(tokens: List<&2, String>, +locals: List<&2, String>, +imports: List<&2, String>,
          +depth: Nat, +body: String, +error: String) -> Result<&2, &2, String, Expression>:
  match tokens depth:
    case Nil{} _: Fail{"missing ')'"}
    case Con{")", rest} 1n: group_finish(error, body, rest)
    case Con{")", rest} 2n+d: group(rest, locals, imports, 1n+d, body ++ ")", error)
    case Con{"(", Con{")", _}} _: Fail{"empty application"}
    case Con{"(", rest} _: group(rest, locals, imports, 1n+depth, body ++ " (", error)
    case Con{+token, rest} _:
      +name = atom(token, locals, imports)
      group(rest, locals, imports, depth, body ++ " " ++ name,
        Bool.pick(String, {String.is_empty(error) && String.is_empty(name) : Bool}, token, error))

def expr(tokens: List<&2, String>, locals: List<&2, String>, imports: List<&2, String>) -> Result<&2, &2, String, Expression>:
  match tokens:
    case Con{"(", Con{")", _}}: Fail{"empty application"}
    case Con{"(", rest}: group(rest, locals, imports, 1n, "(", "")
    case Con{+token, rest}: atom_result(token, atom(token, locals, imports), rest)
    case Nil{}: Fail{"expected a term"}

type Stage is Data:
  Imports{}
  Given{}
  Steps{}
  Complete{}

type State is Data:
  State{stage: Stage, locals: List<&2, String>, imports: List<&2, String>, lean: String}


def declare(valid: Bool, name: String, locals: List<&2, String>, imports: List<&2, String>, lean: String, stage: Stage) -> Result<&2, &2, String, State>:
  match valid:
    case True{}: Done{State{stage, Con{name, locals}, imports, lean}}
    case False{}: Fail{"invalid or repeated local name '" ++ name ++ "'"}

def introduce(parsed: Result<&2, &2, String, Expression>, +locals: List<&2, String>, imports: List<&2, String>, lean: String, claim: Bool) -> Result<&2, &2, String, State>:
  match parsed claim:
    case Fail{message} _: Fail{message}
    case Done{Expression{type_text, Con{+name, Nil{}}}} False{}:
      declare({identifier(name) && Bool.not(exists_name(locals, name)) : Bool},
        name, locals, imports, lean ++ "\n    (v_" ++ name ++ " : " ++ type_text ++ ")", Given{})
    case Done{Expression{proof, Con{+name, Nil{}}}} True{}:
      declare({identifier(name) && Bool.not(exists_name(locals, name)) : Bool},
        name, locals, imports, lean ++ "  have v_" ++ name ++ " := " ++ proof ++ "\n", Steps{})
    case _ _: Fail{"expected a term followed by a new name"}

def goal_or_step(parsed: Result<&2, &2, String, Expression>, locals: List<&2, String>, imports: List<&2, String>, lean: String, action: String) -> Result<&2, &2, String, State>:
  match parsed:
    case Fail{message}: Fail{message}
    case Done{Expression{term, Nil{}}}:
      match action:
        case "then": Done{State{Steps{}, locals, imports, lean ++ " :\n    " ++ term ++ " := by\n"}}
        case "rewrite": Done{State{Steps{}, locals, imports, lean ++ "  rewrite [" ++ term ++ "]\n"}}
        case _: Done{State{Complete{}, locals, imports, lean ++ "  exact " ++ term ++ "\n"}}
    case _: Fail{"unexpected tokens after the term"}

def add_import(valid: Bool, name: String, locals: List<&2, String>, imports: List<&2, String>, lean: String) -> Result<&2, &2, String, State>:
  match valid:
    case True{}: Done{State{Imports{}, locals, Con{name, imports}, lean}}
    case False{}: Fail{"invalid or repeated proof module '" ++ name ++ "'"}

def start(valid: Bool, name: String, locals: List<&2, String>, imports: List<&2, String>) -> Result<&2, &2, String, State>:
  match valid:
    case True{}: Done{State{Given{}, locals, imports, "theorem n_" ++ name}}
    case False{}: Fail{"invalid theorem name"}

def command(state: State, tokens: List<&2, String>) -> Result<&2, &2, String, State>:
  match state tokens:
    case State{Imports{}, locals, +imports, lean} Con{"import", Con{+name, Nil{}}}:
      add_import({identifier(name) && Bool.not(exists_name(imports, name)) : Bool}, name, locals, imports, lean)
    case State{Imports{}, locals, imports, _} Con{"theorem", Con{+name, Nil{}}}:
      start(identifier(name), name, locals, imports)
    case State{Given{}, +locals, +imports, lean} Con{"given", rest}:
      introduce(expr(rest, locals, imports), locals, imports, lean, False{})
    case State{Given{}, +locals, +imports, lean} Con{"then", rest}:
      goal_or_step(expr(rest, locals, imports), locals, imports, lean, "then")
    case State{Steps{}, +locals, +imports, lean} Con{"have", rest}:
      introduce(expr(rest, locals, imports), locals, imports, lean, True{})
    case State{Steps{}, +locals, +imports, lean} Con{"rewrite", rest}:
      goal_or_step(expr(rest, locals, imports), locals, imports, lean, "rewrite")
    case State{Steps{}, +locals, +imports, lean} Con{"exact", rest}:
      goal_or_step(expr(rest, locals, imports), locals, imports, lean, "exact")
    case _ _: Fail{"unexpected line for the current proof scope"}

def line(tokens: List<&2, String>, state: State) -> Result<&2, &2, String, State>:
  match tokens:
    case Nil{}: Done{state}
    case _: command(state, tokens)

def finish(lines: List<&2, String>, +module: String, +index: Nat,
           progress: Result<&2, &2, String, State>) -> Result<&2, &2, String, Document>:
  match lines progress:
    case _ Fail{msg}: Fail{module ++ ":" ++ Nat.show(index) ++ ": " ++ msg}
    case Nil{} Done{State{Complete{}, _, imports, lean}}:
      +namespace = "NProof.m_" ++ module
      Done{Document{List.reverse(&2, String, imports), "namespace " ++ namespace ++ "\n" ++ lean ++ "end " ++ namespace ++ "\n\n"}}
    case Nil{} Done{_}: Fail{module ++ ": expected a complete theorem ending in exact"}
    case Con{raw, rest} Done{state}: finish(rest, module, 1n+index, line(words(raw), state))

def parse_utf(decoded: C.UTFState, module: String) -> Result<&2, &2, String, Document>:
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}:
      finish(String.lines(String.reverse(reversed)), module, 0n, Done{State{Imports{}, Nil{}, Nil{}, ""}})
    case _: Fail{module ++ ": input is not valid UTF-8"}

def parse(module: String, raw: Bytes.Bytes) -> Result<&2, &2, String, Document>:
  parse_utf(C.utf_go(Bytes.to_string(raw), C.UTF{True{}, 0, 0, 0, ""}), module)

def preamble() -> String:
  "import Mathlib\n\nnoncomputable section\n\nnamespace NProofTerms\n" ++
  "abbrev Point (n : ℕ) := Fin n → ℝ\n" ++
  "abbrev Map (n : ℕ) := Point n → Point n\n" ++
  "abbrev Linear (n : ℕ) := Point n →L[ℝ] Point n\n" ++
  "abbrev basis (n : ℕ) := Pi.basisFun ℝ (Fin n)\n" ++
  "abbrev matrix {n : ℕ} := LinearMap.toMatrix (basis n) (basis n)\n" ++
  "abbrev matrix_comp (n : ℕ) := LinearMap.toMatrix_comp (basis n) (basis n) (basis n)\n" ++
  "end NProofTerms\n\n"
