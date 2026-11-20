# Lower verified source formulas to the shared typed N importer. The Lean
# elaborator supplies the same bound-variable and constant identities as Mathlib.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./main.bend as CLI
import ./CanonicalTypedImport.bend as Typed

type Formula is Data:
  F{text: String, comparison: Bool}
  Bad{}

def unary(op: String, value: Formula) -> Formula:
  match op value:
    case "not" F{x, _}: F{"(¬ " ++ x ++ ")", False{}}
    case "succ" F{x, _}: F{"(Nat.succ " ++ x ++ ")", False{}}
    case _ _: Bad{}

def infix_symbol(op: String) -> String:
  match op:
    case "imp": "→"
    case "iff": "↔"
    case "and": "∧"
    case "or": "∨"
    case "eq": "="
    case "le": "≤"
    case "lt": "<"
    case "add": "+"
    case "mul": "*"
    case "sub": "-"
    case "pow": "^"
    case _: ""

def combine(+op: String, symbol: String, left: Formula, right: Formula) -> Formula:
  match symbol left right:
    case SNil{} _ _: Bad{}
    case sym F{x, a} F{y, +b}:
      +is_pair = {String.eq(op, "and") || String.eq(op, "or") : Bool}
      F{"(" ++ x ++ " " ++ sym ++ " " ++ y ++ ")",
        {(String.eq(op, "iff") || String.eq(op, "eq")) ||
          ((String.eq(op, "imp") && b) || (is_pair && (a && b))) : Bool}}
    case _ _ _: Bad{}

def binary(+op: String, left: Formula, right: Formula) -> Formula:
  combine(op, infix_symbol(op), left, right)

def bind(valid: Bool, index: String, ty: String, body: Formula) -> Formula:
  match valid body:
    case True{} F{text, known}: F{"(∀ (v" ++ index ++ " : " ++ ty ++ "), " ++ text ++ ")", known}
    case _ _: Bad{}

def variable(valid: Bool, index: String) -> Formula:
  match valid:
    case True{}: F{"v" ++ index, False{}}
    case False{}: Bad{}

def step(token: String, stack: List<&2, Formula>) -> List<&2, Formula>:
  match token stack:
    case "true" rest: Con{F{"True", False{}}, rest}
    case "false" rest: Con{F{"False", False{}}, rest}
    case "zero" rest: Con{F{"(0 : Nat)", False{}}, rest}
    case "not" Con{x, xs}: Con{unary("not", x), xs}
    case "succ" Con{x, xs}: Con{unary("succ", x), xs}
    case SCon{Chr{118}, +i} xs: Con{variable(Typed.nonempty_digits(i), i), xs}
    case SCon{Chr{80}, +i} Con{x, xs}: Con{bind(Typed.nonempty_digits(i), i, "Prop", x), xs}
    case SCon{Chr{78}, +i} Con{x, xs}: Con{bind(Typed.nonempty_digits(i), i, "Nat", x), xs}
    case op Con{y, Con{x, xs}}: Con{binary(op, x, y), xs}
    case _ _: [Bad{}]

def postfix(tokens: List<&2, String>, stack: List<&2, Formula>) -> Formula:
  match tokens stack:
    case Nil{} Con{x, Nil{}}: x
    case Con{word, rest} xs: postfix(rest, step(word, xs))
    case _ _: Bad{}

# set.mm uses fully parenthesized binary connectives and prefix negation.
type Parsed is Data:
  Parsed{value: Formula, rest: List<&2, String>}
  Invalid{}

def mm_op(token: String) -> String:
  match token:
    case "->": "imp"
    case "<->": "iff"
    case "/\\": "and"
    case "\\/": "or"
    case _: ""

def mm_var(+name: String, names: List<&2, String>, +index: Nat) -> Formula:
  match names:
    case Nil{}: Bad{}
    case Con{first, rest}:
      Bool.pick(Formula, String.eq(name, first), F{"v" ++ Nat.show(index), False{}}, mm_var(name, rest, 1n+index))

def mm_closed(op: String, left: Formula, parsed: Parsed) -> Parsed:
  match parsed:
    case Parsed{right, Con{")", rest}}: Parsed{binary(op, left, right), rest}
    case _: Invalid{}

def mm_right(parsed: Parsed, +names: List<&2, String>) -> Parsed:
  match parsed:
    case Parsed{left, Con{op, rest}}: mm_closed(mm_op(op), left, mm_parse(rest, names))
    case _: Invalid{}

def mm_neg(parsed: Parsed) -> Parsed:
  match parsed:
    case Parsed{x, rest}: Parsed{unary("not", x), rest}
    case Invalid{}: Invalid{}

def mm_parse(tokens: List<&2, String>, +names: List<&2, String>) -> Parsed:
  match tokens:
    case Nil{}: Invalid{}
    case Con{"(", rest}: mm_right(mm_parse(rest, names), names)
    case Con{"-.", rest}: mm_neg(mm_parse(rest, names))
    case Con{"T.", rest}: Parsed{F{"True", False{}}, rest}
    case Con{"F.", rest}: Parsed{F{"False", False{}}, rest}
    case Con{name, rest}: Parsed{mm_var(name, names, 0n), rest}

def complete(parsed: Parsed) -> Formula:
  match parsed:
    case Parsed{f, Nil{}}: f
    case _: Bad{}

def mm_hypotheses(lines: List<&2, String>, +names: List<&2, String>) -> Formula:
  match lines:
    case Con{last, Nil{}}: complete(mm_parse(String.split(last, ' '), names))
    case Con{line, rest}: binary("imp", complete(mm_parse(String.split(line, ' '), names)), mm_hypotheses(rest, names))
    case Nil{}: Bad{}

def mm_binders(names: List<&2, String>, +index: Nat, body: Formula) -> Formula:
  match names:
    case Nil{}: body
    case Con{_, rest}: bind(True{}, Nat.show(index), "Prop", mm_binders(rest, 1n+index, body))

def translate(system: String, fields: List<&2, String>) -> Formula:
  match system fields:
    case "isabelle" Con{formula, Nil{}}: postfix(String.split(formula, ' '), Nil{})
    case "rocq" Con{formula, Nil{}}: postfix(String.split(formula, ' '), Nil{})
    case "metamath" Con{vars, lines}:
      +names = Bool.pick(List<&2, String>, String.is_empty(vars), Nil{}, String.split(vars, ' '))
      mm_binders(names, 0n, mm_hypotheses(lines, names))
    case _ _: Bad{}

def result(name: String, formula: Formula) -> String:
  match formula:
    case F{text, True{}}: name ++ "\t" ++ text ++ "\n"
    case _: ""

def row(system: String, fields: List<&2, String>) -> String:
  match fields:
    case Con{name, rest}: result(name, translate(system, rest))
    case Nil{}: ""

def convert(lines: List<&2, String>, +system: String) -> String:
  match lines:
    case Nil{}: ""
    case Con{line, rest}: row(system, String.split(line, '\t')) ++ convert(rest, system)

def run(args: List<String>) -> IO(Unit):
  match args:
    case Con{system, Con{input, Con{output, Nil{}}}}:
      do IO<Unit>:
        bytes : Bytes.Bytes <- CLI.read_all_bytes(input)
        CLI.write_all(output, convert(String.lines(Bytes.to_string(bytes)), system))
    case _: IO.die(Unit, 2, "expected prover, input records, output formulas")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    run(args)
