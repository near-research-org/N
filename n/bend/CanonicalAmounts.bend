# Positive scalar expressions in the Lean interchange format.
# Ordinary N source still uses only spin terms and scoped comparisons.
import Base

type Expr is Data:
  Symbol{name: String}
  Numeral{value: Nat}
  Add{left: Expr, right: Expr}
  Mul{left: Expr, right: Expr}
  Inv{value: Expr}
  Pow{base: Expr, exponent: Nat}

def digit(+cp: U32) -> Bool:
  {(48 <= cp : U32) && (cp <= 57 : U32) : Bool}

# Bend's immediate Nat holds up to 281474976710655. Check the next digit
# before performing arithmetic, including when checking a named amount.
def append_digit(valid: Bool, acc: Nat, cp: U32) -> Maybe<&2, Nat>:
  match valid:
    case True{}: Some{Nat.add(Nat.mul(acc, 10n), U32.to_nat(U32.sub(cp, 48)))}
    case False{}: None{}

def decimal(chars: String, acc: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match chars acc:
    case _ None{}: None{}
    case SNil{} Some{value}: Some{value}
    case SCon{Chr{+cp}, rest} Some{+value}:
      +limit = Nat.add(Nat.mul(2814749767n, 10000n), 1065n)
      decimal(rest, append_digit({digit(cp) && (Nat.is_lt(value, limit) ||
        (Nat.is_eq(value, limit) && U32.is_le(cp, 53))) : Bool}, value, cp))

def positive_number(n: Maybe<&2, Nat>) -> Maybe<&2, Expr>:
  match n:
    case Some{0n}: None{}
    case Some{1n}: Some{Symbol{"τ"}}
    case Some{1n+value}: Some{Numeral{1n+value}}
    case None{}: None{}

def read_atom(numeric: Bool, text: String) -> Maybe<&2, Expr>:
  match numeric:
    case True{}: positive_number(decimal(text, Some{0n}))
    case False{}: Some{Symbol{text}}

def atom(text: String) -> Maybe<&2, Expr>:
  match text:
    case "1": Some{Symbol{"τ"}}
    case "@": Some{Symbol{"ε"}}
    case SNil{}: None{}
    case SCon{Chr{+cp}, rest}: read_atom(digit(cp), SCon{Chr{cp}, rest})

def merge_product(left: Expr, right: Maybe<&2, Expr>) -> Maybe<&2, Expr>:
  match right:
    case Some{value}: Some{Mul{left, value}}
    case None{}: None{}

def prefixed(rest: List<&2, String>, current: Maybe<&2, Expr>) -> Maybe<&2, Expr>:
  match rest current:
    case Nil{} Some{value}: Some{value}
    case Con{head, tail} Some{left}: merge_product(left, prefixed(tail, atom(head)))
    case _ _: None{}

def legacy(tokens: List<&2, String>) -> Maybe<&2, Expr>:
  match tokens:
    case Nil{}: None{}
    case Con{head, tail}: prefixed(tail, atom(head))

def push(value: Maybe<&2, Expr>, stack: List<&2, Expr>) -> Maybe<&2, List<&2, Expr>>:
  match value:
    case Some{expr}: Some{Con{expr, stack}}
    case None{}: None{}

def exponent(value: Maybe<&2, Nat>, base: Expr, stack: List<&2, Expr>) -> Maybe<&2, List<&2, Expr>>:
  match value:
    case Some{n}: Some{Con{Pow{base, n}, stack}}
    case None{}: None{}

def stack_step(token: String, stack: List<&2, Expr>) -> Maybe<&2, List<&2, Expr>>:
  match token stack:
    case "+" Con{right, Con{left, rest}}: Some{Con{Add{left, right}, rest}}
    case "*" Con{right, Con{left, rest}}: Some{Con{Mul{left, right}, rest}}
    case "!" Con{value, rest}: Some{Con{Inv{value}, rest}}
    case SCon{Chr{94}, SCon{first, digits}} Con{base, rest}: exponent(decimal(SCon{first, digits}, Some{0n}), base, rest)
    case _ _: push(atom(token), stack)

def decode_tokens(tokens: List<&2, String>, current: Maybe<&2, List<&2, Expr>>) -> Maybe<&2, Expr>:
  match tokens current:
    case Nil{} Some{Con{result, Nil{}}}: Some{result}
    case Con{token, rest} Some{stack}: decode_tokens(rest, stack_step(token, stack))
    case _ _: None{}

def decode_postfix(postfix: Bool, text: String) -> Maybe<&2, Expr>:
  match postfix:
    case True{}: decode_tokens(String.split(text, '.'), Some{Nil{}})
    case False{}: legacy(String.split(text, '*'))

def decode(+text: String) -> Maybe<&2, Expr>:
  decode_postfix(String.contains(text, "."), text)

def validated(expr: Expr) -> Bool:
  match expr:
    case Symbol{SCon{Chr{+cp}, SNil{}}}:
      {((65 <= cp : U32) && (cp <= 90 : U32)) || ((97 <= cp : U32) && (cp <= 122 : U32)) ||
        U32.is_eq(cp, 949) || U32.is_eq(cp, 964) : Bool}
    case Symbol{_}: False{}
    case Add{left, right}: {validated(left) && validated(right) : Bool}
    case Mul{left, right}: {validated(left) && validated(right) : Bool}
    case Inv{value}: validated(value)
    case Pow{base, _}: validated(base)
    case Numeral{_}: True{}

def decode_name(parsed: Maybe<&2, Expr>, text: String) -> Maybe<&2, String>:
  match parsed:
    case Some{Symbol{+symbol}}:
      Bool.pick(Maybe<&2, String>, validated(Symbol{symbol}), Some{symbol}, None{})
    case Some{expr}: Bool.pick(Maybe<&2, String>, validated(expr), Some{text}, None{})
    case None{}: None{}

def import_size(+text: String) -> Maybe<&2, String>:
  decode_name(decode(text), text)

def compound_expr(expr: Maybe<&2, Expr>) -> Bool:
  match expr:
    case Some{Symbol{_}}: False{}
    case Some{_}: True{}
    case None{}: False{}

def compound(text: String) -> Bool:
  compound_expr(decode(text))

def value_or_symbol(parsed: Maybe<&2, Expr>, text: String) -> Expr:
  match parsed:
    case Some{expr}: expr
    case None{}: Symbol{text}

def value(+text: String) -> Expr:
  value_or_symbol(decode(text), text)

def multiply(left: Expr, right: Expr) -> Expr:
  match left right:
    case Symbol{"τ"} _: right
    case _ Symbol{"τ"}: left
    case _ _: Mul{left, right}

def normalize(expr: Expr) -> Expr:
  match expr:
    case Mul{a, b}: multiply(normalize(a), normalize(b))
    case Add{a, b}: Add{normalize(a), normalize(b)}
    case Inv{value}: Inv{normalize(value)}
    case Pow{base, exponent}: Pow{normalize(base), exponent}
    case _: expr

def encode(expr: Expr) -> String:
  match expr:
    case Symbol{name}: name
    case Numeral{n}: Nat.show(n)
    case Add{a, b}: encode(a) ++ "." ++ encode(b) ++ ".+"
    case Mul{a, b}: encode(a) ++ "." ++ encode(b) ++ ".*"
    case Inv{value}: encode(value) ++ ".!"
    case Pow{base, exponent}: encode(base) ++ ".^" ++ Nat.show(exponent)

def symbols(expr: Expr, rest: List<&2, String>) -> List<&2, String>:
  match expr:
    case Symbol{name}: Con{name, rest}
    case Numeral{_}: rest
    case Add{a, b}: symbols(a, symbols(b, rest))
    case Mul{a, b}: symbols(a, symbols(b, rest))
    case Inv{value}: symbols(value, rest)
    case Pow{base, _}: symbols(base, rest)
