# Decode the exact typed scope wire format into search terms. Lean still
# receives and checks the original expressions when replaying a derivation.
import Base
import ./CanonicalAmounts.bend as Amounts

type Expr is Data:
  Atom{value: String}
  Index{index: Nat}
  ApplyExpr{fn: Expr, arg: Expr}
  Binder{kind: String, domain: Expr, body: Expr}

def codepoint(value: Maybe<&2, Nat>) -> String:
  match value:
    case Some{n}: SCon{Chr{U32.from_nat(n)}, SNil{}}
    case None{}: ""

def chars(codes: List<&2, String>) -> String:
  match codes:
    case Nil{}: ""
    case Con{code, rest}: codepoint(Amounts.decimal(code, Some{0n})) ++ chars(rest)

def hex_digit(+x: U32) -> Char:
  Chr{U32.add(x, Bool.pick(U32, U32.is_lt(x, 10), 48, 55))}

def escaped_byte(+x: U32) -> String:
  SCon{Chr{37}, SCon{hex_digit(U32.div(x, 16)), SCon{hex_digit(U32.mod(x, 16)), SNil{}}}}

def between(+x: U32, l: U32, r: U32) -> Bool:
  {(l <= x : U32) && (x <= r : U32) : Bool}

def unreserved(+x: U32) -> Bool:
  {between(x, 48, 57) || between(x, 65, 90) || between(x, 97, 122) ||
    U32.is_eq(x, 45) || U32.is_eq(x, 46) || U32.is_eq(x, 95) || U32.is_eq(x, 126) : Bool}

def continuation(x: U32) -> String:
  escaped_byte(U32.add(128, U32.mod(x, 64)))

def escaped_code(one: Bool, two: Bool, three: Bool, four: Bool, +x: U32) -> String:
  match one two three four:
    case True{} _ _ _: SCon{Chr{x}, SNil{}}
    case _ True{} _ _: escaped_byte(x)
    case _ _ True{} _: escaped_byte(U32.add(192, U32.div(x, 64))) ++ continuation(x)
    case _ _ _ True{}: escaped_byte(U32.add(224, U32.div(x, 4096))) ++ continuation(U32.div(x, 64)) ++ continuation(x)
    case _ _ _ _: escaped_byte(U32.add(240, U32.div(x, 262144))) ++ continuation(U32.div(x, 4096)) ++ continuation(U32.div(x, 64)) ++ continuation(x)

def escape_char(+x: U32) -> String:
  escaped_code(unreserved(x), (x < 128 : U32), (x < 2048 : U32), (x < 65536 : U32), x)

def escaped(value: String) -> String:
  match value:
    case SNil{}: ""
    case SCon{Chr{x}, rest}: escape_char(x) ++ escaped(rest)

def node(nodes: List<&2, Expr>, index: Nat) -> Maybe<&2, Expr>:
  match nodes index:
    case Con{e, _} 0n: Some{e}
    case Con{_, rest} 1n+i: node(rest, i)
    case _ _: None{}

def push(value: Maybe<&2, Expr>, stack: List<&2, Expr>) -> List<&2, Expr>:
  match value:
    case Some{e}: Con{e, stack}
    case None{}: Nil{}

def reference(index: Maybe<&2, Nat>, +nodes: List<&2, Expr>, +size: Nat, stack: List<&2, Expr>) -> List<&2, Expr>:
  match index:
    case Some{+i}: Bool.pick(List<&2, Expr>, Nat.is_lt(i, size), push(node(nodes, Nat.sub(size, 1n+i)), stack), Nil{})
    case None{}: Nil{}

def bound(index: Maybe<&2, Nat>, rest: List<&2, Expr>) -> List<&2, Expr>:
  match index:
    case Some{i}: Con{Index{i}, rest}
    case None{}: Nil{}

def logical(op: String, a: Expr, b: Expr, rest: List<&2, Expr>) -> List<&2, Expr>:
  Con{ApplyExpr{ApplyExpr{Atom{op}, a}, b}, rest}

def consume(token: String, stack: List<&2, Expr>, nodes: List<&2, Expr>, size: Nat) -> List<&2, Expr>:
  match token stack:
    case SCon{Chr{35}, text} rest: reference(Amounts.decimal(text, Some{0n}), nodes, size, rest)
    case SCon{Chr{115}, +text} rest:
      Con{Atom{Bool.pick(String, String.is_empty(text), "", chars(String.split(text, ',')))}, rest}
    case SCon{Chr{110}, text} rest: Con{Atom{text}, rest}
    case "A" rest: Con{Atom{""}, rest}
    case "B" Con{Atom{x}, Con{Atom{+name}, rest}}:
      Con{Atom{Bool.pick(String, String.is_empty(name), "", name ++ ".") ++ x}, rest}
    case "C" Con{Atom{x}, Con{Atom{+name}, rest}}:
      Con{Atom{Bool.pick(String, String.is_empty(name), "", name ++ ".") ++ x}, rest}
    case "E" Con{_, rest}: Con{Atom{"level"}, rest}
    case "H" Con{_, rest}: Con{Atom{"level"}, rest}
    case "F" Con{_, Con{_, rest}}: Con{Atom{"level"}, rest}
    case "G" Con{_, Con{_, rest}}: Con{Atom{"level"}, rest}
    case "J" Con{_, Con{_, rest}}: Con{Atom{"levels"}, rest}
    case "Q" Con{Atom{x}, rest}: bound(Amounts.decimal(x, Some{0n}), rest)
    case "R" Con{_, rest}: Con{Atom{"sort"}, rest}
    case "S" Con{_, Con{Atom{name}, rest}}: Con{Atom{"c" ++ escaped(name)}, rest}
    case "T" Con{arg, Con{fn, rest}}: Con{ApplyExpr{fn, arg}, rest}
    case "U" Con{b, Con{a, Con{typ, Con{_, rest}}}}:
      Con{ApplyExpr{ApplyExpr{ApplyExpr{Atom{"cEq"}, typ}, a}, b}, rest}
    case "i" Con{b, Con{a, rest}}: logical("cIff", a, b, rest)
    case "j" Con{b, Con{a, rest}}: logical("cAnd", a, b, rest)
    case "k" Con{b, Con{a, rest}}: logical("cOr", a, b, rest)
    case "V" Con{_, Con{body, Con{dom, Con{_, rest}}}}: Con{Binder{"lambda", dom, body}, rest}
    case "W" Con{_, Con{body, Con{dom, Con{_, rest}}}}: Con{Binder{"pi", dom, body}, rest}
    case "l" Con{_, Con{body, Con{+dom, Con{_, Con{_, rest}}}}}:
      logical("cExists", dom, Binder{"lambda", dom, body}, rest)
    case "X" Con{_, Con{body, Con{value, Con{typ, Con{_, rest}}}}}:
      Con{ApplyExpr{Binder{"lambda", typ, body}, value}, rest}
    case "Y" Con{Atom{value}, rest}: Con{Atom{"lit" ++ value}, rest}
    case "Z" Con{Atom{value}, rest}: Con{Atom{"lit%27" ++ escaped(value) ++ "%27"}, rest}
    case "[" Con{value, Con{Atom{i}, Con{Atom{typ}, rest}}}:
      Con{ApplyExpr{Atom{"proj" ++ escaped(typ) ++ "." ++ i}, value}, rest}
    case placeholder rest: Con{Atom{placeholder}, rest}

def program(tokens: List<&2, String>, stack: List<&2, Expr>, +nodes: List<&2, Expr>, +size: Nat) -> List<&2, Expr>:
  match tokens:
    case Nil{}: stack
    case Con{word, rest}: program(rest, consume(word, stack, nodes, size), nodes, size)

def root_stack(stack: List<&2, Expr>) -> Maybe<&2, Expr>:
  match stack:
    case Con{e, Con{_, Con{_, Nil{}}}}: Some{e}
    case _: None{}

def packed_rows(input: List<&2, String>, +nodes: List<&2, Expr>, +size: Nat) -> Maybe<&2, Expr>:
  match input:
    case Nil{}: None{}
    case Con{line, Nil{}}: root_stack(program(String.split(line, ' '), Nil{}, nodes, size))
    case Con{line, Con{next, rest}}:
      +stack = program(String.split(line, ' '), Nil{}, nodes, size)
      packed_rows(Con{next, rest}, List.append(&2, Expr, stack, nodes), 1n+size)

def expression(input: String) -> Maybe<&2, Expr>:
  match input:
    case SCon{Chr{126}, rows}: packed_rows(String.split(rows, '|'), Nil{}, 0n)
    case line: packed_rows([line], Nil{}, 0n)

def index_string(+i: Nat, +outer: Nat, +depth: Nat, prefix: String) -> String:
  Bool.pick(String, Nat.is_lt(i, depth), "b" ++ Nat.show(i),
    prefix ++ Nat.show(Nat.sub(outer, 1n+Nat.sub(i, depth))))

def show(e: Expr, +outer: Nat, +depth: Nat, +prefix: String, suffix: String) -> String:
  match e:
    case Atom{x}: x ++ suffix
    case Index{i}: index_string(i, outer, depth, prefix) ++ suffix
    case ApplyExpr{fn, arg}: show(fn, outer, depth, prefix, " " ++ show(arg, outer, depth, prefix, " @" ++ suffix))
    case Binder{kind, dom, body}: kind ++ " " ++ show(dom, outer, depth, prefix,
      " @ " ++ show(body, outer, 1n+depth, prefix, " @" ++ suffix))

def project(e: Expr, +outer: Nat, +prefix: String, givens: List<&2, String>) -> String:
  match e:
    case Binder{"pi", dom, body}:
      project(body, 1n+outer, prefix, Con{show(dom, outer, 0n, prefix, ""), givens})
    case x: show(x, outer, 0n, prefix, "") ++ "\t" ++ String.join(List.reverse(&2, String, givens), ";")

def project_valid(e: Maybe<&2, Expr>, prefix: String) -> String:
  match e:
    case Some{expr}: project(expr, 0n, prefix, Nil{})
    case None{}: ""

def projection(packed: String, prefix: String) -> String:
  project_valid(expression(packed), prefix)

def record(fields: List<&2, String>) -> String:
  match fields:
    case Con{name, Con{"typed", Con{"value", _}}}: ""
    case Con{name, Con{"typed", Con{_, Con{_, Con{packed, _}}}}}:
      name ++ "\t" ++ projection(packed, "v")
    case _: ""

def json_escape_char(+x: U32) -> String:
  Bool.pick(String, {U32.is_eq(x, 34) || U32.is_eq(x, 92) || (x < 32 : U32) : Bool},
    "\\u00" ++ SCon{hex_digit(U32.div(x, 16)), SCon{hex_digit(U32.mod(x, 16)), SNil{}}},
    SCon{Chr{x}, SNil{}})

def json_escape(text: String) -> String:
  match text:
    case SNil{}: ""
    case SCon{Chr{x}, rest}: json_escape_char(x) ++ json_escape(rest)
