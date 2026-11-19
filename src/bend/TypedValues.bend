# Bind exported closed values in a comparison and construct its typed scope.
import Base
import ./Canonical.bend as C
import ./CanonicalAmounts.bend as Amounts

type Value is Data:
  Value{name: String, level: String, nodes: List<&2, String>}

def ref(index: Nat) -> String:
  "#" ++ Nat.show(index)

def root_scope(valid: Bool, name: String, +root: String, suffix: String, nodes: List<&2, String>) -> Maybe<&2, Value>:
  match valid:
    case False{}: None{}
    case True{}: Some{Value{name, String.drop(String.take(root,
      Nat.sub(String.length(root), String.length(suffix))), 4n), nodes}}

def unpack(parts: List<&2, String>, name: String) -> Maybe<&2, Value>:
  match parts:
    case Con{+root, Con{+last, +rest}}:
      +operand = ref(List.length(&2, String, rest))
      +suffix = " #0 " ++ operand ++ " " ++ operand ++ " U"
      root_scope({String.starts_with(root, "A I ") && String.ends_with(root, suffix) : Bool}, name,
        root, suffix, List.reverse(&2, String, Con{last, rest}))
    case _: None{}

def read(fields: List<&2, String>) -> Maybe<&2, Value>:
  match fields:
    case Con{_, Con{"typed", Con{"value", Con{name, Con{SCon{'~', nodes}, Nil{}}}}}}:
      unpack(List.reverse(&2, String, String.split(nodes, '|')), name)
    case _: None{}

def choose(value: Maybe<&2, Value>, tail: Maybe<&2, Value>, sought: String) -> Maybe<&2, Value>:
  match value:
    case Some{+v}:
      match v:
        case Value{name, _, _}: Bool.pick(Maybe<&2, Value>, String.eq(name, sought), Some{v}, tail)
    case _: tail

def lookup(rows: List<&2, String>, +name: String) -> Maybe<&2, Value>:
  match rows:
    case Nil{}: None{}
    case Con{row, rest}: choose(read(String.split(row, '\t')), lookup(rest, name), name)

def shifted_index(index: Maybe<&2, Nat>, offset: Nat) -> String:
  match index:
    case Some{i}: ref(Nat.add(i, offset))
    case None{}: "invalid"

def shifted_token(token: String, offset: Nat) -> String:
  match token:
    case SCon{'#', digits}: shifted_index(Amounts.decimal(digits, Some{0n}), offset)
    case _: token

def shift_tokens(tokens: List<&2, String>, +offset: Nat) -> List<&2, String>:
  match tokens:
    case Nil{}: Nil{}
    case Con{t, rest}: Con{shifted_token(t, offset), shift_tokens(rest, offset)}

def shift_rows(rows: List<&2, String>, +offset: Nat) -> List<&2, String>:
  match rows:
    case Nil{}: Nil{}
    case Con{row, rest}: Con{String.join(shift_tokens(String.split(row, ' '), offset), " "), shift_rows(rest, offset)}

def merged(same: Bool, +left: List<&2, String>, right: List<&2, String>) -> List<&2, String>:
  match same:
    case True{}: left
    case False{}: List.append(&2, String, left, shift_rows(right, List.length(&2, String, left)))

def linked(+a: String, +b: String, level: String, +left_size: Nat, +nodes: List<&2, String>) -> String:
  "N scope 1\nN.Linked." ++ a ++ "." ++ b ++ "\ttyped\t" ++ a ++ "\t" ++ b ++ "\t~" ++
    String.join(nodes, "|") ++ "|A I " ++ level ++ " #0 " ++ ref(Nat.sub(left_size, 1n)) ++ " " ++
    ref(Nat.sub(List.length(&2, String, nodes), 1n)) ++ " U\n"

def equality(left: Maybe<&2, Value>, right: Maybe<&2, Value>) -> Result<&2, &2, String, String>:
  match left right:
    case Some{Value{+a, +u, Con{+carrier, +xs}}} Some{Value{+b, v, Con{+domain, ys}}}:
      +ls = {Con{carrier, xs} : List<&2, String>}
      Bool.pick(Result<&2, &2, String, String>, {String.eq(u, v) && String.eq(carrier, domain) : Bool},
        Done{linked(a, b, u, List.length(&2, String, ls), merged(String.eq(a,b), ls, Con{domain,ys}))},
        Fail{"the imported values have different stored types"})
    case _ _: Fail{"each side of the comparison requires a typed value import"}

type Operands is Data:
  ComparisonOperands{left: String, right: String}
  NoOperands{}

def operands(parsed: C.Compilation) -> Operands:
  match parsed:
    case C.Compiled{Con{C.Scope{Con{C.Statement{_, Con{C.Spin{"ε", True{}, a, False{}}, Nil{}}, Con{C.Spin{"ε", True{}, b, False{}}, Nil{}}}, Nil{}}}, Nil{}}, _, _}:
      ComparisonOperands{a, b}
    case _: NoOperands{}

def link_operands(parsed: Operands, +rows: List<&2, String>) -> Result<&2, &2, String, String>:
  match parsed:
    case ComparisonOperands{a, b}: equality(lookup(rows, a), lookup(rows, b))
    case NoOperands{}: Fail{"a typed value comparison requires one forward term on each side"}

def link(parsed: C.Compilation, rows: List<&2, String>) -> Result<&2, &2, String, String>:
  link_operands(operands(parsed), rows)

def valid_export(parsed: C.Compilation, value: Maybe<&2, Value>, +name: String) -> Bool:
  match parsed value:
    case C.Compiled{Con{C.Scope{Con{C.Statement{_, Con{C.Spin{"ε", True{}, "value", False{}}, Nil{}}, Con{C.Spin{"ε", True{}, rhs, False{}}, Nil{}}}, Nil{}}}, Nil{}}, _, _} Some{Value{caption, _, _}}:
      {String.eq(rhs, name) && String.eq(caption, name) : Bool}
    case _ _: False{}
