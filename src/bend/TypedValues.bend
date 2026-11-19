# Bind exported closed values in a comparison and construct its typed scope.
import Base
import ./Canonical.bend as C
import ./CanonicalWords.bend as Words

type Value is Data:
  Value{name: String, level: String, carrier: String, body: String}

def extract_level(valid: Bool, name: String, +root: String, carrier: String, body: String) -> Maybe<&2, Value>:
  match valid:
    case False{}: None{}
    case True{}: Some{Value{name, String.drop(String.take(root, Nat.sub(String.length(root), String.length(" #0 #1 #1 U"))), 4n), carrier, body}}

def unpack(parts: List<&2, String>, name: String) -> Maybe<&2, Value>:
  match parts:
    case Con{carrier, Con{body, Con{+root, Nil{}}}}:
      extract_level({String.starts_with(root, "A I ") && String.ends_with(root, " #0 #1 #1 U") : Bool},
        name, root, carrier, body)
    case _: None{}

def read(fields: List<&2, String>) -> Maybe<&2, Value>:
  match fields:
    case Con{_, Con{"typed", Con{"value", Con{name, Con{SCon{'~', nodes}, Nil{}}}}}}:
      unpack(String.split(nodes, '|'), name)
    case _: None{}

def choose(value: Maybe<&2, Value>, tail: Maybe<&2, Value>, sought: String) -> Maybe<&2, Value>:
  match value:
    case Some{+v}:
      match v:
        case Value{name, _, _, _}: Bool.pick(Maybe<&2, Value>, String.eq(name, sought), Some{v}, tail)
    case _: tail

def lookup(rows: List<&2, String>, +name: String) -> Maybe<&2, Value>:
  match rows:
    case Nil{}: None{}
    case Con{row, rest}: choose(read(String.split(row, '\t')), lookup(rest, name), name)

def equality(left: Maybe<&2, Value>, right: Maybe<&2, Value>) -> Result<&2, &2, String, String>:
  match left right:
    case Some{Value{+a, +u, +carrier, x}} Some{Value{+b, v, domain, y}}:
      Bool.pick(Result<&2, &2, String, String>, {String.eq(u, v) && String.eq(carrier, domain) : Bool},
        Done{"N scope 1\nN.Linked." ++ a ++ "." ++ b ++ "\ttyped\t" ++ a ++ "\t" ++ b ++ "\t~" ++ carrier ++ "|" ++ x ++ "|" ++ y ++ "|A I " ++ u ++ " #0 #1 " ++ Bool.pick(String, String.eq(a, b), "#1", "#2") ++ " U\n"},
        Fail{"the imported values have different stored types"})
    case _ _: Fail{"each side of the comparison requires a typed value import"}

def link(parsed: C.Compilation, +rows: List<&2, String>) -> Result<&2, &2, String, String>:
  match parsed:
    case C.Compiled{Con{C.Scope{Con{C.Statement{_, Con{C.Spin{"ε", True{}, a, False{}}, Nil{}}, Con{C.Spin{"ε", True{}, b, False{}}, Nil{}}}, Nil{}}}, Nil{}}, _, _}:
      equality(lookup(rows, a), lookup(rows, b))
    case _: Fail{"a typed value comparison requires one forward term on each side"}

def valid_export(parsed: C.Compilation, value: Maybe<&2, Value>, +name: String) -> Bool:
  match parsed value:
    case C.Compiled{Con{C.Scope{Con{C.Statement{_, Con{C.Spin{"ε", True{}, "value", False{}}, Nil{}}, Con{C.Spin{"ε", True{}, rhs, False{}}, Nil{}}}, Nil{}}}, Nil{}}, _, _} Some{Value{caption, _, _, _}}:
      {String.eq(rhs, name) && String.eq(caption, name) : Bool}
    case _ _: False{}
