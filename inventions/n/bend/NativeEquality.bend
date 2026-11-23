# A scope of equalities between single forward turns has a carrier-independent
# equality reading. Build its proof from paths through the given comparisons.
import Base
import ./Canonical.bend as C
import ./CanonicalWords.bend as Words
import ./CanonicalAmounts.bend as Amounts

type Edge is Data:
  Edge{left: String, right: String, line: Nat}

def variable(+name: String) -> Bool:
  match name:
    case SCon{Chr{cp}, SNil{}}: Words.ascii_letter(cp)
    case _: False{}

def prepend_edge(valid: Bool, edge: Edge, tail: Maybe<&2, List<&2, Edge>>) -> Maybe<&2, List<&2, Edge>>:
  match valid tail:
    case True{} Some{items}: Some{Con{edge, items}}
    case _ _: None{}

def edges(lines: List<&2, C.Statement>) -> Maybe<&2, List<&2, Edge>>:
  match lines:
    case Nil{}: Some{Nil{}}
    case Con{C.Statement{line, Con{C.Spin{"ε", True{}, +x, False{}}, Nil{}},
                                Con{C.Spin{"ε", True{}, +y, False{}}, Nil{}}}, tail}:
      prepend_edge({variable(x) && variable(y) : Bool}, Edge{x, y, line}, edges(tail))
    case _: None{}

type Vertex is Data:
  Vertex{name: String, proof: String}

def lookup(+name: String, nodes: List<&2, Vertex>) -> Maybe<&2, String>:
  match nodes:
    case Nil{}: None{}
    case Con{Vertex{x, proof}, rest}: Bool.pick(Maybe<&2, String>, String.eq(x, name), Some{proof}, lookup(name, rest))

def extend(left: Maybe<&2, String>, right: Maybe<&2, String>, x: String, y: String, h: String,
           nodes: List<&2, Vertex>) -> List<&2, Vertex>:
  match left right:
    case Some{p} None{}: Con{Vertex{y, "(Eq.trans " ++ p ++ " " ++ h ++ ")"}, nodes}
    case None{} Some{p}: Con{Vertex{x, "(Eq.trans " ++ p ++ " (Eq.symm " ++ h ++ "))"}, nodes}
    case _ _: nodes

def sweep(givens: List<&2, Edge>, +nodes: List<&2, Vertex>) -> List<&2, Vertex>:
  match givens:
    case Nil{}: nodes
    case Con{Edge{+x, +y, line}, rest}:
      sweep(rest, extend(lookup(x, nodes), lookup(y, nodes), x, y, "h" ++ Nat.show(line), nodes))

def path(fuel: Nat, goal: String, +givens: List<&2, Edge>, nodes: List<&2, Vertex>) -> Maybe<&2, String>:
  match fuel:
    case 0n: lookup(goal, nodes)
    case 1n+n: path(n, goal, givens, sweep(givens, nodes))

def premise_text(givens: List<&2, Edge>) -> String:
  match givens:
    case Nil{}: ""
    case Con{Edge{x, y, line}, rest}:
      " (h" ++ Nat.show(line) ++ " : " ++ x ++ " = " ++ y ++ ")" ++ premise_text(rest)

def certificate(proof: Maybe<&2, String>, name: String, args: String, claim: String) -> String:
  match proof:
    case Some{term}: "theorem " ++ name ++ ".proves_equality.{u}" ++ args ++ " : " ++ claim ++ " := " ++ term ++ "\n\n"
    case None{}: ""

def declarations(items: List<&2, Edge>, +name: String, names: String) -> String:
  match items:
    case Con{Edge{+x, +y, _}, reversed}:
      +givens = List.reverse(&2, Edge, reversed)
      +args = " {Carrier : Sort u} (" ++ names ++ " : Carrier)" ++ premise_text(givens)
      +claim = x ++ " = " ++ y
      +proof = path(List.length(&2, Edge, givens), y, givens, [Vertex{x, "(Eq.refl " ++ x ++ ")"}])
      "def " ++ name ++ ".equalityStatement.{u} : Prop := ∀" ++ args ++ ", " ++ claim ++ "\n\n" ++
        certificate(proof, name, args, claim)
    case _: ""

def universal(parsed: Maybe<&2, List<&2, Edge>>, name: String, names: String) -> String:
  match parsed:
    case Some{items}: declarations(List.reverse(&2, Edge, items), name, names)
    case None{}: ""
