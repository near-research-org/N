# Scope-local introductions and first uses determine which labels need a definition.
import Base
import ./Canonical.bend as C
import ./CanonicalWords.bend as Words
import ./CanonicalSymbols.bend as Symbols

def names_in(terms: List<&2, C.Term>, seen: List<&2, String>) -> List<&2, String>:
  Symbols.collect_terms(terms, False{}, seen)

# A word introduced on a right side is local. A first use on the left
# requests a definition. Compact symbols keep the original scope rules.
def requested_names(names: List<&2, String>, +seen: List<&2, String>, +requested: List<&2, String>) -> List<&2, String>:
  match names:
    case Nil{}: requested
    case Con{+name, rest}:
      requested_names(rest, seen, Bool.pick(List<&2, String>,
        {Words.long_name(name) && Bool.not(List.contains(~String, ~String.eq, seen, name)) : Bool},
        Symbols.add_name(name, requested), requested))

def qualified_requests(names: List<&2, String>, +requested: List<&2, String>) -> List<&2, String>:
  match names:
    case Nil{}: requested
    case Con{+name, rest}: qualified_requests(rest,
      Bool.pick(List<&2, String>, Words.qualified_name(name), Symbols.add_name(name, requested), requested))

def requested_lines(statements: List<&2, C.Statement>, +seen: List<&2, String>,
                    requested: List<&2, String>) -> List<&2, String>:
  match statements:
    case Nil{}: requested
    case Con{C.Statement{_, +left, +right}, rest}:
      requested_lines(rest, names_in(right, names_in(left, seen)),
        requested_names(names_in(left, Nil{}), seen, qualified_requests(names_in(right, Nil{}), requested)))

def requested_scopes(scopes: List<&2, C.Scope>, requested: List<&2, String>) -> List<&2, String>:
  match scopes:
    case Nil{}: requested
    case Con{C.Scope{statements}, rest}: requested_scopes(rest, requested_lines(statements, Nil{}, requested))
