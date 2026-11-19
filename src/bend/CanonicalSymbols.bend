# Collect names from canonical N terms.
import Base
import ./Canonical.bend as C
import ./CanonicalAmounts.bend as Amounts

def reserved(+name: String) -> Bool:
  {String.eq(name, "ε") || String.eq(name, "τ") : Bool}

def add_unreserved(skip: Bool, name: String, names: List<&2, String>) -> List<&2, String>:
  match skip:
    case True{}: names
    case False{}: Con{name, names}

def add_name(+name: String, +names: List<&2, String>) -> List<&2, String>:
  add_unreserved(Bool.or(reserved(name), List.contains(~String, ~String.eq, names, name)), name, names)

def collect_amounts(factors: List<&2, String>, names: List<&2, String>) -> List<&2, String>:
  match factors:
    case Nil{}: names
    case Con{factor, rest}: collect_amounts(rest, add_name(factor, names))

def collect_terms(terms: List<&2, C.Term>, bases_only: Bool, names: List<&2, String>) -> List<&2, String>:
  match terms bases_only:
    case Nil{} _: names
    case Con{C.Spin{base, _, _, _}, rest} True{}:
      collect_terms(rest, True{}, add_name(base, names))
    case Con{C.Spin{base, _, amount, _}, rest} False{}:
      collect_terms(rest, False{}, collect_amounts(Amounts.symbols(Amounts.value(amount), Nil{}), add_name(base, names)))
