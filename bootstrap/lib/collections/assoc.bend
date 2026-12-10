# Generic String-keyed association list operations.
import Base
import ../core/control.bend as Ctrl

def assoc_lookup(
  -V: Data, xs: List<&2, Sigma<&2, &2, String, _ => V>>, +k: String
) -> Maybe<&2, V>:
  match xs:
    case Nil{}:
      None{}
    case Con{(+bk, bv), rest}:
      Ctrl.when(Maybe<&2, V>, String.eq(bk, k), u => Some{bv}, u => assoc_lookup(V, rest, k))

def assoc_has(
  -V: Data, xs: List<&2, Sigma<&2, &2, String, _ => V>>, +k: String
) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{(+bk, _), rest}:
      Ctrl.when(Bool, String.eq(bk, k), u => True{}, u => assoc_has(V, rest, k))

def assoc_remove(
  -V: Data, xs: List<&2, Sigma<&2, &2, String, _ => V>>, +k: String
) -> List<&2, Sigma<&2, &2, String, _ => V>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{(+bk, bv), +rest}:
      Ctrl.when(List<&2, Sigma<&2, &2, String, _ => V>>, String.eq(bk, k),
        u => assoc_remove(V, rest, k),
        u => Con{(bk, bv), assoc_remove(V, rest, k)})

def assoc_set(
  -V: Data, xs: List<&2, Sigma<&2, &2, String, _ => V>>, +k: String, v: V
) -> List<&2, Sigma<&2, &2, String, _ => V>>:
  Con{(k, v), assoc_remove(V, xs, k)}
