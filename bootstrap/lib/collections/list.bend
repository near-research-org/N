# Collection helpers for Stage-0 bootstrap modules.
import Base
import ../core/control.bend as Ctrl

def str_list_has(xs: List<&2, String>, +k: String) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+h, t}:
      Ctrl.when(Bool, String.eq(h, k), u => True{}, u => str_list_has(t, k))
