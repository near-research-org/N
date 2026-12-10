# Generic String-keyed association list operations.
import Base
import ../core/control.bend as Ctrl
import ../core/option.bend as Opt
import ../core/pair.bend as Pr
import ./list.bend as Lst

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
  Opt.opt_is_some(V, assoc_lookup(V, xs, k))

def assoc_remove(
  -V: Data, xs: List<&2, Sigma<&2, &2, String, _ => V>>, +k: String
) -> List<&2, Sigma<&2, &2, String, _ => V>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{(+bk, bv), rest}:
      List.filter.put(
        Sigma<&2, &2, String, _ => V>,
        (bk, bv),
        assoc_remove(V, rest, k),
        Bool.not(String.eq(bk, k)))

def assoc_set(
  -V: Data, xs: List<&2, Sigma<&2, &2, String, _ => V>>, +k: String, v: V
) -> List<&2, Sigma<&2, &2, String, _ => V>>:
  Con{(k, v), assoc_remove(V, xs, k)}

def assoc_keys(~V: Data, xs: List<&2, Sigma<&2, &2, String, _ => V>>) -> List<&2, String>:
  Lst.list_map(~(Sigma<&2, &2, String, _ => V>), ~String, ~(p => Pr.sig_fst(String, V, p)), xs)

def assoc_vals(~V: Data, xs: List<&2, Sigma<&2, &2, String, _ => V>>) -> List<&2, V>:
  Lst.list_map(~(Sigma<&2, &2, String, _ => V>), ~V, ~(p => Pr.sig_snd(String, V, p)), xs)

def assoc_extend(
  -V: Data,
  front: List<&2, Sigma<&2, &2, String, _ => V>>,
  back: List<&2, Sigma<&2, &2, String, _ => V>>
) -> List<&2, Sigma<&2, &2, String, _ => V>>:
  List.append(&2, Sigma<&2, &2, String, _ => V>, front, back)
