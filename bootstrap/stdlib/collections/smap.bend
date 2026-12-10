# Ergonomic persistent String-keyed Map and MultiMap operations over Base.Map.
import Base
import ../core/control.bend as Ctrl
import ../core/pair.bend as Pr
import ./list.bend as Lst

def smap_new(-V: Data) -> Map<&2, V>:
  Map.new(&2, V)

def smap_has(-V: Data, +m: Map<&2, V>, k: String) -> Bool:
  Pair.snd(Map<&2, V>, Bool, Map.has(&2, V, m, k))

def smap_has_keep(-V: Data, m: Map<&2, V>, k: String) -> Sigma<&2, &2, Map<&2, V>, _ => Bool>:
  Pr.from_pair(Map<&2, V>, Bool, Map.has(&2, V, m, k))

def smap_get_or(-V: Data, d: V, +m: Map<&2, V>, k: String) -> V:
  Pair.snd(Map<&2, V>, V, Map.get(V, d, m, k))

def smap_get_keep(-V: Data, d: V, m: Map<&2, V>, k: String) -> Sigma<&2, &2, Map<&2, V>, _ => V>:
  Pr.from_pair(Map<&2, V>, V, Map.get(V, d, m, k))

def smap_set(-V: Data, m: Map<&2, V>, k: String, v: V) -> Map<&2, V>:
  Map.set(&2, V, m, k, v)

def smap_set_many(-V: Data, keys: List<&2, String>, +v: V, m: Map<&2, V>) -> Map<&2, V>:
  match keys:
    case Nil{}:
      m
    case Con{k, rest}:
      smap_set_many(V, rest, v, Map.set(&2, V, m, k, v))

def smap_keys(-V: Data, m: Map<&2, V>) -> List<&2, String>:
  Map.keys(&2, V, m)

def multimap_new() -> Map<&2, List<&2, String>>:
  Map.new(&2, List<&2, String>)

def multimap_get(+m: Map<&2, List<&2, String>>, k: String) -> List<&2, String>:
  smap_get_or(List<&2, String>, Nil{}, m, k)

def multimap_has(+m: Map<&2, List<&2, String>>, k: String) -> Bool:
  Bool.not(List.is_empty(&2, String, multimap_get(m, k)))

def multimap_add_unique(
  +m: Map<&2, List<&2, String>>, +k: String, +val: String
) -> Map<&2, List<&2, String>>:
  +cur = multimap_get(m, k)
  next_list = Ctrl.when(List<&2, String>, Lst.str_list_has(cur, val),
    u => cur,
    u => List.append(&2, String, cur, [val]))
  Map.set(&2, List<&2, String>, m, k, next_list)

def multimap_add_keys(
  keys: List<&2, String>, +val: String, m: Map<&2, List<&2, String>>
) -> Map<&2, List<&2, String>>:
  match keys:
    case Nil{}:
      m
    case Con{k, rest}:
      multimap_add_keys(rest, val, multimap_add_unique(m, k, val))
