# Generic dependency-order topological sort (fixpoint round scheduler).
import Base
import ../core/control.bend as Ctrl
import ../collections/list.bend as Lst

type TopoEdge is Data:
  TopoEdge{key: String, deps: List<&2, String>}

type TopoResult is Data:
  TopoResult{ordered: List<&2, String>, cyclic: List<&2, String>}

def topo_all_ready(deps: List<&2, String>, +done_keys: List<&2, String>) -> Bool:
  match deps:
    case Nil{}:
      True{}
    case Con{+d, rest}:
      Lst.str_list_has(done_keys, d) && topo_all_ready(rest, done_keys)

def topo_pass(
  rem: List<&2, TopoEdge>,
  +done_keys: List<&2, String>,
  +ordered_rev: List<&2, String>,
  +def_rev: List<&2, TopoEdge>,
  +progressed: Bool
) -> Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, TopoEdge>, _ => Bool>)>)>:
  match rem:
    case Nil{}:
      (done_keys, (ordered_rev, (List.reverse(&2, TopoEdge, def_rev), progressed)))
    case Con{TopoEdge{+k, +deps}, +rest}:
      ready = topo_all_ready(deps, done_keys)
      Ctrl.when(
        Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, TopoEdge>, _ => Bool>)>)>,
        ready,
        u => topo_pass(
          rest,
          Con{k, done_keys},
          Con{k, ordered_rev},
          def_rev, True{}),
        u => topo_pass(
          rest,
          done_keys, ordered_rev,
          Con{TopoEdge{k, deps}, def_rev}, progressed))

def topo_pass_done(
  o: Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, TopoEdge>, _ => Bool>)>)>
) -> List<&2, String>:
  match o:
    case (d, _):
      d

def topo_pass_ord(
  o: Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, TopoEdge>, _ => Bool>)>)>
) -> List<&2, String>:
  match o:
    case (_, (ord, _)):
      ord

def topo_pass_rem(
  o: Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, TopoEdge>, _ => Bool>)>)>
) -> List<&2, TopoEdge>:
  match o:
    case (_, (_, (rem, _))):
      rem

def topo_pass_prog(
  o: Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, String>, _ => (Sigma<&2, &2, List<&2, TopoEdge>, _ => Bool>)>)>
) -> Bool:
  match o:
    case (_, (_, (_, pr))):
      pr

def topo_edge_keys(xs: List<&2, TopoEdge>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{TopoEdge{k, _}, rest}:
      Con{k, topo_edge_keys(rest)}

def topo_rounds(
  fuel: Nat,
  rem: List<&2, TopoEdge>,
  done_keys: List<&2, String>,
  ord_rev: List<&2, String>
) -> TopoResult:
  match fuel:
    case 0n:
      TopoResult{List.reverse(&2, String, ord_rev), topo_edge_keys(rem)}
    case 1n+p:
      +p2 = p
      +o = topo_pass(rem, done_keys, ord_rev, Nil{}, False{})
      +rem2 = topo_pass_rem(o)
      Ctrl.when(TopoResult, List.is_empty(&2, TopoEdge, rem2),
        u => TopoResult{List.reverse(&2, String, topo_pass_ord(o)), Nil{}},
        u => Ctrl.when(TopoResult, topo_pass_prog(o),
          x => topo_rounds(p2, rem2, topo_pass_done(o), topo_pass_ord(o)),
          x => TopoResult{List.reverse(&2, String, topo_pass_ord(o)), topo_edge_keys(rem2)}))

def topo_sort(+edges: List<&2, TopoEdge>) -> TopoResult:
  topo_rounds(List.length(&2, TopoEdge, edges), edges, Nil{}, Nil{})
