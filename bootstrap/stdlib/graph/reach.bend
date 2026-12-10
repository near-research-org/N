# Generic worklist reachability (transitive closure) over String-keyed directed graphs.
import Base
import ../collections/list.bend as Lst

def reachable_loop(
  ~C: Data, ~adj: C -> String -> List<&2, String>, +ctx: C,
  fuel: Nat, todo: List<&2, String>, +visited: List<&2, String>
) -> List<&2, String>:
  match fuel todo:
    case 0n _:
      visited
    case _ Nil{}:
      visited
    case 1n+p Con{+node, rest}:
      +vis2 = Lst.str_list_add_unique(visited, node)
      neighbors = adj(ctx, node)
      reachable_loop(~C, ~adj, ctx, p, Lst.str_list_push_unseen(neighbors, vis2, rest), vis2)

def reachable_with(
  ~C: Data, ~adj: C -> String -> List<&2, String>, +ctx: C,
  fuel: Nat, seeds: List<&2, String>
) -> List<&2, String>:
  reachable_loop(~C, ~adj, ctx, fuel, seeds, Nil{})
