# Collection helpers for Stage-0 bootstrap modules.
import Base
import ../core/control.bend as Ctrl
import ../core/option.bend as Opt

def list_push_opt(-A: Data, m: Maybe<&2, A>, xs: List<&2, A>) -> List<&2, A>:
  match m:
    case None{}:
      xs
    case Some{x}:
      Con{x, xs}

def list_map(~A: Data, ~B: Data, ~f: A -> B, xs: List<&2, A>) -> List<&2, B>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Con{f(h), list_map(~A, ~B, ~f, t)}

def list_map_with(~C: Data, ~A: Data, ~B: Data, ~f: C -> A -> B, +ctx: C, xs: List<&2, A>) -> List<&2, B>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Con{f(ctx, h), list_map_with(~C, ~A, ~B, ~f, ctx, t)}

def list_filter(~A: Data, ~p: A -> Bool, xs: List<&2, A>) -> List<&2, A>:
  List.filter(~A, ~p, xs)

def list_filter_with(~C: Data, ~A: Data, ~p: C -> A -> Bool, +ctx: C, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+h, t}:
      List.filter.put(A, h, list_filter_with(~C, ~A, ~p, ctx, t), p(ctx, h))

def list_filter_map(~A: Data, ~B: Data, ~f: A -> Maybe<&2, B>, xs: List<&2, A>) -> List<&2, B>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      list_push_opt(B, f(h), list_filter_map(~A, ~B, ~f, t))

def list_filter_map_with(
  ~C: Data, ~A: Data, ~B: Data, ~f: C -> A -> Maybe<&2, B>, +ctx: C, xs: List<&2, A>
) -> List<&2, B>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      list_push_opt(B, f(ctx, h), list_filter_map_with(~C, ~A, ~B, ~f, ctx, t))

def list_flat_map(~A: Data, ~B: Data, ~f: A -> List<&2, B>, xs: List<&2, A>) -> List<&2, B>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      List.append(&2, B, f(h), list_flat_map(~A, ~B, ~f, t))

def list_flat_map_with(
  ~C: Data, ~A: Data, ~B: Data, ~f: C -> A -> List<&2, B>, +ctx: C, xs: List<&2, A>
) -> List<&2, B>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      List.append(&2, B, f(ctx, h), list_flat_map_with(~C, ~A, ~B, ~f, ctx, t))

def list_foldl_with(
  ~C: Data, ~A: Data, ~B: Data, ~f: C -> B -> A -> B, +ctx: C, xs: List<&2, A>, acc: B
) -> B:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      list_foldl_with(~C, ~A, ~B, ~f, ctx, t, f(ctx, acc, h))

def list_find(~A: Data, ~p: A -> Bool, xs: List<&2, A>) -> Maybe<&2, A>:
  List.find(~A, ~p, xs)

def list_find_with(~C: Data, ~A: Data, ~p: C -> A -> Bool, +ctx: C, xs: List<&2, A>) -> Maybe<&2, A>:
  match xs:
    case Nil{}:
      None{}
    case Con{+h, t}:
      Ctrl.when(Maybe<&2, A>, p(ctx, h), u => Some{h}, u => list_find_with(~C, ~A, ~p, ctx, t))

def list_find_map(~A: Data, ~B: Data, ~f: A -> Maybe<&2, B>, xs: List<&2, A>) -> Maybe<&2, B>:
  match xs:
    case Nil{}:
      None{}
    case Con{h, t}:
      Opt.opt_or_else(B, f(h), u => list_find_map(~A, ~B, ~f, t))

def list_find_map_with(
  ~C: Data, ~A: Data, ~B: Data, ~f: C -> A -> Maybe<&2, B>, +ctx: C, xs: List<&2, A>
) -> Maybe<&2, B>:
  match xs:
    case Nil{}:
      None{}
    case Con{h, t}:
      Opt.opt_or_else(B, f(ctx, h), u => list_find_map_with(~C, ~A, ~B, ~f, ctx, t))

def list_any(~A: Data, ~p: A -> Bool, xs: List<&2, A>) -> Bool:
  List.any(~&2, ~A, ~p, xs)

def list_any_with(~C: Data, ~A: Data, ~p: C -> A -> Bool, +ctx: C, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      Ctrl.when(Bool, p(ctx, h), u => True{}, u => list_any_with(~C, ~A, ~p, ctx, t))

def list_all(~A: Data, ~p: A -> Bool, xs: List<&2, A>) -> Bool:
  List.all(~&2, ~A, ~p, xs)

def list_all_with(~C: Data, ~A: Data, ~p: C -> A -> Bool, +ctx: C, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      Ctrl.when(Bool, p(ctx, h), u => list_all_with(~C, ~A, ~p, ctx, t), u => False{})

def list_index_with(
  ~C: Data, ~A: Data, ~p: C -> A -> Bool, +ctx: C, xs: List<&2, A>, +idx: U32
) -> Maybe<&2, U32>:
  match xs:
    case Nil{}:
      None{}
    case Con{h, t}:
      Ctrl.when(Maybe<&2, U32>, p(ctx, h),
        u => Some{idx},
        u => list_index_with(~C, ~A, ~p, ctx, t, (idx + 1 : U32)))

def list_init(-A: Data, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, Nil{}}:
      Nil{}
    case Con{x, rest}:
      Con{x, list_init(A, rest)}

def list_last_or(-A: Data, xs: List<&2, A>, d: A) -> A:
  Opt.opt_unwrap_or(A, List.last(&2, A, xs), d)

def list_unsnoc.cons(
  -A: Data, x: A, p: Sigma<&2, &2, List<&2, A>, _ => A>
) -> Sigma<&2, &2, List<&2, A>, _ => A>:
  (init, last) = p
  (Con{x, init}, last)

def list_unsnoc(-A: Data, xs: List<&2, A>) -> Maybe<&2, Sigma<&2, &2, List<&2, A>, _ => A>>:
  match xs:
    case Nil{}:
      None{}
    case Con{x, Nil{}}:
      Some{(Nil{}, x)}
    case Con{x, rest}:
      Opt.opt_map(
        Sigma<&2, &2, List<&2, A>, _ => A>,
        Sigma<&2, &2, List<&2, A>, _ => A>,
        list_unsnoc(A, rest),
        p => list_unsnoc.cons(A, x, p))

def str_list_has(xs: List<&2, String>, +k: String) -> Bool:
  List.contains(~String, ~String.eq, xs, k)

def str_list_add_unique(xs: List<&2, String>, +k: String) -> List<&2, String>:
  +xs2 = xs
  Bool.pick(List<&2, String>, str_list_has(xs2, k), xs2, Con{k, xs2})

def str_list_push_unseen(
  items: List<&2, String>, +visited: List<&2, String>, +todo: List<&2, String>
) -> List<&2, String>:
  match items:
    case Nil{}:
      todo
    case Con{+x, rest}:
      next_todo = Bool.pick(List<&2, String>, str_list_has(visited, x) || str_list_has(todo, x), todo, Con{x, todo})
      str_list_push_unseen(rest, visited, next_todo)

def str_list_intersects(needles: List<&2, String>, +hay: List<&2, String>) -> Bool:
  list_any_with(~List<&2, String>, ~String, ~(h => n => str_list_has(h, n)), hay, needles)

def str_list_has_dups.go(xs: List<&2, String>, +seen: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+h, t}:
      Ctrl.when(Bool, str_list_has(seen, h), u => True{}, u => str_list_has_dups.go(t, Con{h, seen}))

def str_list_has_dups(xs: List<&2, String>) -> Bool:
  str_list_has_dups.go(xs, Nil{})

def u32_list_eq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{x, xt} Con{y, yt}:
      Ctrl.when(Bool, U32.is_eq(x, y), u => u32_list_eq(xt, yt), u => False{})
    case _ _:
      False{}

def list_take(-A: Data, n: Nat, xs: List<&2, A>) -> List<&2, A>:
  List.take(&2, A, xs, n)

def list_drop(-A: Data, n: Nat, xs: List<&2, A>) -> List<&2, A>:
  List.drop(&2, A, xs, n)

def list_zip_push(
  -A: Data, -B: Data,
  xs: List<&2, A>, ys: List<&2, B>, acc: List<&2, Sigma<&2, &2, A, _ => B>>
) -> Maybe<&2, List<&2, Sigma<&2, &2, A, _ => B>>>:
  match xs ys:
    case Nil{} Nil{}:
      Some{acc}
    case Con{x, xt} Con{y, yt}:
      list_zip_push(A, B, xt, yt, Con{(x, y), acc})
    case _ _:
      None{}

def list_zip_acc(
  -A: Data, -B: Data,
  xs: List<&2, A>, ys: List<&2, B>, acc_rev: List<&2, Sigma<&2, &2, A, _ => B>>
) -> Maybe<&2, List<&2, Sigma<&2, &2, A, _ => B>>>:
  match xs ys:
    case Nil{} Nil{}:
      Some{List.reverse(&2, Sigma<&2, &2, A, _ => B>, acc_rev)}
    case Con{x, xt} Con{y, yt}:
      list_zip_acc(A, B, xt, yt, Con{(x, y), acc_rev})
    case _ _:
      None{}

def list_zip(
  -A: Data, -B: Data, xs: List<&2, A>, ys: List<&2, B>
) -> Maybe<&2, List<&2, Sigma<&2, &2, A, _ => B>>>:
  list_zip_acc(A, B, xs, ys, Nil{})
