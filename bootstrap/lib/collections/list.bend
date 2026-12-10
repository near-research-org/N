# Collection helpers for Stage-0 bootstrap modules.
import Base
import ../core/control.bend as Ctrl

def str_list_has(xs: List<&2, String>, +k: String) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+h, t}:
      Ctrl.when(Bool, String.eq(h, k), u => True{}, u => str_list_has(t, k))

def u32_list_eq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{x, xt} Con{y, yt}:
      Ctrl.when(Bool, U32.is_eq(x, y), u => u32_list_eq(xt, yt), u => False{})
    case _ _:
      False{}

def list_take(-A: Data, n: Nat, xs: List<&2, A>) -> List<&2, A>:
  match n xs:
    case 0n _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case 1n+p Con{h, t}:
      Con{h, list_take(A, p, t)}

def list_drop(-A: Data, n: Nat, xs: List<&2, A>) -> List<&2, A>:
  match n xs:
    case 0n s:
      s
    case _ Nil{}:
      Nil{}
    case 1n+p Con{_, t}:
      list_drop(A, p, t)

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
