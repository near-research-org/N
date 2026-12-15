import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/positive.bend as N
import ../math/power_laws.bend as W
import ../math/products.bend as A
import ./inverses.bend as U
import ./level_rank.bend as L
import ./reindex.bend as R
import ./split_residue.bend as S

# Each middle coordinate sees every place, in the same order.
def append(xs: S.Layout,ys: S.Layout) -> S.Layout:
  match xs:
    case Nil{}: ys
    case x <> rest: x <> append(rest,ys)
def copies(+places: S.Layout,n: Nat) -> S.Layout:
  match n:
    case 0n: []
    case 1n+i: append(places,copies(places,i))
def sum(rs: R.Labels) -> Nat:
  match rs:
    case Nil{}: 0n
    case r <> rest: Nat.add(r,sum(rest))
def length(rs: R.Labels) -> Nat: List.length(&2,Nat,rs)
def layout(places: S.Layout,rs: R.Labels) -> S.Layout: copies(places,sum(rs))

def plus(+xs: S.Layout,+ys: S.Layout) ->
  {S.width(append(xs,ys)) == Nat.add(S.width(xs),S.width(ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case _ <> +rest:
      Equal.cong(Nat,Nat,x => 1n+x,S.width(append(rest,ys)),Nat.add(S.width(rest),S.width(ys)),plus(rest,ys))
def times(+places: S.Layout,+n: Nat) ->
  {S.width(copies(places,n)) == Nat.mul(n,S.width(places)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+i:
      +f = S.width(places)
      %times(places,i) : {S.width(copies(places,1n+i)) == Nat.add(f,_) : Nat}
      plus(places,copies(places,i))
def width(+places: S.Layout,+rs: R.Labels) ->
  {S.width(layout(places,rs)) == Nat.mul(S.width(places),sum(rs)) : Nat}:
  %A.flip(sum(rs),S.width(places)) : {S.width(layout(places,rs)) == _ : Nat}
  times(places,sum(rs))

def fits(+cap: Nat,rs: R.Labels) -> Bool:
  match rs:
    case Nil{}: True{}
    case r <> rest: Nat.is_le(r,cap) && fits(cap,rest)
def limit(+cap: Nat,+rs: R.Labels,h: {fits(cap,rs) == True{} : Bool}) ->
  M.Le(sum(rs),Nat.mul(length(rs),cap)):
  match rs:
    case Nil{}: {==}
    case +r <> +rest:
      +b = Nat.mul(length(rest),cap)
      U.both(Nat.is_le(r,cap),fits(cap,rest),h,M.Le(Nat.add(r,sum(rest)),Nat.add(cap,b)),
        a => k => M.sum(r,cap,sum(rest),b,a,limit(cap,rest,k)))

def bound(+p: B.Bits,+places: S.Layout,+rs: R.Labels,+cap: Nat,h: {fits(cap,rs) == True{} : Bool}) ->
  M.Le(S.count(p,layout(places,rs)),N.repeat(N.repeat(N.value(p),Nat.mul(S.width(places),cap)),length(rs))):
  +q = N.value(p)
  +f = S.width(places)
  +n = length(rs)
  +a = S.count(p,layout(places,rs))
  +d = Nat.mul(f,cap)
  %Equal.sym(Nat,N.repeat(N.repeat(q,d),n),N.repeat(q,Nat.mul(n,d)),W.iterate(q,d,n)) : M.Le(a,_)
  %A.swap(f,n,cap) : M.Le(a,N.repeat(q,_))
  %Equal.sym(Nat,S.width(layout(places,rs)),Nat.mul(f,sum(rs)),width(places,rs)) :
    M.Le(N.repeat(q,_),N.repeat(q,Nat.mul(f,Nat.mul(n,cap))))
  L.power(p,Nat.mul(f,sum(rs)),Nat.mul(f,Nat.mul(n,cap)),A.left(f,sum(rs),Nat.mul(n,cap),limit(cap,rs,h)))
