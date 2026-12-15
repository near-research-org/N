import Base
import ../adder/monotone.bend as M
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./combine.bend as C
import ./fixed_mean.bend as W
import ./inverses.bend as U
import ./jet_chain.bend as J
import ./multi_cut.bend as Y
import ./reindex.bend as R
import ./transfer_action.bend as A
import ./tuple.bend as V

# Exact weights include the nonzero denominator condition, even
# at an empty cut where the point checks would be vacuous.
def layer(+d: Nat,+xs: C.Points,h: {C.exact(d,xs) == True{} : Bool}) -> M.Le(1n,d):
  match xs:
    case Nil{}: h
    case +x <> +tail:
      U.both(C.verified(d,x),C.exact(d,tail),h,M.Le(1n,d),_ => rest => layer(d,tail,rest))
def positive(+ls: C.Plan,h: {C.valid(ls) == True{} : Bool}) -> M.Le(1n,C.product(ls)):
  match ls:
    case Nil{}: {==}
    case C.Cut{+d,+xs} <> +tail:
      U.both(C.exact(d,xs),C.valid(tail),h,M.Le(1n,Nat.mul(d,C.product(tail))),one => rest =>
        M.product(1n,d,1n,C.product(tail),layer(d,xs,one),positive(tail,rest)))

def tree(~f: R.Labels -> S.Vector,~den: Nat -> Nat,~pts: Nat -> C.Points,n: Nat) -> T.Tree:
  C.flat(~(V.leaf(~f)),Y.plan(~den,~pts,n))

# The same unfolding certificates serve both chains, before and
# after the action, and both components of a signed coordinate.
def ordinary(~f: R.Labels -> S.Vector,~den: Nat -> Nat,~pts: Nat -> C.Points,~dom: Nat -> R.Labels,
             ~ok: Nat -> Bool,
             ~good: @+j:Nat -> @+v:V.Test -> @+ps:C.Points -> @+ys:R.Labels -> {ok(j) == True{} : Bool} ->
               V.Law(~f,den(j),pts(j),dom(j),v,ps,ys),
             +n: Nat,+i: Nat,+us: J.Steps,+ks: J.Steps,+passes: {Y.passes(~ok,n) == True{} : Bool},
             valid: {C.valid(Y.plan(~den,~pts,n)) == True{} : Bool},
             h: W.Same(i,us,ks,tree(~f,~den,~pts,n))) ->
  A.Same(Y.ordinary(~f,~dom,n),i,us,ks):
  +ls = Y.plan(~den,~pts,n)
  A.transfer(C.product(ls),tree(~f,~den,~pts,n),Y.ordinary(~f,~dom,n),i,us,ks,positive(ls,valid),h,
    Y.unfold(~f,~den,~pts,~dom,~ok,~good,n,False{},i,us,passes),
    Y.unfold(~f,~den,~pts,~dom,~ok,~good,n,True{},i,us,passes),
    Y.unfold(~f,~den,~pts,~dom,~ok,~good,n,False{},i,ks,passes),
    Y.unfold(~f,~den,~pts,~dom,~ok,~good,n,True{},i,ks,passes))
