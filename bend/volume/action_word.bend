import Base
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./combine.bend as C
import ./fixed_mean.bend as W
import ./jet_chain.bend as J
import ./plan_action.bend as P
import ./rail_balance.bend as D

# Each generator supplies its own permutations of the same source
# layers. Generators need not commute and no product table is needed.
def Valid(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,+ls: C.Plan,us: J.Steps) -> Type:
  match us:
    case Nil{}: {0n == 0n : Nat}
    case +k <> tail:
      &ps:P.Stages -> ({P.plan(~point,ps) == ls : C.Plan} &
        ({P.ready(~f,~point,k,ps) == True{} : Bool} & Valid(~f,~point,ls,tail)))
def prepend(us: J.Steps,ks: J.Steps) -> J.Steps:
  match us:
    case Nil{}: ks
    case k <> tail: k <> prepend(tail,ks)
def fixed(~f: C.Points -> S.Vector,~point: Nat -> Nat -> C.Point,
          +ls: C.Plan,+us: J.Steps,+i: Nat,+ks: J.Steps,h: Valid(~f,~point,ls,us)) ->
  W.Same(i,prepend(us,ks),ks,C.flat(~f,ls)):
  match us:
    case Nil{}: {==}
    case +k <> +tail:
      (+ps,pair) = h
      (same,rest) = pair
      (ready,later) = rest
      +vs = prepend(tail,ks)
      +ws: J.Steps = k <> vs
      +t = C.flat(~f,ls)
      D.trans(T.value(False{},i,ws,t),T.value(True{},i,ws,t),T.value(False{},i,vs,t),
        T.value(True{},i,vs,t),T.value(False{},i,ks,t),T.value(True{},i,ks,t),
        %same : W.Same(i,ws,vs,C.flat(~f,_))
        P.checked(~f,~point,ps,i,k,vs,ready),
        fixed(~f,~point,ls,tail,i,ks,later))
