import Base
import ../math/rational.bend as Q
import ../math/complex.bend as C
import ./exterior.bend as X

# The accepted column indices are listed in reverse order.
type Basis is Data:
  Span{rank: Nat, indices: List<&2,Nat>, form: X.Form}

def empty() -> Basis:
  Span{0n,[],X.Scalar{C.one()}}

# On dependence use a second pass through the column and normalize.
# This branch has no access to the previous form.
def select(dependent: Bool, r: Nat, indices: List<&2,Nat>, i: Nat,
           v: List<&2,C.C>, candidate: X.Form, inv: Q.Q) -> Basis:
  match dependent:
    case False{}: Span{1n+r,i <> indices,candidate}
    case True{}: Span{r,indices,X.scale(X.act(v,candidate),C.real(inv))}

def try_nonzero(inverse: Maybe<Q.Q>, state: Basis, i: Nat, +v: List<&2,C.C>) -> Basis:
  match inverse state:
    case None{} s: s
    case Some{inv} Span{+r,indices,form}:
      +candidate = X.act(v,form)
      dependent = Q.zero_test(X.weight(candidate,1n+r))
      select(dependent,r,indices,i,v,candidate,inv)

def insert(+v: List<&2,C.C>, i: Nat, state: Basis) -> Basis:
  norm = X.total(X.act(v,X.Scalar{C.one()}))
  try_nonzero(Q.inverse(norm),state,i,v)

def scan(vs: List<&2,List<&2,C.C>>, +i: Nat, state: Basis) -> Basis:
  match vs:
    case Nil{}: state
    case v <> tail: scan(tail,1n+i,insert(v,i,state))

def rank(state: Basis) -> Nat:
  match state:
    case Span{r,_,_}: r

def chosen(state: Basis) -> List<&2,Nat>:
  match state:
    case Span{_,indices,_}: indices

def form(state: Basis) -> X.Form:
  match state:
    case Span{_,_,s}: s
