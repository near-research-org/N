import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./class_chain.bend as T
import ./fixed_sum.bend as F
import ./jet_chain.bend as J
import ./reindex.bend as R

def amount(+c: Bool,+t: T.Tree) ->
  {T.amount(c,T.paths(t)) == T.total(c,t) : Nat}:
  +l = T.amount(c,T.paths(t))
  %P.zero(T.total(c,t)) : {l == _ : Nat}
  %T.none(c) : {l == Nat.add(T.total(c,t),_) : Nat}
  T.added(t,c,[],[])

# A descending range visits the new head last. Move its contribution
# to the front for both the count and the sum of weights.
def shift(+c: Bool,+d: Nat,+a: F.Entry,+xs: F.Table,+n: Nat) ->
  {T.total(c,F.tree(d,a <> xs,R.range(1n+n))) ==
    Nat.add(T.total(c,F.seed(d,a)),T.total(c,F.tree(d,xs,R.range(n)))) : Nat}:
  match n:
    case 0n: {==}
    case 1n+j:
      +x = T.total(c,F.seed(d,F.get(xs,j)))
      +y = T.total(c,F.seed(d,a))
      +z = T.total(c,F.tree(d,xs,R.range(j)))
      +u = T.total(c,F.tree(d,a <> xs,R.range(1n+j)))
      %Equal.sym(Nat,u,Nat.add(y,z),shift(c,d,a,xs,j)) :
        {Nat.add(x,_) == Nat.add(y,Nat.add(x,z)) : Nat}
      P.swap(x,y,z)

def count(+d: Nat,+xs: F.Table) ->
  {List.length(&2,J.Path,T.paths(F.sum(d,xs))) == List.length(&2,F.Entry,xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case F.At{+p,+v} <> +tail:
      +n = List.length(&2,F.Entry,tail)
      +t = F.sum(d,F.At{p,v} <> tail)
      +u = F.sum(d,tail)
      %Equal.sym(Nat,T.amount(True{},T.paths(t)),T.total(True{},t),amount(True{},t)) : {_ == 1n+n : Nat}
      %count(d,tail) : {T.total(True{},t) == 1n+_ : Nat}
      %Equal.sym(Nat,T.amount(True{},T.paths(u)),T.total(True{},u),amount(True{},u)) :
        {T.total(True{},t) == 1n+_ : Nat}
      shift(True{},d,F.At{p,v},tail,n)

def bound(+d: Nat,+xs: F.Table,h: F.Weights(d,xs)) ->
  M.Le(J.weight(T.paths(F.sum(d,xs))),Nat.mul(List.length(&2,F.Entry,xs),d)):
  match xs:
    case Nil{}: {==}
    case F.At{+p,+v} <> +tail:
      (one,more) = h
      +n = List.length(&2,F.Entry,tail)
      +t = F.sum(d,F.At{p,v} <> tail)
      +u = F.sum(d,tail)
      +x = B.value(F.weight(d,p))
      +y = T.total(False{},u)
      +z = Nat.mul(n,d)
      %Equal.sym(Nat,J.weight(T.paths(t)),T.total(False{},t),amount(False{},t)) : M.Le(_,Nat.add(d,z))
      %Equal.sym(Nat,T.total(False{},t),Nat.add(x,y),shift(False{},d,F.At{p,v},tail,n)) : M.Le(_,Nat.add(d,z))
      %amount(False{},u) : M.Le(Nat.add(x,_),Nat.add(d,z))
      M.sum(x,d,J.weight(T.paths(u)),z,
        %one : M.Le(x,_)
        %Equal.sym(Nat,Nat.mul(x,1n+p),Nat.add(x,Nat.mul(x,p)),P.mul_succ(x,p)) : M.Le(x,_)
        M.append(x,Nat.mul(x,p)),
        bound(d,tail,more))
