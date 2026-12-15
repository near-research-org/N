import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./combine.bend as C
import ./jet_chain.bend as J
import ./table_mass.bend as D
import ./tree_scale.bend as X

def items(+d: Nat,xs: C.Points) -> Nat:
  match xs:
    case Nil{}: 0n
    case x <> tail: Nat.add(B.value(C.weight(d,x)),items(d,tail))

def mass(ls: C.Plan) -> Nat:
  match ls:
    case Nil{}: 1n
    case C.Cut{d,xs} <> rest: Nat.mul(items(d,xs),mass(rest))

def count(ls: C.Plan) -> Nat:
  match ls:
    case Nil{}: 1n
    case C.Cut{_,xs} <> rest: Nat.mul(List.length(&2,C.Point,xs),count(rest))

# The route determines the leaf vector but never its contribution
# to the weight or the number of paths.
def weighted(~f: C.Points -> S.Vector,+ls: C.Plan,+route: C.Points) ->
  {T.total(False{},C.build(~f,ls,True{},route)) == mass(ls) : Nat}:
  match ls:
    case Nil{}: P.encode(1n)
    case C.Cut{_,Nil{}} <> _: {==}
    case C.Cut{+d,+x <> +xs} <> +rest:
      +w = C.weight(d,x)
      +a = B.value(w)
      +b = items(d,xs)
      +c = mass(rest)
      +t = C.build(~f,rest,True{},x <> route)
      +tail: C.Plan = C.Cut{d,xs} <> rest
      +u = T.total(False{},C.build(~f,tail,True{},route))
      +l = Nat.add(T.total(False{},X.scale(w,t)),u)
      %Equal.sym(Nat,Nat.mul(Nat.add(a,b),c),Nat.add(Nat.mul(a,c),Nat.mul(b,c)),M.distribute(a,b,c)) :
        {l == _ : Nat}
      %weighted(~f,tail,route) : {l == Nat.add(Nat.mul(a,c),_) : Nat}
      %weighted(~f,rest,x <> route) : {l == Nat.add(Nat.mul(a,_),u) : Nat}
      %X.mass(w,t) : {l == Nat.add(_,u) : Nat}
      {==}

def sized(~f: C.Points -> S.Vector,+ls: C.Plan,+route: C.Points) ->
  {T.total(True{},C.build(~f,ls,True{},route)) == count(ls) : Nat}:
  match ls:
    case Nil{}: {==}
    case C.Cut{_,Nil{}} <> _: {==}
    case C.Cut{+d,+x <> +xs} <> +rest:
      +w = C.weight(d,x)
      +t = C.build(~f,rest,True{},x <> route)
      +tail: C.Plan = C.Cut{d,xs} <> rest
      +u = T.total(True{},C.build(~f,tail,True{},route))
      +l = Nat.add(T.total(True{},X.scale(w,t)),u)
      %sized(~f,tail,route) : {l == Nat.add(count(rest),_) : Nat}
      %sized(~f,rest,x <> route) : {l == Nat.add(_,u) : Nat}
      %X.count(w,t) : {l == Nat.add(_,u) : Nat}
      {==}

def total(~f: C.Points -> S.Vector,+ls: C.Plan) ->
  {J.weight(T.paths(C.flat(~f,ls))) == mass(ls) : Nat}:
  %weighted(~f,ls,[]) : {J.weight(T.paths(C.flat(~f,ls))) == _ : Nat}
  D.amount(False{},C.flat(~f,ls))

def length(~f: C.Points -> S.Vector,+ls: C.Plan) ->
  {List.length(&2,J.Path,T.paths(C.flat(~f,ls))) == count(ls) : Nat}:
  %sized(~f,ls,[]) : {List.length(&2,J.Path,T.paths(C.flat(~f,ls))) == _ : Nat}
  D.amount(True{},C.flat(~f,ls))
