import Base
import ../adder/proof.bend as P
import ./class_chain.bend as T
import ./fixed_sum.bend as F
import ./jet_chain.bend as J
import ./reindex.bend as R

def total(+den: Nat,xs: F.Table,+b: Bool,+i: Nat,+ks: J.Steps) -> Nat:
  match xs:
    case Nil{}: 0n
    case a <> tail: Nat.add(T.value(b,i,ks,F.seed(den,a)),total(den,tail,b,i,ks))

# range lists indices in descending order. Move index zero past
# each higher index while shifting the remaining lookups to the tail.
def shift(+den: Nat,+a: F.Entry,+xs: F.Table,+b: Bool,+i: Nat,+ks: J.Steps,+n: Nat) ->
  {F.total(den,a <> xs,i,ks,b,R.range(1n+n)) ==
    Nat.add(T.value(b,i,ks,F.seed(den,a)),F.total(den,xs,i,ks,b,R.range(n))) : Nat}:
  match n:
    case 0n: {==}
    case 1n+j:
      +x = T.value(b,i,ks,F.seed(den,F.get(xs,j)))
      +y = T.value(b,i,ks,F.seed(den,a))
      +z = F.total(den,xs,i,ks,b,R.range(j))
      +u = F.total(den,a <> xs,i,ks,b,R.range(1n+j))
      %Equal.sym(Nat,u,Nat.add(y,z),shift(den,a,xs,b,i,ks,j)) :
        {Nat.add(x,_) == Nat.add(y,Nat.add(x,z)) : Nat}
      P.swap(x,y,z)

def fold(+den: Nat,+xs: F.Table,+b: Bool,+i: Nat,+ks: J.Steps) ->
  {T.value(b,i,ks,F.sum(den,xs)) == total(den,xs,b,i,ks) : Nat}:
  match xs:
    case Nil{}: F.split(den,[],i,ks,b,[])
    case +a <> +tail:
      +x = T.value(b,i,ks,F.seed(den,a))
      +l = T.value(b,i,ks,F.sum(den,a <> tail))
      %fold(den,tail,b,i,ks) : {l == Nat.add(x,_) : Nat}
      %Equal.sym(Nat,T.value(b,i,ks,F.sum(den,tail)),F.total(den,tail,i,ks,b,F.labels(tail)),
        F.split(den,tail,i,ks,b,F.labels(tail))) : {l == Nat.add(x,_) : Nat}
      %shift(den,a,tail,b,i,ks,List.length(&2,F.Entry,tail)) : {l == _ : Nat}
      F.split(den,a <> tail,i,ks,b,F.labels(a <> tail))
