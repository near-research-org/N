import Base
import ../math/units.bend as U
import ../math/local.bend as L
import ../math/rational.bend as Q
import ./determinant.bend as D
import ../adder/proof.bend as P

def Row(xs: List<&2,Q.Q>,+p: Nat) -> Type:
  match xs:
    case Nil{}: {0n == 0n : Nat}
    case a <> tail: (U.Invertible(L.size(a),p) & Row(tail,p))

def Matrix(xs: List<&2,List<&2,Q.Q>>,+p: Nat) -> Type:
  match xs:
    case Nil{}: {0n == 0n : Nat}
    case row <> tail: (Row(row,p) & Matrix(tail,p))

# A minor can use a given cell many times. Retain every modular
# inverse for subsequent reads, including the one just inspected.

def read(+xs: List<&2,Q.Q>,+p: Nat,+i: Nat,h: Row(xs,p),-T: Type,
         k: Row(xs,p) -> U.Invertible(L.size(D.column(xs,i)),p) -> T) -> T:
  match xs i:
    case Nil{} _: k(h,U.one(p))
    case +x <> +tail 0n:
      (head,rest) = h
      (+u,both) = head
      (+q,eq) = both
      P.duplicate(Nat.mul(L.size(x),u),1n+Nat.mul(q,p),eq,T,
        a => b => k(((u,q,a),rest),(u,q,b)))
    case +x <> +tail 1n+j:
      (head,rest) = h
      read(tail,p,j,rest,T,again => cell => k((head,again),cell))

def entry(+xs: List<&2,List<&2,Q.Q>>,+p: Nat,+i: Nat,+j: Nat,h: Matrix(xs,p),-T: Type,
          k: Matrix(xs,p) -> U.Invertible(L.size(D.cell(xs,i,j)),p) -> T) -> T:
  match xs i:
    case Nil{} _: k(h,U.one(p))
    case +row <> +tail 0n:
      (first,rest) = h
      read(row,p,j,first,T,again => cell => k((again,rest),cell))
    case +row <> +tail 1n+s:
      (first,rest) = h
      entry(tail,p,s,j,rest,T,again => cell => k((first,again),cell))

def pass(+xs: List<&2,List<&2,Q.Q>>,+p: Nat,+t: D.Term,h: Matrix(xs,p),-T: Type,
         k: Matrix(xs,p) -> U.Invertible(L.size(D.run(xs,t)),p) -> T) -> T:
  match t:
    case D.Null{}: k(h,U.one(p))
    case D.UnitTerm{}: k(h,U.one(p))
    case D.Cell{i,j}: entry(xs,p,i,j,h,T,k)
    case D.Mul{+x,+y}:
      +a = D.run(xs,x)
      +b = D.run(xs,y)
      pass(xs,p,x,h,T,m => s => pass(xs,p,y,m,T,n => u => k(n,
        %Equal.sym(Nat,L.size(Q.mul(a,b)),Nat.mul(L.size(a),L.size(b)),L.times(a,b)) :
          U.Invertible(_,p)
        U.product(L.size(a),L.size(b),p,s,u))))
    case D.Sub{+x,+y}:
      +a = D.run(xs,x)
      +b = D.run(xs,y)
      pass(xs,p,x,h,T,m => s => pass(xs,p,y,m,T,n => u => k(n,
        %Equal.sym(Nat,L.size(Q.sub(a,b)),Nat.mul(L.size(a),L.size(b)),L.sub(a,b)) :
          U.Invertible(_,p)
        U.product(L.size(a),L.size(b),p,s,u))))

def regular(+xs: List<&2,List<&2,Q.Q>>,+r: Nat,+t: D.Term,h: Matrix(xs,2n+r)) ->
  {L.order(L.denominator(D.run(xs,t)),r) == 0n : Nat}:
  +d = L.denominator(D.run(xs,t))
  pass(xs,2n+r,t,h,{L.order(d,r) == 0n : Nat},m => unit => L.unit(d,r,unit))

def Shape(xs: List<&2,List<&2,Q.Q>>,n: Nat,+d: Nat) -> Type:
  match xs n:
    case Nil{} 0n: {0n == 0n : Nat}
    case row <> tail 1n+k: ({List.length(&2,Q.Q,row) == d : Nat} & Shape(tail,k,d))
    case _ _: {False{} == True{} : Bool}
