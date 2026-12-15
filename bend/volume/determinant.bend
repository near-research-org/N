import Base
import ../adder/monotone.bend as M
import ../math/rational.bend as Q

# A division-free expression over the entries of a square matrix.
type Term is Data:
  Null{}
  UnitTerm{}
  Cell{row: Nat,col: Nat}
  Sub{x: Term,y: Term}
  Mul{x: Term,y: Term}

def axes(+n: Nat) -> List<&2,Nat>:
  match n:
    case 0n: []
    case 1n+k: k <> axes(k)

def restore(xs: List<&2,Nat>,ys: List<&2,Nat>) -> List<&2,Nat>:
  match xs:
    case Nil{}: ys
    case x <> tail: restore(tail,x <> ys)

# Rows and columns are both in descending order. Each row starts
# with a positive sign. Passing a column negates the remaining sum.
def expand(+n: Nat,right: List<&2,Nat>,+left: List<&2,Nat>) -> Term:
  match n right:
    case 0n _: UnitTerm{}
    case 1n+k Nil{}: Null{}
    case 1n+k +j <> +js:
      Sub{Mul{Cell{k,j},expand(k,restore(left,js),[])},expand(1n+k,js,j <> left)}

def det(+n: Nat) -> Term: expand(n,axes(n),[])

def column(xs: List<&2,Q.Q>,i: Nat) -> Q.Q:
  match xs i:
    case Nil{} _: Q.natural(0n)
    case x <> _ 0n: x
    case _ <> tail 1n+k: column(tail,k)

def cell(rows: List<&2,List<&2,Q.Q>>,i: Nat,j: Nat) -> Q.Q:
  match rows i:
    case Nil{} _: Q.natural(0n)
    case xs <> _ 0n: column(xs,j)
    case _ <> tail 1n+k: cell(tail,k,j)

def run(+rows: List<&2,List<&2,Q.Q>>,t: Term) -> Q.Q:
  match t:
    case Null{}: Q.natural(0n)
    case UnitTerm{}: Q.natural(1n)
    case Cell{i,j}: cell(rows,i,j)
    case Sub{x,y}: Q.sub(run(rows,x),run(rows,y))
    case Mul{x,y}: Q.mul(run(rows,x),run(rows,y))

# f is a nonnegative defect. For a local norm take log^+ |value|,
# including f(0) = 0. On both operations f(x op y) <= f(x)+f(y).

def Rules(~A: Data,~f: @+m:A -> @+t:Term -> Nat,+m: A,+t: Term) -> Type:
  match t:
    case Null{}: {f(m,Null{}) == 0n : Nat}
    case UnitTerm{}: {f(m,UnitTerm{}) == 0n : Nat}
    case Cell{i,j}: {f(m,Cell{i,j}) == 0n : Nat}
    case Mul{+x,+y}:
      (M.Le(f(m,Mul{x,y}),Nat.add(f(m,x),f(m,y))) &
       (Rules(~A,~f,m,x) & Rules(~A,~f,m,y)))
    case Sub{+x,+y}:
      (M.Le(f(m,Sub{x,y}),Nat.add(f(m,x),f(m,y))) &
       (Rules(~A,~f,m,x) & Rules(~A,~f,m,y)))

def none(+x: Nat,h: M.Le(x,0n)) -> {x == 0n : Nat}:
  match x:
    case 0n: {==}
    case 1n+k: M.impossible({1n+k == 0n : Nat},h)

def step(+x: Nat,+y: Nat,+z: Nat,h: M.Le(z,Nat.add(x,y)),a: {x == 0n : Nat},b: {y == 0n : Nat}) ->
  {z == 0n : Nat}:
  none(z,%a : M.Le(z,Nat.add(_,0n))
    %b : M.Le(z,Nat.add(x,_))
    h)

def integral(~A: Data,~f: @+m:A -> @+t:Term -> Nat,+m: A,+t: Term,h: Rules(~A,~f,m,t)) ->
  {f(m,t) == 0n : Nat}:
  match t:
    case Null{}: h
    case UnitTerm{}: h
    case Cell{i,j}: h
    case Mul{+x,+y}:
      (scale,both) = h
      (a,b) = both
      step(f(m,x),f(m,y),f(m,Mul{x,y}),scale,integral(~A,~f,m,x,a),integral(~A,~f,m,y,b))
    case Sub{+x,+y}:
      (scale,both) = h
      (a,b) = both
      step(f(m,x),f(m,y),f(m,Sub{x,y}),scale,integral(~A,~f,m,x,a),integral(~A,~f,m,y,b))
