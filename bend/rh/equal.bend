import Base
import ./words.bend as P

# An impossible EQ result lets us transport a trivial proof to any goal.
def goal(c: Cmp, A: Type) -> Type:
  match c:
    case EQ{}: A
    case _: {0n == 0n : Nat}

def lt(-A: Type, h: {LT{} == EQ{} : Cmp}) -> A:
  %h : goal(_,A)
  {==}

def gt(-A: Type, h: {GT{} == EQ{} : Cmp}) -> A:
  %h : goal(_,A)
  {==}

def index(i: Nat, j: Nat, h: {Nat.cmp(i,j) == EQ{} : Cmp}) -> {i == j : Nat}:
  match i j:
    case 0n 0n: {==}
    case 0n 1n+q: lt({0n == 1n+q : Nat},h)
    case 1n+p 0n: gt({1n+p == 0n : Nat},h)
    case 1n+p 1n+q:
      %index(p,q,h) : {1n+p == 1n+_ : Nat}
      {==}

# Both comparisons must be equal for the combined result to be EQ.
def split(c: Cmp, d: Cmp, h: {P.first(c,d) == EQ{} : Cmp}, -A: Type,
          k: {c == EQ{} : Cmp} -> {d == EQ{} : Cmp} -> A) -> A:
  match c:
    case LT{}: lt(A,h)
    case EQ{}: k({==},h)
    case GT{}: gt(A,h)

def equal(+w: List<&2,Nat>, +v: List<&2,Nat>, h: {P.cmp(w,v) == EQ{} : Cmp}) ->
  {w == v : List<&2,Nat>}:
  match w v:
    case Nil{} Nil{}: {==}
    case Nil{} j <> y: lt({[] == j <> y : List<&2,Nat>},h)
    case i <> x Nil{}: gt({i <> x == [] : List<&2,Nat>},h)
    case i <> x j <> y:
      split(Nat.cmp(i,j),P.cmp(x,y),h,{i <> x == j <> y : List<&2,Nat>},a => b =>
        %index(i,j,a) : {i <> x == _ <> y : List<&2,Nat>}
        %equal(x,y,b) : {i <> x == i <> _ : List<&2,Nat>}
        {==})
