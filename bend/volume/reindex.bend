import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./inverses.bend as U
import ./lattice.bend as V

# A permutation certificate by deletion. Consuming each occurrence
# separately rejects a repeated label even when two values agree.
def Labels() -> Data: List<&2,Nat>
def range(n: Nat) -> Labels:
  match n:
    case 0n: []
    case 1n++i: i <> range(i)

def keep(match_head: Bool,y: Nat,ys: Labels,rest: Labels) -> Labels:
  match match_head:
    case True{}: ys
    case False{}: y <> rest

def erase(+x: Nat,ys: Labels) -> Labels:
  match ys:
    case Nil{}: []
    case +y <> +tail: keep(Nat.is_eq(x,y),y,tail,erase(x,tail))

def has(+x: Nat,ys: Labels) -> Bool:
  match ys:
    case Nil{}: False{}
    case y <> tail: Nat.is_eq(x,y) || has(x,tail)

def perm(xs: Labels,+ys: Labels) -> Bool:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}: True{}
        case _ <> _: False{}
    case +x <> rest: has(x,ys) && perm(rest,erase(x,ys))

def sum(~X: Data,~f: @+v:X -> @+b:Bool -> @+i:Nat -> Nat,
        +v: X,+b: Bool,xs: Labels) -> Nat:
  match xs:
    case Nil{}: 0n
    case x <> rest: Nat.add(f(v,b,x),sum(~X,~f,v,b,rest))

def pop(~X: Data,~f: @+v:X -> @+b:Bool -> @+i:Nat -> Nat,
        +v: X,+b: Bool,+x: Nat,+y: Nat,+ys: Labels,+hit: Bool,
        e: {Nat.is_eq(x,y) == hit : Bool},h: {(hit || has(x,ys)) == True{} : Bool},
        later: {has(x,ys) == True{} : Bool} ->
          {sum(~X,~f,v,b,ys) == Nat.add(f(v,b,x),sum(~X,~f,v,b,erase(x,ys))) : Nat}) ->
  {sum(~X,~f,v,b,y <> ys) == Nat.add(f(v,b,x),sum(~X,~f,v,b,keep(hit,y,ys,erase(x,ys)))) : Nat}:
  match hit:
    case True{}:
      %V.equal(x,y,e) : {Nat.add(f(v,b,_),sum(~X,~f,v,b,ys)) == Nat.add(f(v,b,x),sum(~X,~f,v,b,ys)) : Nat}
      {==}
    case False{}:
      +a = f(v,b,y)
      +c = f(v,b,x)
      +d = sum(~X,~f,v,b,erase(x,ys))
      %Equal.sym(Nat,sum(~X,~f,v,b,ys),Nat.add(c,d),later(h)) : {Nat.add(a,_) == Nat.add(c,Nat.add(a,d)) : Nat}
      P.swap(a,c,d)

def remove(~X: Data,~f: @+v:X -> @+b:Bool -> @+i:Nat -> Nat,
           +v: X,+b: Bool,+x: Nat,+ys: Labels,h: {has(x,ys) == True{} : Bool}) ->
  {sum(~X,~f,v,b,ys) == Nat.add(f(v,b,x),sum(~X,~f,v,b,erase(x,ys))) : Nat}:
  match ys:
    case Nil{}: M.impossible({0n == Nat.add(f(v,b,x),0n) : Nat},h)
    case +y <> +tail:
      pop(~X,~f,v,b,x,y,tail,Nat.is_eq(x,y),{==},h,k => remove(~X,~f,v,b,x,tail,k))

def exchange(~X: Data,~f: @+v:X -> @+b:Bool -> @+i:Nat -> Nat,
             +v: X,+b: Bool,+xs: Labels,+ys: Labels,h: {perm(xs,ys) == True{} : Bool}) ->
  {sum(~X,~f,v,b,xs) == sum(~X,~f,v,b,ys) : Nat}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}: {==}
        case +y <> +tail:
          M.impossible({0n == sum(~X,~f,v,b,y <> tail) : Nat},h)
    case +x <> +rest:
      +l = sum(~X,~f,v,b,x <> rest)
      +r = sum(~X,~f,v,b,ys)
      U.both(has(x,ys),perm(rest,erase(x,ys)),h,{l == r : Nat},one => more =>
        %Equal.sym(Nat,r,Nat.add(f(v,b,x),sum(~X,~f,v,b,erase(x,ys))),remove(~X,~f,v,b,x,ys,one)) :
          {l == _ : Nat}
        %exchange(~X,~f,v,b,rest,erase(x,ys),more) : {l == Nat.add(f(v,b,x),_) : Nat}
        {==})
