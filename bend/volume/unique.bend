import Base
import ./reindex.bend as R
import ./finite_image.bend as F
import ./inverses.bend as U
import ./selection.bend as S
import ../adder/monotone.bend as M

def unique(xs: R.Labels) -> Bool:
  match xs:
    case Nil{}: True{}
    case +x <> +tail: Bool.not(R.has(x,tail)) && unique(tail)

# Sorting preserves membership, including when insertion passes the head.
def swap(+a: Bool,+b: Bool,+c: Bool) -> {(a || (b || c)) == (b || (a || c)) : Bool}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def placed(+b: Bool,+z: Nat,+x: Nat,+y: Nat,+ys: R.Labels,
           h: {R.has(z,F.insert(x,ys)) == R.has(z,x <> ys) : Bool}) ->
  {R.has(z,F.place(b,x,y,ys,F.insert(x,ys))) == R.has(z,x <> y <> ys) : Bool}:
  match b:
    case True{}: {==}
    case False{}:
      %Equal.sym(Bool,R.has(z,F.insert(x,ys)),R.has(z,x <> ys),h) :
        {(Nat.is_eq(z,y) || _) == R.has(z,x <> y <> ys) : Bool}
      swap(Nat.is_eq(z,y),Nat.is_eq(z,x),R.has(z,ys))

def inserted(+z: Nat,+x: Nat,+ys: R.Labels) ->
  {R.has(z,F.insert(x,ys)) == R.has(z,x <> ys) : Bool}:
  match ys:
    case Nil{}: {==}
    case +y <> +tail: placed(Nat.is_le(y,x),z,x,y,tail,inserted(z,x,tail))

def sorted(+z: Nat,+xs: R.Labels) -> {R.has(z,F.sort(xs)) == R.has(z,xs) : Bool}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      %sorted(z,tail) : {R.has(z,F.insert(x,F.sort(tail))) == (Nat.is_eq(z,x) || _) : Bool}
      inserted(z,x,F.sort(tail))

def sharpen(+x: Nat,+y: Nat,h: M.Le(y,x),k: {Bool.not(Nat.is_eq(x,y)) == True{} : Bool}) ->
  M.Le(1n+y,x):
  match x y:
    case 0n 0n: M.impossible(M.Le(1n,0n),k)
    case 0n 1n+j: M.impossible(M.Le(2n+j,0n),h)
    case 1n+i 0n: M.zero(i)
    case 1n+i 1n+j: sharpen(i,j,h,k)

def neither(+a: Bool,+b: Bool,h: {Bool.not(a || b) == True{} : Bool},-T: Type,
            k: {Bool.not(a) == True{} : Bool} -> {Bool.not(b) == True{} : Bool} -> T) -> T:
  match a:
    case True{}: M.impossible(T,h)
    case False{}: k({==},h)

def cons(+n: Nat,+x: Nat,+xs: R.Labels,h: M.Le(1n+x,n),k: {F.descent(xs,x) == True{} : Bool}) ->
  {F.descent(x <> xs,n) == True{} : Bool}:
  %Equal.sym(Bool,Nat.is_le(1n+x,n),True{},h) : {(_ && F.descent(xs,x)) == True{} : Bool}
  k

# Maintain a strict upper bound as insertion moves down the list.
def place(+b: Bool,+n: Nat,+x: Nat,+y: Nat,+ys: R.Labels,e: {Nat.is_le(y,x) == b : Bool},
          a: M.Le(1n+x,n),c: M.Le(1n+y,n),d: {F.descent(ys,y) == True{} : Bool},
          h: {Bool.not(R.has(x,y <> ys)) == True{} : Bool},
          later: M.Le(1n+x,y) -> {F.descent(ys,y) == True{} : Bool} ->
            {Bool.not(R.has(x,ys)) == True{} : Bool} -> {F.descent(F.insert(x,ys),y) == True{} : Bool}) ->
  {F.descent(F.place(b,x,y,ys,F.insert(x,ys)),n) == True{} : Bool}:
  match b:
    case True{}:
      neither(Nat.is_eq(x,y),R.has(x,ys),h,{F.descent(x <> y <> ys,n) == True{} : Bool},
        p => q => cons(n,x,y <> ys,a,cons(x,y,ys,sharpen(x,y,e,p),d)))
    case False{}:
      neither(Nat.is_eq(x,y),R.has(x,ys),h,{F.descent(y <> F.insert(x,ys),n) == True{} : Bool},
        p => q => cons(n,y,F.insert(x,ys),c,later(S.greater(y,x,e),d,q)))

def insert(+ys: R.Labels,+x: Nat,+n: Nat,a: M.Le(1n+x,n),d: {F.descent(ys,n) == True{} : Bool},
           h: {Bool.not(R.has(x,ys)) == True{} : Bool}) ->
  {F.descent(F.insert(x,ys),n) == True{} : Bool}:
  match ys:
    case Nil{}: cons(n,x,[],a,{==})
    case +y <> +tail:
      U.both(Nat.is_le(1n+y,n),F.descent(tail,y),d,{F.descent(F.insert(x,y <> tail),n) == True{} : Bool},
        c => r => place(Nat.is_le(y,x),n,x,y,tail,{==},a,c,r,h,p => q => t => insert(tail,x,y,p,q,t)))

def drop(+n: Nat,+xs: R.Labels,h: {F.descent(xs,n) == True{} : Bool}) -> {F.strict(xs) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      U.both(Nat.is_le(1n+x,n),F.descent(tail,x),h,{F.descent(tail,x) == True{} : Bool},a => r => r)

def strict(+x: Nat,+ys: R.Labels,d: {F.strict(ys) == True{} : Bool},
           h: {Bool.not(R.has(x,ys)) == True{} : Bool}) -> {F.strict(F.insert(x,ys)) == True{} : Bool}:
  match ys:
    case Nil{}: {==}
    case +y <> +tail:
      +n = Nat.add(1n,Nat.add(x,y))
      drop(n,F.insert(x,y <> tail),insert(y <> tail,x,n,M.append(x,y),cons(n,y,tail,M.widen(y,y,x,M.same(y)),d),h))

def distinct(+xs: R.Labels,h: {unique(xs) == True{} : Bool}) -> {F.distinct(xs) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      U.both(Bool.not(R.has(x,tail)),unique(tail),h,{F.distinct(x <> tail) == True{} : Bool},
        a => r => strict(x,F.sort(tail),distinct(tail,r),
          %Equal.sym(Bool,R.has(x,F.sort(tail)),R.has(x,tail),sorted(x,tail)) : {Bool.not(_) == True{} : Bool}
          a))
