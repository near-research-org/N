import Base
import ./reindex.bend as R
import ./inverses.bend as U
import ../adder/monotone.bend as M

# Sort only the labels present, largest first. Keep equal entries so
# strict descent detects every collision.
def place(first: Bool,x: Nat,y: Nat,ys: R.Labels,rest: R.Labels) -> R.Labels:
  match first:
    case True{}: x <> y <> ys
    case False{}: y <> rest

def insert(+x: Nat,ys: R.Labels) -> R.Labels:
  match ys:
    case Nil{}: [x]
    case +y <> +tail: place(Nat.is_le(y,x),x,y,tail,insert(x,tail))

def sort(xs: R.Labels) -> R.Labels:
  match xs:
    case Nil{}: []
    case x <> tail: insert(x,sort(tail))

def descent(xs: R.Labels,n: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case +x <> tail: Nat.is_le(1n+x,n) && descent(tail,x)

def strict(xs: R.Labels) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> tail: descent(tail,x)

def distinct(xs: R.Labels) -> Bool: strict(sort(xs))

def below(+n: Nat,xs: R.Labels) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> tail: Nat.is_le(1n+x,n) && below(n,tail)

def size(xs: R.Labels) -> Nat: List.length(&2,Nat,xs)

def placed(+b: Bool,+x: Nat,+y: Nat,+ys: R.Labels,+rest: R.Labels,
           e: {size(rest) == 1n+size(ys) : Nat}) ->
  {size(place(b,x,y,ys,rest)) == 2n+size(ys) : Nat}:
  match b:
    case True{}: {==}
    case False{}: Equal.cong(Nat,Nat,i => 1n+i,size(rest),1n+size(ys),e)

def grows(+x: Nat,+ys: R.Labels) -> {size(insert(x,ys)) == 1n+size(ys) : Nat}:
  match ys:
    case Nil{}: {==}
    case +y <> +tail: placed(Nat.is_le(y,x),x,y,tail,insert(x,tail),grows(x,tail))

def length(+xs: R.Labels) -> {size(sort(xs)) == size(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      %length(tail) : {size(insert(x,sort(tail))) == 1n+_ : Nat}
      grows(x,sort(tail))

def cons(+n: Nat,+x: Nat,+xs: R.Labels,h: M.Le(1n+x,n),k: {below(n,xs) == True{} : Bool}) ->
  {below(n,x <> xs) == True{} : Bool}:
  %Equal.sym(Bool,Nat.is_le(1n+x,n),True{},h) : {(_ && below(n,xs)) == True{} : Bool}
  k

def place_below(+b: Bool,+n: Nat,+x: Nat,+y: Nat,+ys: R.Labels,
                h: M.Le(1n+x,n),k: {below(n,y <> ys) == True{} : Bool},
                later: M.Le(1n+x,n) -> {below(n,ys) == True{} : Bool} ->
                  {below(n,insert(x,ys)) == True{} : Bool}) ->
  {below(n,place(b,x,y,ys,insert(x,ys))) == True{} : Bool}:
  match b:
    case True{}: cons(n,x,y <> ys,h,k)
    case False{}:
      U.both(Nat.is_le(1n+y,n),below(n,ys),k,{below(n,y <> insert(x,ys)) == True{} : Bool},
        a => rest => cons(n,y,insert(x,ys),a,later(h,rest)))

def insert_below(+n: Nat,+x: Nat,+ys: R.Labels,h: M.Le(1n+x,n),k: {below(n,ys) == True{} : Bool}) ->
  {below(n,insert(x,ys)) == True{} : Bool}:
  match ys:
    case Nil{}: cons(n,x,[],h,k)
    case +y <> +tail:
      place_below(Nat.is_le(y,x),n,x,y,tail,h,k,a => r => insert_below(n,x,tail,a,r))

def sort_below(+n: Nat,+xs: R.Labels,h: {below(n,xs) == True{} : Bool}) ->
  {below(n,sort(xs)) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      U.both(Nat.is_le(1n+x,n),below(n,tail),h,{below(n,insert(x,sort(tail))) == True{} : Bool},
        a => r => insert_below(n,x,sort(tail),a,sort_below(n,tail,r)))

def descending_bound(+xs: R.Labels,+n: Nat,h: {descent(xs,n) == True{} : Bool}) ->
  M.Le(size(xs),n):
  match xs:
    case Nil{}: M.zero(n)
    case +x <> +tail:
      U.both(Nat.is_le(1n+x,n),descent(tail,x),h,M.Le(1n+size(tail),n),
        a => r => M.trans(1n+size(tail),1n+x,n,descending_bound(tail,x,r),a))

def sorted_bound(+n: Nat,+xs: R.Labels,h: {strict(xs) == True{} : Bool},
                 fits: {below(n,xs) == True{} : Bool}) -> M.Le(size(xs),n):
  match xs:
    case Nil{}: M.zero(n)
    case +x <> +tail:
      U.both(Nat.is_le(1n+x,n),below(n,tail),fits,M.Le(1n+size(tail),n),
        a => rest => M.trans(1n+size(tail),1n+x,n,descending_bound(tail,x,h),a))

def bound(+n: Nat,+xs: R.Labels,h: {distinct(xs) == True{} : Bool},
          fits: {below(n,xs) == True{} : Bool}) -> M.Le(List.length(&2,Nat,xs),n):
  %length(xs) : M.Le(_,n)
  sorted_bound(n,sort(xs),h,sort_below(n,xs,fits))
