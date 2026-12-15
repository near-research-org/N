import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./affine_character.bend as F
import ./character.bend as H
import ./cyclic.bend as C
import ./cyclic_pair.bend as R
import ./pairing.bend as V
import ./positive.bend as N
import ./products.bend as A

# Count powers of z in the unnormalised Fourier kernel. The phase
# starts at a. Each coordinate adds k*j for j in [0,N).
def count(+p: B.Bits,+i: Nat,ks: V.Vec,+a: Nat,n: Nat) -> Nat:
  match ks:
    case Nil{}: H.hit(i,C.red(p,a))
    case +k <> +tail:
      match n:
        case 0n: 0n
        case 1n++j:
          Nat.add(count(p,i,tail,Nat.add(a,Nat.mul(k,j)),N.value(p)),count(p,i,k <> tail,a,j))

def size(+p: B.Bits,ks: V.Vec) -> Nat: N.repeat(N.value(p),List.length(&2,Nat,ks))
def silent(ks: V.Vec) -> Bool:
  match ks:
    case Nil{}: True{}
    case 0n <> tail: silent(tail)
    case _: False{}

def copies(+p: B.Bits,+i: Nat,+ks: V.Vec,+a: Nat,+n: Nat) ->
  {count(p,i,0n <> ks,a,n) == Nat.mul(n,count(p,i,ks,a,N.value(p))) : Nat}:
  match n:
    case 0n: {==}
    case 1n++j:
      +l = count(p,i,0n <> ks,a,1n+j)
      +x = count(p,i,ks,a,N.value(p))
      %copies(p,i,ks,a,j) : {l == Nat.add(x,_) : Nat}
      %P.zero(a) : {l == Nat.add(count(p,i,ks,_,N.value(p)),count(p,i,0n <> ks,a,j)) : Nat}
      {==}

def diagonal(+p: B.Bits,+i: Nat,+ks: V.Vec,+a: Nat,h: {silent(ks) == True{} : Bool}) ->
  {count(p,i,ks,a,N.value(p)) == Nat.mul(size(p,ks),H.hit(i,C.red(p,a))) : Nat}:
  match ks:
    case Nil{}:
      +x = H.hit(i,C.red(p,a))
      Equal.sym(Nat,Nat.add(x,0n),x,P.zero(x))
    case 0n <> +tail:
      +l = count(p,i,0n <> tail,a,N.value(p))
      +x = H.hit(i,C.red(p,a))
      %Equal.sym(Nat,Nat.mul(size(p,0n <> tail),x),Nat.mul(N.value(p),Nat.mul(size(p,tail),x)),
        A.assoc(N.value(p),size(p,tail),x)) : {l == _ : Nat}
      %diagonal(p,i,tail,a,h) : {l == Nat.mul(N.value(p),_) : Nat}
      copies(p,i,tail,a,N.value(p))
    case (1n++k) <> +tail:
      +v: V.Vec = (1n+k) <> tail
      M.impossible({count(p,i,v,a,N.value(p)) == Nat.mul(size(p,v),H.hit(i,C.red(p,a))) : Nat},h)

# If the remaining digits are silent, each visit contributes
# one copy for every possible choice of those digits.
def sweep(+p: B.Bits,+i: Nat,+ks: V.Vec,+a: Nat,+k: Nat,+n: Nat,
          +h: {silent(ks) == True{} : Bool}) ->
  {count(p,i,k <> ks,a,n) == Nat.mul(size(p,ks),F.visits(p,i,a,k,n)) : Nat}:
  match n:
    case 0n: Equal.sym(Nat,Nat.mul(size(p,ks),0n),0n,A.zero(size(p,ks)))
    case 1n++j:
      +l = count(p,i,k <> ks,a,1n+j)
      +b = Nat.add(a,Nat.mul(k,j))
      +x = H.hit(i,C.red(p,b))
      +y = F.visits(p,i,a,k,j)
      +m = size(p,ks)
      %Equal.sym(Nat,Nat.mul(m,Nat.add(x,y)),Nat.add(Nat.mul(m,x),Nat.mul(m,y)),P.add_right(m,x,y)) : {l == _ : Nat}
      %diagonal(p,i,ks,b,h) : {l == Nat.add(_,Nat.mul(m,y)) : Nat}
      %sweep(p,i,ks,a,k,j,h) : {l == Nat.add(count(p,i,ks,b,N.value(p)),_) : Nat}
      {==}

def decide(+b: Bool,-T: Type,yes: {b == True{} : Bool} -> T,no: {b == False{} : Bool} -> T) -> T:
  match b:
    case True{}: yes({==})
    case False{}: no({==})

def one_at(x: Nat) -> Bool:
  match x:
    case 1n: True{}
    case _: False{}
def valid(+x: Nat,h: {one_at(x) == True{} : Bool}) -> {x == 1n : Nat}:
  match x:
    case 0n: M.impossible({0n == 1n : Nat},h)
    case 1n: {==}
    case 2n+j: M.impossible({2n+j == 1n : Nat},h)
def select(-T: Data,b: Bool,x: T,y: T) -> T:
  match b:
    case True{}: x
    case False{}: y

def search(+p: B.Bits,+k: Nat,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n++j:
      select(Nat,one_at(C.red(p,Nat.mul(k,1n+j))),1n+j,search(p,k,j))
def inv(+p: B.Bits,k: Nat) -> Nat: search(p,k,B.value(p))
def unit(+p: B.Bits,+k: Nat) -> Bool: one_at(C.red(p,Nat.mul(k,inv(p,k))))

# Only the last nonzero digit ever has to be inverted.
def ready(+p: B.Bits,ks: V.Vec) -> Bool:
  match ks:
    case Nil{}: False{}
    case k <> +tail:
      select(Bool,silent(tail),unit(p,k),ready(p,tail))
def after(ks: V.Vec) -> V.Vec:
  match ks:
    case Nil{}: []
    case _ <> tail: tail
def pick(+p: B.Bits,+k: Nat,+ks: V.Vec,h: {ready(p,k <> ks) == True{} : Bool},q: {silent(ks) == True{} : Bool}) ->
  {unit(p,k) == True{} : Bool}:
  %q : {select(Bool,_,unit(p,k),ready(p,ks)) == True{} : Bool}
  h

def skip(+p: B.Bits,+k: Nat,+ks: V.Vec,h: {ready(p,k <> ks) == True{} : Bool},q: {silent(ks) == False{} : Bool}) ->
  {ready(p,ks) == True{} : Bool}:
  %q : {select(Bool,_,unit(p,k),ready(p,ks)) == True{} : Bool}
  h

def partial(+p: B.Bits,+i: Nat,+ks: V.Vec,+n: Nat,+a: Nat) -> Type:
  {count(p,i,ks,a,n) == count(p,B.value(p),ks,a,n) : Nat}

def last(+p: B.Bits,+i: Nat,+k: Nat,+ks: V.Vec,+a: Nat,
         h: {ready(p,k <> ks) == True{} : Bool},+q: {silent(ks) == True{} : Bool},
         b: M.Le(1n+i,B.value(p))) -> partial(p,i,k <> ks,N.value(p),a):
  +d = B.value(p)
  +n = N.value(p)
  +u = inv(p,k)
  +l = count(p,i,k <> ks,a,n)
  %Equal.sym(Nat,count(p,d,k <> ks,a,n),Nat.mul(size(p,ks),F.visits(p,d,a,k,n)),sweep(p,d,ks,a,k,n,q)) : {l == _ : Nat}
  %F.cancel(p,i,a,k,u,valid(C.red(p,Nat.mul(k,u)),pick(p,k,ks,h,q)),b) : {l == Nat.mul(size(p,ks),_) : Nat}
  sweep(p,i,ks,a,k,n,q)

def shorter(+v: Bool,+n: Nat,+m: Nat,h: {v == False{} : Bool},q: {v == True{} : Bool}) ->
  {n == m : Nat}:
  M.impossible({n == m : Nat},%h : {_ == True{} : Bool} q)

# The digit where cancellation happens must run over a full period.
# All outer digits may be summed over arbitrary prefixes.
def cancel(+p: B.Bits,+i: Nat,+ks: V.Vec,+n: Nat,+a: Nat,
           +h: {ready(p,ks) == True{} : Bool},+b: {Nat.is_le(1n+i,B.value(p)) == True{} : Bool},
           end: {silent(after(ks)) == True{} : Bool} -> {n == N.value(p) : Nat}) ->
  partial(p,i,ks,n,a):
  match ks:
    case Nil{}: M.impossible(partial(p,i,[],n,a),h)
    case +k <> +tail:
      match n:
        case 0n: {==}
        case 1n++j:
          +t: V.Vec = k <> tail
          +x = Nat.add(a,Nat.mul(k,j))
          +m = N.value(p)
          +l = count(p,i,t,a,1n+j)
          decide(silent(tail),partial(p,i,t,1n+j,a),
            +q => %Equal.sym(Nat,1n+j,m,end(q)) : partial(p,i,t,_,a)
              last(p,i,k,tail,a,h,q,b),
            +q =>
              %cancel(p,i,tail,m,x,skip(p,k,tail,h,q),b,_ => {==}) :
                {l == Nat.add(_,count(p,B.value(p),t,a,j)) : Nat}
              %cancel(p,i,t,j,a,h,b,r => shorter(silent(tail),j,m,q,r)) :
                {l == Nat.add(count(p,i,tail,x,m),_) : Nat}
              {==})

# For small levels we can check invertibility of all nonzero
# residues once, independently of the dimension or sample.
def table(+p: B.Bits,n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n++k: unit(p,1n+k) && table(p,k)
def field(+p: B.Bits) -> Bool: Nat.is_le(1n,B.value(p)) && table(p,B.value(p))
def both(+a: Bool,+b: Bool,h: {(a && b) == True{} : Bool},-T: Type,
         k: {a == True{} : Bool} -> {b == True{} : Bool} -> T) -> T:
  match a:
    case False{}: M.impossible(T,h)
    case True{}: k({==},h)
def boundary(+k: Nat,+j: Nat,b: M.Le(k,j),r: {Nat.is_le(1n+k,j) == False{} : Bool}) ->
  {j == k : Nat}:
  match k j:
    case 0n 0n: {==}
    case 0n 1n++y: M.impossible({1n+y == 0n : Nat},%r : {_ == True{} : Bool} M.zero(y))
    case 1n++x 0n: M.impossible({0n == 1n+x : Nat},b)
    case 1n++x 1n++y: Equal.cong(Nat,Nat,t => 1n+t,y,x,boundary(x,y,b,r))
def lookup(+p: B.Bits,+n: Nat,+k: Nat,h: {table(p,n) == True{} : Bool},b: M.Le(1n+k,n)) ->
  {unit(p,1n+k) == True{} : Bool}:
  match n:
    case 0n: M.impossible({unit(p,1n+k) == True{} : Bool},b)
    case 1n++j:
      both(unit(p,1n+j),table(p,j),h,{unit(p,1n+k) == True{} : Bool},x => y =>
        decide(Nat.is_le(1n+k,j),{unit(p,1n+k) == True{} : Bool},q => lookup(p,j,k,y,q),
          r => %boundary(k,j,b,r) : {unit(p,1n+_) == True{} : Bool} x))

def nonzero(+p: B.Bits,+k: Nat,+ks: V.Vec,h: {field(p) == True{} : Bool},
            b: M.Le(k,B.value(p)),q: {silent(k <> ks) == False{} : Bool},r: {silent(ks) == True{} : Bool}) ->
  {unit(p,k) == True{} : Bool}:
  match k:
    case 0n: M.impossible({unit(p,0n) == True{} : Bool},%q : {_ == True{} : Bool} r)
    case 1n++j:
      both(Nat.is_le(1n,B.value(p)),table(p,B.value(p)),h,{unit(p,1n+j) == True{} : Bool},
        _ => t => lookup(p,B.value(p),j,t,b))

def available(+p: B.Bits,+v: V.Vec,+h: {field(p) == True{} : Bool},q: {silent(R.reduce(p,v)) == False{} : Bool}) ->
  {ready(p,R.reduce(p,v)) == True{} : Bool}:
  match v:
    case Nil{}: M.impossible({ready(p,[]) == True{} : Bool},Equal.sym(Bool,True{},False{},q))
    case +x <> +tail:
      +k = C.red(p,x)
      +t = R.reduce(p,tail)
      decide(silent(t),{ready(p,k <> t) == True{} : Bool},
        +r => %Equal.sym(Bool,silent(t),True{},r) : {select(Bool,_,unit(p,k),ready(p,t)) == True{} : Bool}
          nonzero(p,k,t,h,C.bound(p,x),q,r),
        +r => %Equal.sym(Bool,silent(t),False{},r) : {select(Bool,_,unit(p,k),ready(p,t)) == True{} : Bool}
          available(p,tail,h,r))
