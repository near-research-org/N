import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../primes/division.bend as D
import ../math/positive.bend as N
import ../math/radix.bend as X
import ../math/radix_complete.bend as H
import ./inverses.bend as U
import ./lattice.bend as V
import ./paths.bend as L

# One bit per residue position. A place seen on the first side
# contributes to the last column, its complement to the last row.
# Indices name the shifts, in their respective local coordinates.
def Layout() -> Data: List<&2,Bool>
def width(ms: Layout) -> Nat: List.length(&2,Bool,ms)
def count(p: B.Bits,ms: Layout) -> Nat: N.repeat(N.value(p),width(ms))
type Slot is Data:
  End{}
  Cell{column: Nat,row: Nat,next: Slot}

def split(+p: B.Bits,ms: Layout,xs: X.Digits) -> Slot:
  match ms xs:
    case False{} <> tail x <> rest: Cell{X.digit(x,p),0n,split(p,tail,rest)}
    case True{} <> tail x <> rest: Cell{0n,X.digit(x,p),split(p,tail,rest)}
    case _ _: End{}
def at(+p: B.Bits,+ms: Layout,i: Nat) -> Slot:
  split(p,ms,X.expand(p,width(ms),B.encode(i)))
def read(+p: B.Bits,x: Slot) -> Nat:
  match x:
    case End{}: 0n
    case Cell{a,b,rest}: Nat.add(Nat.add(a,b),Nat.mul(read(p,rest),N.value(p)))
def origin(ms: Layout) -> Slot:
  match ms:
    case Nil{}: End{}
    case _ <> tail: Cell{0n,0n,origin(tail)}

def zero(+p: B.Bits,+ms: Layout) -> {at(p,ms,0n) == origin(ms) : Slot}:
  match ms:
    case Nil{}: {==}
    case False{} <> +tail: Equal.cong(Slot,Slot,t => Cell{0n,0n,t},at(p,tail,0n),origin(tail),zero(p,tail))
    case True{} <> +tail: Equal.cong(Slot,Slot,t => Cell{0n,0n,t},at(p,tail,0n),origin(tail),zero(p,tail))

def recover(+p: B.Bits,+ms: Layout,+z: B.Bits) ->
  {read(p,split(p,ms,X.expand(p,width(ms),z))) == X.code(p,X.expand(p,width(ms),z)) : Nat}:
  match ms:
    case Nil{}: {==}
    case False{} <> +tail:
      +x = D.residue(z,p)
      +q = X.quotient(z,p)
      +xs = X.expand(p,width(tail),q)
      +a = read(p,split(p,tail,xs))
      +l = Nat.add(Nat.add(X.digit(x,p),0n),Nat.mul(a,N.value(p)))
      %Equal.sym(Nat,X.code(p,x <> xs),Nat.add(X.digit(x,p),Nat.mul(X.code(p,xs),N.value(p))),
        X.step(p,x,X.pack(p,xs))) : {l == _ : Nat}
      %recover(p,tail,q) : {l == Nat.add(X.digit(x,p),Nat.mul(_,N.value(p))) : Nat}
      %P.zero(X.digit(x,p)) : {l == Nat.add(_,Nat.mul(a,N.value(p))) : Nat}
      {==}
    case True{} <> +tail:
      +x = D.residue(z,p)
      +q = X.quotient(z,p)
      +xs = X.expand(p,width(tail),q)
      +l = Nat.add(X.digit(x,p),Nat.mul(read(p,split(p,tail,xs)),N.value(p)))
      %Equal.sym(Nat,X.code(p,x <> xs),Nat.add(X.digit(x,p),Nat.mul(X.code(p,xs),N.value(p))),
        X.step(p,x,X.pack(p,xs))) : {l == _ : Nat}
      %recover(p,tail,q) : {l == Nat.add(X.digit(x,p),Nat.mul(_,N.value(p))) : Nat}
      {==}

def inverse(+p: B.Bits,+ms: Layout,+i: Nat,h: M.Le(1n+i,count(p,ms))) ->
  {read(p,at(p,ms,i)) == i : Nat}:
  +z = B.encode(i)
  +a = read(p,at(p,ms,i))
  %P.encode(i) : {a == _ : Nat}
  %H.complete(p,width(ms),z,
    %Equal.sym(Nat,B.value(z),i,P.encode(i)) : M.Le(1n+_,count(p,ms))
    h) : {a == _ : Nat}
  recover(p,ms,z)

def same(x: Slot,y: Slot) -> Bool:
  match x y:
    case End{} End{}: True{}
    case Cell{a,b,xs} Cell{c,d,ys}: Nat.is_eq(a,c) && (Nat.is_eq(b,d) && same(xs,ys))
    case _ _: False{}
def self(+x: Slot) -> {same(x,x) == True{} : Bool}:
  match x:
    case End{}: {==}
    case Cell{+a,+b,+xs}:
      %Equal.sym(Bool,Nat.is_eq(a,a),True{},L.self_eq(a)) :
        {(_ && (Nat.is_eq(b,b) && same(xs,xs))) == True{} : Bool}
      %Equal.sym(Bool,Nat.is_eq(b,b),True{},L.self_eq(b)) :
        {(_ && same(xs,xs)) == True{} : Bool}
      self(xs)

def agree(+p: B.Bits,+x: Slot,+y: Slot,h: {same(x,y) == True{} : Bool}) ->
  {read(p,x) == read(p,y) : Nat}:
  match x y:
    case End{} End{}: {==}
    case End{} Cell{+c,+d,+ys}: M.impossible({0n == read(p,Cell{c,d,ys}) : Nat},h)
    case Cell{+a,+b,+xs} End{}: M.impossible({read(p,Cell{a,b,xs}) == 0n : Nat},h)
    case Cell{+a,+b,+xs} Cell{+c,+d,+ys}:
      +u = read(p,Cell{a,b,xs})
      +v = read(p,Cell{c,d,ys})
      +k = N.value(p)
      U.both(Nat.is_eq(a,c),Nat.is_eq(b,d) && same(xs,ys),h,{u == v : Nat},left => rest =>
        U.both(Nat.is_eq(b,d),same(xs,ys),rest,{u == v : Nat},right => tail =>
          %V.equal(a,c,left) : {u == Nat.add(Nat.add(_,d),Nat.mul(read(p,ys),k)) : Nat}
          %V.equal(b,d,right) : {u == Nat.add(Nat.add(a,_),Nat.mul(read(p,ys),k)) : Nat}
          %agree(p,xs,ys,tail) : {u == Nat.add(Nat.add(a,b),Nat.mul(_,k)) : Nat}
          {==}))

def distinct(+p: B.Bits,+ms: Layout,+i: Nat,+j: Nat,a: M.Le(1n+i,count(p,ms)),b: M.Le(1n+j,count(p,ms)),
             h: {same(at(p,ms,i),at(p,ms,j)) == True{} : Bool}) ->
  {i == j : Nat}:
  %inverse(p,ms,i,a) : {_ == j : Nat}
  %inverse(p,ms,j,b) : {read(p,at(p,ms,i)) == _ : Nat}
  agree(p,at(p,ms,i),at(p,ms,j),h)

def positive(+p: B.Bits,+ms: Layout) -> M.Le(1n,count(p,ms)):
  %N.power_ok(p,width(ms)) : M.Le(1n,_)
  M.zero(B.value(N.power(p,width(ms))))

def decide(+b: Bool,-T: Type,yes: {b == True{} : Bool} -> T,no: {b == False{} : Bool} -> T) -> T:
  match b:
    case True{}: yes({==})
    case False{}: no({==})

def apart(+p: B.Bits,+ms: Layout,+i: Nat,+j: Nat,a: M.Le(1n+i,count(p,ms)),b: M.Le(1n+j,count(p,ms)),
          ne: {Nat.is_eq(i,j) == False{} : Bool}) ->
  {same(at(p,ms,i),at(p,ms,j)) == False{} : Bool}:
  +u = same(at(p,ms,i),at(p,ms,j))
  decide(u,{u == False{} : Bool},eq =>
    M.impossible({u == False{} : Bool},
      %ne : {_ == True{} : Bool}
      %distinct(p,ms,i,j,a,b,eq) : {Nat.is_eq(i,_) == True{} : Bool}
      L.self_eq(i)),x => x)

def less(+i: Nat,+j: Nat,h: M.Le(1n+i,j)) -> {Nat.is_eq(i,j) == False{} : Bool}:
  match i j:
    case +k 0n: M.impossible({Nat.is_eq(k,0n) == False{} : Bool},h)
    case 0n 1n+q: {==}
    case 1n+k 1n+q: less(k,q,h)
