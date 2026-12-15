import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./cyclic.bend as C
import ./positive.bend as N
import ./units.bend as U

def hit(+i: Nat,+j: Nat) -> Nat:
  match i j:
    case 0n 0n: 1n
    case 1n+x 1n+y: hit(x,y)
    case _ _: 0n
def raw(+i: Nat,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n++k: Nat.add(hit(i,k),raw(i,k))
def drop(+i: Nat,+n: Nat) -> {raw(1n+i,1n+n) == raw(i,n) : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      %drop(i,k) : {raw(1n+i,2n+k) == Nat.add(hit(i,k),_) : Nat}
      {==}
def first(+n: Nat) -> {raw(0n,1n+n) == 1n : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: first(k)
def single(+i: Nat,+n: Nat,h: M.Le(1n+i,n)) -> {raw(i,n) == 1n : Nat}:
  match i n:
    case +x 0n: M.impossible({raw(x,0n) == 1n : Nat},h)
    case 0n 1n+k: first(k)
    case 1n+x 1n+k:
      %single(x,k,h) : {raw(1n+x,1n+k) == _ : Nat}
      drop(x,k)

def shifted(+p: B.Bits,+i: Nat,+a: Nat,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n++k: Nat.add(hit(i,C.red(p,Nat.add(a,k))),shifted(p,i,a,k))
def count(+p: B.Bits,+i: Nat,n: Nat) -> Nat: shifted(p,i,0n,n)
def prefix(+p: B.Bits,+i: Nat,+n: Nat,+h: {Nat.is_le(n,N.value(p)) == True{} : Bool}) ->
  {count(p,i,n) == raw(i,n) : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      %C.small(p,k,h) : {count(p,i,1n+k) == Nat.add(hit(i,_),raw(i,k)) : Nat}
      %prefix(p,i,k,M.more(k,B.value(p),h)) : {count(p,i,1n+k) == Nat.add(hit(i,C.red(p,k)),_) : Nat}
      {==}
def once(+p: B.Bits,+i: Nat,h: M.Le(1n+i,N.value(p))) ->
  {count(p,i,N.value(p)) == 1n : Nat}:
  %single(i,N.value(p),h) : {count(p,i,N.value(p)) == _ : Nat}
  prefix(p,i,N.value(p),M.same(N.value(p)))

# Compare a window of n+1 samples with the window omitting its first.
def slide(+p: B.Bits,+i: Nat,+a: Nat,+n: Nat) ->
  {shifted(p,i,a,1n+n) == Nat.add(hit(i,C.red(p,a)),shifted(p,i,1n+a,n)) : Nat}:
  match n:
    case 0n:
      %P.zero(a) : {shifted(p,i,a,1n) == Nat.add(hit(i,C.red(p,_)),0n) : Nat}
      {==}
    case 1n++k:
      +x = hit(i,C.red(p,1n+Nat.add(a,k)))
      +y = hit(i,C.red(p,a))
      +z = shifted(p,i,1n+a,k)
      +l = shifted(p,i,a,2n+k)
      %P.swap(x,y,z) : {l == _ : Nat}
      %slide(p,i,a,k) : {l == Nat.add(x,_) : Nat}
      %P.succ(a,k) : {l == Nat.add(hit(i,C.red(p,_)),shifted(p,i,a,1n+k)) : Nat}
      {==}

def wrap(+p: B.Bits,+a: Nat) ->
  {C.red(p,Nat.add(a,N.value(p))) == C.red(p,a) : Nat}:
  %P.zero(N.value(p)) : {C.red(p,Nat.add(a,_)) == C.red(p,a) : Nat}
  C.shift(p,a,1n)

def orbit(+p: B.Bits,+i: Nat,+a: Nat,h: M.Le(1n+i,N.value(p))) ->
  {shifted(p,i,a,N.value(p)) == 1n : Nat}:
  match a:
    case 0n: once(p,i,h)
    case 1n++k:
      +n = N.value(p)
      +x = hit(i,C.red(p,k))
      +y = shifted(p,i,1n+k,n)
      U.cancel(x,y,1n,
        %slide(p,i,k,n) : {_ == Nat.add(x,1n) : Nat}
        %orbit(p,i,k,h) : {shifted(p,i,k,1n+n) == Nat.add(x,_) : Nat}
        %wrap(p,k) : {shifted(p,i,k,1n+n) == Nat.add(hit(i,_),shifted(p,i,k,n)) : Nat}
        {==})

# In coordinates omitting the last root, coordinate i is the number
# of visits to i minus the number of visits to the omitted root.
def cancel(+p: B.Bits,+i: Nat,+a: Nat,h: M.Le(1n+i,B.value(p))) ->
  {shifted(p,i,a,N.value(p)) == shifted(p,B.value(p),a,N.value(p)) : Nat}:
  %Equal.sym(Nat,shifted(p,B.value(p),a,N.value(p)),1n,orbit(p,B.value(p),a,M.same(B.value(p)))) :
    {shifted(p,i,a,N.value(p)) == _ : Nat}
  orbit(p,i,a,M.more(1n+i,B.value(p),h))
