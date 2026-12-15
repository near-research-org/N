import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./character.bend as H
import ./cyclic.bend as C
import ./cyclic_pair.bend as R
import ./positive.bend as N
import ./products.bend as A
import ./word_log.bend as L

def visits(+p: B.Bits,+i: Nat,+a: Nat,+k: Nat,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n++j: Nat.add(H.hit(i,C.red(p,Nat.add(a,Nat.mul(k,j)))),visits(p,i,a,k,j))

def diagonal(+x: Nat) -> {H.hit(x,x) == 1n : Nat}:
  match x:
    case 0n: {==}
    case 1n+j: diagonal(j)

# Multiplying residues can merge hits. A left inverse gives the reverse bound.
def transform(+p: B.Bits,+u: Nat,+d: Nat,+x: Nat) -> Nat:
  C.red(p,Nat.add(d,Nat.mul(u,x)))
def next(+p: B.Bits,+u: Nat,+d: Nat,+x: Nat) ->
  {transform(p,u,Nat.add(d,u),x) == transform(p,u,d,1n+x) : Nat}:
  %Equal.sym(Nat,Nat.mul(u,1n+x),Nat.add(u,Nat.mul(u,x)),P.mul_succ(u,x)) :
    {transform(p,u,Nat.add(d,u),x) == C.red(p,Nat.add(d,_)) : Nat}
  Equal.cong(Nat,Nat,t => C.red(p,t),Nat.add(Nat.add(d,u),Nat.mul(u,x)),Nat.add(d,Nat.add(u,Nat.mul(u,x))),P.assoc(d,u,Nat.mul(u,x)))
def push(+p: B.Bits,+u: Nat,+x: Nat,+y: Nat,+d: Nat) ->
  M.Le(H.hit(x,y),H.hit(transform(p,u,d,x),transform(p,u,d,y))):
  match x y:
    case 0n 0n:
      +f = transform(p,u,d,0n)
      %Equal.sym(Nat,H.hit(f,f),1n,diagonal(f)) : M.Le(1n,_) {==}
    case 0n 1n++b: M.zero(H.hit(transform(p,u,d,0n),transform(p,u,d,1n+b)))
    case 1n++a 0n: M.zero(H.hit(transform(p,u,d,1n+a),transform(p,u,d,0n)))
    case 1n++a 1n++b:
      %next(p,u,d,a) : M.Le(H.hit(a,b),H.hit(_,transform(p,u,d,1n+b)))
      %next(p,u,d,b) : M.Le(H.hit(a,b),H.hit(transform(p,u,Nat.add(d,u),a),_))
      push(p,u,a,b,Nat.add(d,u))

def unscale(+p: B.Bits,+k: Nat,+u: Nat,+x: Nat,h: {C.red(p,Nat.mul(k,u)) == 1n : Nat}) ->
  {C.red(p,Nat.mul(k,C.red(p,Nat.mul(u,x)))) == C.red(p,x) : Nat}:
  +l = C.red(p,Nat.mul(k,C.red(p,Nat.mul(u,x))))
  %P.zero(x) : {l == C.red(p,_) : Nat}
  %h : {l == C.red(p,Nat.mul(_,x)) : Nat}
  %Equal.sym(Nat,C.red(p,Nat.mul(C.red(p,Nat.mul(k,u)),x)),C.red(p,Nat.mul(Nat.mul(k,u),x)),
    C.mul_left(p,Nat.mul(k,u),x)) : {l == _ : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.mul(k,u),x),Nat.mul(k,Nat.mul(u,x)),A.assoc(k,u,x)) : {l == C.red(p,_) : Nat}
  C.mul_right(p,k,Nat.mul(u,x))


def preserve(+p: B.Bits,+k: Nat,+u: Nat,+i: Nat,+j: Nat,
             +h: {C.red(p,Nat.mul(k,u)) == 1n : Nat},b: M.Le(i,B.value(p)),c: M.Le(j,B.value(p))) ->
  {H.hit(i,j) == H.hit(C.red(p,Nat.mul(u,i)),C.red(p,Nat.mul(u,j))) : Nat}:
  +x = C.red(p,Nat.mul(u,i))
  +y = C.red(p,Nat.mul(u,j))
  L.both(H.hit(i,j),H.hit(x,y),push(p,u,i,j,0n),
    %C.small(p,i,b) : M.Le(H.hit(x,y),H.hit(_,j))
    %C.small(p,j,c) : M.Le(H.hit(x,y),H.hit(C.red(p,i),_))
    %unscale(p,k,u,i,h) : M.Le(H.hit(x,y),H.hit(_,C.red(p,j)))
    %unscale(p,k,u,j,h) : M.Le(H.hit(x,y),H.hit(C.red(p,Nat.mul(k,x)),_))
    push(p,k,x,y,0n))

def straighten(+p: B.Bits,+a: Nat,+k: Nat,+u: Nat,+j: Nat,h: {C.red(p,Nat.mul(k,u)) == 1n : Nat}) ->
  {C.red(p,Nat.mul(u,transform(p,k,a,j))) == C.red(p,Nat.add(Nat.mul(u,a),j)) : Nat}:
  +x = Nat.mul(k,j)
  +y = Nat.mul(u,a)
  %Equal.sym(Nat,C.red(p,Nat.mul(u,transform(p,k,a,j))),C.red(p,Nat.mul(u,Nat.add(a,x))),C.mul_right(p,u,Nat.add(a,x))) : {_ == C.red(p,Nat.add(y,j)) : Nat}
  %Equal.sym(Nat,Nat.mul(u,Nat.add(a,x)),Nat.add(y,Nat.mul(u,x)),P.add_right(u,a,x)) :
    {C.red(p,_) == C.red(p,Nat.add(y,j)) : Nat}
  R.add(p,y,Nat.mul(u,x),y,j,{==},
    %C.mul_right(p,u,x) : {_ == C.red(p,j) : Nat}
    unscale(p,u,k,j,%A.flip(k,u) : {C.red(p,_) == 1n : Nat} h))


# Rescale both sides of each comparison by the inverse, leaving
# the consecutive window starting at u*a.
def prefix(+p: B.Bits,+i: Nat,+a: Nat,+k: Nat,+u: Nat,+n: Nat,
           +h: {C.red(p,Nat.mul(k,u)) == 1n : Nat},+b: {Nat.is_le(i,B.value(p)) == True{} : Bool}) ->
  {visits(p,i,a,k,n) == H.shifted(p,C.red(p,Nat.mul(u,i)),Nat.mul(u,a),n) : Nat}:
  match n:
    case 0n: {==}
    case 1n++j:
      +l = visits(p,i,a,k,1n+j)
      +x = C.red(p,Nat.mul(u,i))
      +y = transform(p,k,a,j)
      %prefix(p,i,a,k,u,j,h,b) : {l == Nat.add(H.hit(x,C.red(p,Nat.add(Nat.mul(u,a),j))),_) : Nat}
      %straighten(p,a,k,u,j,h) : {l == Nat.add(H.hit(x,_),visits(p,i,a,k,j)) : Nat}
      %preserve(p,k,u,i,y,h,b,C.bound(p,Nat.add(a,Nat.mul(k,j)))) : {l == Nat.add(_,visits(p,i,a,k,j)) : Nat}
      {==}

def orbit(+p: B.Bits,+i: Nat,+a: Nat,+k: Nat,+u: Nat,
          h: {C.red(p,Nat.mul(k,u)) == 1n : Nat},b: M.Le(1n+i,N.value(p))) ->
  {visits(p,i,a,k,N.value(p)) == 1n : Nat}:
  %H.orbit(p,C.red(p,Nat.mul(u,i)),Nat.mul(u,a),C.bound(p,Nat.mul(u,i))) : {visits(p,i,a,k,N.value(p)) == _ : Nat}
  prefix(p,i,a,k,u,N.value(p),h,b)

def cancel(+p: B.Bits,+i: Nat,+a: Nat,+k: Nat,+u: Nat,
           +h: {C.red(p,Nat.mul(k,u)) == 1n : Nat},b: M.Le(1n+i,B.value(p))) ->
  {visits(p,i,a,k,N.value(p)) == visits(p,B.value(p),a,k,N.value(p)) : Nat}:
  %Equal.sym(Nat,visits(p,B.value(p),a,k,N.value(p)),1n,orbit(p,B.value(p),a,k,u,h,M.same(B.value(p)))) :
    {visits(p,i,a,k,N.value(p)) == _ : Nat}
  orbit(p,i,a,k,u,h,M.more(1n+i,B.value(p),b))
