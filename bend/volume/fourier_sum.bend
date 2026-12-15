import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/character.bend as H
import ../math/cyclic.bend as C
import ../math/dual.bend as D
import ../math/fourier.bend as F
import ../math/pairing.bend as V
import ../math/positive.bend as N
import ../math/products.bend as A
import ../math/probe_sum.bend as T
import ../math/weyl_loop.bend as L
import ./rail_balance.bend as R
import ./sign_orbit.bend as Z
import ./signed_sum.bend as S

# The forward row at j contributes z^(a + (w*j).x). The
# conjugate row at y subtracts (w*j).y. D.probe identifies
# their product with one Weyl move on x-y.
def kernel(+p: B.Bits,w: V.Vec,x: V.Vec,y: V.Vec,a: Nat,i: Nat) -> Nat:
  T.replay(p,i,w,x,y,a)
def count(+p: B.Bits,+w: V.Vec,+x: V.Vec,+y: V.Vec,+a: Nat,+i: Nat,
          h: {L.width(D.steps(p,w,x,y)) == L.width(w) : Nat}) ->
  {F.count(p,i,D.steps(p,w,x,y),a,N.value(p)) == kernel(p,w,x,y,a,i) : Nat}:
  +ks = D.steps(p,w,x,y)
  +n = N.value(p)
  %h : {F.count(p,i,ks,a,n) == T.direct(p,i,w,x,y,a,_,n,[]) : Nat}
  Equal.sym(Nat,T.direct(p,i,w,x,y,a,L.width(ks),n,[]),F.count(p,i,ks,a,n),T.exact(p,i,w,x,y,a,ks,n,T.Start{},{==}))

def point(+p: B.Bits,x: V.Vec,y: V.Vec,a: Nat,i: Nat) -> Nat:
  F.select(Nat,D.same(p,x,y),H.hit(i,C.red(p,a)),0n)
def Exact(+p: B.Bits,+w: V.Vec,+x: V.Vec,+y: V.Vec,+a: Nat,+i: Nat) -> Type:
  R.Same(kernel(p,w,x,y,a,i),kernel(p,w,x,y,a,B.value(p)),
    Nat.mul(F.size(p,w),point(p,x,y,a,i)),Nat.mul(F.size(p,w),point(p,x,y,a,B.value(p))))

def here(+p: B.Bits,+w: V.Vec,+x: V.Vec,+y: V.Vec,+a: Nat,+i: Nat,
         v: D.Identifies(p,w,x,y),+h: {D.same(p,x,y) == True{} : Bool}) ->
  {kernel(p,w,x,y,a,i) == Nat.mul(F.size(p,w),point(p,x,y,a,i)) : Nat}:
  (eq,+b) = v
  +ks = D.steps(p,w,x,y)
  +l = kernel(p,w,x,y,a,i)
  +c = H.hit(i,C.red(p,a))
  %Equal.sym(Bool,D.same(p,x,y),True{},h) : {l == Nat.mul(F.size(p,w),F.select(Nat,_,c,0n)) : Nat}
  %b : {l == Nat.mul(N.repeat(N.value(p),_),c) : Nat}
  %count(p,w,x,y,a,i,b) : {_ == Nat.mul(F.size(p,ks),c) : Nat}
  F.diagonal(p,i,ks,a,%Equal.sym(Bool,F.silent(ks),D.same(p,x,y),eq) : {_ == True{} : Bool} h)

def away(+p: B.Bits,+w: V.Vec,+x: V.Vec,+y: V.Vec,+a: Nat,+i: Nat,
         v: D.Identifies(p,w,x,y),+h: {D.same(p,x,y) == False{} : Bool},
         field: {F.field(p) == True{} : Bool},b: M.Le(1n+i,B.value(p))) ->
  Exact(p,w,x,y,a,i):
  (eq,+len) = v
  +ks = D.steps(p,w,x,y)
  +d = B.value(p)
  +c = C.red(p,a)
  +m = F.size(p,w)
  +l = kernel(p,w,x,y,a,i)
  +r = kernel(p,w,x,y,a,d)
  %Equal.sym(Bool,D.same(p,x,y),False{},h) :
    R.Same(l,r,Nat.mul(m,F.select(Nat,_,H.hit(i,c),0n)),Nat.mul(m,point(p,x,y,a,d)))
  %Equal.sym(Bool,D.same(p,x,y),False{},h) :
    R.Same(l,r,Nat.mul(m,0n),Nat.mul(m,F.select(Nat,_,H.hit(d,c),0n)))
  %P.comm(r,Nat.mul(m,0n)) : {Nat.add(l,Nat.mul(m,0n)) == _ : Nat}
  %count(p,w,x,y,a,i,len) : {Nat.add(_,Nat.mul(m,0n)) == Nat.add(r,Nat.mul(m,0n)) : Nat}
  %count(p,w,x,y,a,d,len) : {Nat.add(F.count(p,i,ks,a,N.value(p)),Nat.mul(m,0n)) == Nat.add(_,Nat.mul(m,0n)) : Nat}
  Equal.cong(Nat,Nat,t => Nat.add(t,Nat.mul(m,0n)),F.count(p,i,ks,a,N.value(p)),F.count(p,d,ks,a,N.value(p)),
    F.cancel(p,i,ks,N.value(p),a,F.available(p,D.times(w,D.delta(p,x,y)),field,
      %Equal.sym(Bool,F.silent(ks),D.same(p,x,y),eq) : {_ == False{} : Bool} h),b,_ => {==}))

def exact(+p: B.Bits,+w: V.Vec,+x: V.Vec,+y: V.Vec,+a: Nat,+i: Nat,
          field: {F.field(p) == True{} : Bool},+h: {D.fits(p,w,x,y) == True{} : Bool},b: M.Le(1n+i,B.value(p))) ->
  Exact(p,w,x,y,a,i):
  +d = B.value(p)
  +m = F.size(p,w)
  F.decide(D.same(p,x,y),Exact(p,w,x,y,a,i),
    +q =>
      %here(p,w,x,y,a,i,D.identifies(p,w,x,y,h),q) :
        R.Same(kernel(p,w,x,y,a,i),kernel(p,w,x,y,a,d),_,Nat.mul(m,point(p,x,y,a,d)))
      %here(p,w,x,y,a,d,D.identifies(p,w,x,y,h),q) :
        R.Same(kernel(p,w,x,y,a,i),kernel(p,w,x,y,a,d),kernel(p,w,x,y,a,i),_)
      {==},
    q => away(p,w,x,y,a,i,D.identifies(p,w,x,y,h),q,field,b))

# A sparse list may repeat positions and may use unreduced phases.
# Two lists give the positive and negative parts of a signed signal.
type Pulses is Data:
  Empty{}
  Pulse{x: V.Vec,a: Nat,weight: Nat,more: Pulses}
def valid(+p: B.Bits,+w: V.Vec,+y: V.Vec,t: Pulses) -> Bool:
  match t:
    case Empty{}: True{}
    case Pulse{x,_,_,s}: D.fits(p,w,x,y) && valid(p,w,y,s)
def read(+p: B.Bits,+y: V.Vec,t: Pulses,+i: Nat) -> Nat:
  match t:
    case Empty{}: 0n
    case Pulse{x,a,k,s}: Nat.add(Nat.mul(k,point(p,x,y,a,i)),read(p,y,s,i))
def total(+p: B.Bits,+w: V.Vec,+y: V.Vec,t: Pulses,+i: Nat) -> Nat:
  match t:
    case Empty{}: 0n
    case Pulse{x,a,k,s}: Nat.add(Nat.mul(k,kernel(p,w,x,y,a,i)),total(p,w,y,s,i))
def scaled(+p: B.Bits,w: V.Vec,y: V.Vec,t: Pulses,i: Nat) -> Nat:
  Nat.mul(F.size(p,w),read(p,y,t,i))
def Recovers(+p: B.Bits,+w: V.Vec,+y: V.Vec,+t: Pulses,+i: Nat) -> Type:
  R.Same(total(p,w,y,t,i),total(p,w,y,t,B.value(p)),scaled(p,w,y,t,i),scaled(p,w,y,t,B.value(p)))

def factor(+p: B.Bits,+w: V.Vec,+x: V.Vec,+y: V.Vec,+a: Nat,+k: Nat,+s: Pulses,+i: Nat) ->
  {Nat.add(Nat.mul(k,Nat.mul(F.size(p,w),point(p,x,y,a,i))),scaled(p,w,y,s,i)) ==
   scaled(p,w,y,Pulse{x,a,k,s},i) : Nat}:
  +m = F.size(p,w)
  +c = point(p,x,y,a,i)
  %A.swap(m,k,c) : {Nat.add(_,scaled(p,w,y,s,i)) == scaled(p,w,y,Pulse{x,a,k,s},i) : Nat}
  Equal.sym(Nat,Nat.mul(m,Nat.add(Nat.mul(k,c),read(p,y,s,i))),Nat.add(Nat.mul(m,Nat.mul(k,c)),scaled(p,w,y,s,i)),
    P.add_right(m,Nat.mul(k,c),read(p,y,s,i)))

def recover(+p: B.Bits,+w: V.Vec,+y: V.Vec,+t: Pulses,+i: Nat,
            +field: {F.field(p) == True{} : Bool},h: {valid(p,w,y,t) == True{} : Bool},
            +b: {Nat.is_le(1n+i,B.value(p)) == True{} : Bool}) ->
  Recovers(p,w,y,t,i):
  match t:
    case Empty{}: Equal.sym(Nat,Nat.add(Nat.mul(F.size(p,w),0n),0n),Nat.mul(F.size(p,w),0n),P.zero(Nat.mul(F.size(p,w),0n)))
    case Pulse{+x,+a,+k,+s}:
      +m = F.size(p,w)
      +d = B.value(p)
      +z: Pulses = Pulse{x,a,k,s}
      +u = kernel(p,w,x,y,a,i)
      +v = kernel(p,w,x,y,a,d)
      +c = Nat.mul(m,point(p,x,y,a,i))
      +e = Nat.mul(m,point(p,x,y,a,d))
      %factor(p,w,x,y,a,k,s,i) : R.Same(total(p,w,y,z,i),total(p,w,y,z,d),_,scaled(p,w,y,z,d))
      %factor(p,w,x,y,a,k,s,d) : R.Same(total(p,w,y,z,i),total(p,w,y,z,d),Nat.add(Nat.mul(k,c),scaled(p,w,y,s,i)),_)
      F.both(D.fits(p,w,x,y),valid(p,w,y,s),h,
        R.Same(total(p,w,y,z,i),total(p,w,y,z,d),Nat.add(Nat.mul(k,c),scaled(p,w,y,s,i)),Nat.add(Nat.mul(k,e),scaled(p,w,y,s,d))),
        q => r => R.add(Nat.mul(k,u),Nat.mul(k,v),Nat.mul(k,c),Nat.mul(k,e),
          total(p,w,y,s,i),total(p,w,y,s,d),scaled(p,w,y,s,i),scaled(p,w,y,s,d),
          R.scale(k,u,v,c,e,exact(p,w,x,y,a,i,field,q,b)),recover(p,w,y,s,i,field,r,b)))

def invert(+p: B.Bits,+w: V.Vec,+y: V.Vec,+t: Pulses,+s: Pulses,+i: Nat) -> Z.Atom:
  S.reduced(Nat.add(total(p,w,y,t,i),total(p,w,y,s,B.value(p))),
            Nat.add(total(p,w,y,t,B.value(p)),total(p,w,y,s,i)))
def expected(+p: B.Bits,+w: V.Vec,+y: V.Vec,+t: Pulses,+s: Pulses,+i: Nat) -> Z.Atom:
  S.reduced(Nat.add(scaled(p,w,y,t,i),scaled(p,w,y,s,B.value(p))),
            Nat.add(scaled(p,w,y,t,B.value(p)),scaled(p,w,y,s,i)))

def flip(+a: Nat,+b: Nat,+c: Nat,+d: Nat,h: R.Same(a,b,c,d)) -> R.Same(b,a,d,c):
  %P.comm(c,b) : {_ == Nat.add(d,a) : Nat}
  %P.comm(a,d) : {Nat.add(c,b) == _ : Nat}
  Equal.sym(Nat,Nat.add(a,d),Nat.add(c,b),h)

def inversion(+p: B.Bits,+w: V.Vec,+y: V.Vec,+t: Pulses,+s: Pulses,+i: Nat,
              +field: {F.field(p) == True{} : Bool},r: {valid(p,w,y,t) == True{} : Bool},
              q: {valid(p,w,y,s) == True{} : Bool},+b: {Nat.is_le(1n+i,B.value(p)) == True{} : Bool}) ->
  {invert(p,w,y,t,s,i) == expected(p,w,y,t,s,i) : Z.Atom}:
  +d = B.value(p)
  +a = total(p,w,y,t,i)
  +u = total(p,w,y,t,d)
  +c = scaled(p,w,y,t,i)
  +v = scaled(p,w,y,t,d)
  +e = total(p,w,y,s,i)
  +f = total(p,w,y,s,d)
  +g = scaled(p,w,y,s,i)
  +j = scaled(p,w,y,s,d)
  R.normal(Nat.add(a,f),Nat.add(u,e),Nat.add(c,j),Nat.add(v,g),
    R.add(a,u,c,v,f,e,j,g,recover(p,w,y,t,i,field,r,b),flip(e,f,g,j,recover(p,w,y,s,i,field,q,b))))

# Guard the executable path before reading any coefficient.
def accept(+p: B.Bits,+w: V.Vec,+y: V.Vec,t: Pulses,s: Pulses,i: Nat) -> Bool:
  F.field(p) && (D.fits(p,w,y,y) && (valid(p,w,y,t) && (valid(p,w,y,s) && Nat.is_le(1n+i,B.value(p)))))
def choose(b: Bool,+p: B.Bits,w: V.Vec,y: V.Vec,t: Pulses,s: Pulses,i: Nat) -> Maybe<Z.Atom>:
  match b:
    case False{}: None{}
    case True{}: Some{invert(p,w,y,t,s,i)}
def checked(+p: B.Bits,+w: V.Vec,+y: V.Vec,+t: Pulses,+s: Pulses,+i: Nat) -> Maybe<Z.Atom>:
  choose(accept(p,w,y,t,s,i),p,w,y,t,s,i)

def sound(+p: B.Bits,+w: V.Vec,+y: V.Vec,+t: Pulses,+s: Pulses,+i: Nat,
          +h: {accept(p,w,y,t,s,i) == True{} : Bool}) ->
  {checked(p,w,y,t,s,i) == Some{expected(p,w,y,t,s,i)} : Maybe<Z.Atom>}:
  +a = F.field(p)
  +b = D.fits(p,w,y,y)
  +c = valid(p,w,y,t)
  +d = valid(p,w,y,s)
  +e = Nat.is_le(1n+i,B.value(p))
  %Equal.sym(Bool,accept(p,w,y,t,s,i),True{},h) : {choose(_,p,w,y,t,s,i) == Some{expected(p,w,y,t,s,i)} : Maybe<Z.Atom>}
  Equal.cong(Z.Atom,Maybe<Z.Atom>,x => Some{x},invert(p,w,y,t,s,i),expected(p,w,y,t,s,i),
    F.both(a,b && (c && (d && e)),h,{invert(p,w,y,t,s,i) == expected(p,w,y,t,s,i) : Z.Atom},u => v =>
      F.both(b,c && (d && e),v,{invert(p,w,y,t,s,i) == expected(p,w,y,t,s,i) : Z.Atom},_ => m =>
        F.both(c,d && e,m,{invert(p,w,y,t,s,i) == expected(p,w,y,t,s,i) : Z.Atom},r => n =>
          F.both(d,e,n,{invert(p,w,y,t,s,i) == expected(p,w,y,t,s,i) : Z.Atom},q => j =>
            inversion(p,w,y,t,s,i,u,r,q,j))))))
