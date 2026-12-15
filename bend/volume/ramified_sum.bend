import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../math/character.bend as H
import ../math/cyclic.bend as C
import ../math/cyclic_pair.bend as D
import ../math/fourier.bend as F
import ../math/pairing.bend as V
import ../math/positive.bend as N
import ../math/probe_sum.bend as T
import ../math/ramified.bend as A
import ../math/split_lift.bend as K
import ../math/unit_support.bend as U
import ../math/weyl.bend as W
import ../math/weyl_loop.bend as L
import ./fourier_sum.bend as S
import ./rail_balance.bend as R
import ./signed_sum.bend as G
import ./sign_orbit.bend as Z

# t is the bottom-right entry at the split places. Group by t
# before applying the common character to the signed multiplicity.
def exponent(p: B.Bits,w: V.Vec,t: V.Vec,a: Nat) -> Nat:
  T.exponent(W.act(p,L.frequency(w),W.At{t,a}))
def fiber(+p: B.Bits,+us: V.Vec,+w: V.Vec,+t: V.Vec,s: S.Pulses,+i: Nat,+odd: Bool) -> Nat:
  match s:
    case S.Empty{}: 0n
    case S.Pulse{x,a,k,more}:
      +b = H.hit(i,exponent(p,w,t,a))
      Nat.add(Nat.mul(Nat.mul(k,b),A.count(p,us,0n,x,t,odd)),fiber(p,us,w,t,more,i,odd))

def zero(+p: B.Bits,+us: V.Vec,+w: V.Vec,+t: V.Vec,+s: S.Pulses,+i: Nat,
         +h: {A.allowed(p,us) == True{} : Bool},+len: {L.width(t) == L.width(us) : Nat},
         +field: {F.field(p) == True{} : Bool},+bad: {U.units(p,t) == False{} : Bool}) ->
  {fiber(p,us,w,t,s,i,False{}) == fiber(p,us,w,t,s,i,True{}) : Nat}:
  match s:
    case S.Empty{}: {==}
    case S.Pulse{+x,+a,+k,+more}:
      +l = fiber(p,us,w,t,S.Pulse{x,a,k,more},i,False{})
      +b = Nat.mul(k,H.hit(i,exponent(p,w,t,a)))
      %A.vanish(p,us,x,t,h,len,field,bad) :
        {l == Nat.add(Nat.mul(b,_),fiber(p,us,w,t,more,i,True{})) : Nat}
      %zero(p,us,w,t,more,i,h,len,field,bad) :
        {l == Nat.add(Nat.mul(b,A.count(p,us,0n,x,t,False{})),_) : Nat}
      {==}

# The second path omits nonunits entirely. On a unit, recover the
# corner from the images of the last basis under the local matrices.
def include(keep: Bool,+p: B.Bits,us: V.Vec,w: V.Vec,t: V.Vec,xs: K.Upper,s: S.Pulses,i: Nat,odd: Bool) -> Nat:
  match keep:
    case False{}: 0n
    case True{}: fiber(p,us,w,K.corner(K.image(p,t,xs)),s,i,odd)
def leaf(mode: Bool,+p: B.Bits,us: V.Vec,w: V.Vec,+t: V.Vec,xs: K.Upper,s: S.Pulses,i: Nat,odd: Bool) -> Nat:
  match mode:
    case False{}: fiber(p,us,w,t,s,i,odd)
    case True{}: include(U.units(p,t),p,us,w,t,xs,s,i,odd)

def EqualLeaf(+p: B.Bits,+us: V.Vec,+w: V.Vec,+t: V.Vec,+xs: K.Upper,+s: S.Pulses,+i: Nat) -> Type:
  R.Same(leaf(False{},p,us,w,t,xs,s,i,False{}),leaf(False{},p,us,w,t,xs,s,i,True{}),
         leaf(True{},p,us,w,t,xs,s,i,False{}),leaf(True{},p,us,w,t,xs,s,i,True{}))

def one(+p: B.Bits,+us: V.Vec,+w: V.Vec,+t: V.Vec,+xs: K.Upper,+s: S.Pulses,+i: Nat,
        h: {A.allowed(p,us) == True{} : Bool},len: {L.width(t) == L.width(us) : Nat},
        field: {F.field(p) == True{} : Bool},c: {D.reduce(p,t) == t : V.Vec}) ->
  EqualLeaf(p,us,w,t,xs,s,i):
  +a = fiber(p,us,w,t,s,i,False{})
  +b = fiber(p,us,w,t,s,i,True{})
  +m = U.units(p,t)
  F.decide(m,EqualLeaf(p,us,w,t,xs,s,i),
    +q =>
      %Equal.sym(Bool,m,True{},q) :
        R.Same(a,b,include(_,p,us,w,t,xs,s,i,False{}),leaf(True{},p,us,w,t,xs,s,i,True{}))
      %Equal.sym(Bool,m,True{},q) :
        R.Same(a,b,include(True{},p,us,w,t,xs,s,i,False{}),include(_,p,us,w,t,xs,s,i,True{}))
      %Equal.sym(V.Vec,K.corner(K.image(p,t,xs)),t,K.recover(p,xs,t,q,c)) :
        R.Same(a,b,fiber(p,us,w,_,s,i,False{}),fiber(p,us,w,_,s,i,True{}))
      {==},
    +r =>
      %Equal.sym(Bool,m,False{},r) :
        R.Same(a,b,include(_,p,us,w,t,xs,s,i,False{}),leaf(True{},p,us,w,t,xs,s,i,True{}))
      %Equal.sym(Bool,m,False{},r) :
        R.Same(a,b,0n,include(_,p,us,w,t,xs,s,i,True{}))
      %Equal.sym(Nat,Nat.add(a,0n),a,P.zero(a)) : {_ == b : Nat}
      zero(p,us,w,t,s,i,h,len,field,r))

def box(+mode: Bool,+p: B.Bits,+us: V.Vec,+w: V.Vec,+xs: K.Upper,+s: S.Pulses,+i: Nat,+odd: Bool,
        d: Nat,n: Nat,+t: V.Vec) -> Nat:
  match d:
    case 0n: leaf(mode,p,us,w,t,xs,s,i,odd)
    case 1n++r:
      match n:
        case 0n: 0n
        case 1n++j:
          Nat.add(box(mode,p,us,w,xs,s,i,odd,r,N.value(p),C.red(p,j) <> t),
                  box(mode,p,us,w,xs,s,i,odd,1n+r,j,t))

def EqualBox(+p: B.Bits,+us: V.Vec,+w: V.Vec,+xs: K.Upper,+s: S.Pulses,+i: Nat,+d: Nat,+n: Nat,+t: V.Vec) -> Type:
  R.Same(box(False{},p,us,w,xs,s,i,False{},d,n,t),box(False{},p,us,w,xs,s,i,True{},d,n,t),
         box(True{},p,us,w,xs,s,i,False{},d,n,t),box(True{},p,us,w,xs,s,i,True{},d,n,t))

def canonical(+p: B.Bits,+j: Nat,+t: V.Vec,h: {D.reduce(p,t) == t : V.Vec}) ->
  {D.reduce(p,C.red(p,j) <> t) == C.red(p,j) <> t : V.Vec}:
  +l = D.reduce(p,C.red(p,j) <> t)
  %C.small(p,C.red(p,j),C.bound(p,j)) : {l == _ <> t : V.Vec}
  %h : {l == C.red(p,C.red(p,j)) <> _ : V.Vec}
  {==}

def all(+p: B.Bits,+us: V.Vec,+w: V.Vec,+xs: K.Upper,+s: S.Pulses,+i: Nat,+d: Nat,+n: Nat,+t: V.Vec,
        +h: {A.allowed(p,us) == True{} : Bool},+len: {Nat.add(d,L.width(t)) == L.width(us) : Nat},
        +field: {F.field(p) == True{} : Bool},+c: {D.reduce(p,t) == t : V.Vec}) ->
  EqualBox(p,us,w,xs,s,i,d,n,t):
  match d:
    case 0n: one(p,us,w,t,xs,s,i,h,len,field,c)
    case 1n++r:
      match n:
        case 0n: {==}
        case 1n++j:
          +v: V.Vec = C.red(p,j) <> t
          +m = N.value(p)
          R.add(
            box(False{},p,us,w,xs,s,i,False{},r,m,v),box(False{},p,us,w,xs,s,i,True{},r,m,v),
            box(True{},p,us,w,xs,s,i,False{},r,m,v),box(True{},p,us,w,xs,s,i,True{},r,m,v),
            box(False{},p,us,w,xs,s,i,False{},1n+r,j,t),box(False{},p,us,w,xs,s,i,True{},1n+r,j,t),
            box(True{},p,us,w,xs,s,i,False{},1n+r,j,t),box(True{},p,us,w,xs,s,i,True{},1n+r,j,t),
            all(p,us,w,xs,s,i,r,m,v,h,
              %Equal.sym(Nat,Nat.add(r,1n+L.width(t)),1n+Nat.add(r,L.width(t)),P.succ(r,L.width(t))) :
                {_ == L.width(us) : Nat} len,
              field,canonical(p,j,t,c)),
            all(p,us,w,xs,s,i,1n+r,j,t,h,len,field,c))

def sum(mode: Bool,+p: B.Bits,+us: V.Vec,w: V.Vec,xs: K.Upper,s: S.Pulses,i: Nat,odd: Bool) -> Nat:
  box(mode,p,us,w,xs,s,i,odd,L.width(us),N.value(p),[])

def read(+mode: Bool,+p: B.Bits,+us: V.Vec,+w: V.Vec,+xs: K.Upper,+s: S.Pulses,+i: Nat) -> Z.Atom:
  G.reduced(Nat.add(sum(mode,p,us,w,xs,s,i,False{}),sum(mode,p,us,w,xs,s,B.value(p),True{})),
            Nat.add(sum(mode,p,us,w,xs,s,i,True{}),sum(mode,p,us,w,xs,s,B.value(p),False{})))

def exact(+p: B.Bits,+us: V.Vec,+w: V.Vec,+xs: K.Upper,+s: S.Pulses,+i: Nat,
          +h: {A.allowed(p,us) == True{} : Bool},+field: {F.field(p) == True{} : Bool}) ->
  {read(False{},p,us,w,xs,s,i) == read(True{},p,us,w,xs,s,i) : Z.Atom}:
  +j = B.value(p)
  +d = L.width(us)
  +m = N.value(p)
  +a = sum(False{},p,us,w,xs,s,i,False{})
  +b = sum(False{},p,us,w,xs,s,i,True{})
  +c = sum(True{},p,us,w,xs,s,i,False{})
  +e = sum(True{},p,us,w,xs,s,i,True{})
  +q = sum(False{},p,us,w,xs,s,j,False{})
  +r = sum(False{},p,us,w,xs,s,j,True{})
  +u = sum(True{},p,us,w,xs,s,j,False{})
  +v = sum(True{},p,us,w,xs,s,j,True{})
  R.normal(Nat.add(a,r),Nat.add(b,q),Nat.add(c,v),Nat.add(e,u),
    R.add(a,b,c,e,r,q,v,u,all(p,us,w,xs,s,i,d,m,[],h,P.zero(d),field,{==}),
      S.flip(q,r,u,v,all(p,us,w,xs,s,j,d,m,[],h,P.zero(d),field,{==}))))

# Public evaluation of a retained coefficient. A zero character
# weight is legitimate here. It need not distinguish positions.
def shape(+d: Nat,s: S.Pulses) -> Bool:
  match s:
    case S.Empty{}: True{}
    case S.Pulse{x,_,_,tail}: Nat.is_eq(L.width(x),d) && shape(d,tail)
def accept(+p: B.Bits,+us: V.Vec,w: V.Vec,s: S.Pulses,i: Nat) -> Bool:
  +d = L.width(us)
  F.field(p) && (A.allowed(p,us) && (Nat.is_eq(L.width(w),d) && shape(d,s) && Nat.is_le(1n+i,B.value(p))))
def choose(b: Bool,p: B.Bits,us: V.Vec,w: V.Vec,xs: K.Upper,s: S.Pulses,i: Nat) -> Maybe<Z.Atom>:
  match b:
    case False{}: None{}
    case True{}: Some{read(True{},p,us,w,xs,s,i)}
def checked(+p: B.Bits,+us: V.Vec,+w: V.Vec,xs: K.Upper,+s: S.Pulses,+i: Nat) -> Maybe<Z.Atom>:
  choose(accept(p,us,w,s,i),p,us,w,xs,s,i)

def sound(+p: B.Bits,+us: V.Vec,+w: V.Vec,+xs: K.Upper,+s: S.Pulses,+i: Nat,
          +h: {accept(p,us,w,s,i) == True{} : Bool}) ->
  {checked(p,us,w,xs,s,i) == Some{read(False{},p,us,w,xs,s,i)} : Maybe<Z.Atom>}:
  +d = L.width(us)
  +b = Nat.is_eq(L.width(w),d) && shape(d,s) && Nat.is_le(1n+i,B.value(p))
  +l = read(False{},p,us,w,xs,s,i)
  +r = read(True{},p,us,w,xs,s,i)
  %Equal.sym(Bool,accept(p,us,w,s,i),True{},h) : {choose(_,p,us,w,xs,s,i) == Some{l} : Maybe<Z.Atom>}
  %F.both(F.field(p),A.allowed(p,us) && b,h,{l == r : Z.Atom},f => q =>
    F.both(A.allowed(p,us),b,q,{l == r : Z.Atom},a => _ => exact(p,us,w,xs,s,i,a,f))) :
    {Some{_} == Some{l} : Maybe<Z.Atom>}
  {==}
