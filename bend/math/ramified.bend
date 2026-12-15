import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./character_basis.bend as D
import ./cyclic.bend as C
import ./dual.bend as R
import ./fourier.bend as F
import ./pairing.bend as V
import ./unit_support.bend as U
import ./weyl_loop.bend as L

# Each factor is 1 minus a scalar action at one place. Expand
# each difference separately, recording the parity of the sign.
def count(+p: B.Bits,us: V.Vec,+i: Nat,+x: V.Vec,+t: V.Vec,+odd: Bool) -> Nat:
  match us:
    case Nil{}: F.select(Nat,odd,0n,F.select(Nat,R.same(p,x,t),1n,0n))
    case u <> +tail:
      Nat.add(count(p,tail,1n+i,x,t,odd),count(p,tail,1n+i,U.scale(p,i,u,x),t,Bool.not(odd)))

def allowed(+p: B.Bits,us: V.Vec) -> Bool:
  match us:
    case Nil{}: True{}
    case u <> tail: F.unit(p,u) && allowed(p,tail)

def commute(+p: B.Bits,+i: Nat,+j: Nat,+u: Nat,+v: Nat,+x: V.Vec,h: M.Le(1n+i,j)) ->
  {U.scale(p,j,v,U.scale(p,i,u,x)) == U.scale(p,i,u,U.scale(p,j,v,x)) : V.Vec}:
  match i j x:
    case +k 0n +y:
      M.impossible({U.scale(p,0n,v,U.scale(p,k,u,y)) == U.scale(p,k,u,U.scale(p,0n,v,y)) : V.Vec},h)
    case 0n 1n+_ Nil{}: {==}
    case 0n 1n+_ _ <> _: {==}
    case 1n+_ 1n+_ Nil{}: {==}
    case 1n++r 1n++s +a <> +tail:
      Equal.cong(V.Vec,V.Vec,t => a <> t,
        U.scale(p,s,v,U.scale(p,r,u,tail)),U.scale(p,r,u,U.scale(p,s,v,tail)),commute(p,r,s,u,v,tail,h))

# Move the distinguished scalar past the later factors. At the
# leaf, the target indicator is invariant under this scalar.
def fixed(+p: B.Bits,+us: V.Vec,+i: Nat,+j: Nat,+u: Nat,+x: V.Vec,+t: V.Vec,+odd: Bool,
          +h: {Nat.is_le(1n+i,j) == True{} : Bool},+unit: {F.unit(p,u) == True{} : Bool},
          +z: {C.red(p,D.coordinate(t,i)) == 0n : Nat}) ->
  {count(p,us,j,U.scale(p,i,u,x),t,odd) == count(p,us,j,x,t,odd) : Nat}:
  match us:
    case Nil{}:
      %U.invariant(p,i,u,x,t,unit,z) :
        {count(p,[],j,U.scale(p,i,u,x),t,odd) == F.select(Nat,odd,0n,F.select(Nat,_,1n,0n)) : Nat}
      {==}
    case +v <> +tail:
      +y = U.scale(p,i,u,x)
      +w = U.scale(p,j,v,x)
      +l = count(p,v <> tail,j,y,t,odd)
      +a = count(p,tail,1n+j,y,t,odd)
      +b = Bool.not(odd)
      %fixed(p,tail,i,1n+j,u,x,t,odd,M.more(1n+i,j,h),unit,z) : {l == Nat.add(_,count(p,tail,1n+j,w,t,b)) : Nat}
      %fixed(p,tail,i,1n+j,u,w,t,b,M.more(1n+i,j,h),unit,z) : {l == Nat.add(a,_) : Nat}
      %commute(p,i,j,u,v,x,h) : {l == Nat.add(a,count(p,tail,1n+j,_,t,b)) : Nat}
      {==}

def Cancels(+p: B.Bits,+us: V.Vec,+j: Nat,+x: V.Vec,+t: V.Vec) -> Type:
  {count(p,us,j,x,t,False{}) == count(p,us,j,x,t,True{}) : Nat}

def pair(+p: B.Bits,+us: V.Vec,+i: Nat,+u: Nat,+x: V.Vec,+t: V.Vec,
         +unit: {F.unit(p,u) == True{} : Bool},+z: {C.red(p,D.coordinate(t,i)) == 0n : Nat}) ->
  Cancels(p,u <> us,i,x,t):
  +a = count(p,us,1n+i,x,t,False{})
  +b = count(p,us,1n+i,x,t,True{})
  %Equal.sym(Nat,count(p,us,1n+i,U.scale(p,i,u,x),t,True{}),b,fixed(p,us,i,1n+i,u,x,t,True{},M.same(i),unit,z)) :
    {Nat.add(a,_) == count(p,u <> us,i,x,t,True{}) : Nat}
  %Equal.sym(Nat,count(p,us,1n+i,U.scale(p,i,u,x),t,False{}),a,fixed(p,us,i,1n+i,u,x,t,False{},M.same(i),unit,z)) :
    {Nat.add(a,b) == Nat.add(b,_) : Nat}
  P.comm(a,b)

def cancel(+p: B.Bits,+us: V.Vec,+j: Nat,+x: V.Vec,+t: V.Vec,+k: Nat,
           h: {allowed(p,us) == True{} : Bool},+b: {Nat.is_le(1n+k,L.width(us)) == True{} : Bool},
           +z: {C.red(p,D.coordinate(t,Nat.add(k,j))) == 0n : Nat}) ->
  Cancels(p,us,j,x,t):
  match us k:
    case Nil{} _: M.impossible(Cancels(p,[],j,x,t),b)
    case +u <> +tail 0n:
      F.both(F.unit(p,u),allowed(p,tail),h,Cancels(p,u <> tail,j,x,t),
        q => _ => pair(p,tail,j,u,x,t,q,z))
    case +u <> +tail 1n++r:
      +y = U.scale(p,j,u,x)
      +l = count(p,u <> tail,j,x,t,False{})
      +a = count(p,tail,1n+j,x,t,False{})
      +v = count(p,tail,1n+j,y,t,False{})
      F.both(F.unit(p,u),allowed(p,tail),h,Cancels(p,u <> tail,j,x,t),
        _ => +q =>
          %cancel(p,tail,1n+j,x,t,r,q,b,
             %Equal.sym(Nat,Nat.add(r,1n+j),1n+Nat.add(r,j),P.succ(r,j)) : {C.red(p,D.coordinate(t,_)) == 0n : Nat} z) :
            {l == Nat.add(_,v) : Nat}
          %cancel(p,tail,1n+j,y,t,r,q,b,
             %Equal.sym(Nat,Nat.add(r,1n+j),1n+Nat.add(r,j),P.succ(r,j)) : {C.red(p,D.coordinate(t,_)) == 0n : Nat} z) :
            {Nat.add(a,_) == Nat.add(a,v) : Nat}
          {==})

def at_zero(+p: B.Bits,+us: V.Vec,+x: V.Vec,+t: V.Vec,h: {allowed(p,us) == True{} : Bool},
            len: {L.width(t) == L.width(us) : Nat},missing: U.Zero(p,t)) ->
  Cancels(p,us,0n,x,t):
  (+k,rest) = missing
  (b,z) = rest
  cancel(p,us,0n,x,t,k,h,%len : M.Le(1n+k,_) b,
    %Equal.sym(Nat,Nat.add(k,0n),k,P.zero(k)) : {C.red(p,D.coordinate(t,_)) == 0n : Nat} z)

def vanish(+p: B.Bits,+us: V.Vec,+x: V.Vec,+t: V.Vec,h: {allowed(p,us) == True{} : Bool},
           len: {L.width(t) == L.width(us) : Nat},field: {F.field(p) == True{} : Bool},
           bad: {U.units(p,t) == False{} : Bool}) -> Cancels(p,us,0n,x,t):
  at_zero(p,us,x,t,h,len,U.missing(p,t,field,bad))
