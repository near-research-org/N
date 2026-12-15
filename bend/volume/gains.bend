import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../adder/peak.bend as A
import ../math/isqrt.bend as I
import ../math/range.bend as R
import ./decay.bend as D
import ./batches.bend as B

# At an inverse tolerance p/e put w=2d and c=w*e. At rank f
# the excess is (d-f)*p-c. Record each gain times p, newest first.
# x is the excess just before the FINAL block, so x>c.
def Gains() -> Data: List<&2,Nat>
def count(gs: Gains) -> Nat: List.length(&2,Nat,gs)
def first(gs: Gains,+x: Nat) -> Nat:
  match gs:
    case Nil{}: x
    case g <> tail: first(tail,Nat.add(g,x))

def Gain(w: Nat,v: Nat,+g: Nat,x: Nat) -> Type:
  M.Le(Nat.mul(v,Nat.add(g,x)),Nat.mul(w,g))

def Path(gs: Gains,+w: Nat,+v: Nat,+x: Nat) -> Type:
  match gs:
    case Nil{}: {0n == 0n : Nat}
    case +g <> tail: (Gain(w,v,g,x) & Path(tail,w,v,Nat.add(g,x)))

def factor(+a: Nat,+b: Nat,+t: Nat,p: M.Le(1n,t),h: M.Le(Nat.mul(a,t),Nat.mul(b,t))) ->
  M.Le(a,b):
  match a b:
    case 0n _: M.zero(b)
    case 1n+i 0n:
      M.impossible(M.Le(1n+i,0n),
        M.trans(1n,Nat.add(t,Nat.mul(i,t)),0n,
          M.trans(1n,t,Nat.add(t,Nat.mul(i,t)),p,M.append(t,Nat.mul(i,t))),h))
    case 1n+i 1n+j:
      factor(i,j,t,p,I.cancel(t,Nat.mul(i,t),Nat.mul(j,t),h))

def narrow(+w: Nat,+v: Nat,+g: Nat,+x: Nat,p: M.Le(1n,x),h: Gain(w,v,g,x)) -> M.Le(v,w):
  +y = Nat.add(g,x)
  factor(v,w,y,M.widen(1n,x,g,p),
    M.trans(Nat.mul(v,y),Nat.mul(w,g),Nat.mul(w,y),h,
      M.product(w,w,g,y,M.same(w),M.append(g,x))))

def add_right(+w: Nat,+g: Nat,+x: Nat) ->
  {Nat.mul(w,Nat.add(g,x)) == Nat.add(Nat.mul(w,g),Nat.mul(w,x)) : Nat}:
  %B.flip(g,w) : {Nat.mul(w,Nat.add(g,x)) == Nat.add(_,Nat.mul(w,x)) : Nat}
  %B.flip(x,w) : {Nat.mul(w,Nat.add(g,x)) == Nat.add(Nat.mul(g,w),_) : Nat}
  %M.distribute(g,x,w) : {Nat.mul(w,Nat.add(g,x)) == _ : Nat}
  B.flip(w,Nat.add(g,x))

# The local gain inequality pays for the decrease. This is the
# algebraic link to the dyadic induction, with no real division.
def step(+w: Nat,+v: Nat,+g: Nat,+x: Nat,l: M.Le(v,w),h: Gain(w,v,g,x)) ->
  D.Step(w,v,Nat.add(g,x),x):
  +y = Nat.add(g,x)
  +a = Nat.mul(v,y)
  +z = Nat.mul(w,x)
  +r = Nat.sub(w,v)
  (M.widen(x,x,g,M.same(x)),I.cancel(a,z,Nat.mul(r,y),
    %M.distribute(v,r,y) : M.Le(Nat.add(a,z),_)
    %Equal.sym(Nat,Nat.add(v,r),w,A.restore(v,w,l)) : M.Le(Nat.add(a,z),Nat.mul(_,y))
    %Equal.sym(Nat,Nat.mul(w,y),Nat.add(Nat.mul(w,g),z),add_right(w,g,x)) : M.Le(Nat.add(a,z),_)
    M.sum(a,Nat.mul(w,g),z,z,h,M.same(z))))

def chain(+gs: Gains,+w: Nat,+v: Nat,+x: Nat,l: M.Le(v,w),h: Path(gs,w,v,x)) ->
  D.Chain(count(gs),w,v,first(gs,x),x):
  match gs:
    case Nil{}: {==}
    case +g <> +tail:
      (gain,rest) = h
      +y = Nat.add(g,x)
      M.twice(Nat.is_le(v,w),l,D.Chain(1n+count(tail),w,v,first(tail,y),x),
        a => b => (y,(chain(tail,w,v,y,a,rest),step(w,v,g,x,b,gain))))

# The final block can overshoot the stopping threshold. Its gain
# never exceeds the entire remaining deficit x+c.
def Last(+w: Nat,v: Nat,+x: Nat,c: Nat) -> Type:
  M.Le(Nat.mul(v,x),Nat.mul(w,Nat.add(x,c)))

def final_gain(+w: Nat,+v: Nat,+x: Nat,+c: Nat,+g: Nat,h: M.Le(Nat.mul(v,x),Nat.mul(w,g)),
               cap: M.Le(g,Nat.add(x,c))) -> Last(w,v,x,c):
  M.trans(Nat.mul(v,x),Nat.mul(w,g),Nat.mul(w,Nat.add(x,c)),h,
    M.product(w,w,g,Nat.add(x,c),M.same(w),cap))

def one(+w: Nat,+v: Nat,+x: Nat,+c: Nat,+k: Nat,h: M.Le(1n+c,x),l: Last(w,v,x,c),
        big: M.Le(1n,k)) -> M.Le(Nat.mul(1n,v),Nat.mul(1n+k,w)):
  +q = Nat.mul(w,x)
  +y = Nat.add(w,w)
  +a = Nat.mul(v,x)
  %Equal.sym(Nat,Nat.mul(1n,v),v,P.zero(v)) : M.Le(_,Nat.mul(1n+k,w))
  M.trans(v,y,Nat.mul(1n+k,w),
    M.twice(Nat.is_le(1n+c,x),h,M.Le(v,y),s => r =>
      factor(v,y,x,M.trans(1n,1n+c,x,M.zero(c),s),
        %Equal.sym(Nat,Nat.mul(y,x),Nat.add(q,q),M.distribute(w,w,x)) : M.Le(a,_)
        M.trans(a,Nat.mul(w,Nat.add(x,c)),Nat.add(q,q),l,
          %Equal.sym(Nat,Nat.mul(w,Nat.add(x,c)),Nat.add(q,Nat.mul(w,c)),add_right(w,x,c)) : M.Le(_,Nat.add(q,q))
          M.sum(q,q,Nat.mul(w,c),q,M.same(q),M.product(w,w,c,x,M.same(w),R.weaken(c,x,r)))))),
    M.sum(w,w,w,Nat.mul(k,w),M.same(w),
      %P.zero(w) : M.Le(_,Nat.mul(k,w))
      M.product(1n,k,w,w,big,M.same(w))))

def bound(+gs: Gains,+w: Nat,+v: Nat,+x: Nat,+c: Nat,+k: Nat,
          p: M.Le(1n,w),big: M.Le(1n,k),open: M.Le(1n+c,x),
          high: M.Le(1n+first(gs,x),D.scale(k,x)),
          path: Path(gs,w,v,x),last: Last(w,v,x,c)) ->
  M.Le(Nat.mul(1n+count(gs),v),Nat.mul(1n+k,w)):
  match gs:
    case Nil{}: one(w,v,x,c,k,open,last,big)
    case +g <> +tail:
      (gain,rest) = path
      +y = Nat.add(g,x)
      +n = count(g <> tail)
      M.twice(Nat.is_le(Nat.mul(v,y),Nat.mul(w,g)),gain,M.Le(Nat.mul(1n+n,v),Nat.mul(1n+k,w)),
        a => b => M.twice(Nat.is_le(v,w),narrow(w,v,g,x,M.trans(1n,1n+c,x,M.zero(c),open),a),
          M.Le(Nat.mul(1n+n,v),Nat.mul(1n+k,w)),s => r =>
          D.budget(n,w,v,first(tail,y),x,k,p,s,chain(g <> tail,w,v,x,r,(b,rest)),high)))
