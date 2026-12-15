import Base
import ../adder/binary.bend as B
import ../adder/peak.bend as Peak
import ../math/isqrt.bend as I
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/products.bend as A
import ./branch_sum.bend as S
import ./inverses.bend as U
import ./lattice.bend as V
import ./sign_orbit.bend as C
import ./signed_sum.bend as D

# A cleared linear map, with a proposed squared-norm multiplier.
# Check it at the vector actually entering this stage.
def Matrix() -> Data: List<&2,S.Vector>
type Step is Data:
  Jet{factor: Nat,rows: Matrix}

def Steps() -> Data: List<&2,Step>
def width(xs: S.Vector) -> Nat: List.length(&2,C.Atom,xs)
def energy(+x: S.Vector) -> Nat: S.norm(width(x),x)

def mul(x: C.Atom,y: C.Atom) -> C.Atom:
  match x y:
    case C.Diff{+a,+b} C.Diff{+c,+d}:
      C.Diff{B.add(B.mul(a,c),B.mul(b,d)),B.add(B.mul(a,d),B.mul(b,c))}

def dot(a: S.Vector,v: S.Vector) -> C.Atom:
  match a v:
    case x <> xs y <> ys: D.plus(mul(x,y),dot(xs,ys))
    case _ _: C.num(0n,0n)

def apply(m: Matrix,+v: S.Vector) -> S.Vector:
  match m:
    case Nil{}: []
    case a <> tail: dot(a,v) <> apply(tail,v)

def rectangular(m: Matrix,+d: Nat) -> Bool:
  match m:
    case Nil{}: True{}
    case a <> tail: Nat.is_eq(width(a),d) && rectangular(tail,d)

def run(steps: Steps,v: S.Vector) -> S.Vector:
  match steps:
    case Nil{}: v
    case Jet{_,m} <> tail: run(tail,apply(m,v))

def gain(steps: Steps) -> Nat:
  match steps:
    case Nil{}: 1n
    case Jet{k,_} <> tail: Nat.mul(gain(tail),k)

def valid(steps: Steps,+v: S.Vector) -> Bool:
  match steps:
    case Nil{}: True{}
    case Jet{k,+m} <> tail:
      +y = apply(m,v)
      rectangular(m,width(v)) &&
        (Nat.is_le(energy(y),Nat.mul(k,energy(v))) && valid(tail,y))

def StepsAt(+steps: Steps,+v: S.Vector) -> Type:
  match steps:
    case Nil{}: {0n == 0n : Nat}
    case Jet{k,+m} <> tail:
      ({rectangular(m,width(v)) == True{} : Bool} &
       (M.Le(energy(apply(m,v)),Nat.mul(k,energy(v))) & StepsAt(tail,apply(m,v))))

def verify(+steps: Steps,+v: S.Vector,h: {valid(steps,v) == True{} : Bool}) -> StepsAt(steps,v):
  match steps:
    case Nil{}: {==}
    case Jet{+k,+m} <> +tail:
      +y = apply(m,v)
      +p = Nat.is_le(energy(y),Nat.mul(k,energy(v)))
      U.both(rectangular(m,width(v)),p && valid(tail,y),h,StepsAt(Jet{k,m} <> tail,v),shape => pair =>
        U.both(p,valid(tail,y),pair,StepsAt(Jet{k,m} <> tail,v),bound => more =>
          (shape,(bound,verify(tail,y,more)))))

def chain(+steps: Steps,+v: S.Vector,h: StepsAt(steps,v)) ->
  M.Le(energy(run(steps,v)),Nat.mul(gain(steps),energy(v))):
  match steps:
    case Nil{}: M.append(energy(v),0n)
    case Jet{+k,+m} <> +tail:
      (_,both) = h
      (step,later) = both
      +y = apply(m,v)
      +a = gain(tail)
      +e = energy(run(tail,y))
      %Equal.sym(Nat,Nat.mul(Nat.mul(a,k),energy(v)),Nat.mul(a,Nat.mul(k,energy(v))),A.assoc(a,k,energy(v))) :
        M.Le(e,_)
      M.trans(e,Nat.mul(a,energy(y)),Nat.mul(a,Nat.mul(k,energy(v))),chain(tail,y,later),
        A.left(a,energy(y),Nat.mul(k,energy(v)),step))

# The two indices in exists_chain_eq_sum (translation and branch)
# may be flattened. Count the coefficient again for each branch.
type Path is Data:
  PathAt{w: B.Bits,input: S.Vector,steps: Steps}

def Paths() -> Data: List<&2,Path>

def terms(xs: Paths) -> S.Terms:
  match xs:
    case Nil{}: []
    case PathAt{w,v,steps} <> rest: S.Branch{w,run(steps,v)} <> terms(rest)

def weight(xs: Paths) -> Nat:
  match xs:
    case Nil{}: 0n
    case PathAt{w,_,_} <> rest: Nat.add(B.value(w),weight(rest))

def total(xs: Paths) -> Nat:
  match xs:
    case Nil{}: 0n
    case PathAt{w,v,steps} <> rest:
      Nat.add(Nat.mul(B.value(w),Nat.mul(gain(steps),energy(v))),total(rest))

def budget(+xs: Paths) -> Nat: Nat.mul(weight(xs),total(xs))

def check(+d: Nat,xs: Paths) -> Bool:
  match xs:
    case Nil{}: True{}
    case PathAt{_,+v,+steps} <> tail:
      valid(steps,v) && (Nat.is_eq(width(run(steps,v)),d) && check(d,tail))

def Sized(+d: Nat,xs: Paths) -> Type:
  match xs:
    case Nil{}: {0n == 0n : Nat}
    case PathAt{_,+v,+steps} <> tail:
      (StepsAt(steps,v) & ({width(run(steps,v)) == d : Nat} & Sized(d,tail)))

def certify(+d: Nat,+xs: Paths,h: {check(d,xs) == True{} : Bool}) -> Sized(d,xs):
  match xs:
    case Nil{}: {==}
    case PathAt{+w,+v,+steps} <> +tail:
      +n = width(run(steps,v))
      U.both(valid(steps,v),Nat.is_eq(n,d) && check(d,tail),h,Sized(d,PathAt{w,v,steps} <> tail),
        ok => next => U.both(Nat.is_eq(n,d),check(d,tail),next,Sized(d,PathAt{w,v,steps} <> tail),
          shape => later => (verify(steps,v,ok),(V.equal(n,d,shape),certify(d,tail,later)))))

def counted(+xs: Paths) -> {S.mass(terms(xs)) == weight(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case PathAt{+w,+v,+steps} <> +tail:
      %counted(tail) : {S.mass(terms(PathAt{w,v,steps} <> tail)) == Nat.add(B.value(w),_) : Nat}
      {==}

def sum_bound(+d: Nat,+xs: Paths,h: Sized(d,xs)) -> M.Le(S.moment(d,terms(xs)),total(xs)):
  match xs:
    case Nil{}: {==}
    case PathAt{+w,+v,+steps} <> +tail:
      (checked,pair) = h
      (shape,later) = pair
      +z = run(steps,v)
      +a = B.value(w)
      +x = S.norm(d,z)
      +y = Nat.mul(gain(steps),energy(v))
      M.sum(Nat.mul(a,x),Nat.mul(a,y),S.moment(d,terms(tail)),total(tail),
        A.left(a,x,y,%shape : M.Le(S.norm(_,z),y) chain(steps,v,checked)),sum_bound(d,tail,later))

def allowance(+d: Nat,+xs: Paths) -> Nat: Nat.mul(S.mass(terms(xs)),S.moment(d,terms(xs)))

def moment_bound(+d: Nat,+xs: Paths,h: Sized(d,xs)) -> M.Le(allowance(d,xs),budget(xs)):
  +m = S.mass(terms(xs))
  %counted(xs) : M.Le(allowance(d,xs),Nat.mul(_,total(xs)))
  A.left(m,S.moment(d,terms(xs)),total(xs),sum_bound(d,xs,h))

def bound(+d: Nat,+xs: Paths,h: Sized(d,xs)) -> M.Le(S.energy(d,terms(xs)),budget(xs)):
  M.trans(S.energy(d,terms(xs)),allowance(d,xs),budget(xs),S.weighted(d,terms(xs)),moment_bound(d,xs,h))

# Recover the weighted variance, independently of the slack in the
# individual stage multipliers. No variance is credited for a single path.
def spread(+d: Nat,+xs: Paths) -> Nat: Nat.sub(allowance(d,xs),S.energy(d,terms(xs)))

def sharpen(+d: Nat,+xs: Paths,+u: Nat,h: Sized(d,xs),price: M.Le(budget(xs),Nat.add(spread(d,xs),u))) ->
  M.Le(S.energy(d,terms(xs)),u):
  +s = spread(d,xs)
  +e = S.energy(d,terms(xs))
  +b = allowance(d,xs)
  I.cancel(s,e,u,
    %P.comm(e,s) : M.Le(_,Nat.add(s,u))
    %Equal.sym(Nat,Nat.add(e,s),b,Peak.restore(e,b,S.weighted(d,terms(xs)))) : M.Le(_,Nat.add(s,u))
    M.trans(b,budget(xs),Nat.add(s,u),moment_bound(d,xs,h),price))

# If every path has output energy at most u by its local factors,
# the uniform version costs (sum of absolute coefficients)^2 u.
def Limits(xs: Paths,+u: Nat) -> Type:
  match xs:
    case Nil{}: {0n == 0n : Nat}
    case PathAt{_,v,steps} <> tail:
      (M.Le(Nat.mul(gain(steps),energy(v)),u) & Limits(tail,u))

def average(+xs: Paths,+u: Nat,h: Limits(xs,u)) -> M.Le(total(xs),Nat.mul(weight(xs),u)):
  match xs:
    case Nil{}: {==}
    case PathAt{+w,+v,+steps} <> +tail:
      (one,rest) = h
      +a = B.value(w)
      +b = weight(tail)
      +p = Nat.mul(gain(steps),energy(v))
      %Equal.sym(Nat,Nat.mul(Nat.add(a,b),u),Nat.add(Nat.mul(a,u),Nat.mul(b,u)),M.distribute(a,b,u)) :
        M.Le(Nat.add(Nat.mul(a,p),total(tail)),_)
      M.sum(Nat.mul(a,p),Nat.mul(a,u),total(tail),Nat.mul(b,u),A.left(a,p,u,one),average(tail,u,rest))

def ceiling(+xs: Paths,+u: Nat,+m: Nat,each: Limits(xs,u),count: M.Le(weight(xs),m)) ->
  M.Le(budget(xs),Nat.mul(Nat.mul(m,m),u)):
  +w = weight(xs)
  M.trans(budget(xs),Nat.mul(w,Nat.mul(w,u)),Nat.mul(Nat.mul(m,m),u),
    A.left(w,total(xs),Nat.mul(w,u),average(xs,u,each)),
    %A.assoc(w,w,u) : M.Le(_,Nat.mul(Nat.mul(m,m),u))
    A.right(Nat.mul(w,w),Nat.mul(m,m),u,S.square(w,m,count)))

def uniform(+d: Nat,+xs: Paths,+u: Nat,+m: Nat,h: Sized(d,xs),each: Limits(xs,u),count: M.Le(weight(xs),m)) ->
  M.Le(S.energy(d,terms(xs)),Nat.mul(Nat.mul(m,m),u)):
  M.trans(S.energy(d,terms(xs)),budget(xs),Nat.mul(Nat.mul(m,m),u),bound(d,xs,h),
    ceiling(xs,u,m,each,count))
