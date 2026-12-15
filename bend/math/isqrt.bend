import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../adder/proof.bend as P
import ../adder/monotone.bend as M

type RootRem is Data:
  Answer{r: B.Bits, m: B.Bits}

def rad(s: RootRem) -> B.Bits:
  match s:
    case Answer{r,m}: r

def rem(s: RootRem) -> B.Bits:
  match s:
    case Answer{r,m}: m

# Bring down two digits at once. The next odd square costs 4r+1
# more than the even square. One subtraction also tests affordability.
def choose(r: B.Bits,w: B.Bits,d: O.Difference) -> RootRem:
  match d:
    case O.Short{}: Answer{B.Digit{False{},r},w}
    case O.Paid{t}: Answer{B.Digit{True{},r},t}

def trial(r: B.Bits) -> B.Bits:
  B.Digit{True{},B.Digit{False{},r}}

def pair(a: Bool,b: Bool,x: B.Bits) -> B.Bits: B.Digit{a,B.Digit{b,x}}

def step(a: Bool,b: Bool,+s: RootRem) -> RootRem:
  +r = rad(s)
  +w = pair(a,b,rem(s))
  choose(r,w,O.diff(w,trial(r),False{}))

def solve(x: B.Bits) -> RootRem:
  match x:
    case B.End{}: Answer{B.End{},B.End{}}
    case B.Digit{a,y}:
      match y:
        case B.End{}: step(a,False{},Answer{B.End{},B.End{}})
        case B.Digit{b,z}: step(a,b,solve(z))

def root(x: B.Bits) -> B.Bits: rad(solve(x))

def zero() -> {B.value(root(B.End{})) == 0n : Nat}: {==}
def below() -> {B.value(root(B.encode(24n))) == 4n : Nat}: {==}
def square() -> {B.value(root(B.encode(25n))) == 5n : Nat}: {==}
def above() -> {B.value(root(B.encode(26n))) == 5n : Nat}: {==}

# Reconstruction, with the remainder first for little-endian digits.
def sq(+x: Nat) -> Nat: Nat.mul(x,x)
def four(x: Nat) -> Nat: Nat.double(Nat.double(x))
def total(+s: RootRem) -> Nat:
  Nat.add(B.value(rem(s)),sq(B.value(rad(s))))

def shift_right(+x: Nat,+y: Nat) ->
  {Nat.mul(x,Nat.double(y)) == Nat.double(Nat.mul(x,y)) : Nat}:
  match x:
    case 0n: {==}
    case 1n+k:
      %Equal.sym(Nat,Nat.double(Nat.add(y,Nat.mul(k,y))),Nat.add(Nat.double(y),Nat.double(Nat.mul(k,y))),P.double_add(y,Nat.mul(k,y))) :
        {Nat.mul(1n+k,Nat.double(y)) == _ : Nat}
      %shift_right(k,y) : {Nat.mul(1n+k,Nat.double(y)) == Nat.add(Nat.double(y),_) : Nat}
      {==}

def even_sq(+x: Nat) -> {sq(Nat.double(x)) == four(sq(x)) : Nat}:
  %shift_right(x,x) : {sq(Nat.double(x)) == Nat.double(_) : Nat}
  Equal.sym(Nat,Nat.double(Nat.mul(x,Nat.double(x))),sq(Nat.double(x)),P.shift(x,Nat.double(x)))

def succ_sq(+x: Nat) -> {sq(1n+x) == 1n+Nat.add(Nat.double(x),sq(x)) : Nat}:
  %P.twice(x) : {sq(1n+x) == 1n+Nat.add(_,sq(x)) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(x,x),sq(x)),Nat.add(x,Nat.add(x,sq(x))),P.assoc(x,x,sq(x))) :
    {sq(1n+x) == 1n+_ : Nat}
  %P.mul_succ(x,x) : {sq(1n+x) == 1n+Nat.add(x,_) : Nat}
  {==}

def restore(+w: Nat,+k: Nat,+t: Nat,h: {1n+t == Nat.sub(w,k) : Nat}) ->
  {Nat.add(1n+k,t) == w : Nat}:
  match w k:
    case 0n _: M.impossible({Nat.add(1n+k,t) == 0n : Nat},Equal.sym(Bool,True{},False{},Equal.cong(Nat,Bool,O.positive,1n+t,0n,h)))
    case 1n+p 0n: h
    case 1n+p 1n+q:
      %restore(p,q,t,h) : {Nat.add(2n+q,t) == 1n+_ : Nat}
      {==}

def paid_sum(+x: Nat,+t: Nat) ->
  {Nat.add(t,sq(1n+Nat.double(x))) == Nat.add(Nat.add(1n+four(x),t),four(sq(x))) : Nat}:
  +k = four(x)
  +v = four(sq(x))
  %P.comm(t,1n+k) : {Nat.add(t,sq(1n+Nat.double(x))) == Nat.add(_,v) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(t,1n+k),v),Nat.add(t,Nat.add(1n+k,v)),P.assoc(t,1n+k,v)) :
    {Nat.add(t,sq(1n+Nat.double(x))) == _ : Nat}
  %even_sq(x) : {Nat.add(t,sq(1n+Nat.double(x))) == Nat.add(t,Nat.add(1n+k,_)) : Nat}
  %succ_sq(Nat.double(x)) : {Nat.add(t,sq(1n+Nat.double(x))) == Nat.add(t,_) : Nat}
  {==}

def choose_ok(+r: B.Bits,+w: B.Bits,+d: O.Difference,
  h: {O.code(d) == Nat.sub(B.value(w),four(B.value(r))) : Nat}) ->
  {total(choose(r,w,d)) == Nat.add(B.value(w),four(sq(B.value(r)))) : Nat}:
  match d:
    case O.Short{}: Equal.cong(Nat,Nat,x => Nat.add(B.value(w),x),sq(Nat.double(B.value(r))),four(sq(B.value(r))),even_sq(B.value(r)))
    case O.Paid{t}:
      %restore(B.value(w),four(B.value(r)),B.value(t),h) :
        {total(choose(r,w,O.Paid{t})) == Nat.add(_,four(sq(B.value(r)))) : Nat}
      paid_sum(B.value(r),B.value(t))

def put_add(+a: Bool,+x: Nat,+y: Nat) ->
  {Nat.add(B.put(a,Nat.double(x)),Nat.double(y)) == B.put(a,Nat.double(Nat.add(x,y))) : Nat}:
  match a:
    case False{}: Equal.sym(Nat,Nat.double(Nat.add(x,y)),Nat.add(Nat.double(x),Nat.double(y)),P.double_add(x,y))
    case True{}:
      %Equal.sym(Nat,Nat.double(Nat.add(x,y)),Nat.add(Nat.double(x),Nat.double(y)),P.double_add(x,y)) :
        {1n+Nat.add(Nat.double(x),Nat.double(y)) == 1n+_ : Nat}
      {==}

def step_ok(+a: Bool,+b: Bool,+s: RootRem,+z: B.Bits,h: {total(s) == B.value(z) : Nat}) ->
  {total(step(a,b,s)) == B.value(pair(a,b,z)) : Nat}:
  +u = B.value(rem(s))
  +v = sq(B.value(rad(s)))
  +w = pair(a,b,rem(s))
  +r = rad(s)
  %h : {total(step(a,b,s)) == B.put(a,Nat.double(B.put(b,Nat.double(_)))) : Nat}
  %put_add(b,u,v) : {total(step(a,b,s)) == B.put(a,Nat.double(_)) : Nat}
  %put_add(a,B.put(b,Nat.double(u)),Nat.double(v)) : {total(step(a,b,s)) == _ : Nat}
  choose_ok(r,w,O.diff(w,trial(r),False{}),O.diff_ok(w,trial(r),False{}))

def exact(+x: B.Bits) -> {total(solve(x)) == B.value(x) : Nat}:
  match x:
    case B.End{}: {==}
    case B.Digit{a,y}:
      match y:
        case B.End{}: step_ok(a,False{},Answer{B.End{},B.End{}},B.End{},{==})
        case B.Digit{b,z}: step_ok(a,b,solve(z),z,exact(z))

# Each pair adds at most three. After a successful subtraction,
# (8r+3) - (4r+1) leaves at most 4r+2.
def fit(+s: RootRem) -> Type:
  M.Le(B.value(rem(s)),Nat.double(B.value(rad(s))))

def short(+w: Nat,+k: Nat,h: {0n == Nat.sub(w,k) : Nat}) -> M.Le(w,k):
  match w k:
    case 0n _: M.zero(k)
    case 1n+p 0n: M.impossible(M.Le(1n+p,0n),Equal.cong(Nat,Bool,O.positive,0n,1n+p,h))
    case 1n+p 1n+q: short(p,q,h)

def cancel(+k: Nat,+x: Nat,+y: Nat,h: M.Le(Nat.add(k,x),Nat.add(k,y))) -> M.Le(x,y):
  match k:
    case 0n: h
    case 1n+p: cancel(p,x,y,h)

def paid_bound(+w: Nat,+k: Nat,+t: Nat,h: {1n+t == Nat.sub(w,k) : Nat},
  j: M.Le(w,3n+Nat.double(k))) -> M.Le(t,2n+k):
  cancel(1n+k,t,2n+k,
    %Equal.sym(Nat,Nat.add(1n+k,t),w,restore(w,k,t,h)) : M.Le(_,Nat.add(1n+k,2n+k))
    %Equal.sym(Nat,Nat.add(k,2n+k),1n+Nat.add(k,1n+k),P.succ(k,1n+k)) : M.Le(w,1n+_)
    %Equal.sym(Nat,Nat.add(k,1n+k),1n+Nat.add(k,k),P.succ(k,k)) : M.Le(w,2n+_)
    %Equal.sym(Nat,Nat.add(k,k),Nat.double(k),P.twice(k)) : M.Le(w,3n+_)
    j)

def choose_fit(+r: B.Bits,+w: B.Bits,+d: O.Difference,
  h: {O.code(d) == Nat.sub(B.value(w),four(B.value(r))) : Nat},
  j: M.Le(B.value(w),3n+Nat.double(four(B.value(r))))) -> fit(choose(r,w,d)):
  match d:
    case O.Short{}: short(B.value(w),four(B.value(r)),h)
    case O.Paid{t}: paid_bound(B.value(w),four(B.value(r)),B.value(t),h,j)

def digit_bound(+a: Bool,+x: Nat,+y: Nat,h: M.Le(x,y)) ->
  M.Le(B.put(a,Nat.double(x)),1n+Nat.double(y)):
  match a x y:
    case False{} 0n _: {==}
    case True{} 0n _: M.zero(Nat.double(y))
    case _ 1n+p 0n: M.impossible(M.Le(B.put(a,Nat.double(1n+p)),1n),h)
    case _ 1n+p 1n+q: digit_bound(a,p,q,h)

def step_fit(+a: Bool,+b: Bool,+s: RootRem,h: fit(s)) -> fit(step(a,b,s)):
  +u = B.value(rem(s))
  +r = rad(s)
  +w = pair(a,b,rem(s))
  choose_fit(r,w,O.diff(w,trial(r),False{}),O.diff_ok(w,trial(r),False{}),
    digit_bound(a,B.put(b,Nat.double(u)),1n+four(B.value(r)),
      digit_bound(b,u,Nat.double(B.value(r)),h)))

def bound(+x: B.Bits) -> fit(solve(x)):
  match x:
    case B.End{}: {==}
    case B.Digit{a,y}:
      match y:
        case B.End{}: step_fit(a,False{},Answer{B.End{},B.End{}},{==})
        case B.Digit{b,z}: step_fit(a,b,solve(z),bound(z))

# The two floor-root invariants stated directly in terms of the public API.
def reconstruction(+x: B.Bits) ->
  {B.value(x) == Nat.add(sq(B.value(root(x))),B.value(rem(solve(x)))) : Nat}:
  %P.comm(B.value(rem(solve(x))),sq(B.value(root(x)))) : {B.value(x) == _ : Nat}
  Equal.sym(Nat,total(solve(x)),B.value(x),exact(x))

def remainder_bound(+x: B.Bits) ->
  M.Le(B.value(rem(solve(x))),Nat.double(B.value(root(x)))):
  bound(x)
