import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../adder/peak.bend as A
import ../math/isqrt.bend as I

# The excess over a rank threshold shrinks with each block.
# w is the cost of one halving, v the cost of the current block.
# The before and after readings y,x satisfy w*x <= (w-v)*y.
def Step(+w: Nat,v: Nat,+y: Nat,+x: Nat) -> Type:
  (M.Le(x,y) & M.Le(Nat.mul(w,x),Nat.mul(Nat.sub(w,v),y)))

def scale(j: Nat,+x: Nat) -> Nat:
  match j:
    case 0n: x
    case 1n+k: scale(k,Nat.add(x,x))

def monotone(+j: Nat,+a: Nat,+b: Nat,h: M.Le(a,b)) -> M.Le(scale(j,a),scale(j,b)):
  match j:
    case 0n: h
    case 1n+k:
      monotone(k,Nat.add(a,a),Nat.add(b,b),
        M.twice(Nat.is_le(a,b),h,M.Le(Nat.add(a,a),Nat.add(b,b)),
          l => r => M.sum(a,b,a,b,l,r)))

def price(w: Nat,j: Nat,b: Nat) -> Nat: Nat.add(b,Nat.mul(j,w))
def mass(w: Nat,b: Nat,x: Nat) -> Nat: Nat.mul(Nat.add(b,w),x)
def claim(w: Nat,j: Nat,b: Nat,x: Nat) -> Nat: scale(j,mass(w,b,x))

# If at least jw+b has been spent, 2^j (w+b) x is bounded by
# the initial mass. The remainder b need not be less than w.
def Paid(+w: Nat,c: Nat,initial: Nat,x: Nat) -> Type:
  @+j:Nat -> @+b:Nat -> M.Le(price(w,j,b),c) -> M.Le(claim(w,j,b,x),initial)

def start(+w: Nat,+x: Nat,+j: Nat,+b: Nat,h: M.Le(price(w,j,b),0n)) ->
  M.Le(claim(w,j,b,x),Nat.mul(w,x)):
  match w j b:
    case _ _ 1n+t: M.impossible(M.Le(claim(w,j,1n+t,x),Nat.mul(w,x)),h)
    case _ 0n 0n: M.same(Nat.mul(w,x))
    case 0n 1n+k 0n: start(0n,x,k,0n,h)
    case 1n+a 1n+k 0n: M.impossible(M.Le(claim(1n+a,1n+k,0n,x),Nat.mul(1n+a,x)),h)

def spend(+w: Nat,+v: Nat,+y: Nat,+x: Nat,+b: Nat,t: Step(w,v,y,x)) ->
  M.Le(mass(w,b,x),mass(Nat.sub(w,v),b,y)):
  (l,r) = t
  +h = Nat.sub(w,v)
  %Equal.sym(Nat,mass(w,b,x),Nat.add(Nat.mul(b,x),Nat.mul(w,x)),M.distribute(b,w,x)) :
    M.Le(_,mass(h,b,y))
  %Equal.sym(Nat,mass(h,b,y),Nat.add(Nat.mul(b,y),Nat.mul(h,y)),M.distribute(b,h,y)) :
    M.Le(Nat.add(Nat.mul(b,x),Nat.mul(w,x)),_)
  M.sum(Nat.mul(b,x),Nat.mul(b,y),Nat.mul(w,x),Nat.mul(h,y),
    M.product(b,b,x,y,M.same(b),l),r)

def split(+w: Nat,+v: Nat,+c: Nat,l: M.Le(v,w)) ->
  {Nat.add(Nat.add(v,c),Nat.sub(w,v)) == Nat.add(c,w) : Nat}:
  +h = Nat.sub(w,v)
  %A.restore(v,w,l) : {Nat.add(Nat.add(v,c),h) == Nat.add(c,_) : Nat}
  %P.swap(v,c,h) : {Nat.add(Nat.add(v,c),h) == _ : Nat}
  P.assoc(v,c,h)

# Pay for the last v units out of the remainder.
def same(+w: Nat,+v: Nat,+y: Nat,+x: Nat,+j: Nat,+b: Nat,+c: Nat,+z: Nat,
         l: M.Le(v,w),t: Step(w,v,y,x),prev: Paid(w,c,z,y),
         h: M.Le(price(w,j,Nat.add(v,b)),Nat.add(v,c))) ->
  M.Le(claim(w,j,Nat.add(v,b),x),z):
  +q = price(w,j,b)
  +a = Nat.add(v,b)
  +m = mass(w,a,x)
  M.trans(scale(j,m),claim(w,j,b,y),z,
    monotone(j,m,mass(w,b,y),
      %split(w,v,b,l) : M.Le(m,Nat.mul(_,y))
      spend(w,v,y,x,a,t)),
    prev(j,b,I.cancel(v,q,c,
      %P.assoc(v,b,Nat.mul(j,w)) : M.Le(_,Nat.add(v,c))
      h)))

def short(+w: Nat,+v: Nat,+b: Nat,l: M.Le(v,w),r: M.Le(b,v)) ->
  M.Le(Nat.add(b,Nat.sub(w,v)),w):
  +h = Nat.sub(w,v)
  %A.restore(v,w,l) : M.Le(Nat.add(b,h),_)
  M.sum(b,v,h,h,r,M.same(h))

# When b <= v the credit remaining at the preceding step is b+w-v.
# Two copies of that credit fit in one copy plus w.
def pair(+w: Nat,+v: Nat,+y: Nat,+x: Nat,+b: Nat,
         l: M.Le(v,w),r: M.Le(b,v),t: Step(w,v,y,x)) ->
  M.Le(Nat.add(mass(w,b,x),mass(w,b,x)),mass(w,Nat.add(b,Nat.sub(w,v)),y)):
  +u = mass(w,b,x)
  +a = Nat.add(b,Nat.sub(w,v))
  +z = Nat.mul(a,y)
  %Equal.sym(Nat,mass(w,a,y),Nat.add(z,Nat.mul(w,y)),M.distribute(a,w,y)) :
    M.Le(Nat.add(u,u),_)
  M.twice(Nat.is_le(u,z),spend(w,v,y,x,b,t),M.Le(Nat.add(u,u),Nat.add(z,Nat.mul(w,y))),
    p => q => M.sum(u,z,u,Nat.mul(w,y),p,
      M.trans(u,z,Nat.mul(w,y),q,M.product(a,w,y,y,short(w,v,b,l,r),M.same(y)))))

def previous(+w: Nat,+v: Nat,+b: Nat,+j: Nat,l: M.Le(v,w)) ->
  {price(w,1n+j,b) == Nat.add(v,price(w,j,Nat.add(b,Nat.sub(w,v)))) : Nat}:
  +i = Nat.mul(j,w)
  +a = Nat.add(b,Nat.sub(w,v))
  %P.assoc(v,a,i) : {price(w,1n+j,b) == _ : Nat}
  %P.swap(b,v,Nat.sub(w,v)) : {price(w,1n+j,b) == Nat.add(_,i) : Nat}
  %Equal.sym(Nat,Nat.add(v,Nat.sub(w,v)),w,A.restore(v,w,l)) : {price(w,1n+j,b) == Nat.add(Nat.add(b,_),i) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(b,w),i),price(w,1n+j,b),P.assoc(b,w,i))

def borrow(+w: Nat,+v: Nat,+y: Nat,+x: Nat,+j: Nat,+b: Nat,+c: Nat,+z: Nat,
           l: M.Le(v,w),r: M.Le(b,v),t: Step(w,v,y,x),prev: Paid(w,c,z,y),
           h: M.Le(price(w,j,b),Nat.add(v,c))) ->
  M.Le(claim(w,j,b,x),z):
  match j:
    case 0n:
      +m = mass(w,b,x)
      +a = Nat.add(b,Nat.sub(w,v))
      M.trans(m,Nat.mul(w,y),z,
        M.trans(m,Nat.mul(a,y),Nat.mul(w,y),spend(w,v,y,x,b,t),
          M.product(a,w,y,y,short(w,v,b,l,r),M.same(y))),prev(0n,0n,M.zero(c)))
    case 1n+k:
      +m = mass(w,b,x)
      +a = Nat.add(b,Nat.sub(w,v))
      M.twice(Nat.is_le(v,w),l,M.Le(claim(w,1n+k,b,x),z),s => u =>
        M.trans(claim(w,1n+k,b,x),claim(w,k,a,y),z,
          monotone(k,Nat.add(m,m),mass(w,a,y),pair(w,v,y,x,b,s,r,t)),
          prev(k,a,I.cancel(v,price(w,k,a),c,
            %previous(w,v,b,k,u) : M.Le(_,Nat.add(v,c))
            h))))

def cases(+w: Nat,+v: Nat,+y: Nat,+x: Nat,+j: Nat,+b: Nat,+c: Nat,+z: Nat,
          +test: Bool,eq: {Nat.is_le(v,b) == test : Bool},
          l: M.Le(v,w),t: Step(w,v,y,x),prev: Paid(w,c,z,y),
          h: M.Le(price(w,j,b),Nat.add(v,c))) ->
  M.Le(claim(w,j,b,x),z):
  match test:
    case False{}: borrow(w,v,y,x,j,b,c,z,l,A.reverse(v,b,eq),t,prev,h)
    case True{}:
      M.twice(Nat.is_le(v,b),eq,M.Le(claim(w,j,b,x),z),p => q =>
        %A.restore(v,b,p) : M.Le(claim(w,j,_,x),z)
        same(w,v,y,x,j,Nat.sub(b,v),c,z,l,t,prev,
          %Equal.sym(Nat,Nat.add(v,Nat.sub(b,v)),b,A.restore(v,b,q)) :
            M.Le(price(w,j,_),Nat.add(v,c))
          h))

def advance(+w: Nat,+v: Nat,+y: Nat,+x: Nat,+c: Nat,+z: Nat,
            l: M.Le(v,w),t: Step(w,v,y,x),prev: Paid(w,c,z,y)) ->
  Paid(w,Nat.add(v,c),z,x):
  j => b => h => cases(w,v,y,x,j,b,c,z,Nat.is_le(v,b),{==},l,t,prev,h)

# The chain ends just BEFORE the last (possibly overshooting) block.
# Only the scalar readings need to be retained.
def Chain(n: Nat,+w: Nat,+v: Nat,y: Nat,+x: Nat) -> Type:
  match n:
    case 0n: {y == x : Nat}
    case 1n+k: &a:Nat -> (Chain(k,w,v,y,a) & Step(w,v,a,x))

def paid(+n: Nat,+w: Nat,+v: Nat,+y: Nat,+x: Nat,l: M.Le(v,w),t: Chain(n,w,v,y,x)) ->
  Paid(w,Nat.mul(n,v),Nat.mul(w,y),x):
  match n:
    case 0n:
      %t : Paid(w,0n,Nat.mul(w,y),_)
      j => b => h => start(w,y,j,b,h)
    case 1n+k:
      (+a,proof) = t
      (prefix,step) = proof
      M.twice(Nat.is_le(v,w),l,Paid(w,Nat.mul(1n+k,v),Nat.mul(w,y),x),
        p => q => advance(w,v,a,x,Nat.mul(k,v),Nat.mul(w,y),p,step,paid(k,w,v,y,a,q,prefix)))

def less(+a: Nat,h: M.Le(1n+a,a)) -> {False{} == True{} : Bool}:
  match a:
    case 0n: h
    case 1n+k: less(k,h)

def times(+j: Nat,+w: Nat,+x: Nat) ->
  {Nat.mul(w,scale(j,x)) == scale(j,Nat.mul(w,x)) : Nat}:
  match j:
    case 0n: {==}
    case 1n+k:
      +u = Nat.mul(w,x)
      %Equal.sym(Nat,Nat.add(u,u),Nat.double(u),P.twice(u)) :
        {Nat.mul(w,scale(1n+k,x)) == scale(k,_) : Nat}
      %I.shift_right(w,x) : {Nat.mul(w,scale(1n+k,x)) == scale(k,_) : Nat}
      %P.twice(x) : {Nat.mul(w,scale(1n+k,x)) == scale(k,Nat.mul(w,_)) : Nat}
      times(k,w,Nat.add(x,x))

def scaled(+j: Nat,+w: Nat,+y: Nat,+x: Nat,p: M.Le(1n,w),l: M.Le(1n+y,scale(j,x))) ->
  M.Le(1n+Nat.mul(w,y),claim(w,j,0n,x)):
  +u = Nat.mul(w,y)
  %times(j,w,x) : M.Le(1n+u,_)
  M.trans(1n+u,Nat.mul(w,1n+y),Nat.mul(w,scale(j,x)),
    %Equal.sym(Nat,Nat.mul(w,1n+y),Nat.add(w,u),P.mul_succ(w,y)) : M.Le(1n+u,_)
    M.sum(1n,w,u,u,p,M.same(u)),
    M.product(w,w,1n+y,scale(j,x),M.same(w),l))

def limit(+w: Nat,+c: Nat,+j: Nat,+z: Nat,+x: Nat,+b: Bool,
          eq: {Nat.is_le(Nat.mul(j,w),c) == b : Bool},h: Paid(w,c,z,x),
          high: M.Le(1n+z,claim(w,j,0n,x))) -> M.Le(c,Nat.mul(j,w)):
  match b:
    case False{}: A.reverse(Nat.mul(j,w),c,eq)
    case True{}:
      M.impossible(M.Le(c,Nat.mul(j,w)),less(z,
        M.trans(1n+z,claim(w,j,0n,x),z,high,h(j,0n,eq))))

# If the last positive reading exceeds the initial one divided by 2^j,
# all n steps and one final block together cost at most w*(j+1).
def budget(+n: Nat,+w: Nat,+v: Nat,+y: Nat,+x: Nat,+j: Nat,
           p: M.Le(1n,w),l: M.Le(v,w),t: Chain(n,w,v,y,x),h: M.Le(1n+y,scale(j,x))) ->
  M.Le(Nat.mul(1n+n,v),Nat.mul(1n+j,w)):
  +cost = Nat.mul(n,v)
  +cap = Nat.mul(j,w)
  M.twice(Nat.is_le(v,w),l,M.Le(Nat.add(v,cost),Nat.add(w,cap)),
    s => r => M.sum(v,w,cost,cap,s,
      limit(w,cost,j,Nat.mul(w,y),x,Nat.is_le(cap,cost),{==},
            paid(n,w,v,y,x,r,t),scaled(j,w,y,x,p,h))))
