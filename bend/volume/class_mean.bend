import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/products.bend as A
import ./inverses.bend as U
import ./lattice.bend as V
import ./rail_balance.bend as D
import ./reindex.bend as R

# Number the representatives first. For every g < r the q images
# must cover its class once. Only the transversal is needed here.
def fiber(~a: @+k:Nat -> @+g:Nat -> Nat,q: Nat,+g: Nat,tail: R.Labels) -> R.Labels:
  match q:
    case 0n: tail
    case 1n++k: a(k,g) <> fiber(~a,k,g,tail)

def tiles(~a: @+k:Nat -> @+g:Nat -> Nat,+q: Nat,r: Nat) -> R.Labels:
  match r:
    case 0n: []
    case 1n++g: fiber(~a,q,g,tiles(~a,q,g))

def covers(~a: @+k:Nat -> @+g:Nat -> Nat,+q: Nat,r: Nat,n: Nat) -> Bool:
  Nat.is_le(1n,q) && R.perm(tiles(~a,q,r),R.range(n))

def equal(+a: Nat,+b: Nat,+c: Nat,+d: Nat) -> Bool: Nat.is_eq(Nat.add(a,d),Nat.add(c,b))

# Compare the signed contribution after summing translations. A change
# in both unsigned components by the same amount is harmless.
def fixed(~X: Data,~f: @+v:X -> @+b:Bool -> @+i:Nat -> Nat,~a: @+k:Nat -> @+g:Nat -> Nat,
          +v: X,q: Nat,+g: Nat) -> Bool:
  match q:
    case 0n: True{}
    case 1n++k:
      +p = a(k,g)
      equal(f(v,False{},p),f(v,True{},p),f(v,False{},g),f(v,True{},g)) &&
        fixed(~X,~f,~a,v,k,g)

def joint(~X: Data,~f: @+v:X -> @+b:Bool -> @+i:Nat -> Nat,~a: @+k:Nat -> @+g:Nat -> Nat,
          +v: X,+q: Nat,r: Nat) -> Bool:
  match r:
    case 0n: True{}
    case 1n++g: Nat.is_eq(a(0n,g),g) && (fixed(~X,~f,~a,v,q,g) && joint(~X,~f,~a,v,q,g))

def part(~X: Data,~f: @+v:X -> @+b:Bool -> @+i:Nat -> Nat,~a: @+k:Nat -> @+g:Nat -> Nat,
         +v: X,+q: Nat,+g: Nat,+ys: R.Labels,+b: Bool) -> Nat:
  R.sum(~X,~f,v,b,fiber(~a,q,g,ys))

def packed(~X: Data,~f: @+v:X -> @+b:Bool -> @+i:Nat -> Nat,
           +v: X,+q: Nat,+g: Nat,+ys: R.Labels,+b: Bool) -> Nat:
  Nat.add(Nat.mul(q,f(v,b,g)),R.sum(~X,~f,v,b,ys))

def one(~X: Data,~f: @+v:X -> @+b:Bool -> @+i:Nat -> Nat,~a: @+k:Nat -> @+g:Nat -> Nat,
        +v: X,+q: Nat,+g: Nat,+ys: R.Labels,h: {fixed(~X,~f,~a,v,q,g) == True{} : Bool}) ->
  D.Same(part(~X,~f,~a,v,q,g,ys,False{}),part(~X,~f,~a,v,q,g,ys,True{}),
         packed(~X,~f,v,q,g,ys,False{}),packed(~X,~f,v,q,g,ys,True{})):
  match q:
    case 0n: {==}
    case 1n++k:
      +p = a(k,g)
      +x = f(v,False{},p)
      +y = f(v,True{},p)
      +l = f(v,False{},g)
      +m = f(v,True{},g)
      +u = part(~X,~f,~a,v,k,g,ys,False{})
      +w = part(~X,~f,~a,v,k,g,ys,True{})
      +s = packed(~X,~f,v,k,g,ys,False{})
      +t = packed(~X,~f,v,k,g,ys,True{})
      +e = R.sum(~X,~f,v,False{},ys)
      +d = R.sum(~X,~f,v,True{},ys)
      %Equal.sym(Nat,Nat.add(Nat.mul(1n+k,l),e),Nat.add(l,s),P.assoc(l,Nat.mul(k,l),e)) :
        D.Same(Nat.add(x,u),Nat.add(y,w),_,Nat.add(Nat.mul(1n+k,m),d))
      %Equal.sym(Nat,Nat.add(Nat.mul(1n+k,m),d),Nat.add(m,t),P.assoc(m,Nat.mul(k,m),d)) :
        D.Same(Nat.add(x,u),Nat.add(y,w),Nat.add(l,s),_)
      U.both(equal(x,y,l,m),fixed(~X,~f,~a,v,k,g),h,
        D.Same(Nat.add(x,u),Nat.add(y,w),Nat.add(l,s),Nat.add(m,t)),now => later =>
          D.add(x,y,l,m,u,w,s,t,V.equal(Nat.add(x,m),Nat.add(l,y),now),one(~X,~f,~a,v,k,g,ys,later)))

def sum(~X: Data,~f: @+v:X -> @+b:Bool -> @+i:Nat -> Nat,
        +v: X,n: Nat,+b: Bool) -> Nat: R.sum(~X,~f,v,b,R.range(n))

def times(~X: Data,~f: @+v:X -> @+b:Bool -> @+i:Nat -> Nat,
          +v: X,q: Nat,r: Nat,+b: Bool) -> Nat: Nat.mul(q,sum(~X,~f,v,r,b))

def grouped(~X: Data,~f: @+v:X -> @+b:Bool -> @+i:Nat -> Nat,~a: @+k:Nat -> @+g:Nat -> Nat,
            +v: X,+q: Nat,+r: Nat,h: {joint(~X,~f,~a,v,q,r) == True{} : Bool}) ->
  D.Same(R.sum(~X,~f,v,False{},tiles(~a,q,r)),R.sum(~X,~f,v,True{},tiles(~a,q,r)),
         times(~X,~f,v,q,r,False{}),times(~X,~f,v,q,r,True{})):
  match r:
    case 0n:
      %Equal.sym(Nat,Nat.mul(q,0n),0n,A.zero(q)) : D.Same(0n,0n,_,_)
      {==}
    case 1n++g:
      +ys = tiles(~a,q,g)
      +x = part(~X,~f,~a,v,q,g,ys,False{})
      +y = part(~X,~f,~a,v,q,g,ys,True{})
      +l = f(v,False{},g)
      +m = f(v,True{},g)
      +u = R.sum(~X,~f,v,False{},ys)
      +w = R.sum(~X,~f,v,True{},ys)
      +i = sum(~X,~f,v,g,False{})
      +j = sum(~X,~f,v,g,True{})
      +s = Nat.mul(q,l)
      +t = Nat.mul(q,m)
      +p = Nat.mul(q,i)
      +r2 = Nat.mul(q,j)
      +c = fixed(~X,~f,~a,v,q,g)
      +d = joint(~X,~f,~a,v,q,g)
      %Equal.sym(Nat,Nat.mul(q,Nat.add(l,i)),Nat.add(s,p),P.add_right(q,l,i)) :
        D.Same(x,y,_,Nat.mul(q,Nat.add(m,j)))
      %Equal.sym(Nat,Nat.mul(q,Nat.add(m,j)),Nat.add(t,r2),P.add_right(q,m,j)) :
        D.Same(x,y,Nat.add(s,p),_)
      U.both(Nat.is_eq(a(0n,g),g),c && d,h,D.Same(x,y,Nat.add(s,p),Nat.add(t,r2)),id => ok =>
        U.both(c,d,ok,D.Same(x,y,Nat.add(s,p),Nat.add(t,r2)),now => later =>
          D.trans(x,y,Nat.add(s,u),Nat.add(t,w),Nat.add(s,p),Nat.add(t,r2),
            one(~X,~f,~a,v,q,g,ys,now),
            D.add(s,t,s,t,u,w,p,r2,{==},grouped(~X,~f,~a,v,q,g,later)))))

# Clear the positive group order. This avoids division or rounding
# of signed values and keeps the conclusion useful for zero sums.
def mean(~X: Data,~f: @+v:X -> @+b:Bool -> @+i:Nat -> Nat,~a: @+k:Nat -> @+g:Nat -> Nat,
         +v: X,+q: Nat,+r: Nat,+n: Nat,free: {covers(~a,q,r,n) == True{} : Bool},
         stable: {joint(~X,~f,~a,v,q,r) == True{} : Bool}) ->
  D.Same(sum(~X,~f,v,n,False{}),sum(~X,~f,v,n,True{}),
         times(~X,~f,v,q,r,False{}),times(~X,~f,v,q,r,True{})):
  +xs = tiles(~a,q,r)
  +ys = R.range(n)
  +x = sum(~X,~f,v,n,False{})
  +y = sum(~X,~f,v,n,True{})
  +s = times(~X,~f,v,q,r,False{})
  +t = times(~X,~f,v,q,r,True{})
  U.both(Nat.is_le(1n,q),R.perm(xs,ys),free,D.Same(x,y,s,t),pos => ok =>
    M.twice(R.perm(xs,ys),ok,D.Same(x,y,s,t),i => j =>
      %R.exchange(~X,~f,v,False{},xs,ys,i) : D.Same(_,y,s,t)
      %R.exchange(~X,~f,v,True{},xs,ys,j) : D.Same(R.sum(~X,~f,v,False{},xs),_,s,t)
      grouped(~X,~f,~a,v,q,r,stable)))
