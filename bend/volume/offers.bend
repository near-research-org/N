import Base
import ../adder/binary.bend as B
import ../adder/check.bend as H
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../adder/order.bend as O
import ./average.bend as A
import ./gains.bend as G
import ./slots.bend as U
import ./cover.bend as C
import ./selection.bend as S

# 3bf9ddd:nc/nt/grh/enough_forms.n, finite averages.
# Each option carries a scaled rank gain and the next deficit.
type Choices is Data:
  Last{gain: Nat,rest: Nat}
  More{gain: Nat,rest: Nat,others: Choices}

def count(xs: Choices) -> Nat:
  match xs:
    case Last{_,_}: 1n
    case More{_,_,ys}: 1n+count(ys)

def total(xs: Choices) -> Nat:
  match xs:
    case Last{g,_}: g
    case More{g,_,ys}: Nat.add(g,total(ys))

def Mean(+xs: Choices,w: Nat,b: Nat) -> Type:
  M.Le(Nat.mul(count(xs),b),Nat.mul(w,total(xs)))

def product(w: Nat,g: Nat) -> B.Bits: B.mul(B.encode(w),B.encode(g))

def rows(xs: Choices,+w: Nat,+b: Nat) -> A.Rows:
  match xs:
    case Last{g,_}: A.Last{B.encode(b),product(w,g)}
    case More{g,_,ys}: A.More{B.encode(b),product(w,g),rows(ys,w,b)}

def left(+xs: Choices,+w: Nat,+b: Nat) ->
  {A.left(rows(xs,w,b)) == Nat.mul(count(xs),b) : Nat}:
  match xs:
    case Last{_,_}:
      %Equal.sym(Nat,Nat.add(b,0n),b,P.zero(b)) : {B.value(B.encode(b)) == _ : Nat}
      P.encode(b)
    case More{+g,r,+ys}:
      +z = A.left(rows(More{g,r,ys},w,b))
      %left(ys,w,b) : {z == Nat.add(b,_) : Nat}
      %P.encode(b) : {z == Nat.add(_,A.left(rows(ys,w,b))) : Nat}
      P.add(B.encode(b),A.sum_left(rows(ys,w,b)))

def right(+xs: Choices,+w: Nat,+b: Nat) ->
  {A.right(rows(xs,w,b)) == Nat.mul(w,total(xs)) : Nat}:
  match xs:
    case Last{g,_}: H.times(w,g)
    case More{+g,r,+ys}:
      +z = A.right(rows(More{g,r,ys},w,b))
      +a = Nat.add(Nat.mul(w,g),Nat.mul(w,total(ys)))
      %Equal.sym(Nat,Nat.mul(w,Nat.add(g,total(ys))),a,G.add_right(w,g,total(ys))) : {z == _ : Nat}
      %right(ys,w,b) : {z == Nat.add(Nat.mul(w,g),_) : Nat}
      %H.times(w,g) : {z == Nat.add(_,A.right(rows(ys,w,b))) : Nat}
      P.add(product(w,g),A.sum_right(rows(ys,w,b)))

def hit(+xs: Choices,+w: Nat,+b: Nat,h: Mean(xs,w,b)) ->
  {A.some(rows(xs,w,b)) == True{} : Bool}:
  +r = rows(xs,w,b)
  A.detect(r,
    %Equal.sym(Bool,O.le(A.sum_left(r),A.sum_right(r)),Nat.is_le(A.left(r),A.right(r)),
      O.le_ok(A.sum_left(r),A.sum_right(r))) : {_ == True{} : Bool}
    %Equal.sym(Nat,A.left(r),Nat.mul(count(xs),b),left(xs,w,b)) : M.Le(_,A.right(r))
    %Equal.sym(Nat,A.right(r),Nat.mul(w,total(xs)),right(xs,w,b)) : M.Le(Nat.mul(count(xs),b),_)
    h)

def valid(ok: S.States,t: Nat,y: Nat,g: Nat,+r: Nat) -> Type:
  ({Nat.add(g,r) == y : Nat} & ok(1n+t,r))

def All(ok: S.States,+t: Nat,+y: Nat,xs: Choices) -> Type:
  match xs:
    case Last{g,r}: valid(ok,t,y,g,r)
    case More{g,r,ys}: (valid(ok,t,y,g,r) & All(ok,t,y,ys))

def Next(ok: S.States,t: Nat,y: Nat,w: Nat,b: Nat) -> Type:
  &g:Nat -> &r:Nat -> ({Nat.add(g,r) == y : Nat} &
     (M.Le(b,Nat.mul(w,g)) & ok(1n+t,r)))

def take(-ok: S.States,+t: Nat,+y: Nat,+w: Nat,+b: Nat,+g: Nat,+r: Nat,
         a: valid(ok,t,y,g,r),h: {O.le(B.encode(b),product(w,g)) == True{} : Bool}) ->
  Next(ok,t,y,w,b):
  (eq,state) = a
  +z = product(w,g)
  (g,r,(eq,(
    %P.encode(b) : M.Le(_,Nat.mul(w,g))
    %H.times(w,g) : M.Le(B.value(B.encode(b)),_)
    %O.le_ok(B.encode(b),z) : {_ == True{} : Bool}
    h,state)))

def decide(-ok: S.States,+t: Nat,+y: Nat,+w: Nat,+b: Nat,+g: Nat,+r: Nat,
           +test: Bool,+more: Bool,eq: {O.le(B.encode(b),product(w,g)) == test : Bool},
           h: {(test || more) == True{} : Bool},a: valid(ok,t,y,g,r),
           rest: {more == True{} : Bool} -> Next(ok,t,y,w,b)) -> Next(ok,t,y,w,b):
  match test:
    case True{}: take(ok,t,y,w,b,g,r,a,eq)
    case False{}: rest(h)

def pick(-ok: S.States,+t: Nat,+y: Nat,+w: Nat,+b: Nat,+xs: Choices,a: All(ok,t,y,xs),
         h: {A.some(rows(xs,w,b)) == True{} : Bool}) -> Next(ok,t,y,w,b):
  match xs:
    case Last{g,r}: take(ok,t,y,w,b,g,r,a,h)
    case More{+g,+r,+ys}:
      (one,others) = a
      decide(ok,t,y,w,b,g,r,O.le(B.encode(b),product(w,g)),A.some(rows(ys,w,b)),{==},h,one,
        u => pick(ok,t,y,w,b,ys,others,u))

# The source gives the whole family and just ONE bound on the sum.
def Family(ok: S.States,t: Nat,y: Nat,w: Nat,b: Nat) -> Type:
  &xs:Choices -> (All(ok,t,y,xs) & Mean(xs,w,b))

def choose(-ok: S.States,+t: Nat,+y: Nat,+w: Nat,+b: Nat,input: Family(ok,t,y,w,b)) ->
  Next(ok,t,y,w,b):
  (+xs,h) = input
  (a,mean) = h
  pick(ok,t,y,w,b,xs,a,hit(xs,w,b,mean))

def Source(ok: S.States,w: Nat,v: Nat,+c: Nat) -> Type:
  @+t:Nat -> @+x:Nat -> M.Le(1n+c,x) -> ok(t,Nat.add(c,x)) ->
    Family(ok,t,Nat.add(c,x),w,Nat.mul(v,x))

def Supply(n: Nat,ok: S.States,+w: Nat,+v: Nat,+c: Nat) -> Type:
  match n:
    case 0n: {0n == 0n : Nat}
    case 1n+j: (Source(ok,w,v,c) & Supply(j,ok,w,v,c))

def convert(+n: Nat,-ok: S.States,+w: Nat,+v: Nat,+c: Nat,steps: Supply(n,ok,w,v,c)) ->
  S.Supply(n,ok,w,v,c):
  match n:
    case 0n: {==}
    case 1n+j:
      (source,more) = steps
      (t => x => live => state =>
         choose(ok,t,Nat.add(c,x),w,Nat.mul(v,x),source(t,x,live,state)),
       convert(j,ok,w,v,c,more))

def few(-ok: S.States,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,
        pos: M.Le(1n,d),cols: M.Le(1n,v),seed: ok(0n,Nat.mul(d,B.value(p))),
        steps: Supply(U.count(d,v,p,e),ok,C.width(d),v,C.edge(d,e))) ->
  S.Covered(ok,d,v,p,e):
  S.few(ok,d,v,p,e,pos,cols,seed,convert(U.count(d,v,p,e),ok,C.width(d),v,C.edge(d,e),steps))

def tight(-ok: S.States,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,
          pos: M.Le(1n,d),cols: M.Le(1n,v),seed: ok(0n,Nat.mul(d,B.value(p))),
          steps: Supply(U.count(d,v,p,e),ok,C.width(d),v,C.edge(d,e))) ->
  S.Tight(ok,d,v,p,e):
  S.tight(ok,d,v,p,e,pos,cols,seed,convert(U.count(d,v,p,e),ok,C.width(d),v,C.edge(d,e),steps))
