import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../adder/proof.bend as P
import ../adder/monotone.bend as M
import ../math/isqrt.bend as I
import ./division.bend as D

# Leading zero removal is invisible to the measured arithmetic.
def head(+b: Bool,+x: B.Bits) ->
  {B.value(D.trim_head(b,x)) == B.put(b,Nat.double(B.value(x))) : Nat}:
  match b x:
    case False{} B.End{}: {==}
    case False{} B.Digit{_,_}: {==}
    case True{} _: {==}

def trim(+x: B.Bits) -> {B.value(D.trim(x)) == B.value(x) : Nat}:
  match x:
    case B.End{}: {==}
    case B.Digit{b,y}:
      %trim(y) : {B.value(D.trim(B.Digit{b,y})) == B.put(b,Nat.double(_)) : Nat}
      head(b,D.trim(y))

def total(+s: D.QR,k: Nat) -> Nat:
  Nat.add(B.value(D.remainder(s)),Nat.mul(B.value(D.quotient(s)),1n+k))

def test(+w: B.Bits,+p: B.Bits) ->
  {O.code(O.diff(w,B.bump(p,True{}),False{})) == Nat.sub(B.value(w),B.value(p)) : Nat}:
  %P.bump(p,True{}) :
    {O.code(O.diff(w,B.bump(p,True{}),False{})) == Nat.sub(1n+B.value(w),_) : Nat}
  O.diff_ok(w,B.bump(p,True{}),False{})

# A successful subtraction transfers exactly one divisor from the
# remainder to the next quotient digit.
def paid(+x: Nat,+k: Nat,+v: Nat) ->
  {Nat.add(x,Nat.add(1n+k,v)) == Nat.add(Nat.add(1n+k,x),v) : Nat}:
  %P.comm(x,1n+k) :
        {Nat.add(x,Nat.add(1n+k,v)) == Nat.add(_,v) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(x,1n+k),v),Nat.add(x,Nat.add(1n+k,v)),P.assoc(x,1n+k,v))

def transfer(+q: B.Bits,+w: B.Bits,+k: Nat,+d: O.Difference,
           h: {O.code(d) == Nat.sub(B.value(w),k) : Nat}) ->
  {total(D.choose(q,w,d),k) == Nat.add(B.value(w),Nat.mul(Nat.double(B.value(q)),1n+k)) : Nat}:
  match d:
    case O.Short{}:
      +v = Nat.mul(Nat.double(B.value(q)),1n+k)
      %Equal.sym(Nat,B.value(D.trim_head(False{},q)),Nat.double(B.value(q)),head(False{},q)) :
        {Nat.add(B.value(w),Nat.mul(_,1n+k)) == Nat.add(B.value(w),v) : Nat}
      {==}
    case O.Paid{u}:
      +v = Nat.mul(Nat.double(B.value(q)),1n+k)
      %I.restore(B.value(w),k,B.value(u),h) :
        {total(D.choose(q,w,O.Paid{u}),k) == Nat.add(_,v) : Nat}
      %Equal.sym(Nat,B.value(D.trim(u)),B.value(u),trim(u)) :
        {Nat.add(_,Nat.add(1n+k,v)) == Nat.add(Nat.add(1n+k,B.value(u)),v) : Nat}
      paid(B.value(u),k,v)

def choose(+q: B.Bits,+w: B.Bits,+k: Nat,+d: O.Difference,
           h: {O.code(d) == Nat.sub(B.value(w),k) : Nat}) ->
  {total(D.choose(q,w,d),k) == Nat.add(B.value(w),Nat.double(Nat.mul(B.value(q),1n+k))) : Nat}:
  +v = Nat.mul(Nat.double(B.value(q)),1n+k)
  %Equal.sym(Nat,Nat.double(Nat.mul(B.value(q),1n+k)),v,P.shift(B.value(q),1n+k)) :
    {total(D.choose(q,w,d),k) == Nat.add(B.value(w),_) : Nat}
  transfer(q,w,k,d,h)

def step(+b: Bool,+s: D.QR,+p: B.Bits,+x: B.Bits,
         h: {total(s,B.value(p)) == B.value(x) : Nat}) ->
  {total(D.bring_down(s,b,B.bump(p,True{})),B.value(p)) == B.value(B.Digit{b,x}) : Nat}:
  match s:
    case D.Divided{+q,+r}:
      +y = total(D.bring_down(D.Divided{q,r},b,B.bump(p,True{})),B.value(p))
      +w = D.trim_head(b,r)
      +v = Nat.mul(B.value(q),1n+B.value(p))
      %h : {y == B.put(b,Nat.double(_)) : Nat}
      %I.put_add(b,B.value(r),v) : {y == _ : Nat}
      %head(b,r) : {y == Nat.add(_,Nat.double(v)) : Nat}
      choose(q,w,B.value(p),O.diff(w,B.bump(p,True{}),False{}),test(w,p))

def exact(+x: B.Bits,+p: B.Bits) ->
  {total(D.divide(x,p),B.value(p)) == B.value(x) : Nat}:
  match x:
    case B.End{}: {==}
    case B.Digit{b,y}: step(b,D.divide(y,p),p,y,exact(y,p))

# If r <= k then 2r+b <= 2k+1. After a payment of k+1
# the remainder therefore fits again.
def fit(s: D.QR,k: Nat) -> Type: M.Le(B.value(D.remainder(s)),k)

def choose_fit(+q: B.Bits,+w: B.Bits,+k: Nat,+d: O.Difference,
    h: {O.code(d) == Nat.sub(B.value(w),k) : Nat},
    j: M.Le(B.value(w),1n+Nat.double(k))) -> fit(D.choose(q,w,d),k):
  match d:
    case O.Short{}: I.short(B.value(w),k,h)
    case O.Paid{u}:
      %Equal.sym(Nat,B.value(D.trim(u)),B.value(u),trim(u)) : M.Le(_,k)
      I.cancel(1n+k,B.value(u),k,
        %Equal.sym(Nat,Nat.add(1n+k,B.value(u)),B.value(w),I.restore(B.value(w),k,B.value(u),h)) :
          M.Le(_,Nat.add(1n+k,k))
        %Equal.sym(Nat,Nat.add(k,k),Nat.double(k),P.twice(k)) : M.Le(B.value(w),1n+_)
        j)

def step_fit(+b: Bool,+s: D.QR,+p: B.Bits,h: fit(s,B.value(p))) ->
  fit(D.bring_down(s,b,B.bump(p,True{})),B.value(p)):
  match s:
    case D.Divided{q,+r}:
      +w = D.trim_head(b,r)
      choose_fit(q,w,B.value(p),O.diff(w,B.bump(p,True{}),False{}),test(w,p),
        %Equal.sym(Nat,B.value(w),B.put(b,Nat.double(B.value(r))),head(b,r)) : M.Le(_,1n+Nat.double(B.value(p)))
        I.digit_bound(b,B.value(r),B.value(p),h))

def remainder_bound(+x: B.Bits,+p: B.Bits) -> M.Below(D.residue(x,p),p):
  match x:
    case B.End{}: M.zero(B.value(p))
    case B.Digit{b,y}: step_fit(b,D.divide(y,p),p,remainder_bound(y,p))

# Public form, with divisor 1 + value(p).
def reconstruction(+x: B.Bits,+p: B.Bits) ->
  {B.value(x) == Nat.add(Nat.mul(B.value(D.quotient(D.divide(x,p))),1n+B.value(p)),B.value(D.residue(x,p))) : Nat}:
  %P.comm(B.value(D.residue(x,p)),Nat.mul(B.value(D.quotient(D.divide(x,p))),1n+B.value(p))) :
    {B.value(x) == _ : Nat}
  Equal.sym(Nat,total(D.divide(x,p),B.value(p)),B.value(x),exact(x,p))

# The public interface either recognizes a zero divisor or gives the
# Euclidean decomposition and a strict remainder bound.
def Spec(x: Nat,+y: Nat,s: Maybe<D.QR>) -> Type:
  match s:
    case None{}: {y == 0n : Nat}
    case Some{+pair}:
      ({x == Nat.add(Nat.mul(B.value(D.quotient(pair)),y),B.value(D.remainder(pair))) : Nat}
       & M.Le(1n+B.value(D.remainder(pair)),y))

def checked(+x: B.Bits,+y: Nat,+d: O.Difference,h: {O.code(d) == y : Nat}) ->
  Spec(B.value(x),y,D.checked(x,d)):
  match d:
    case O.Short{}: Equal.sym(Nat,0n,y,h)
    case O.Paid{p}:
      %h : Spec(B.value(x),_,D.checked(x,O.Paid{p}))
      (reconstruction(x,p),remainder_bound(x,p))

def sub_zero(+x: Nat) -> {Nat.sub(x,0n) == x : Nat}:
  match x:
    case 0n: {==}
    case 1n+k: {==}

def divmod(+x: B.Bits,+y: B.Bits) -> Spec(B.value(x),B.value(y),D.divmod(x,y)):
  +one: B.Bits = B.Digit{True{},B.End{}}
  checked(x,B.value(y),O.diff(y,one,False{}),
    %sub_zero(B.value(y)) : {O.code(O.diff(y,one,False{})) == _ : Nat}
    O.diff_ok(y,one,False{}))
