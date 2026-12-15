import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./product_log.bend as L
import ./profile.bend as F
import ./tails.bend as T
import ./range.bend as R

# Feed the product theorem with the observed orders. Keep the actual
# nonzero integer in the numerator of its direct log sample.
def profile(+xs: F.Sites,+x: B.Bits,+ns: F.Powers,h: F.Complete(xs,x,ns)) ->
  (M.Le(1n,B.value(x)) & {F.value(xs,F.read(xs,x)) == B.value(x) : Nat}):
  (pos,rest) = h
  (eq,units) = rest
  +v = B.value(x)
  +y = F.value(xs,ns)
  M.twice(Nat.is_le(1n,v),pos,(M.Le(1n,v) & {F.value(xs,F.read(xs,x)) == v : Nat}),a => b =>
    (a,P.duplicate(v,y,eq,{F.value(xs,F.read(xs,x)) == v : Nat},c => d =>
      %Equal.sym(F.Powers,F.read(xs,x),ns,F.exact(xs,x,ns,(b,(c,units)))) : {F.value(xs,_) == v : Nat}
      Equal.sym(Nat,v,y,d))))

def direct(i: Nat,x: B.Bits) -> Nat: L.reading(i,B.value(x))
def local(i: Nat,+xs: F.Sites,x: B.Bits) -> Nat: L.total(i,xs,F.read(xs,x))
def error(i: Nat,xs: F.Sites,x: B.Bits) -> Nat: L.width(i,F.read(xs,x))

def from_product(+i: Nat,+xs: F.Sites,+x: B.Bits,+ns: F.Powers,pos: M.Le(1n,B.value(x)),
                 eq: {F.value(xs,ns) == B.value(x) : Nat}) ->
  L.Gap(L.total(i,xs,ns),direct(i,x),L.width(i,ns)):
  P.duplicate(F.value(xs,ns),B.value(x),eq,L.Gap(L.total(i,xs,ns),direct(i,x),L.width(i,ns)),
    a => b =>
    %a : L.Gap(L.total(i,xs,ns),L.reading(i,_),L.width(i,ns))
    L.measured(i,1n+i,xs,ns,
      %Equal.sym(Nat,F.value(xs,ns),B.value(x),b) : M.Le(1n,_) pos))

def observe(+i: Nat,+xs: F.Sites,+x: B.Bits,
            h: (M.Le(1n,B.value(x)) & {F.value(xs,F.read(xs,x)) == B.value(x) : Nat})) ->
  L.Gap(local(i,xs,x),direct(i,x),error(i,xs,x)):
  (pos,eq) = h
  from_product(i,xs,x,F.read(xs,x),pos,eq)

def bound(+i: Nat,+xs: F.Sites,+x: B.Bits,+ns: F.Powers,h: F.Complete(xs,x,ns)) ->
  L.Gap(local(i,xs,x),direct(i,x),error(i,xs,x)):
  observe(i,xs,x,profile(xs,x,ns,h))

# Move the negative side of each fraction across before comparing.
# For each direction only the positive direct reading spends an error.
def side(+x: Nat,+y: Nat,+a: Nat,+b: Nat,+c: Nat,
         high: M.Le(x,Nat.add(a,c)),low: M.Le(b,y)) ->
  M.Le(Nat.add(x,b),Nat.add(Nat.add(y,a),c)):
  %P.comm(b,x) : M.Le(_,Nat.add(Nat.add(y,a),c))
  %Equal.sym(Nat,Nat.add(Nat.add(y,a),c),Nat.add(y,Nat.add(a,c)),P.assoc(y,a,c)) :
    M.Le(Nat.add(b,x),_)
  M.sum(b,y,x,Nat.add(a,c),low,high)

def combined(+i: Nat,xs: F.Sites,x: B.Bits,y: B.Bits) -> Nat:
  Nat.add(direct(i,x),local(i,xs,y))

def sides(+k: Nat,+i: Nat,+xs: F.Sites,+x: B.Bits,+y: B.Bits,
          a: L.Gap(local(i,xs,x),direct(i,x),error(i,xs,x)),
          b: L.Gap(local(i,xs,y),direct(i,y),error(i,xs,y)),
          c: M.Le(Nat.mul(1n+k,L.count(F.read(xs,x))),1n+i),
          d: M.Le(Nat.mul(1n+k,L.count(F.read(xs,y))),1n+i)) ->
  L.Near(k,L.denominator(i),combined(i,xs,x,y),combined(i,xs,y,x)):
  (xl,xu) = a
  (yl,yu) = b
  +p = direct(i,x)
  +q = direct(i,y)
  +s = local(i,xs,x)
  +t = local(i,xs,y)
  +u = error(i,xs,x)
  +v = error(i,xs,y)
  (L.spend(k,L.denominator(i),Nat.add(p,t),Nat.add(q,s),u,side(p,q,s,t,u,xu,yl),
     L.pay(k,R.pow(i),L.count(F.read(xs,x)),1n+i,c)),
   L.spend(k,L.denominator(i),Nat.add(q,s),Nat.add(p,t),v,side(q,p,t,s,v,yu,xl),
     L.pay(k,R.pow(i),L.count(F.read(xs,y)),1n+i,d)))

def start(+k: Nat,+xs: F.Sites,x: B.Bits,y: B.Bits) -> Nat:
  Nat.add(Nat.mul(1n+k,L.count(F.read(xs,x))),Nat.mul(1n+k,L.count(F.read(xs,y))))

def test(k: Nat,+i: Nat,+xs: F.Sites,+x: B.Bits,+y: B.Bits) -> Type:
  L.Near(k,L.denominator(i),combined(i,xs,x,y),combined(i,xs,y,x))

def later(+k: Nat,+j: Nat,+xs: F.Sites,+x: B.Bits,+y: B.Bits,+ns: F.Powers,+ds: F.Powers,
          num: F.Complete(xs,x,ns),den: F.Complete(xs,y,ds)) ->
  test(k,Nat.add(start(k,xs,x,y),j),xs,x,y):
  +a = Nat.mul(1n+k,L.count(F.read(xs,x)))
  +b = Nat.mul(1n+k,L.count(F.read(xs,y)))
  +s = Nat.add(a,b)
  +i = Nat.add(s,j)
  sides(k,i,xs,x,y,bound(i,xs,x,ns,num),bound(i,xs,y,ds,den),
    M.more(a,i,M.trans(a,s,i,M.append(a,b),M.append(s,j))),
    M.more(b,i,M.trans(b,s,i,M.widen(b,b,a,M.same(b)),M.append(s,j))))

def Formula(xs: F.Sites,x: B.Bits,y: B.Bits,k: Nat) -> Type:
  T.Tail(i => test(k,i,xs,x,y))

def formula(+xs: F.Sites,+x: B.Bits,+y: B.Bits,+ns: F.Powers,+ds: F.Powers,+k: Nat,
            num: F.Complete(xs,x,ns),den: F.Complete(xs,y,ds)) -> Formula(xs,x,y,k):
  (start(k,xs,x,y),j => later(k,j,xs,x,y,ns,ds,num,den))
