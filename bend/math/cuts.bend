import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ./rational.bend as Q
import ./comparison.bend as C
import ./positive.bend as D

def Below(x: Q.Q,q: Q.Q) -> Type: {Q.le(x,q) == True{} : Bool}
def Above(x: Q.Q,q: Q.Q) -> Type: {Q.le(x,q) == False{} : Bool}

# Test a rational cut without normalizing either fraction.
def read(+x: Q.Q,+q: Q.Q,h: Below(x,q)) -> {C.le(x,q) == True{} : Bool}:
  %C.le_ok(x,q) : {_ == True{} : Bool}
  h

def write(+x: Q.Q,+q: Q.Q,h: {C.le(x,q) == True{} : Bool}) -> Below(x,q):
  %Equal.sym(Bool,Q.le(x,q),C.le(x,q),C.le_ok(x,q)) : {_ == True{} : Bool}
  h

# Shrink the positive rail and increase the negative rail, holding the
# denominator fixed. Every upper bound on the old reading still applies.
def shrink(+p: B.Bits,+n: B.Bits,+a: B.Bits,+b: B.Bits,+d: B.Bits,+q: Q.Q,
           small: M.Below(a,p),large: M.Below(n,b),h: Below(Q.Ratio{p,n,d},q)) ->
  Below(Q.Ratio{a,b,d},q):
  match q:
    case Q.Ratio{+u,+v,+e}:
      +l = C.cross(v,d,a,e)
      +r = C.cross(u,d,b,e)
      +x = C.cross(v,d,p,e)
      +y = C.cross(u,d,n,e)
      +t = D.value(e)
      write(Q.Ratio{a,b,d},Q.Ratio{u,v,e},
        M.trans(l,x,r,
          M.sum(C.scale(v,d),C.scale(v,d),C.scale(a,e),C.scale(p,e),
            M.same(C.scale(v,d)),M.product(B.value(a),B.value(p),t,t,small,M.same(t))),
          M.trans(x,y,r,read(Q.Ratio{p,n,d},Q.Ratio{u,v,e},h),
            M.sum(C.scale(u,d),C.scale(u,d),C.scale(n,e),C.scale(b,e),
              M.same(C.scale(u,d)),M.product(B.value(n),B.value(b),t,t,large,M.same(t))))))

def disjoint(+x: Q.Q,+q: Q.Q,lo: Below(x,q),hi: Above(x,q)) -> {False{} == True{} : Bool}:
  %hi : {_ == True{} : Bool}
  lo

# Compare the rails before cancellation. This stronger order lets each
# addition preserve the paired denominators of two independent runs.
def Rails(x: Q.Q,y: Q.Q) -> Type:
  match x y:
    case Q.Ratio{a,b,d} Q.Ratio{p,n,e}:
      {d == e : B.Bits} & (M.Below(a,p) & M.Below(n,b))

def transfer(+x: Q.Q,+y: Q.Q,+q: Q.Q,r: Rails(x,y),h: Below(y,q)) -> Below(x,q):
  match x y:
    case Q.Ratio{+a,+b,+d} Q.Ratio{+p,+n,+e}:
      (same,ineq) = r
      (small,large) = ineq
      %Equal.sym(B.Bits,d,e,same) : Below(Q.Ratio{a,b,_},q)
      shrink(p,n,a,b,e,q,small,large,h)

def rail(+a: B.Bits,+b: B.Bits,+p: B.Bits,+q: B.Bits,+d: B.Bits,+e: B.Bits,
         h: M.Below(a,p),j: M.Below(b,q)) -> M.Below(C.rail(a,e,b,d),C.rail(p,e,q,d)):
  %Equal.sym(Nat,B.value(C.rail(a,e,b,d)),C.cross(a,e,b,d),C.rail_ok(a,e,b,d)) :
    M.Le(_,B.value(C.rail(p,e,q,d)))
  %Equal.sym(Nat,B.value(C.rail(p,e,q,d)),C.cross(p,e,q,d),C.rail_ok(p,e,q,d)) :
    M.Le(C.cross(a,e,b,d),_)
  M.sum(C.scale(a,e),C.scale(p,e),C.scale(b,d),C.scale(q,d),
    M.product(B.value(a),B.value(p),D.value(e),D.value(e),h,M.same(D.value(e))),
    M.product(B.value(b),B.value(q),D.value(d),D.value(d),j,M.same(D.value(d))))

def add(+x: Q.Q,+y: Q.Q,+u: Q.Q,+v: Q.Q,h: Rails(x,y),j: Rails(u,v)) ->
  Rails(Q.add(x,u),Q.add(y,v)):
  match x y u v:
    case Q.Ratio{+a,+b,+d} Q.Ratio{+p,+n,+f} Q.Ratio{+i,+k,+e} Q.Ratio{+q,+m,+g}:
      (first,h1) = h
      (ap,nb) = h1
      (second,h2) = j
      (iq,mk) = h2
      %first : Rails(Q.add(Q.Ratio{a,b,d},Q.Ratio{i,k,e}),Q.add(Q.Ratio{p,n,_},Q.Ratio{q,m,g}))
      %second : Rails(Q.add(Q.Ratio{a,b,d},Q.Ratio{i,k,e}),Q.add(Q.Ratio{p,n,d},Q.Ratio{q,m,_}))
      ({==},(rail(a,i,p,q,d,e,ap,iq),rail(n,m,b,k,d,e,nb,mk)))

def divide(+x: Q.Q,+y: Q.Q,+pred: B.Bits,h: Rails(x,y)) ->
  Rails(Q.divide(x,pred),Q.divide(y,pred)):
  match x y:
    case Q.Ratio{+a,+b,+d} Q.Ratio{+p,+n,+e}:
      (same,ineq) = h
      (l,r) = ineq
      (Equal.cong(B.Bits,B.Bits,k => Q.both(k,pred),d,e,same),(l,r))
