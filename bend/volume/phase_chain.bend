import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/positive.bend as N
import ../math/weyl_word.bend as Y
import ./branch_sum.bend as S
import ./inverses.bend as U
import ./jet_chain.bend as J
import ./lattice.bend as L
import ./phase_budget.bend as H
import ./phase_layout.bend as K
import ./weyl_energy.bend as A
import ./weyl_field.bend as G
import ./weyl_matrix.bend as F

# Charge a checked chain once, using only the input coefficients.
def size(+p: B.Bits,d: Nat) -> Nat: Nat.mul(N.repeat(N.value(p),d),B.value(p))
def cost(+p: B.Bits,+d: Nat,+v: S.Vector) -> Nat:
  H.price(N.value(p),J.energy(v),H.savings(p,d,G.Plain{v}))
def valid(+p: B.Bits,+d: Nat,+ws: A.Words,+v: S.Vector) -> Bool:
  Nat.is_eq(J.width(v),size(p,d)) && A.accepts(p,d,ws,v)

def shaped(+p: B.Bits,+op: Y.Product,+v: S.Vector,+w: S.Vector,
           h: {A.valid(p,op,v,w) == True{} : Bool}) ->
  {Nat.is_eq(J.width(w),size(p,F.rank(op))) == True{} : Bool}:
  +d = size(p,F.rank(op))
  +b = Nat.is_eq(J.width(w),d)
  U.both(A.shape(p,op,v,w),A.check(p,op,v,w),h,{b == True{} : Bool},ok => checked =>
    U.both(Nat.is_eq(J.width(v),d),b,ok,{b == True{} : Bool},first => last => last))

def stays(+p: B.Bits,+d: Nat,+ws: A.Words,+v: S.Vector,
          init: {Nat.is_eq(J.width(v),size(p,d)) == True{} : Bool},h: {A.accepts(p,d,ws,v) == True{} : Bool}) ->
  {J.width(A.run(p,ws,v)) == size(p,d) : Nat}:
  match ws:
    case Nil{}: L.equal(J.width(v),size(p,d),init)
    case +ms <> +rest:
      +op = Y.collect(ms)
      +w = A.apply(p,ms,v)
      +n = J.width(A.run(p,rest,w))
      U.both(Nat.is_eq(F.rank(op),d),A.valid(p,op,v,w) && A.accepts(p,d,rest,w),h,
        {n == size(p,d) : Nat},eq => both =>
          U.both(A.valid(p,op,v,w),A.accepts(p,d,rest,w),both,{n == size(p,d) : Nat},one => more =>
            stays(p,d,rest,w,
              %L.equal(F.rank(op),d,eq) : {Nat.is_eq(J.width(w),size(p,_)) == True{} : Bool}
              shaped(p,op,v,w,one),more)))

def agree(+p: B.Bits,+d: Nat,+v: S.Vector,h: {J.width(v) == size(p,d) : Nat}) ->
  {H.norm(p,d,G.Plain{v}) == J.energy(v) : Nat}:
  %Equal.sym(Nat,J.width(v),size(p,d),h) : {H.norm(p,d,G.Plain{v}) == S.norm(_,v) : Nat}
  K.flat(p,v,d)

def checked(+p: B.Bits,+d: Nat,+ws: A.Words,+v: S.Vector,
            +init: {Nat.is_eq(J.width(v),size(p,d)) == True{} : Bool},+h: {A.accepts(p,d,ws,v) == True{} : Bool}) ->
  M.Le(J.energy(A.run(p,ws,v)),cost(p,d,v)):
  +w = A.run(p,ws,v)
  +s = H.savings(p,d,G.Plain{v})
  %agree(p,d,w,stays(p,d,ws,v,init,h)) : M.Le(_,cost(p,d,v))
  %agree(p,d,v,L.equal(J.width(v),size(p,d),init)) :
    M.Le(H.norm(p,d,G.Plain{w}),H.price(N.value(p),_,s))
  H.transfer(p,d,G.Plain{v},G.Plain{w},A.chain(p,d,ws,v,h))

def bound(+p: B.Bits,+d: Nat,+ws: A.Words,+v: S.Vector,h: {valid(p,d,ws,v) == True{} : Bool}) ->
  M.Le(J.energy(A.run(p,ws,v)),cost(p,d,v)):
  U.both(Nat.is_eq(J.width(v),size(p,d)),A.accepts(p,d,ws,v),h,M.Le(J.energy(A.run(p,ws,v)),cost(p,d,v)),
    init => ok => checked(p,d,ws,v,init,ok))
def uniform(+p: B.Bits,+d: Nat,+ws: A.Words,+v: S.Vector,h: {valid(p,d,ws,v) == True{} : Bool}) ->
  M.Le(J.energy(A.run(p,ws,v)),Nat.mul(N.value(p),J.energy(v))):
  +x = Nat.mul(N.value(p),J.energy(v))
  M.trans(J.energy(A.run(p,ws,v)),cost(p,d,v),x,bound(p,d,ws,v,h),M.trim(x,H.savings(p,d,G.Plain{v})))
