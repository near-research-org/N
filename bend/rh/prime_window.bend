import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/isqrt.bend as I
import ../volume/gains.bend as G

# 3bf9ddd:nc/nt/grh/star.n, window_residual at any nonnegative remainder cap.
# R, error and shift each use two natural readings. They need not
# be reduced, and no subtraction can saturate on a negative term.
def PrimeWindow(+cap: Nat,+rp: Nat,+rm: Nat,+w: Nat,+ep: Nat,+em: Nat,
           +sp: Nat,+sm: Nat,+win: Nat,+target: Nat) -> Type:
  (M.Le(1n,w) &
    ({Nat.add(Nat.add(rm,Nat.mul(sm,w)),Nat.mul(ep,w)) ==
      Nat.add(Nat.add(rp,Nat.mul(sp,w)),Nat.mul(em,w)) : Nat} &
     (M.Le(sp,Nat.add(sm,win)) &
      M.Le(Nat.add(cap,Nat.mul(win,w)),Nat.mul(target,w)))))

# R + w shift <= w target, with the common negative part retained.
def combine(+rp: Nat,+rm: Nat,+a: Nat,+b: Nat,+u: Nat,+v: Nat,+t: Nat,
            r: M.Le(rp,Nat.add(rm,u)),s: M.Le(a,Nat.add(b,v)),
            budget: M.Le(Nat.add(u,v),t)) ->
  M.Le(Nat.add(rp,a),Nat.add(Nat.add(rm,b),t)):
  +x = Nat.add(rm,u)
  +y = Nat.add(b,v)
  +z = Nat.add(rm,b)
  M.trans(Nat.add(rp,a),Nat.add(x,y),Nat.add(z,t),M.sum(rp,x,a,y,r,s),
    %P.interchange(rm,b,u,v) : M.Le(_,Nat.add(z,t))
    M.sum(z,z,Nat.add(u,v),t,M.same(z),budget))

def restore(+m: Nat,+p: Nat,+x: Nat,+y: Nat,+t: Nat,
            eq: {Nat.add(m,x) == Nat.add(p,y) : Nat},
            paid: M.Le(p,Nat.add(m,t))) -> M.Le(x,Nat.add(y,t)):
  I.cancel(m,x,Nat.add(y,t),
    %Equal.sym(Nat,Nat.add(m,x),Nat.add(p,y),eq) : M.Le(_,Nat.add(m,Nat.add(y,t)))
    %P.comm(t,y) : M.Le(Nat.add(p,y),Nat.add(m,_))
    %P.assoc(m,t,y) : M.Le(Nat.add(p,y),_)
    M.sum(p,Nat.add(m,t),y,y,paid,M.same(y)))

def bound(+cap: Nat,+rp: Nat,+rm: Nat,+w: Nat,+ep: Nat,+em: Nat,
          +sp: Nat,+sm: Nat,+win: Nat,+target: Nat,
          r: M.Le(rp,Nat.add(rm,cap)),
          h: PrimeWindow(cap,rp,rm,w,ep,em,sp,sm,win,target)) ->
  M.Le(ep,Nat.add(em,target)):
  (pos,data) = h
  (eq,pair) = data
  (shift,budget) = pair
  +a = Nat.mul(sp,w)
  +b = Nat.mul(sm,w)
  +x = Nat.mul(ep,w)
  +y = Nat.mul(em,w)
  +v = Nat.mul(win,w)
  +t = Nat.mul(target,w)
  G.factor(ep,Nat.add(em,target),w,pos,
    %Equal.sym(Nat,Nat.mul(Nat.add(em,target),w),Nat.add(y,t),M.distribute(em,target,w)) : M.Le(x,_)
    restore(Nat.add(rm,b),Nat.add(rp,a),x,y,t,eq,
      combine(rp,rm,a,b,cap,v,t,r,
        %M.distribute(sm,win,w) : M.Le(a,_)
        M.product(sp,Nat.add(sm,win),w,w,shift,M.same(w)),budget)))

# R=35, shift=-2, error=3 and w=7. The scale and remainder caps are tight.
def negative_shift() -> M.Le(4n,Nat.add(1n,5n)):
  bound(35n,38n,3n,7n,4n,1n,2n,4n,0n,5n,{==},({==},({==},({==},{==}))))

# R=-6, shift=-1, error=-3 and w=3. The subtraction of an oversized
# negative rail must not be truncated.
def negative_error() -> M.Le(2n,Nat.add(5n,0n)):
  bound(0n,1n,7n,3n,2n,5n,1n,2n,0n,0n,{==},({==},({==},({==},{==}))))

# All three caps are attained. Lowering the target would fail the budget.
def tight() -> M.Le(9n,Nat.add(1n,8n)):
  bound(35n,35n,0n,7n,9n,1n,3n,0n,3n,8n,{==},({==},({==},({==},{==}))))
