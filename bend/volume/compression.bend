import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./average.bend as A
import ./square.bend as S
import ./gains.bend as G
import ./nullity.bend as N
import ./offers.bend as F

# u is the scaled inverse-image sum, a is the cost of the live excess.
# The mass of the projector plus that cost is independent of its rank.
def compare(+r: A.Rows,+u: Nat,+a: Nat,+cap: Nat,+t: Nat,+loss: Nat,+budget: Nat,
            pos: M.Le(1n,t),
            compression: M.Le(Nat.mul(u,t),Nat.add(S.overlap(r),loss)),
            frame: M.Le(Nat.add(S.energy(r),loss),budget),
            split: M.Le(Nat.add(budget,Nat.add(S.mass(r),Nat.mul(a,t))),Nat.mul(cap,t))) ->
  M.Le(Nat.add(u,a),cap):
  +x = S.energy(r)
  +y = S.mass(r)
  +z = S.overlap(r)
  +ut = Nat.mul(u,t)
  +at = Nat.mul(a,t)
  +ct = Nat.mul(cap,t)
  +b = Nat.add(x,loss)
  +c = Nat.add(y,at)
  +h = Nat.add(Nat.add(x,y),loss)
  G.factor(Nat.add(u,a),cap,t,pos,
    %Equal.sym(Nat,Nat.mul(Nat.add(u,a),t),Nat.add(ut,at),M.distribute(u,a,t)) :
      M.Le(_,ct)
    M.trans(Nat.add(ut,at),Nat.add(h,at),ct,
      M.sum(ut,h,at,at,
        M.trans(ut,Nat.add(z,loss),h,compression,
          M.sum(z,Nat.add(x,y),loss,loss,S.bound(r),M.same(loss))),M.same(at)),
      %Equal.sym(Nat,Nat.add(h,at),Nat.add(Nat.add(x,y),Nat.add(loss,at)),
        P.assoc(Nat.add(x,y),loss,at)) : M.Le(_,ct)
      %P.interchange(x,loss,y,at) : M.Le(_,ct)
      M.trans(Nat.add(b,c),Nat.add(budget,c),ct,
        M.sum(b,budget,c,c,frame,M.same(c)),split)))

def need(xs: F.Choices,v: Nat,x: Nat) -> Nat: Nat.mul(F.count(xs),Nat.mul(v,x))
def cap(xs: F.Choices,v: Nat,p: Nat,w: Nat) -> Nat: Nat.mul(w,need(xs,v,p))
def raw(ks: List<&2,Nat>,p: Nat,w: Nat) -> Nat: Nat.mul(w,N.scaled(ks,p))

def mean(+xs: F.Choices,+ks: List<&2,Nat>,+p: Nat,+v: Nat,+w: Nat,+x: Nat,
         +r: A.Rows,+t: Nat,+loss: Nat,+budget: Nat,
         rows: N.Fits(xs,ks,p,v),pos: M.Le(1n,t),
         compression: M.Le(Nat.mul(raw(ks,p,w),t),Nat.add(S.overlap(r),loss)),
         frame: M.Le(Nat.add(S.energy(r),loss),budget),
         split: M.Le(Nat.add(budget,Nat.add(S.mass(r),Nat.mul(need(xs,v,x),t))),
                     Nat.mul(cap(xs,v,p,w),t))) ->
  F.Mean(xs,w,Nat.mul(v,x)):
  N.mean(xs,ks,p,v,w,x,rows,
    compare(r,raw(ks,p,w),need(xs,v,x),cap(xs,v,p,w),t,loss,budget,
      pos,compression,frame,split))
