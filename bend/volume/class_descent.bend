import Base
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./class_mean.bend as H
import ./class_slice.bend as G
import ./jet_chain.bend as J
import ./matrix_linear.bend as L
import ./rail_balance.bend as D
import ./sign_orbit.bend as C
import ./signed_sum.bend as Z

# Fix all levels except the one being integrated. The contribution
# of each point contains the entire weighted sum over translations.
type Focus is Data:
  At{out: T.Levels,pre: T.Levels,ws: T.Support,h: Nat,i: Nat}

def point(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,+v: Focus,+b: Bool,+g: Nat) -> Nat:
  match v:
    case At{out,pre,ws,h,i}: T.value(b,i,[],G.fixed(~seed,~kernel,out,g,pre,ws,0n,h))

def partial(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,v: Focus,n: Nat,b: Bool) -> Nat:
  match v:
    case At{out,pre,ws,h,i}: T.value(b,i,[],T.build(~seed,~kernel,G.levels(out,n,pre),ws,0n,h))

def total(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,+v: Focus,n: Nat,+b: Bool) -> Nat:
  H.sum(~Focus,~(point(~seed,~kernel)),v,n,b)

def split(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
          +b: Bool,+n: Nat,+out: T.Levels,+pre: T.Levels,+ws: T.Support,+h: Nat,+i: Nat) ->
  {partial(~seed,~kernel,At{out,pre,ws,h,i},n,b) == total(~seed,~kernel,At{out,pre,ws,h,i},n,b) : Nat}:
  match n:
    case 0n: G.zero(~seed,~kernel,b,i,out,pre,ws,0n,h)
    case 1n++g:
      +v: Focus = At{out,pre,ws,h,i}
      %split(~seed,~kernel,b,g,out,pre,ws,h,i) :
        {partial(~seed,~kernel,v,1n+g,b) == Nat.add(point(~seed,~kernel,v,b,g),_) : Nat}
      G.peel(~seed,~kernel,b,i,out,g,pre,ws,0n,h)

def stable(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
           ~a: @+k:Nat -> @+g:Nat -> Nat,v: Focus,q: Nat,r: Nat) -> Bool:
  H.joint(~Focus,~(point(~seed,~kernel)),~a,v,q,r)

def descend(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
            ~a: @+k:Nat -> @+g:Nat -> Nat,+v: Focus,+q: Nat,+r: Nat,+n: Nat,
            free: {H.covers(~a,q,r,n) == True{} : Bool},
            joint: {stable(~seed,~kernel,~a,v,q,r) == True{} : Bool}) ->
  D.Same(partial(~seed,~kernel,v,n,False{}),partial(~seed,~kernel,v,n,True{}),
    Nat.mul(q,partial(~seed,~kernel,v,r,False{})),Nat.mul(q,partial(~seed,~kernel,v,r,True{}))):
  match v:
    case At{+out,+pre,+ws,+h,+i}:
      +z: Focus = At{out,pre,ws,h,i}
      +x = partial(~seed,~kernel,z,n,False{})
      +y = partial(~seed,~kernel,z,n,True{})
      +u = partial(~seed,~kernel,z,r,False{})
      +w = partial(~seed,~kernel,z,r,True{})
      +l = total(~seed,~kernel,z,n,False{})
      +m = total(~seed,~kernel,z,n,True{})
      +s = total(~seed,~kernel,z,r,False{})
      +t = total(~seed,~kernel,z,r,True{})
      %Equal.sym(Nat,x,l,split(~seed,~kernel,False{},n,out,pre,ws,h,i)) :
        D.Same(_,y,Nat.mul(q,u),Nat.mul(q,w))
      %Equal.sym(Nat,y,m,split(~seed,~kernel,True{},n,out,pre,ws,h,i)) :
        D.Same(l,_,Nat.mul(q,u),Nat.mul(q,w))
      %Equal.sym(Nat,u,s,split(~seed,~kernel,False{},r,out,pre,ws,h,i)) :
        D.Same(l,m,Nat.mul(q,_),Nat.mul(q,w))
      %Equal.sym(Nat,w,t,split(~seed,~kernel,True{},r,out,pre,ws,h,i)) :
        D.Same(l,m,Nat.mul(q,s),Nat.mul(q,_))
      H.mean(~Focus,~(point(~seed,~kernel)),~a,z,q,r,n,free,joint)

def reduced(+x: C.Atom) ->
  {Z.normal(x) == Z.reduced(L.rail(False{},x),L.rail(True{},x)) : C.Atom}:
  match x:
    case C.Diff{_,_}: {==}

def at(+i: Nat,t: T.Tree) -> C.Atom: Z.normal(S.at(T.direct(t),i))

def recover(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
            ~a: @+k:Nat -> @+g:Nat -> Nat,+out: T.Levels,+pre: T.Levels,+ws: T.Support,+h: Nat,+i: Nat,
            +t: Nat,+r: Nat,+n: Nat,free: {H.covers(~a,1n+t,r,n) == True{} : Bool},
            joint: {stable(~seed,~kernel,~a,At{out,pre,ws,h,i},1n+t,r) == True{} : Bool}) ->
  {D.divide(t,at(i,T.build(~seed,~kernel,G.levels(out,n,pre),ws,0n,h))) ==
    at(i,T.build(~seed,~kernel,G.levels(out,r,pre),ws,0n,h)) : C.Atom}:
  +v: Focus = At{out,pre,ws,h,i}
  +x = S.at(T.direct(T.build(~seed,~kernel,G.levels(out,n,pre),ws,0n,h)),i)
  +y = S.at(T.direct(T.build(~seed,~kernel,G.levels(out,r,pre),ws,0n,h)),i)
  +p = partial(~seed,~kernel,v,n,False{})
  +m = partial(~seed,~kernel,v,n,True{})
  +u = partial(~seed,~kernel,v,r,False{})
  +w = partial(~seed,~kernel,v,r,True{})
  %Equal.sym(C.Atom,Z.normal(x),Z.reduced(p,m),reduced(x)) :
    {D.divide(t,_) == Z.normal(y) : C.Atom}
  %Equal.sym(C.Atom,Z.normal(y),Z.reduced(u,w),reduced(y)) :
    {D.divide(t,Z.reduced(p,m)) == _ : C.Atom}
  D.mean(p,m,u,w,t,descend(~seed,~kernel,~a,v,1n+t,r,n,free,joint))
