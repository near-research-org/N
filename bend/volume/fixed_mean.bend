import Base
import ./class_chain.bend as T
import ./class_mean.bend as H
import ./fixed_sum.bend as F
import ./inverses.bend as U
import ./jet_chain.bend as J
import ./paired_lift.bend as P
import ./paths.bend as N
import ./rail_balance.bend as D
import ./reindex.bend as R

# Check generators independently. A product of any length still
# fixes the same sum, even if the permutations differ at every step.
type Moves is Data:
  Stop{}
  More{k: J.Step,perm: R.Labels,rest: Moves}
def prepend(ms: Moves,ks: J.Steps) -> J.Steps:
  match ms:
    case Stop{}: ks
    case More{k,_,tail}: k <> prepend(tail,ks)
def valid(+den: Nat,+xs: F.Table,ms: Moves) -> Bool:
  match ms:
    case Stop{}: True{}
    case More{k,p,tail}: F.accepted(k,den,xs,p) && valid(den,xs,tail)

def Same(+i: Nat,+us: J.Steps,+ks: J.Steps,+t: T.Tree) -> Type:
  D.Same(T.value(False{},i,us,t),T.value(True{},i,us,t),T.value(False{},i,ks,t),T.value(True{},i,ks,t))

def fixed(+i: Nat,+ks: J.Steps,+den: Nat,+xs: F.Table,+ms: Moves,h: {valid(den,xs,ms) == True{} : Bool}) ->
  Same(i,prepend(ms,ks),ks,F.sum(den,xs)):
  match ms:
    case Stop{}: {==}
    case More{+k,+p,+tail}:
      +us = prepend(tail,ks)
      +vs: J.Steps = k <> us
      +t = F.sum(den,xs)
      U.both(F.accepted(k,den,xs,p),valid(den,xs,tail),h,Same(i,vs,ks,t),one => rest =>
        D.trans(T.value(False{},i,vs,t),T.value(True{},i,vs,t),T.value(False{},i,us,t),
          T.value(True{},i,us,t),T.value(False{},i,ks,t),T.value(True{},i,ks,t),
          F.fixed(i,k,us,den,xs,p,one),fixed(i,ks,den,xs,tail,rest)))

# A point is observed through its matrix chain. For each image,
# factor that chain into a word of checked actions and the chain
# of its representative. No final coordinate enters this condition.
type Input is Data:
  At{den: Nat,xs: F.Table,i: Nat}
def read(~obs: Nat -> J.Steps,+v: Input,+b: Bool,+g: Nat) -> Nat:
  match v:
    case At{den,xs,i}: T.value(b,i,obs(g),F.sum(den,xs))
def Link(+den: Nat,+xs: F.Table,+us: J.Steps,+ks: J.Steps) -> Type:
  &ms:Moves -> ({valid(den,xs,ms) == True{} : Bool} & {us == prepend(ms,ks) : J.Steps})

def check(+a: Nat,+b: Nat,+c: Nat,+d: Nat,h: D.Same(a,b,c,d)) ->
  {H.equal(a,b,c,d) == True{} : Bool}:
  %h : {Nat.is_eq(Nat.add(a,d),_) == True{} : Bool}
  N.self_eq(Nat.add(a,d))

def test(+i: Nat,+den: Nat,+xs: F.Table,+us: J.Steps,+ks: J.Steps,w: Link(den,xs,us,ks)) ->
  Same(i,us,ks,F.sum(den,xs)):
  (+ms,pair) = w
  (ok,eq) = pair
  %Equal.sym(J.Steps,us,prepend(ms,ks),eq) : Same(i,_,ks,F.sum(den,xs))
  fixed(i,ks,den,xs,ms,ok)

def Fiber(~obs: Nat -> J.Steps,~a: @+k:Nat -> @+g:Nat -> Nat,
          +den: Nat,+xs: F.Table,q: Nat,+g: Nat) -> Type:
  match q:
    case 0n: {0n == 0n : Nat}
    case 1n++k: (Link(den,xs,obs(a(k,g)),obs(g)) & Fiber(~obs,~a,den,xs,k,g))

def fiber(~obs: Nat -> J.Steps,~a: @+k:Nat -> @+g:Nat -> Nat,
          +den: Nat,+xs: F.Table,+i: Nat,+q: Nat,+g: Nat,w: Fiber(~obs,~a,den,xs,q,g)) ->
  {H.fixed(~Input,~(read(~obs)),~a,At{den,xs,i},q,g) == True{} : Bool}:
  match q:
    case 0n: {==}
    case 1n++k:
      (link,rest) = w
      +v: Input = At{den,xs,i}
      +p = a(k,g)
      +l = read(~obs,v,False{},p)
      +m = read(~obs,v,True{},p)
      +u = read(~obs,v,False{},g)
      +z = read(~obs,v,True{},g)
      P.both(H.equal(l,m,u,z),H.fixed(~Input,~(read(~obs)),~a,v,k,g),
        check(l,m,u,z,test(i,den,xs,obs(p),obs(g),link)),fiber(~obs,~a,den,xs,i,k,g,rest))

def Family(~obs: Nat -> J.Steps,~a: @+k:Nat -> @+g:Nat -> Nat,
           +den: Nat,+xs: F.Table,+q: Nat,r: Nat) -> Type:
  match r:
    case 0n: {0n == 0n : Nat}
    case 1n++g: ({a(0n,g) == g : Nat} & (Fiber(~obs,~a,den,xs,q,g) & Family(~obs,~a,den,xs,q,g)))

def joint(~obs: Nat -> J.Steps,~a: @+k:Nat -> @+g:Nat -> Nat,
          +den: Nat,+xs: F.Table,+i: Nat,+q: Nat,+r: Nat,w: Family(~obs,~a,den,xs,q,r)) ->
  {H.joint(~Input,~(read(~obs)),~a,At{den,xs,i},q,r) == True{} : Bool}:
  match r:
    case 0n: {==}
    case 1n++g:
      (id,pair) = w
      (links,rest) = pair
      +v: Input = At{den,xs,i}
      +l = H.fixed(~Input,~(read(~obs)),~a,v,q,g)
      +m = H.joint(~Input,~(read(~obs)),~a,v,q,g)
      P.both(Nat.is_eq(a(0n,g),g),l && m,
        %Equal.sym(Nat,a(0n,g),g,id) : {Nat.is_eq(_,g) == True{} : Bool}
        N.self_eq(g),
        P.both(l,m,fiber(~obs,~a,den,xs,i,q,g,links),joint(~obs,~a,den,xs,i,q,g,rest)))

def mean(~obs: Nat -> J.Steps,~a: @+k:Nat -> @+g:Nat -> Nat,
         +den: Nat,+xs: F.Table,+i: Nat,+q: Nat,+r: Nat,+n: Nat,
         free: {H.covers(~a,q,r,n) == True{} : Bool},w: Family(~obs,~a,den,xs,q,r)) ->
  D.Same(H.sum(~Input,~(read(~obs)),At{den,xs,i},n,False{}),H.sum(~Input,~(read(~obs)),At{den,xs,i},n,True{}),
         H.times(~Input,~(read(~obs)),At{den,xs,i},q,r,False{}),H.times(~Input,~(read(~obs)),At{den,xs,i},q,r,True{})):
  H.mean(~Input,~(read(~obs)),~a,At{den,xs,i},q,r,n,free,joint(~obs,~a,den,xs,i,q,r,w))
