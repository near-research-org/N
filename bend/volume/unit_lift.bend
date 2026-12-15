import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/character_basis.bend as Basis
import ../math/cyclic.bend as C
import ../math/dual.bend as D
import ../math/fourier.bend as F
import ../math/pairing.bend as V
import ../math/unit_support.bend as U
import ../math/weyl_loop.bend as L

# In the source representation, phi lies in the image of
# 1 - rho(c_i) at each place. K records the scalar lift. Only its
# residue enters the action on the test. Each place may use a
# different preimage of phi.
def Ramified(~X: Data,~K: Data,~res: K -> Nat,~act: Nat -> K -> X -> X,~sub: X -> X -> X,
             +p: B.Bits,+d: Nat,+phi: X) -> Type:
  @+i:Nat -> M.Le(1n+i,d) ->
    &u:K -> &v:X -> ({F.unit(p,res(u)) == True{} : Bool} & {phi == sub(v,act(i,u,v)) : X})

# A target t fixes only the bottom right entry. Pull the indicator
# back through the source scalar action at i.
def Invariant(+p: B.Bits,+i: Nat,+u: Nat,+t: V.Vec) -> Type:
  @+x:V.Vec -> {D.same(p,U.scale(p,i,u,x),t) == D.same(p,x,t) : Bool}

def Equivariance(~X: Data,~Y: Data,~K: Data,~res: K -> Nat,~act: Nat -> K -> X -> X,~read: V.Vec -> X -> Y,
                 +p: B.Bits,+t: V.Vec) -> Type:
  @+i:Nat -> @+u:K -> @+v:X -> {F.unit(p,res(u)) == True{} : Bool} -> Invariant(p,i,res(u),t) ->
    {read(t,act(i,u,v)) == read(t,v) : Y}

def at(~X: Data,~Y: Data,~K: Data,~res: K -> Nat,~act: Nat -> K -> X -> X,~sub: X -> X -> X,~read: V.Vec -> X -> Y,
       +p: B.Bits,+t: V.Vec,+phi: X,+zero: Y,+i: Nat,
       witness: &u:K -> &v:X -> ({F.unit(p,res(u)) == True{} : Bool} & {phi == sub(v,act(i,u,v)) : X}),
       fixed: {C.red(p,Basis.coordinate(t,i)) == 0n : Nat},
       linear: @+a:X -> @+b:X -> {read(t,b) == read(t,a) : Y} -> {read(t,sub(a,b)) == zero : Y},
       equiv: Equivariance(~X,~Y,~K,~res,~act,~read,p,t)) ->
  {read(t,phi) == zero : Y}:
  (+u,rest) = witness
  (+v,cert) = rest
  (+unit,eq) = cert
  %Equal.sym(X,phi,sub(v,act(i,u,v)),eq) : {read(t,_) == zero : Y}
  linear(v,act(i,u,v),equiv(i,u,v,unit,+x => U.invariant(p,i,res(u),x,t,unit,fixed)))

def vanish(~X: Data,~Y: Data,~K: Data,~res: K -> Nat,~act: Nat -> K -> X -> X,~sub: X -> X -> X,~read: V.Vec -> X -> Y,
           +p: B.Bits,+t: V.Vec,+phi: X,+zero: Y,
           h: Ramified(~X,~K,~res,~act,~sub,p,L.width(t),phi),bad: U.Zero(p,t),
           linear: @+a:X -> @+b:X -> {read(t,b) == read(t,a) : Y} -> {read(t,sub(a,b)) == zero : Y},
           equiv: Equivariance(~X,~Y,~K,~res,~act,~read,p,t)) ->
  {read(t,phi) == zero : Y}:
  (+i,witness) = bad
  (b,z) = witness
  at(~X,~Y,~K,~res,~act,~sub,~read,p,t,phi,zero,i,h(i,b),z,linear,equiv)

def restrict(~X: Data,~Y: Data,~K: Data,~res: K -> Nat,~act: Nat -> K -> X -> X,~sub: X -> X -> X,~read: V.Vec -> X -> Y,
             +p: B.Bits,+t: V.Vec,+phi: X,+zero: Y,field: {F.field(p) == True{} : Bool},
             h: Ramified(~X,~K,~res,~act,~sub,p,L.width(t),phi),
             linear: @+a:X -> @+b:X -> {read(t,b) == read(t,a) : Y} -> {read(t,sub(a,b)) == zero : Y},
             equiv: Equivariance(~X,~Y,~K,~res,~act,~read,p,t)) ->
  {read(t,phi) == F.select(Y,U.units(p,t),read(t,phi),zero) : Y}:
  +m = U.units(p,t)
  +a = read(t,phi)
  F.decide(m,{a == F.select(Y,m,a,zero) : Y},
    q => %Equal.sym(Bool,m,True{},q) : {a == F.select(Y,_,a,zero) : Y} {==},
    +q => %Equal.sym(Bool,m,False{},q) : {a == F.select(Y,_,a,zero) : Y}
      vanish(~X,~Y,~K,~res,~act,~sub,~read,p,t,phi,zero,h,U.missing(p,t,field,q),linear,equiv))
