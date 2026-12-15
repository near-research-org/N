import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/sums.bend as S
import ./return.bend as H

# Logarithmic readings, with a common denominator. No choice of cutoff
# or embeddings can be changed between the columns of this table.
type Signed is Data:
  Diff{p: Nat,m: Nat}

type Place is Data:
  At{lift: Signed,normal: Signed,aux: Signed,index: Nat}

def pos(a: Signed) -> Nat:
  match a:
    case Diff{p,_}: p

def neg(a: Signed) -> Nat:
  match a:
    case Diff{_,m}: m

def v(a: Place) -> Signed:
  match a:
    case At{x,_,_,_}: x

def w(a: Place) -> Signed:
  match a:
    case At{_,x,_,_}: x

def j(a: Place) -> Signed:
  match a:
    case At{_,_,x,_}: x

def fee(+a: Place) -> Nat:
  match a:
    case At{_,_,_,x}: x

def vp(+a: Place) -> Nat: pos(v(a))
def vm(+a: Place) -> Nat: neg(v(a))
def wp(+a: Place) -> Nat: pos(w(a))
def wm(+a: Place) -> Nat: neg(w(a))
def jp(+a: Place) -> Nat: pos(j(a))
def jm(+a: Place) -> Nat: neg(j(a))

# Y = -V-W by the row factorization, with V = U-DK, W = D C0.
def yp(+a: Place) -> Nat: Nat.add(vm(a),wm(a))
def ym(+a: Place) -> Nat: Nat.add(vp(a),wp(a))
def pair(+a: Place) -> Nat: Nat.add(fee(a),fee(a))
def allow(+a: Place) -> Nat: Nat.add(jm(a),pair(a))

def plus(xs: List<&2,Place>) -> Nat: S.total(~Place,~yp,xs)
def minus(xs: List<&2,Place>) -> Nat: S.total(~Place,~ym,xs)
def delta(xs: List<&2,Place>) -> Nat: S.total(~Place,~fee,xs)

# Y_i + J_i <= 2 e_i for every place, including the shift in J.
def Local(xs: List<&2,Place>) -> Type: S.Both(~Place,~yp,~jp,~ym,~allow,xs)

def pair_eq(+x: Place) -> {pair(x) == Nat.add(fee(x),fee(x)) : Nat}: {==}
def allow_eq(+x: Place) -> {allow(x) == Nat.add(jm(x),pair(x)) : Nat}: {==}

def collected(+xs: List<&2,Place>,h: Local(xs)) ->
  M.Le(Nat.add(plus(xs),S.total(~Place,~jp,xs)),
       Nat.add(minus(xs),Nat.add(S.total(~Place,~jm,xs),Nat.add(delta(xs),delta(xs))))):
  +a = Nat.add(plus(xs),S.total(~Place,~jp,xs))
  %S.split(~Place,~fee,~fee,~pair,~pair_eq,xs) : M.Le(a,Nat.add(minus(xs),Nat.add(S.total(~Place,~jm,xs),_)))
  %S.split(~Place,~jm,~pair,~allow,~allow_eq,xs) : M.Le(a,Nat.add(minus(xs),_))
  S.bound(~Place,~yp,~jp,~ym,~allow,xs,h)

def yp_eq(+x: Place) -> {yp(x) == Nat.add(vm(x),wm(x)) : Nat}: {==}
def ym_eq(+x: Place) -> {ym(x) == Nat.add(vp(x),wp(x)) : Nat}: {==}

def arch(n: Nat,s: Nat,g: Nat,x: Nat) -> Nat: Nat.add(Nat.mul(n,g),Nat.mul(s,x))

def Arch(+xs: List<&2,Place>,n: Nat,s: Nat,g: Nat,x: Nat) -> Type:
  M.Le(S.total(~Place,~jm,xs),Nat.add(S.total(~Place,~jp,xs),arch(n,s,g,x)))

def Lift(+xs: List<&2,Place>,+d: Nat,g: Nat,l: Nat,rp: Nat,rm: Nat) -> Type:
  M.Le(Nat.add(S.total(~Place,~vp,xs),Nat.mul(d,Nat.add(g,rp))),
       Nat.add(S.total(~Place,~vm,xs),Nat.mul(d,Nat.add(rm,Nat.mul(2n,l)))))

def Normal(+xs: List<&2,Place>,d: Nat,l: Nat) -> Type:
  M.Le(S.total(~Place,~wp,xs),Nat.add(S.total(~Place,~wm,xs),Nat.mul(d,l)))

def three(+d: Nat,+rm: Nat,+l: Nat) ->
  {Nat.add(Nat.mul(d,Nat.add(rm,Nat.mul(2n,l))),Nat.mul(d,l)) ==
   Nat.mul(d,Nat.add(rm,Nat.mul(3n,l))) : Nat}:
  +a = Nat.mul(2n,l)
  +b = Nat.mul(d,Nat.add(rm,Nat.mul(3n,l)))
  %P.add_right(d,Nat.add(rm,a),l) : {_ == b : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(rm,a),l),Nat.add(rm,Nat.add(a,l)),P.assoc(rm,a,l)) :
    {Nat.mul(d,_) == b : Nat}
  %P.comm(l,a) : {Nat.mul(d,Nat.add(rm,_)) == b : Nat}
  {==}

# 3bf9ddd:nc/nt/grh/integral_forms_long.n, prior to star_residual.
def heights(+xs: List<&2,Place>,+d: Nat,+n: Nat,+s: Nat,+l: Nat,+x: Nat,+g: Nat,
            +rp: Nat,+rm: Nat,local: Local(xs),aux: Arch(xs,n,s,g,x),
            lifts: Lift(xs,d,g,l,rp,rm),normal: Normal(xs,d,l)) ->
  H.Heights(d,n,s,l,x,delta(xs),g,plus(xs),minus(xs),rp,rm):
  +a = Nat.add(delta(xs),delta(xs))
  +b = Nat.mul(d,Nat.add(g,rp))
  +c = Nat.mul(d,Nat.add(rm,Nat.mul(3n,l)))
  +f = Nat.mul(d,Nat.add(rm,Nat.mul(2n,l)))
  +i = Nat.add(S.total(~Place,~vp,xs),S.total(~Place,~wp,xs))
  +j = Nat.add(S.total(~Place,~vm,xs),S.total(~Place,~wm,xs))
  (%P.assoc(Nat.mul(n,g),Nat.mul(s,x),a) : M.Le(plus(xs),Nat.add(minus(xs),_))
   S.transfer(plus(xs),minus(xs),S.total(~Place,~jp,xs),S.total(~Place,~jm,xs),
     arch(n,s,g,x),a,collected(xs,local),aux),
   %Equal.sym(Nat,minus(xs),i,S.split(~Place,~vp,~wp,~ym,~ym_eq,xs)) :
     M.Le(Nat.add(_,b),Nat.add(plus(xs),c))
   %Equal.sym(Nat,plus(xs),j,S.split(~Place,~vm,~wm,~yp,~yp_eq,xs)) :
     M.Le(Nat.add(i,b),Nat.add(_,c))
   %three(d,rm,l) : M.Le(Nat.add(i,b),Nat.add(j,_))
   S.attach(S.total(~Place,~vp,xs),S.total(~Place,~vm,xs),S.total(~Place,~wp,xs),
     S.total(~Place,~wm,xs),b,f,Nat.mul(d,l),lifts,normal))
