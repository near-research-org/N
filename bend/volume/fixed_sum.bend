import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/signed_floor.bend as F
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./class_descent.bend as E
import ./signed_sum.bend as Z
import ./sign_orbit.bend as C
import ./class_slice.bend as G
import ./jet_chain.bend as J
import ./matrix_linear.bend as L
import ./linear_test.bend as Q
import ./rail_balance.bend as D
import ./reindex.bend as R
import ./inverses.bend as U
import ./lattice.bend as V

# A value on each finite coset, of cover multiplicity 1+p.
# Work with the whole sum multiplied through by a common denominator.
type Entry is Data:
  At{p: Nat,v: S.Vector}
def Table() -> Data: List<&2,Entry>
def labels(xs: Table) -> R.Labels: R.range(List.length(&2,Entry,xs))
def get(xs: Table,i: Nat) -> Entry:
  match xs i:
    case Nil{} _: At{0n,[]}
    case a <> _ 0n: a
    case _ <> tail 1n+j: get(tail,j)

def weight(den: Nat,p: Nat) -> B.Bits: B.encode(F.div(B.encode(den),p))
def seed(den: Nat,a: Entry) -> T.Tree:
  match a:
    case At{p,v}: T.Seed{weight(den,p),v}
def tree(+den: Nat,+xs: Table,ids: R.Labels) -> T.Tree:
  match ids:
    case Nil{}: T.Empty{}
    case i <> tail: T.Sum{seed(den,get(xs,i)),tree(den,xs,tail)}

# Prove the interpretation of the integer weights separately from
# invariance. A common rounding error could preserve invariance.
def exact(+den: Nat,+p: Nat) -> Bool: Nat.is_eq(Nat.mul(B.value(weight(den,p)),1n+p),den)
def cleared(+den: Nat,xs: Table) -> Bool:
  match xs:
    case Nil{}: Nat.is_le(1n,den)
    case At{p,_} <> rest: exact(den,p) && cleared(den,rest)

def Weights(+den: Nat,xs: Table) -> Type:
  match xs:
    case Nil{}: M.Le(1n,den)
    case At{+p,_} <> rest: ({Nat.mul(B.value(weight(den,p)),1n+p) == den : Nat} & Weights(den,rest))

def weights(+den: Nat,+xs: Table,h: {cleared(den,xs) == True{} : Bool}) -> Weights(den,xs):
  match xs:
    case Nil{}: h
    case At{+p,+v} <> +rest:
      U.both(exact(den,p),cleared(den,rest),h,Weights(den,At{p,v} <> rest),one => more =>
        (V.equal(Nat.mul(B.value(weight(den,p)),1n+p),den,one),weights(den,rest,more)))

# Test the action on each vector before choosing any linear observation.
def test(k: J.Step,a: Entry,b: Entry) -> Bool:
  match k a b:
    case J.Jet{_,+m} At{+p,+x} At{q,+y}:
      (J.rectangular(m,J.width(x)) && Nat.is_eq(List.length(&2,S.Vector,m),J.width(y))) &&
        (Nat.is_eq(p,q) && Q.check(J.apply(m,x),y))
def valid(+k: J.Step,+xs: Table,src: R.Labels,dst: R.Labels) -> Bool:
  match src dst:
    case Nil{} Nil{}: True{}
    case i <> ids j <> js: test(k,get(xs,i),get(xs,j)) && valid(k,xs,ids,js)
    case _ _: False{}
def accepted(k: J.Step,+den: Nat,+xs: Table,+dst: R.Labels) -> Bool:
  cleared(den,xs) && (R.perm(dst,labels(xs)) && valid(k,xs,labels(xs),dst))

def covers(+k: J.Step,+den: Nat,+xs: Table,+dst: R.Labels,
           h: {accepted(k,den,xs,dst) == True{} : Bool}) -> Weights(den,xs):
  U.both(cleared(den,xs),R.perm(dst,labels(xs)) && valid(k,xs,labels(xs),dst),h,
    Weights(den,xs),ok => rest => weights(den,xs,ok))

type Probe is Data:
  Observe{den: Nat,xs: Table,i: Nat,ks: J.Steps}
def read(+v: Probe,+b: Bool,+j: Nat) -> Nat:
  match v:
    case Observe{den,xs,i,ks}: T.value(b,i,ks,seed(den,get(xs,j)))
def total(den: Nat,xs: Table,i: Nat,ks: J.Steps,b: Bool,js: R.Labels) -> Nat:
  R.sum(~Probe,~read,Observe{den,xs,i,ks},b,js)

def split(+den: Nat,+xs: Table,+i: Nat,+ks: J.Steps,+b: Bool,+js: R.Labels) ->
  {T.value(b,i,ks,tree(den,xs,js)) == total(den,xs,i,ks,b,js) : Nat}:
  match js:
    case Nil{}: G.empty(b,i,ks)
    case +j <> +tail:
      +a = seed(den,get(xs,j))
      +u = tree(den,xs,tail)
      %split(den,xs,i,ks,b,tail) : {T.value(b,i,ks,T.Sum{a,u}) == Nat.add(T.value(b,i,ks,a),_) : Nat}
      G.plus(b,i,ks,a,u)

def Related(+i: Nat,+k: J.Step,+ks: J.Steps,+t: T.Tree,+u: T.Tree) -> Type:
  D.Same(T.value(False{},i,k <> ks,t),T.value(True{},i,k <> ks,t),
         T.value(False{},i,ks,u),T.value(True{},i,ks,u))

def scaled(+i: Nat,+k: J.Step,+ks: J.Steps,+w: B.Bits,+x: S.Vector,+y: S.Vector,
           h: Q.agree(J.run([k],x),y)) -> Related(i,k,ks,T.Seed{w,x},T.Seed{w,y}):
  match k:
    case J.Jet{+a,+m}:
      +us: J.Steps = J.Jet{a,m} <> ks
      +z = J.apply(m,x)
      +v = B.value(w)
      +p = Q.read(False{},i,ks,z)
      +q = Q.read(True{},i,ks,z)
      +r = Q.read(False{},i,ks,y)
      +s = Q.read(True{},i,ks,y)
      +t: T.Tree = T.Seed{w,x}
      +u: T.Tree = T.Seed{w,y}
      %Equal.sym(Nat,T.value(False{},i,us,t),Nat.mul(v,p),L.image(L.Scale{w},False{},i,us,x,[])) :
        D.Same(_,T.value(True{},i,us,t),T.value(False{},i,ks,u),T.value(True{},i,ks,u))
      %Equal.sym(Nat,T.value(True{},i,us,t),Nat.mul(v,q),L.image(L.Scale{w},True{},i,us,x,[])) :
        D.Same(Nat.mul(v,p),_,T.value(False{},i,ks,u),T.value(True{},i,ks,u))
      %Equal.sym(Nat,T.value(False{},i,ks,u),Nat.mul(v,r),L.image(L.Scale{w},False{},i,ks,y,[])) :
        D.Same(Nat.mul(v,p),Nat.mul(v,q),_,T.value(True{},i,ks,u))
      %Equal.sym(Nat,T.value(True{},i,ks,u),Nat.mul(v,s),L.image(L.Scale{w},True{},i,ks,y,[])) :
        D.Same(Nat.mul(v,p),Nat.mul(v,q),Nat.mul(v,r),_)
      D.scale(v,p,q,r,s,Q.test(i,ks,z,y,h))

def each(+i: Nat,+k: J.Step,+ks: J.Steps,+den: Nat,+a: Entry,+b: Entry,
         h: {test(k,a,b) == True{} : Bool}) -> Related(i,k,ks,seed(den,a),seed(den,b)):
  match k a b:
    case J.Jet{+c,+m} At{+p,+x} At{+q,+y}:
      +j: J.Step = J.Jet{c,m}
      +z = J.apply(m,x)
      +shape = J.rectangular(m,J.width(x)) && Nat.is_eq(List.length(&2,S.Vector,m),J.width(y))
      +t: T.Tree = T.Seed{weight(den,p),x}
      +u: T.Tree = T.Seed{weight(den,q),y}
      U.both(shape,Nat.is_eq(p,q) && Q.check(z,y),h,Related(i,j,ks,t,u),ok => pair =>
        U.both(Nat.is_eq(p,q),Q.check(z,y),pair,Related(i,j,ks,t,u),eq => move =>
          %V.equal(p,q,eq) : Related(i,j,ks,t,T.Seed{weight(den,_),y})
          scaled(i,j,ks,weight(den,p),x,y,Q.certify(Q.cross(z,y),Q.cross(y,z),move))))

def Match(+i: Nat,+k: J.Step,+ks: J.Steps,+den: Nat,+xs: Table,+src: R.Labels,+dst: R.Labels) -> Type:
  D.Same(total(den,xs,i,k <> ks,False{},src),total(den,xs,i,k <> ks,True{},src),
         total(den,xs,i,ks,False{},dst),total(den,xs,i,ks,True{},dst))

def pass(+i: Nat,+k: J.Step,+ks: J.Steps,+den: Nat,+xs: Table,+src: R.Labels,+dst: R.Labels,
         h: {valid(k,xs,src,dst) == True{} : Bool}) -> Match(i,k,ks,den,xs,src,dst):
  match src dst:
    case Nil{} Nil{}: {==}
    case Nil{} +j <> +js: M.impossible(Match(i,k,ks,den,xs,[],j <> js),h)
    case +j <> +js Nil{}: M.impossible(Match(i,k,ks,den,xs,j <> js,[]),h)
    case +j <> +js +l <> +ls:
      +a = get(xs,j)
      +b = get(xs,l)
      +t = seed(den,a)
      +u = seed(den,b)
      +us: J.Steps = k <> ks
      U.both(test(k,a,b),valid(k,xs,js,ls),h,Match(i,k,ks,den,xs,j <> js,l <> ls),one => more =>
        D.add(T.value(False{},i,us,t),T.value(True{},i,us,t),T.value(False{},i,ks,u),T.value(True{},i,ks,u),
          total(den,xs,i,us,False{},js),total(den,xs,i,us,True{},js),
          total(den,xs,i,ks,False{},ls),total(den,xs,i,ks,True{},ls),
          each(i,k,ks,den,a,b,one),pass(i,k,ks,den,xs,js,ls,more)))

def restore(+i: Nat,+k: J.Step,+ks: J.Steps,+den: Nat,+xs: Table,+src: R.Labels,+dst: R.Labels,
            perm: {R.perm(dst,src) == True{} : Bool},h: Match(i,k,ks,den,xs,src,dst)) ->
  Match(i,k,ks,den,xs,src,src):
  +v: Probe = Observe{den,xs,i,ks}
  +p = total(den,xs,i,k <> ks,False{},src)
  +q = total(den,xs,i,k <> ks,True{},src)
  M.twice(R.perm(dst,src),perm,Match(i,k,ks,den,xs,src,src),l => r =>
    %R.exchange(~Probe,~read,v,False{},dst,src,l) : D.Same(p,q,_,total(den,xs,i,ks,True{},src))
    %R.exchange(~Probe,~read,v,True{},dst,src,r) : D.Same(p,q,total(den,xs,i,ks,False{},dst),_)
    h)

def sum(+den: Nat,+xs: Table) -> T.Tree: tree(den,xs,labels(xs))

# The certificate mentions neither the observing coordinate nor the
# chain after the action. Both may be chosen after this check succeeds.
def fixed(+i: Nat,+k: J.Step,+ks: J.Steps,+den: Nat,+xs: Table,+dst: R.Labels,
          h: {accepted(k,den,xs,dst) == True{} : Bool}) -> Related(i,k,ks,sum(den,xs),sum(den,xs)):
  +src = labels(xs)
  +v = valid(k,xs,src,dst)
  +p = R.perm(dst,src)
  +t = sum(den,xs)
  +us: J.Steps = k <> ks
  +a = total(den,xs,i,us,False{},src)
  +b = total(den,xs,i,us,True{},src)
  +c = total(den,xs,i,ks,False{},src)
  +d = total(den,xs,i,ks,True{},src)
  %Equal.sym(Nat,T.value(False{},i,us,t),a,split(den,xs,i,us,False{},src)) :
    D.Same(_,T.value(True{},i,us,t),T.value(False{},i,ks,t),T.value(True{},i,ks,t))
  %Equal.sym(Nat,T.value(True{},i,us,t),b,split(den,xs,i,us,True{},src)) :
    D.Same(a,_,T.value(False{},i,ks,t),T.value(True{},i,ks,t))
  %Equal.sym(Nat,T.value(False{},i,ks,t),c,split(den,xs,i,ks,False{},src)) :
    D.Same(a,b,_,T.value(True{},i,ks,t))
  %Equal.sym(Nat,T.value(True{},i,ks,t),d,split(den,xs,i,ks,True{},src)) : D.Same(a,b,c,_)
  U.both(cleared(den,xs),p && v,h,Match(i,k,ks,den,xs,src,src),ok => pair =>
    U.both(p,v,pair,Match(i,k,ks,den,xs,src,src),perm => moves =>
      restore(i,k,ks,den,xs,src,dst,perm,pass(i,k,ks,den,xs,src,dst,moves))))

def observe(i: Nat,ks: J.Steps,t: T.Tree) -> C.Atom: Z.normal(S.at(J.run(ks,T.direct(t)),i))

def unchanged(+i: Nat,+k: J.Step,+ks: J.Steps,+t: T.Tree,h: Related(i,k,ks,t,t)) ->
  {observe(i,k <> ks,t) == observe(i,ks,t) : C.Atom}:
  +us: J.Steps = k <> ks
  +x = S.at(J.run(us,T.direct(t)),i)
  +y = S.at(J.run(ks,T.direct(t)),i)
  +a = T.value(False{},i,us,t)
  +b = T.value(True{},i,us,t)
  +c = T.value(False{},i,ks,t)
  +d = T.value(True{},i,ks,t)
  %Equal.sym(C.Atom,Z.normal(x),Z.reduced(a,b),E.reduced(x)) : {_ == Z.normal(y) : C.Atom}
  %Equal.sym(C.Atom,Z.normal(y),Z.reduced(c,d),E.reduced(y)) : {Z.reduced(a,b) == _ : C.Atom}
  D.normal(a,b,c,d,h)

def invariant(+i: Nat,+k: J.Step,+ks: J.Steps,+den: Nat,+xs: Table,+dst: R.Labels,
              h: {accepted(k,den,xs,dst) == True{} : Bool}) ->
  {observe(i,k <> ks,sum(den,xs)) == observe(i,ks,sum(den,xs)) : C.Atom}:
  unchanged(i,k,ks,sum(den,xs),fixed(i,k,ks,den,xs,dst,h))
