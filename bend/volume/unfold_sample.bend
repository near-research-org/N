import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../math/products.bend as A
import ../math/cofactor.bend as C
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./cut.bend as K
import ./datum_sample.bend as X
import ./fixed_sum.bend as F
import ./jet_chain.bend as J
import ./linear_test.bend as Q
import ./matrix_linear.bend as L
import ./reindex.bend as R

# For an arbitrary vector at each point, form the sum on the two
# translates, then attach the multiplicities computed from the cut.
def pair(~f: Nat -> S.Vector,t: Nat) -> S.Vector:
  +j = t
  L.mix(L.Sum{},f(X.back(0n,j)),f(X.back(1n,j)))
def data(~f: Nat -> S.Vector) -> F.Table: K.take(K.table(~X.back,~(pair(~f)),X.cut()),{==})
def grouped(~f: Nat -> S.Vector) -> T.Tree: F.sum(2n,data(~f))

type Test is Data:
  At{i: Nat,ks: J.Steps}
def read(~f: Nat -> S.Vector,+v: Test,+b: Bool,+t: Nat) -> Nat:
  match v:
    case At{i,ks}: Q.read(b,i,ks,f(t))
def total(~f: Nat -> S.Vector,i: Nat,ks: J.Steps,b: Bool,ts: R.Labels) -> Nat:
  R.sum(~Test,~(read(~f)),At{i,ks},b,ts)

def block(+b: Bool,+i: Nat,+ks: J.Steps,+w: B.Bits,+x: S.Vector,+y: S.Vector) ->
  {T.value(b,i,ks,T.Seed{w,L.mix(L.Sum{},x,y)}) ==
    Nat.mul(B.value(w),Nat.add(Q.read(b,i,ks,x),Q.read(b,i,ks,y))) : Nat}:
  +z = L.mix(L.Sum{},x,y)
  %L.image(L.Sum{},b,i,ks,x,y) : {T.value(b,i,ks,T.Seed{w,z}) == Nat.mul(B.value(w),_) : Nat}
  L.image(L.Scale{w},b,i,ks,z,[])

# The fixed point is present twice in its own pair. Its weight is
# half that of the other two pairs.
def regroup(+x: Nat,+y: Nat,+z: Nat) ->
  {Nat.add(Nat.mul(1n,Nat.add(x,x)),Nat.add(Nat.mul(2n,y),Nat.add(Nat.mul(2n,z),0n))) ==
    Nat.mul(2n,Nat.add(x,Nat.add(y,Nat.add(z,0n)))) : Nat}:
  +l = Nat.add(Nat.mul(1n,Nat.add(x,x)),Nat.add(Nat.mul(2n,y),Nat.add(Nat.mul(2n,z),0n)))
  %Equal.sym(Nat,Nat.add(z,0n),z,P.zero(z)) : {l == Nat.mul(2n,Nat.add(x,Nat.add(y,_))) : Nat}
  %Equal.sym(Nat,Nat.mul(2n,Nat.add(x,Nat.add(y,z))),Nat.add(Nat.mul(2n,x),Nat.mul(2n,Nat.add(y,z))),
    P.add_right(2n,x,Nat.add(y,z))) : {l == _ : Nat}
  %Equal.sym(Nat,Nat.mul(2n,Nat.add(y,z)),Nat.add(Nat.mul(2n,y),Nat.mul(2n,z)),P.add_right(2n,y,z)) :
    {l == Nat.add(Nat.mul(2n,x),_) : Nat}
  %P.zero(Nat.mul(2n,z)) : {l == Nat.add(Nat.mul(2n,x),Nat.add(Nat.mul(2n,y),_)) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(x,x),0n),Nat.add(x,Nat.add(x,0n)),P.assoc(x,x,0n)) :
    {Nat.add(_,Nat.add(Nat.mul(2n,y),Nat.add(Nat.mul(2n,z),0n))) == Nat.add(Nat.mul(2n,x),Nat.add(Nat.mul(2n,y),Nat.add(Nat.mul(2n,z),0n))) : Nat}
  {==}

def unfold(~f: Nat -> S.Vector,+b: Bool,+i: Nat,+ks: J.Steps) ->
  {T.value(b,i,ks,grouped(~f)) == Nat.mul(2n,total(~f,i,ks,b,R.range(5n))) : Nat}:
  +xs = data(~f)
  +l = T.value(b,i,ks,grouped(~f))
  +v: Test = At{i,ks}
  +ts: R.Labels = [2n,1n,4n,0n,3n]
  +r = Nat.mul(2n,total(~f,i,ks,b,ts))
  +a = Q.read(b,i,ks,f(2n))
  +y = Nat.add(Q.read(b,i,ks,f(1n)),Q.read(b,i,ks,f(4n)))
  +z = Nat.add(Q.read(b,i,ks,f(0n)),Q.read(b,i,ks,f(3n)))
  +p = F.read(F.Observe{2n,xs,i,ks},b,2n)
  +q = F.read(F.Observe{2n,xs,i,ks},b,1n)
  +s = F.read(F.Observe{2n,xs,i,ks},b,0n)
  +end = Nat.add(Nat.mul(1n,Nat.add(a,a)),Nat.add(Nat.mul(2n,y),Nat.add(Nat.mul(2n,z),0n)))
  %R.exchange(~Test,~(read(~f)),v,b,ts,R.range(5n),{==}) : {l == Nat.mul(2n,_) : Nat}
  %Equal.sym(Nat,l,F.total(2n,xs,i,ks,b,R.range(3n)),F.split(2n,xs,i,ks,b,R.range(3n))) : {_ == r : Nat}
  %Equal.sym(Nat,p,Nat.mul(1n,Nat.add(a,a)),block(b,i,ks,B.encode(1n),f(2n),f(2n))) :
    {Nat.add(_,Nat.add(q,Nat.add(s,0n))) == r : Nat}
  %Equal.sym(Nat,q,Nat.mul(2n,y),block(b,i,ks,B.encode(2n),f(1n),f(4n))) :
    {Nat.add(Nat.mul(1n,Nat.add(a,a)),Nat.add(_,Nat.add(s,0n))) == r : Nat}
  %Equal.sym(Nat,s,Nat.mul(2n,z),block(b,i,ks,B.encode(2n),f(0n),f(3n))) :
    {Nat.add(Nat.mul(1n,Nat.add(a,a)),Nat.add(Nat.mul(2n,y),Nat.add(_,0n))) == r : Nat}
  %P.assoc(Q.read(b,i,ks,f(0n)),Q.read(b,i,ks,f(3n)),0n) :
    {end == Nat.mul(2n,Nat.add(a,Nat.add(Q.read(b,i,ks,f(1n)),Nat.add(Q.read(b,i,ks,f(4n)),_)))) : Nat}
  %P.assoc(Q.read(b,i,ks,f(1n)),Q.read(b,i,ks,f(4n)),Nat.add(z,0n)) :
    {end == Nat.mul(2n,Nat.add(a,_)) : Nat}
  regroup(a,y,z)

# Extend the three values constantly along the translating involution.
# Now each pair sums to twice its value on the cut.
def field(t: Nat) -> S.Vector:
  match t:
    case 3n: X.entry(0n)
    case 4n: X.entry(1n)
    case j: X.entry(j)

def twice() -> S.Vector: L.mix(L.Scale{B.encode(2n)},T.direct(X.sum()),[])
def values() -> {L.view(T.direct(grouped(~field))) == L.view(twice()) : S.Vector}: {==}

def reduced(+b: Bool,+i: Nat,+ks: J.Steps) ->
  {T.value(b,i,ks,grouped(~field)) == Nat.mul(2n,T.value(b,i,ks,X.sum())) : Nat}:
  +x = T.direct(grouped(~field))
  +y = twice()
  +u = J.run(ks,x)
  +v = J.run(ks,y)
  +r = Nat.mul(2n,T.value(b,i,ks,X.sum()))
  %L.at(b,u,i) : {_ == r : Nat}
  %Equal.sym(S.Vector,L.view(u),L.view(v),L.run_eq(ks,x,y,values())) : {L.rail(b,S.at(_,i)) == r : Nat}
  %Equal.sym(Nat,L.rail(b,S.at(L.view(v),i)),L.rail(b,S.at(v,i)),L.at(b,v,i)) : {_ == r : Nat}
  L.image(L.Scale{B.encode(2n)},b,i,ks,T.direct(X.sum()),[])

def original(+b: Bool,+i: Nat,+ks: J.Steps) ->
  {T.value(b,i,ks,X.sum()) == total(~field,i,ks,b,R.range(5n)) : Nat}:
  +x = T.value(b,i,ks,X.sum())
  +y = total(~field,i,ks,b,R.range(5n))
  C.cancel(x,y,0n,
    %A.flip(2n,x) : {_ == Nat.mul(y,2n) : Nat}
    %A.flip(2n,y) : {Nat.mul(2n,x) == _ : Nat}
    %reduced(b,i,ks) : {_ == Nat.mul(2n,y) : Nat}
    unfold(~field,b,i,ks))

# Unequal values on the two sides distinguish the full orbit sum
# from simply duplicating a representative.
def trial(t: Nat) -> S.Vector: [X.pos(t)]
def matches() -> Bool:
  Nat.is_eq(total(~trial,0n,[],False{},R.range(5n)),10n) &&
    Nat.is_eq(T.value(False{},0n,[],grouped(~trial)),20n) &&
    Nat.is_eq(total(~field,0n,[],False{},R.range(5n)),9n) &&
    Nat.is_eq(T.value(False{},0n,[],grouped(~field)),18n) &&
    Nat.is_eq(total(~field,0n,[X.action(2n)],True{},R.range(5n)),20n)
