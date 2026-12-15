import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/power_log.bend as D
import ../math/products.bend as A
import ../math/product_log.bend as Log
import ../volume/field_gram.bend as F
import ../volume/lattice.bend as V
import ../volume/mixed.bend as G
import ../volume/power_basis.bend as B
import ../volume/power_lattice.bend as L
import ./field_lifts.bend as J
import ./group.bend as Group
import ./local_index.bend as I
import ./normalize.bend as N
import ./places.bend as Z
import ./recombine.bend as R

# Sum the actual indices before applying the weight at this prime.
# The two conjugate families have separate integer budgets.
def index(f: B.Row,+d: Nat,cs: F.Family,+r: Nat,v: L.View) -> Nat:
  V.exponent(r,V.det(d,L.run(f,r,v,d,cs)))

def total(+f: B.Row,+d: Nat,+cs: F.Family,+r: Nat,vs: J.Views) -> Nat:
  match vs:
    case Nil{}: 0n
    case v <> tail: Nat.add(index(f,d,cs,r,v),total(f,d,cs,r,tail))

def Paid(+x: Z.Place,+w: Nat,a: Nat,b: Nat) -> Type:
  (R.OnePlace(x) & M.Le(Z.pair(x),Nat.add(Nat.mul(w,a),Nat.mul(w,b))))

def receipt(+f: B.Row,+d: Nat,+cs: J.Form,+r: Nat,+v: L.View,+w: Nat,+x: Z.Place,
            h: J.AtImage(f,d,cs,r,v,w,x)) ->
  Paid(x,w,index(f,d,J.left(cs),r,v),index(f,d,J.right(cs),r,v)):
  (+u,one) = h
  (+y,two) = one
  (+j,three) = two
  (_,four) = three
  (a,five) = four
  (_,first) = a
  (left,_) = first
  (b,six) = five
  (_,second) = b
  (right,_) = second
  (_,seven) = six
  (_,pair) = seven
  (fee,eq) = pair
  +m = L.run(f,r,v,d,J.left(cs))
  +n = L.run(f,r,v,d,J.right(cs))
  +c = J.charge(d,r,w,u,y)
  %Equal.sym(G.Matrix,m,u,left) : (R.OnePlace(x) & M.Le(Z.pair(x),J.charge(d,r,w,_,n)))
  %Equal.sym(G.Matrix,n,y,right) : (R.OnePlace(x) & M.Le(Z.pair(x),J.charge(d,r,w,u,_)))
  P.duplicate(Z.pair(x),c,fee,Paid(x,w,V.exponent(r,V.det(d,u)),V.exponent(r,V.det(d,y))),
    copy => cost => (J.compare(x,c,w,j,copy,eq),%cost : M.Le(Z.pair(x),_) M.same(Z.pair(x))))

def Charges(+xs: List<&2,Z.Place>,+w: Nat,a: Nat,b: Nat) -> Type:
  (Z.Local(xs) & M.Le(Nat.add(Z.delta(xs),Z.delta(xs)),Nat.add(Nat.mul(w,a),Nat.mul(w,b))))

def join(+e: Nat,+s: Nat,+w: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,
         one: M.Le(Nat.add(e,e),Nat.add(Nat.mul(w,a),Nat.mul(w,b))),
         later: M.Le(Nat.add(s,s),Nat.add(Nat.mul(w,c),Nat.mul(w,d)))) ->
  M.Le(Nat.add(Nat.add(e,s),Nat.add(e,s)),Nat.add(Nat.mul(w,Nat.add(a,c)),Nat.mul(w,Nat.add(b,d)))):
  +x = Nat.mul(w,a)
  +y = Nat.mul(w,b)
  +z = Nat.mul(w,c)
  +t = Nat.mul(w,d)
  +u = Nat.add(Nat.add(e,e),Nat.add(s,s))
  %P.interchange(e,e,s,s) : M.Le(_,Nat.add(Nat.mul(w,Nat.add(a,c)),Nat.mul(w,Nat.add(b,d))))
  %Equal.sym(Nat,Nat.mul(w,Nat.add(a,c)),Nat.add(x,z),P.add_right(w,a,c)) :
    M.Le(u,Nat.add(_,Nat.mul(w,Nat.add(b,d))))
  %Equal.sym(Nat,Nat.mul(w,Nat.add(b,d)),Nat.add(y,t),P.add_right(w,b,d)) :
    M.Le(u,Nat.add(Nat.add(x,z),_))
  %P.interchange(x,y,z,t) : M.Le(u,_)
  M.sum(Nat.add(e,e),Nat.add(x,y),Nat.add(s,s),Nat.add(z,t),one,later)

def insert(+x: Z.Place,+tail: List<&2,Z.Place>,+w: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,
           one: Paid(x,w,a,b),more: Charges(tail,w,c,d)) ->
  Charges(x <> tail,w,Nat.add(a,c),Nat.add(b,d)):
  (local,fee) = one
  (done,later) = more
  ((local,done),join(Z.fee(x),Z.delta(tail),w,a,b,c,d,fee,later))

def charges(+f: B.Row,+d: Nat,+cs: J.Form,+r: Nat,+w: Nat,+vs: J.Views,+xs: List<&2,Z.Place>,
            h: J.Family(f,d,cs,r,w,vs,xs)) ->
  Charges(xs,w,total(f,d,J.left(cs),r,vs),total(f,d,J.right(cs),r,vs)):
  match vs xs:
    case Nil{} Nil{}: (h,M.zero(Nat.add(Nat.mul(w,0n),Nat.mul(w,0n))))
    case Nil{} +x <> +tail: M.impossible(Charges(x <> tail,w,0n,0n),h)
    case +v <> +later Nil{}:
      M.impossible(Charges([],w,total(f,d,J.left(cs),r,v <> later),total(f,d,J.right(cs),r,v <> later)),h)
    case +v <> +later +x <> +tail:
      (one,rest) = h
      insert(x,tail,w,index(f,d,J.left(cs),r,v),index(f,d,J.right(cs),r,v),
        total(f,d,J.left(cs),r,later),total(f,d,J.right(cs),r,later),
        receipt(f,d,cs,r,v,w,x,one),charges(f,d,cs,r,w,later,tail,rest))

def Limits(+h: Nat,+l: Nat,a: Nat,b: Nat) -> Type:
  &x:Nat -> &y:Nat ->
    ({a == x : Nat} & ({b == y : Nat} & (M.Le(x,Nat.mul(h,l)) & M.Le(y,Nat.mul(h,l)))))

def bound(+e: Nat,+h: Nat,+w: Nat,+l: Nat,+a: Nat,+b: Nat,
          charge: M.Le(Nat.add(e,e),Nat.add(Nat.mul(w,a),Nat.mul(w,b))),
          limits: Limits(h,l,a,b)) -> M.Le(e,I.cost(h,w,l)):
  (+x,one) = limits
  (+y,two) = one
  (ax,three) = two
  (by,proofs) = three
  (left,right) = proofs
  +c = I.cost(h,w,l)
  D.unscale(e,c,%P.twice(e) : M.Le(_,Nat.double(c))
    %P.twice(c) : M.Le(Nat.add(e,e),_)
    M.trans(Nat.add(e,e),Nat.add(Nat.mul(w,x),Nat.mul(w,y)),Nat.add(c,c),
      %ax : M.Le(Nat.add(e,e),Nat.add(Nat.mul(w,_),Nat.mul(w,y)))
      %by : M.Le(Nat.add(e,e),Nat.add(Nat.mul(w,a),Nat.mul(w,_))) charge,
      M.sum(Nat.mul(w,x),c,Nat.mul(w,y),c,I.weighted(h,w,l,x,left),I.weighted(h,w,l,y,right))))

def Room(+f: B.Row,+d: Nat,+cs: J.Form,+t: Nat,plan: N.Plan,vs: J.Schedule,+h: Nat,+v: Nat) -> Type:
  match plan vs:
    case Nil{} Nil{}: {0n == 0n : Nat}
    case N.At{+r,a,_} <> tail +views <> rest:
      (Limits(h,I.cap(t,v,a),total(f,d,J.left(cs),r,views),total(f,d,J.right(cs),r,views)) &
       Room(f,d,cs,t,tail,rest,h,v))
    case _ _: {False{} == True{} : Bool}

def Priced(m: Nat,i: Nat,t: Nat,plan: N.Plan,+groups: Group.Groups,h: Nat,v: Nat) -> Type:
  (Group.Fits(m,groups) & I.Checks(i,t,plan,Group.totals(groups),h,v))

def cons(+m: Nat,+i: Nat,+t: Nat,+r: Nat,+x: Nat,+y: Nat,+plan: N.Plan,
         +xs: List<&2,Z.Place>,+groups: Group.Groups,+h: Nat,+v: Nat,+a: Nat,+b: Nat,
         degree: {List.length(&2,Z.Place,xs) == m : Nat},
         sums: Charges(xs,Log.reading(i,2n+r),a,b),limits: Limits(h,I.cap(t,v,x),a,b),
         later: Priced(m,i,t,plan,groups,h,v)) ->
  Priced(m,i,t,N.At{r,x,y} <> plan,xs <> groups,h,v):
  (local,fee) = sums
  (valid,checks) = later
  ((degree,(local,valid)),(bound(Z.delta(xs),h,Log.reading(i,2n+r),I.cap(t,v,x),a,b,fee,limits),checks))

def price(+f: B.Row,+d: Nat,+cs: J.Form,+i: Nat,+t: Nat,+plan: N.Plan,
          +vs: J.Schedule,+groups: Group.Groups,+h: Nat,+v: Nat,
          data: J.Sources(f,d,cs,N.sites(i,plan),vs,groups),room: Room(f,d,cs,t,plan,vs,h,v)) ->
  Priced(B.degree(f),i,t,plan,groups,h,v):
  match plan vs groups:
    case Nil{} Nil{} Nil{}: (data,room)
    case Nil{} Nil{} +xs <> +tail:
      M.impossible(Priced(B.degree(f),i,t,[],xs <> tail,h,v),data)
    case Nil{} _ <> _ _: M.impossible(Priced(B.degree(f),i,t,[],groups,h,v),data)
    case N.At{+r,+a,+b} <> +ps Nil{} _:
      M.impossible(Priced(B.degree(f),i,t,N.At{r,a,b} <> ps,groups,h,v),data)
    case N.At{+r,+a,+b} <> +ps _ <> _ Nil{}:
      M.impossible(Priced(B.degree(f),i,t,N.At{r,a,b} <> ps,[],h,v),data)
    case N.At{+r,+a,+b} <> +ps +views <> +more +xs <> +tail:
      (degree,proof) = data
      (_,parts) = proof
      (first,later) = parts
      (limits,next) = room
      cons(B.degree(f),i,t,r,a,b,ps,xs,tail,h,v,total(f,d,J.left(cs),r,views),total(f,d,J.right(cs),r,views),
        degree,charges(f,d,cs,r,Log.reading(i,2n+r),views,xs,first),limits,
        price(f,d,cs,i,t,ps,more,tail,h,v,later,next))

# Transport the previously verified pivot changes through the index.
# This keeps elimination out of determinant normalization.
def two(+f: B.Row,+d: Nat,+cs: F.Family,+r: Nat,+a: L.View,+b: L.View,
        +u: G.Matrix,+v: G.Matrix,+k: Nat,
        x: {L.run(f,r,a,d,cs) == u : G.Matrix},y: {L.run(f,r,b,d,cs) == v : G.Matrix},
        add: {Nat.add(V.exponent(r,V.det(d,u)),Nat.add(V.exponent(r,V.det(d,v)),0n)) == k : Nat}) ->
  {total(f,d,cs,r,[a,b]) == k : Nat}:
  %Equal.sym(G.Matrix,L.run(f,r,a,d,cs),u,x) :
    {Nat.add(V.exponent(r,V.det(d,_)),Nat.add(index(f,d,cs,r,b),0n)) == k : Nat}
  %Equal.sym(G.Matrix,L.run(f,r,b,d,cs),v,y) :
    {Nat.add(V.exponent(r,V.det(d,u)),Nat.add(V.exponent(r,V.det(d,_)),0n)) == k : Nat}
  add

def reject(+h: Nat,+a: Nat,+b: Nat,-T: Type,limits: Limits(h,0n,a,b),positive: {a == 1n : Nat}) -> T:
  (+x,one) = limits
  (_,two) = one
  (ax,three) = two
  (_,proofs) = three
  (left,_) = proofs
  M.impossible(T,%A.zero(h) : M.Le(1n,_) %positive : M.Le(_,Nat.mul(h,0n))
    %Equal.sym(Nat,a,x,ax) : M.Le(_,Nat.mul(h,0n)) left)
