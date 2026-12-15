import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/rational.bend as Q
import ../math/product_log.bend as L
import ../volume/mixed.bend as G
import ../volume/eliminate.bend as E
import ../volume/lattice.bend as V
import ./height.bend as H
import ./normalize.bend as N
import ./places.bend as Z
import ./recombine.bend as R
import ./local_index.bend as I

# Rational coordinates in an orthonormal basis. The lift tested
# for integrality is also the one used for the mixed determinant.
def gram(+cs: G.Matrix,+u: G.Matrix) -> G.Matrix:
  +ys = G.pairs(u,cs)
  G.pairs(ys,ys)

def Link(+d: Nat,+r: Nat,+w: Nat,x: Z.Place,cs: G.Matrix,+u: G.Matrix) -> Type:
  R.Link(x,R.change(d,r,w,u),R.change(d,r,w,u),V.det(d,gram(cs,u)),r,w)

def cost(d: Nat,r: Nat,w: Nat,u: G.Matrix) -> Nat: Nat.mul(w,V.exponent(r,V.det(d,u)))

def gram_checks(+d: Nat,+r: Nat,+w: Nat,+x: Z.Place,+u: G.Matrix,+g: G.Matrix) -> Type:
  ({V.valid(g,r,d,d) == True{} : Bool} &
   ({Q.zero_test(V.det(d,g)) == False{} : Bool} &
    R.Link(x,R.change(d,r,w,u),R.change(d,r,w,u),V.det(d,g),r,w)))

def Input(+d: Nat,+r: Nat,+w: Nat,+x: Z.Place,+cs: G.Matrix,+u: G.Matrix,k: Nat) -> Type:
  (V.Solution(r,d,cs,u,k) &
   ({Z.fee(x) == cost(d,r,w,u) : Nat} & (M.Le(1n,w) & gram_checks(d,r,w,x,u,gram(cs,u)))))

def loss(+d: Nat,+r: Nat,+w: Nat,+u: G.Matrix,+e: Nat,eq: {e == cost(d,r,w,u) : Nat}) ->
  R.loss(R.change(d,r,w,u),e):
  +c = cost(d,r,w,u)
  +v = R.power(V.det(d,u),r,w)
  %Equal.sym(Nat,e,c,eq) : M.Le(c,Nat.add(v,_))
  M.widen(c,c,v,M.same(c))

def site(+d: Nat,+r: Nat,+w: Nat,+x: Z.Place,+cs: G.Matrix,+u: G.Matrix,
         data: V.Integral(gram(cs,u),r,d,d),pos: M.Le(1n,w),
         nz: {Q.zero_test(V.det(d,gram(cs,u))) == False{} : Bool},
         fee: {Z.fee(x) == cost(d,r,w,u) : Nat},link: Link(d,r,w,x,cs,u)) -> R.AtSite(d,x,r,w):
  (shape,entries) = data
  +a = R.change(d,r,w,u)
  (a,a,gram(cs,u),((shape,pos),(entries,(nz,
    %Equal.sym(Nat,Z.fee(x),cost(d,r,w,u),fee) :
      (R.loss(a,_) & (R.loss(a,_) & Link(d,r,w,x,cs,u)))
    (loss(d,r,w,u,cost(d,r,w,u),{==}),(loss(d,r,w,u,cost(d,r,w,u),{==}),link))))))

def Paid(+d: Nat,+r: Nat,+w: Nat,+x: Z.Place,h: Nat,b: Nat) -> Type:
  (R.AtSite(d,x,r,w) & M.Le(Z.fee(x),I.cost(h,w,b)))

def paid(+d: Nat,+r: Nat,+w: Nat,+x: Z.Place,+h: Nat,+b: Nat,+cs: G.Matrix,+u: G.Matrix,
         data: Input(d,r,w,x,cs,u,Nat.mul(h,b))) -> Paid(d,r,w,x,h,b):
  (cert,rest) = data
  (_,parts) = cert
  (_,results) = parts
  (_,price) = results
  (_,index) = price
  (fee,more) = rest
  (pos,checks) = more
  (valid,last) = checks
  (nz,link) = last
  P.duplicate(Z.fee(x),cost(d,r,w,u),fee,Paid(d,r,w,x,h,b),a => c =>
    (site(d,r,w,x,cs,u,V.entries(gram(cs,u),r,d,d,valid),pos,nz,a,link),
     %Equal.sym(Nat,Z.fee(x),cost(d,r,w,u),c) : M.Le(_,I.cost(h,w,b))
     I.weighted(h,w,b,V.exponent(r,V.det(d,u)),index)))

def Sources(+d: Nat,+i: Nat,+t: Nat,xs: N.Plan,rows: H.Rows,+cs: G.Matrix,+h: Nat,+v: Nat) -> Type:
  match xs rows:
    case Nil{} Nil{}: {0n == 0n : Nat}
    case N.At{+r,a,_} <> tail x <> rest:
      (Input(d,r,L.reading(i,2n+r),x,cs,E.run(r,d,cs),Nat.mul(h,I.cap(t,v,a))) &
       Sources(d,i,t,tail,rest,cs,h,v))
    case _ _: {False{} == True{} : Bool}

def Priced(+d: Nat,+i: Nat,t: Nat,+xs: N.Plan,+rows: H.Rows,h: Nat,v: Nat) -> Type:
  (R.Indexed(d,N.sites(i,xs),rows) & I.Checks(i,t,xs,rows,h,v))

def join(+d: Nat,+i: Nat,+t: Nat,+r: Nat,+a: Nat,+b: Nat,+xs: N.Plan,+x: Z.Place,
         +rows: H.Rows,+h: Nat,+v: Nat,
         first: Paid(d,r,L.reading(i,2n+r),x,h,I.cap(t,v,a)),
         later: Priced(d,i,t,xs,rows,h,v)) -> Priced(d,i,t,N.At{r,a,b} <> xs,x <> rows,h,v):
  (site0,fee) = first
  (mixed,fees) = later
  ((site0,mixed),(fee,fees))

def family(+d: Nat,+i: Nat,+t: Nat,+xs: N.Plan,+rows: H.Rows,+cs: G.Matrix,+h: Nat,+v: Nat,
           data: Sources(d,i,t,xs,rows,cs,h,v)) -> Priced(d,i,t,xs,rows,h,v):
  match xs rows:
    case Nil{} Nil{}: ({==},{==})
    case Nil{} +x <> +rest: M.impossible(Priced(d,i,t,[],x <> rest,h,v),data)
    case N.At{+r,+a,+b} <> +tail Nil{}:
      M.impossible(Priced(d,i,t,N.At{r,a,b} <> tail,[],h,v),data)
    case N.At{+r,+a,+b} <> +tail +x <> +rest:
      (one,later) = data
      join(d,i,t,r,a,b,tail,x,rest,h,v,
        paid(d,r,L.reading(i,2n+r),x,h,I.cap(t,v,a),cs,E.run(r,d,cs),one),
        family(d,i,t,tail,rest,cs,h,v,later))

# Use one equality for the entire Gram matrix. Validation, determinant
# and local order then share one normalized representative.
def assemble(+d: Nat,+r: Nat,+w: Nat,+x: Z.Place,+cs: G.Matrix,+u: G.Matrix,+k: Nat,+g: G.Matrix,
             solved: V.Solution(r,d,cs,u,k),fee: {Z.fee(x) == cost(d,r,w,u) : Nat},pos: M.Le(1n,w),
             eq: {gram(cs,u) == g : G.Matrix},data: gram_checks(d,r,w,x,u,g)) ->
  Input(d,r,w,x,cs,u,k):
  (solved,(fee,(pos,%Equal.sym(G.Matrix,gram(cs,u),g,eq) : gram_checks(d,r,w,x,u,_) data)))

def cons(+d: Nat,+i: Nat,+t: Nat,+r: Nat,+a: Nat,+b: Nat,+xs: N.Plan,+x: Z.Place,
         +rows: H.Rows,+cs: G.Matrix,+h: Nat,+v: Nat,+w: Nat,+u: G.Matrix,
         weight: {L.reading(i,2n+r) == w : Nat},matrix: {E.run(r,d,cs) == u : G.Matrix},
         first: Input(d,r,w,x,cs,u,Nat.mul(h,I.cap(t,v,a))),
         tail: Sources(d,i,t,xs,rows,cs,h,v)) ->
  Sources(d,i,t,N.At{r,a,b} <> xs,x <> rows,cs,h,v):
  +m = Nat.mul(h,I.cap(t,v,a))
  (%Equal.sym(Nat,L.reading(i,2n+r),w,weight) : Input(d,r,_,x,cs,E.run(r,d,cs),m)
   %Equal.sym(G.Matrix,E.run(r,d,cs),u,matrix) : Input(d,r,w,x,cs,_,m) first,tail)
