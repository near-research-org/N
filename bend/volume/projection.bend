import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ./gram.bend as G
import ./ramify.bend as R

# Norm squared on the inverse image and its orthogonal complement.
type Parts is Data:
  Slice{on: Nat,off: Nat}

def used(x: Parts) -> Nat:
  match x:
    case Slice{on,_}: on

def total(x: Parts) -> Nat:
  match x:
    case Slice{on,off}: Nat.add(on,off)

def contract(+x: Parts) -> M.Le(used(x),total(x)):
  match x:
    case Slice{+on,+off}: M.append(on,off)

# On the inverse image, the good component lands in F. The part
# rejected by BOTH commuting projections was counted twice.
def Split(image: Nat,f: Parts,a: Parts,b: Parts,common: Nat) -> Type:
  {Nat.add(image,common) == Nat.add(used(f),Nat.add(used(a),used(b))) : Nat}

def rejected(a: Parts,b: Parts) -> Nat: Nat.add(total(a),total(b))

def project(+image: Nat,+f: Parts,+a: Parts,+b: Parts,+common: Nat,+j: Nat,
            norm: Split(image,f,a,b,common),overlap: M.Le(total(f),j)) ->
  M.Le(image,Nat.add(j,rejected(a,b))):
  +u = Nat.add(used(a),used(b))
  +y = Nat.add(j,rejected(a,b))
  M.trans(image,Nat.add(image,common),y,M.append(image,common),
    %Equal.sym(Nat,Nat.add(image,common),Nat.add(used(f),u),norm) : M.Le(_,y)
    M.sum(used(f),j,u,rejected(a,b),M.trans(used(f),total(f),j,contract(f),overlap),
      M.sum(used(a),total(a),used(b),total(b),contract(a),contract(b))))

def loss(cols: G.Columns,a: Parts,b: Parts,maps: R.Steps,cap: Nat) -> Nat:
  Nat.add(rejected(a,b),Nat.add(G.cost(cols),R.cost(maps,cap)))

def combine(+k: Nat,+start: Nat,+image: Nat,+j: Nat,+g: Nat,+bad: Nat,+change: Nat,
            maps: M.Le(k,Nat.add(start,change)),
            gram: M.Le(start,Nat.add(image,g)),
            proj: M.Le(image,Nat.add(j,bad))) ->
  M.Le(k,Nat.add(j,Nat.add(bad,Nat.add(g,change)))):
  +b = Nat.add(j,bad)
  +c = Nat.add(g,change)
  +z = Nat.add(j,Nat.add(bad,c))
  M.trans(k,Nat.add(start,change),z,maps,
    M.trans(Nat.add(start,change),Nat.add(Nat.add(image,g),change),z,
      M.sum(start,Nat.add(image,g),change,change,gram,M.same(change)),
      %Equal.sym(Nat,Nat.add(Nat.add(image,g),change),Nat.add(image,c),P.assoc(image,g,change)) :
        M.Le(_,z)
      %P.assoc(j,bad,c) : M.Le(Nat.add(image,c),_)
      M.sum(image,b,c,c,proj,M.same(c))))

# k is the final scaled rank sum and j is the frame's doubled overlap.
# This supplies the compression argument of compression.mean.
def prove(+k: Nat,+j: Nat,+start: Nat,+image: Nat,+cols: G.Columns,+n: Nat,
          +f: Parts,+a: Parts,+b: Parts,+common: Nat,+extra: Nat,+maps: R.Steps,+cap: Nat,
          pos: M.Le(1n,n),bounds: G.Fits(cols,n),trace: G.Trace(cols,n,start,image),
          norm: Split(image,f,a,b,common),overlap: {Nat.add(total(f),extra) == j : Nat},
          path: R.Path(maps,start,k,cap)) ->
  M.Le(k,Nat.add(j,loss(cols,a,b,maps,cap))):
  combine(k,start,image,j,G.cost(cols),rejected(a,b),R.cost(maps,cap),
    R.bound(maps,start,k,cap,path),G.rank(cols,n,start,image,pos,bounds,trace),
    project(image,f,a,b,common,j,norm,
      %overlap : M.Le(total(f),_)
      M.append(total(f),extra)))

def empty() -> Parts: Slice{0n,0n}

# A central projection is charged by its signed trace. Its Bessel
# and complement terms can use the same weighted column calculation.
def Receipt(+cols: G.Columns,+n: Nat,amount: Nat) -> Type:
  (M.Le(1n,n) & (G.Fits(cols,n) & G.Trace(cols,n,amount,0n)))

def paid(+cols: G.Columns,+n: Nat,+amount: Nat,h: Receipt(cols,n,amount)) ->
  M.Le(amount,G.cost(cols)):
  (p,both) = h
  (bounds,trace) = both
  G.rank(cols,n,amount,0n,p,bounds,trace)

def allowance(g: G.Columns,a: G.Columns,b: G.Columns,maps: R.Steps,cap: Nat) -> Nat:
  Nat.add(Nat.add(G.cost(a),G.cost(b)),Nat.add(G.cost(g),R.cost(maps,cap)))

def charge(+k: Nat,+j: Nat,+g: G.Columns,+a: Parts,+b: Parts,+maps: R.Steps,+cap: Nat,
           +left: G.Columns,+right: G.Columns,
           first: M.Le(total(a),G.cost(left)),second: M.Le(total(b),G.cost(right)),
           proof: M.Le(k,Nat.add(j,loss(g,a,b,maps,cap)))) ->
  M.Le(k,Nat.add(j,allowance(g,left,right,maps,cap))):
  +l = G.cost(left)
  +r = G.cost(right)
  +u = Nat.add(G.cost(g),R.cost(maps,cap))
  M.trans(k,Nat.add(j,loss(g,a,b,maps,cap)),Nat.add(j,allowance(g,left,right,maps,cap)),proof,
    M.sum(j,j,loss(g,a,b,maps,cap),allowance(g,left,right,maps,cap),M.same(j),
      M.sum(rejected(a,b),Nat.add(l,r),u,u,
        M.sum(total(a),l,total(b),r,first,second),
        M.same(u))))

def single(+w: B.Bits,+p: G.Paired,+n: B.Bits,+amount: B.Bits,
           pos: {O.le(B.encode(1n),n) == True{} : Bool},
           norms: G.Test(p,n),eq: G.Binary(G.Term{w,p,G.End{}},n,amount,B.End{})) ->
  M.Le(B.value(amount),G.cost(G.Term{w,p,G.End{}})):
  paid(G.Term{w,p,G.End{}},B.value(n),B.value(amount),
    (%O.le_ok(B.encode(1n),n) : {_ == True{} : Bool} pos,
      ((G.ball(p,n,norms),{==}),G.checked(G.Term{w,p,G.End{}},n,amount,B.End{},eq))))
