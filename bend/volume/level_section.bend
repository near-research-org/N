import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/radix.bend as X
import ../math/place_digits.bend as G
import ../math/positive.bend as N
import ../math/rational.bend as Q
import ../math/reduce_again.bend as W
import ./combine.bend as C
import ./finite_image.bend as F
import ./inverses.bend as U
import ./lattice.bend as V
import ./level_image.bend as I
import ./level_plan.bend as L
import ./level_rank.bend as D
import ./paths.bend as Paths
import ./plan_bound.bend as H
import ./reindex.bend as R
import ./unique.bend as A

# A class depends only on the action of the reduced matrix. Any
# representative in its fibre will do, including noncanonical lifts.
def labels(xs: C.Points) -> R.Labels:
  match xs:
    case Nil{}: []
    case C.At{x,_,_} <> tail: x <> labels(tail)

def key(~action: Nat -> R.Labels -> Nat,p: B.Bits,j: Nat,w: X.Digits) -> Nat:
  action(j,X.reduced(p,w))

def fits(~action: Nat -> R.Labels -> Nat,+p: B.Bits,+j: Nat,+d: Nat,+x: Nat,+w: X.Digits) -> Bool:
  Nat.is_eq(X.width(w),d) && Nat.is_eq(key(~action,p,j,w),x)

def section(~matrix: Nat -> Nat -> X.Digits,~action: Nat -> R.Labels -> Nat,
            +p: B.Bits,+j: Nat,+d: Nat,xs: C.Points) -> Bool:
  match xs:
    case Nil{}: True{}
    case C.At{+x,_,_} <> tail: fits(~action,p,j,d,x,matrix(j,x)) && section(~matrix,~action,p,j,d,tail)

def decode(~action: Nat -> R.Labels -> Nat,p: B.Bits,j: Nat,d: Nat,c: Nat) -> Nat:
  action(j,X.unpack(p,d,B.encode(c)))

def read(~action: Nat -> R.Labels -> Nat,+p: B.Bits,+j: Nat,+d: Nat,+x: Nat,+w: X.Digits,
         h: {fits(~action,p,j,d,x,w) == True{} : Bool}) ->
  {decode(~action,p,j,d,X.code(p,w)) == x : Nat}:
  +a = key(~action,p,j,w)
  +z = B.encode(X.code(p,w))
  U.both(Nat.is_eq(X.width(w),d),Nat.is_eq(a,x),h,{action(j,X.unpack(p,d,z)) == x : Nat},
    dim => id =>
      %V.equal(X.width(w),d,dim) : {action(j,X.unpack(p,_,z)) == x : Nat}
      %Equal.sym(R.Labels,X.unpack(p,X.width(w),z),X.reduced(p,w),X.recover(p,w,z,P.encode(X.code(p,w)))) :
        {action(j,_) == x : Nat}
      V.equal(a,x,id))

def separate(~action: Nat -> R.Labels -> Nat,+p: B.Bits,+j: Nat,+d: Nat,
             +x: Nat,+y: Nat,+w: X.Digits,+v: X.Digits,
             a: {fits(~action,p,j,d,x,w) == True{} : Bool},
             b: {fits(~action,p,j,d,y,v) == True{} : Bool},
             h: {X.code(p,w) == X.code(p,v) : Nat}) -> {x == y : Nat}:
  %read(~action,p,j,d,x,w,a) : {_ == y : Nat}
  %read(~action,p,j,d,y,v,b) : {decode(~action,p,j,d,X.code(p,w)) == _ : Nat}
  Equal.cong(Nat,Nat,c => decode(~action,p,j,d,c),X.code(p,w),X.code(p,v),h)

def apart(+a: Nat,+b: Nat,+x: Nat,+y: Nat,+hit: Bool,e: {Nat.is_eq(a,b) == hit : Bool},
          neq: {Bool.not(Nat.is_eq(x,y)) == True{} : Bool},
          via: {a == b : Nat} -> {x == y : Nat}) -> {Bool.not(hit) == True{} : Bool}:
  match hit:
    case False{}: {==}
    case True{}:
      %Paths.self_eq(y) : {Bool.not(_) == True{} : Bool}
      %via(V.equal(a,b,e)) : {Bool.not(Nat.is_eq(_,y)) == True{} : Bool}
      neq

def join(+a: Bool,+b: Bool,x: {a == True{} : Bool},y: {b == True{} : Bool}) ->
  {(a && b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},x) : {(_ && b) == True{} : Bool}
  y

def neither(+a: Bool,+b: Bool,x: {Bool.not(a) == True{} : Bool},y: {Bool.not(b) == True{} : Bool}) ->
  {Bool.not(a || b) == True{} : Bool}:
  match a:
    case True{}: x
    case False{}: y

def fresh(~matrix: Nat -> Nat -> X.Digits,~action: Nat -> R.Labels -> Nat,
          +p: B.Bits,+j: Nat,+d: Nat,+x: Nat,+xs: C.Points,
          +a: {fits(~action,p,j,d,x,matrix(j,x)) == True{} : Bool},
          h: {section(~matrix,~action,p,j,d,xs) == True{} : Bool},
          outside: {Bool.not(R.has(x,labels(xs))) == True{} : Bool}) ->
  {Bool.not(R.has(X.code(p,matrix(j,x)),I.codes(~matrix,p,j,xs))) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case C.At{+y,_,_} <> +tail:
      +w = matrix(j,x)
      +v = matrix(j,y)
      +s = X.code(p,w)
      +t = X.code(p,v)
      +later = R.has(s,I.codes(~matrix,p,j,tail))
      +hit = Nat.is_eq(s,t)
      U.both(fits(~action,p,j,d,y,v),section(~matrix,~action,p,j,d,tail),h,
        {Bool.not(hit || later) == True{} : Bool},b => rest =>
        A.neither(Nat.is_eq(x,y),R.has(x,labels(tail)),outside,
          {Bool.not(hit || later) == True{} : Bool},l => r =>
          neither(hit,later,
            apart(s,t,x,y,hit,{==},l,eq => separate(~action,p,j,d,x,y,w,v,a,b,eq)),
            fresh(~matrix,~action,p,j,d,x,tail,a,rest,r))))

def unique(~matrix: Nat -> Nat -> X.Digits,~action: Nat -> R.Labels -> Nat,
           +p: B.Bits,+j: Nat,+d: Nat,+xs: C.Points,
           h: {section(~matrix,~action,p,j,d,xs) == True{} : Bool},
           src: {A.unique(labels(xs)) == True{} : Bool}) ->
  {A.unique(I.codes(~matrix,p,j,xs)) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case C.At{+x,_,_} <> +tail:
      +w = matrix(j,x)
      +s = X.code(p,w)
      +ys = I.codes(~matrix,p,j,tail)
      U.both(fits(~action,p,j,d,x,w),section(~matrix,~action,p,j,d,tail),h,
        {A.unique(s <> ys) == True{} : Bool},a => rest =>
        U.both(Bool.not(R.has(x,labels(tail))),A.unique(labels(tail)),src,
          {A.unique(s <> ys) == True{} : Bool},l => r =>
          M.twice(section(~matrix,~action,p,j,d,tail),rest,{A.unique(s <> ys) == True{} : Bool},
            now => more =>
            join(Bool.not(R.has(s,ys)),A.unique(ys),
              fresh(~matrix,~action,p,j,d,x,tail,a,now,l),
              unique(~matrix,~action,p,j,d,tail,more,r)))))

def shape(~matrix: Nat -> Nat -> X.Digits,~action: Nat -> R.Labels -> Nat,
          +p: B.Bits,+j: Nat,+d: Nat,+xs: C.Points,
          h: {section(~matrix,~action,p,j,d,xs) == True{} : Bool}) ->
  {I.shape(~matrix,j,d,xs) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case C.At{+x,_,_} <> +tail:
      +w = matrix(j,x)
      +dim = Nat.is_eq(X.width(w),d)
      +b = I.shape(~matrix,j,d,tail)
      U.both(fits(~action,p,j,d,x,w),section(~matrix,~action,p,j,d,tail),h,
        {(dim && b) == True{} : Bool},head => rest =>
        U.both(dim,Nat.is_eq(key(~action,p,j,w),x),head,{(dim && b) == True{} : Bool},
          a => _ => join(dim,b,a,shape(~matrix,~action,p,j,d,tail,rest))))

def image(~matrix: Nat -> Nat -> X.Digits,~action: Nat -> R.Labels -> Nat,
          +p: B.Bits,+j: Nat,+n: Nat,+xs: C.Points,
          +h: {section(~matrix,~action,p,j,D.square(n),xs) == True{} : Bool},
          src: {A.unique(labels(xs)) == True{} : Bool}) ->
  {I.check(~matrix,p,j,n,xs) == True{} : Bool}:
  +d = D.square(n)
  +ys = I.codes(~matrix,p,j,xs)
  join(I.shape(~matrix,j,d,xs),F.distinct(ys),
    shape(~matrix,~action,p,j,d,xs,h),
    A.distinct(ys,unique(~matrix,~action,p,j,d,xs,h,src)))

# For integer lifts, any observation of the two local matrices
# descends to the common reduction.
def local(~observe: Nat -> R.Labels -> R.Labels -> Nat,~a: B.Bits,~b: B.Bits,
          j: Nat,xs: R.Labels) -> Nat:
  +ys = xs
  observe(j,W.lower(a,ys),W.lower(b,ys))

def descend(~observe: Nat -> R.Labels -> R.Labels -> Nat,~a: B.Bits,~b: B.Bits,
            +j: Nat,+f: Nat,+w: X.Digits) ->
  {key(~(local(~observe,~a,~b)),W.common(a,b,f),j,w) == observe(j,X.reduced(a,w),X.reduced(b,w)) : Nat}:
  +q = X.reduced(W.common(a,b,f),w)
  +z = observe(j,W.lower(a,q),W.lower(b,q))
  %W.left(a,b,f,w) : {z == observe(j,_,X.reduced(b,w)) : Nat}
  %W.right(a,b,f,w) : {z == observe(j,W.lower(a,q),_) : Nat}
  {==}

# Exactly the stages present in the plan must have sections.
def valid(~matrix: Nat -> Nat -> X.Digits,~action: Nat -> R.Labels -> Nat,
          +p: B.Bits,+r: Nat,+t: Nat,ls: C.Plan) -> Bool:
  match ls:
    case Nil{}: True{}
    case C.Cut{_,+xs} <> +tail:
      +j = H.depth(tail)
      section(~matrix,~action,p,j,D.square(D.rank(r,t,j)),xs) &&
        (A.unique(labels(xs)) && valid(~matrix,~action,p,r,t,tail))

def plan(~matrix: Nat -> Nat -> X.Digits,~action: Nat -> R.Labels -> Nat,
         +p: B.Bits,+r: Nat,+t: Nat,+ls: C.Plan,h: {valid(~matrix,~action,p,r,t,ls) == True{} : Bool}) ->
  {L.check(~matrix,p,r,t,ls) == True{} : Bool}:
  match ls:
    case Nil{}: {==}
    case C.Cut{_,+xs} <> +tail:
      +j = H.depth(tail)
      +n = D.rank(r,t,j)
      +a = I.check(~matrix,p,j,n,xs)
      +b = L.check(~matrix,p,r,t,tail)
      +u = A.unique(labels(xs))
      +v = valid(~matrix,~action,p,r,t,tail)
      U.both(section(~matrix,~action,p,j,D.square(n),xs),u && v,h,{(a && b) == True{} : Bool},
        one => rest => U.both(u,v,rest,{(a && b) == True{} : Bool},
          fresh => later => join(a,b,image(~matrix,~action,p,j,n,xs,one,fresh),
            plan(~matrix,~action,p,r,t,tail,later))))

# Local entries at repeated places can be independent even if their
# residue fields have the same size. Read every position separately.
def places(~observe: Nat -> G.Rows -> Nat,~a: B.Bits,~b: B.Bits,~f: Nat,j: Nat,xs: R.Labels) -> Nat:
  observe(j,G.decode(a,b,f,xs))

def product(~observe: Nat -> G.Rows -> Nat,~a: B.Bits,~b: B.Bits,~f: Nat,
            +j: Nat,+m: G.Matrix,h: G.Shape(f,m)) ->
  {key(~(places(~observe,~a,~b,~f)),N.power(Q.combine(a,b),f),j,G.encode(a,b,m)) ==
    observe(j,G.original(a,b,m)) : Nat}:
  +xs = X.reduced(N.power(Q.combine(a,b),f),G.encode(a,b,m))
  Equal.cong(G.Rows,Nat,ys => observe(j,ys),G.decode(a,b,f,xs),G.original(a,b,m),G.recover_all(a,b,f,m,h))
