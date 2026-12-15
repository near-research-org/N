import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../math/products.bend as A
import ./branch_sum.bend as S
import ./class_chain.bend as T
import ./class_slice.bend as G
import ./combine.bend as C
import ./inverses.bend as U
import ./jet_chain.bend as J
import ./matrix_linear.bend as L
import ./reindex.bend as R
import ./tuple.bend as V

# Number layers from the inside out. Each layer can have a different
# domain, action and common denominator.
def plan(~den: Nat -> Nat,~pts: Nat -> C.Points,n: Nat) -> C.Plan:
  match n:
    case 0n: []
    case 1n++j: C.Cut{den(j),pts(j)} <> plan(~den,~pts,j)
def top(~pts: Nat -> C.Points,n: Nat) -> C.Points:
  match n:
    case 0n: []
    case 1n+j: pts(j)
def part(~den: Nat -> Nat,~pts: Nat -> C.Points,n: Nat,xs: C.Points) -> C.Plan:
  match n:
    case 0n: []
    case 1n++j: C.Cut{den(j),xs} <> plan(~den,~pts,j)
def full(~den: Nat -> Nat,~pts: Nat -> C.Points,+n: Nat) ->
  {part(~den,~pts,n,top(~pts,n)) == plan(~den,~pts,n) : C.Plan}:
  match n:
    case 0n: {==}
    case 1n+j: {==}

def axes(~dom: Nat -> R.Labels,n: Nat,ps: C.Points) -> C.Points:
  match n:
    case 0n: ps
    case 1n++j: axes(~dom,j,V.box(dom(j)) <> ps)
def stick(~dom: Nat -> R.Labels,+n: Nat,+ps: C.Points,+tail: C.Points) ->
  {V.append(axes(~dom,n,ps),tail) == axes(~dom,n,V.append(ps,tail)) : C.Points}:
  match n:
    case 0n: {==}
    case 1n++j: stick(~dom,j,V.box(dom(j)) <> ps,tail)

def target(~f: R.Labels -> S.Vector,~den: Nat -> Nat,~pts: Nat -> C.Points,~dom: Nat -> R.Labels,
           +v: V.Test,n: Nat,xs: C.Points,ps: C.Points) -> Nat:
  match n:
    case 0n: V.read(~f,v,ps,[])
    case 1n++j:
      Nat.mul(C.product(plan(~den,~pts,j)),V.charge(~f,v,den(j),axes(~dom,j,[]),xs,ps,[]))

# Only the requested prefix needs certificates. Each local proof
# applies to arbitrary surrounding points and fixed labels.
def passes(~ok: Nat -> Bool,n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n++j: ok(j) && passes(~ok,j)
def top_ok(~ok: Nat -> Bool,+j: Nat,h: {passes(~ok,1n+j) == True{} : Bool}) ->
  {ok(j) == True{} : Bool}:
  U.both(ok(j),passes(~ok,j),h,{ok(j) == True{} : Bool},x => _ => x)
def prior(~ok: Nat -> Bool,+j: Nat,h: {passes(~ok,1n+j) == True{} : Bool}) ->
  {passes(~ok,j) == True{} : Bool}:
  U.both(ok(j),passes(~ok,j),h,{passes(~ok,j) == True{} : Bool},_ => y => y)

def all(~f: R.Labels -> S.Vector,~den: Nat -> Nat,~pts: Nat -> C.Points,~dom: Nat -> R.Labels,
        ~ok: Nat -> Bool,
        ~good: @+j:Nat -> @+v:V.Test -> @+ps:C.Points -> @+ys:R.Labels -> {ok(j) == True{} : Bool} ->
          V.Law(~f,den(j),pts(j),dom(j),v,ps,ys),
        +v: V.Test,+n: Nat,+ps: C.Points,+h: {passes(~ok,n) == True{} : Bool}) ->
  {target(~f,~den,~pts,~dom,v,n,top(~pts,n),ps) ==
    Nat.mul(C.product(plan(~den,~pts,n)),V.read(~f,v,axes(~dom,n,ps),[])) : Nat}:
  match n:
    case 0n:
      +x = V.read(~f,v,ps,[])
      Equal.sym(Nat,Nat.add(x,0n),x,P.zero(x))
    case 1n++j:
      +q = C.product(plan(~den,~pts,j))
      +d = den(j)
      +z = V.read(~f,v,axes(~dom,1n+j,ps),[])
      +l = target(~f,~den,~pts,~dom,v,1n+j,pts(j),ps)
      %Equal.sym(Nat,Nat.mul(Nat.mul(d,q),z),Nat.mul(d,Nat.mul(q,z)),A.assoc(d,q,z)) : {l == _ : Nat}
      %A.swap(q,d,z) : {l == _ : Nat}
      %stick(~dom,j,[],V.box(dom(j)) <> ps) : {l == Nat.mul(q,Nat.mul(d,V.read(~f,v,_,[]))) : Nat}
      %V.extend(~f,~den,~pts,~dom,~ok,~good,j,v,ps,axes(~dom,j,[]),[],top_ok(~ok,j,h)) : {l == Nat.mul(q,_) : Nat}
      {==}

def partial(~f: R.Labels -> S.Vector,~den: Nat -> Nat,~pts: Nat -> C.Points,~dom: Nat -> R.Labels,
            ~ok: Nat -> Bool,
            ~good: @+j:Nat -> @+v:V.Test -> @+ps:C.Points -> @+ys:R.Labels -> {ok(j) == True{} : Bool} ->
              V.Law(~f,den(j),pts(j),dom(j),v,ps,ys),
            +n: Nat,+xs: C.Points,+ps: C.Points,+b: Bool,+i: Nat,+ks: J.Steps,+h: {passes(~ok,n) == True{} : Bool}) ->
  {T.value(b,i,ks,C.build(~(V.leaf(~f)),part(~den,~pts,n,xs),True{},ps)) ==
    target(~f,~den,~pts,~dom,V.See{b,i,ks},n,xs,ps) : Nat}:
  match n:
    case 0n:
      +v = V.vector(~f,ps,[])
      +z = V.read(~f,V.See{b,i,ks},ps,[])
      %P.zero(z) : {T.value(b,i,ks,T.Seed{B.encode(1n),v}) == _ : Nat}
      L.image(L.Scale{B.encode(1n)},b,i,ks,v,[])
    case 1n++j:
      match xs:
        case Nil{}:
          +q = C.product(plan(~den,~pts,j))
          %Equal.sym(Nat,Nat.mul(q,0n),0n,A.zero(q)) : {T.value(b,i,ks,T.Empty{}) == _ : Nat}
          G.empty(b,i,ks)
        case +x <> +tail:
          +v: V.Test = V.See{b,i,ks}
          +d = den(j)
          +w = C.weight(d,x)
          +a = B.value(w)
          +ls = plan(~den,~pts,j)
          +q = C.product(ls)
          +u = C.build(~(V.leaf(~f)),ls,True{},x <> ps)
          +y = C.build(~(V.leaf(~f)),C.Cut{d,tail} <> ls,True{},ps)
          +z = V.read(~f,v,V.append(axes(~dom,j,[]),x <> ps),[])
          +m = V.charge(~f,v,d,axes(~dom,j,[]),tail,ps,[])
          +l = T.value(b,i,ks,T.Sum{C.apply(True{},w,u),y})
          %Equal.sym(Nat,Nat.mul(q,Nat.add(Nat.mul(a,z),m)),Nat.add(Nat.mul(q,Nat.mul(a,z)),Nat.mul(q,m)),
            P.add_right(q,Nat.mul(a,z),m)) : {l == _ : Nat}
          %A.swap(a,q,z) : {l == Nat.add(_,Nat.mul(q,m)) : Nat}
          %partial(~f,~den,~pts,~dom,~ok,~good,1n+j,tail,ps,b,i,ks,h) : {l == Nat.add(Nat.mul(a,Nat.mul(q,z)),_) : Nat}
          %Equal.sym(C.Points,V.append(axes(~dom,j,[]),x <> ps),axes(~dom,j,x <> ps),stick(~dom,j,[],x <> ps)) :
            {l == Nat.add(Nat.mul(a,Nat.mul(q,V.read(~f,v,_,[]))),T.value(b,i,ks,y)) : Nat}
          %all(~f,~den,~pts,~dom,~ok,~good,v,j,x <> ps,prior(~ok,j,h)) : {l == Nat.add(Nat.mul(a,_),T.value(b,i,ks,y)) : Nat}
          %partial(~f,~den,~pts,~dom,~ok,~good,j,top(~pts,j),x <> ps,b,i,ks,prior(~ok,j,h)) :
            {l == Nat.add(Nat.mul(a,_),T.value(b,i,ks,y)) : Nat}
          %Equal.sym(C.Plan,part(~den,~pts,j,top(~pts,j)),ls,full(~den,~pts,j)) :
            {l == Nat.add(Nat.mul(a,T.value(b,i,ks,C.build(~(V.leaf(~f)),_,True{},x <> ps))),T.value(b,i,ks,y)) : Nat}
          C.join(b,i,ks,True{},w,u,y)

# The ordinary sum enumerates all tuples of domain labels.
# The flat tree has one leaf per tuple of cut points.
def ordinary(~f: R.Labels -> S.Vector,~dom: Nat -> R.Labels,n: Nat) -> S.Vector:
  V.vector(~f,axes(~dom,n,[]),[])
def unfold(~f: R.Labels -> S.Vector,~den: Nat -> Nat,~pts: Nat -> C.Points,~dom: Nat -> R.Labels,
           ~ok: Nat -> Bool,
           ~good: @+j:Nat -> @+v:V.Test -> @+ps:C.Points -> @+ys:R.Labels -> {ok(j) == True{} : Bool} ->
             V.Law(~f,den(j),pts(j),dom(j),v,ps,ys),
           +n: Nat,+b: Bool,+i: Nat,+ks: J.Steps,+h: {passes(~ok,n) == True{} : Bool}) ->
  {T.value(b,i,ks,C.flat(~(V.leaf(~f)),plan(~den,~pts,n))) ==
    Nat.mul(C.product(plan(~den,~pts,n)),V.read(~f,V.See{b,i,ks},axes(~dom,n,[]),[])) : Nat}:
  +v: V.Test = V.See{b,i,ks}
  +ls = plan(~den,~pts,n)
  +l = T.value(b,i,ks,C.flat(~(V.leaf(~f)),ls))
  %all(~f,~den,~pts,~dom,~ok,~good,v,n,[],h) : {l == _ : Nat}
  %full(~den,~pts,n) :
    {T.value(b,i,ks,C.flat(~(V.leaf(~f)),_)) == target(~f,~den,~pts,~dom,v,n,top(~pts,n),[]) : Nat}
  partial(~f,~den,~pts,~dom,~ok,~good,n,top(~pts,n),[],b,i,ks,h)
