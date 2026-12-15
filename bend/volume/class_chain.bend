import Base
import ../adder/binary.bend as B
import ../adder/peak.bend as Peak
import ../adder/order.bend as O
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/products.bend as A
import ./branch_sum.bend as S
import ./jet_chain.bend as J
import ./matrix_linear.bend as L
import ./signed_sum.bend as D
import ./sign_orbit.bend as C

# A finite sum of class lifts can be evaluated before distributing
# each matrix over the partial sum. It can also be expanded into paths.
type Tree is Data:
  Empty{}
  Seed{w: B.Bits,v: S.Vector}
  Sum{a: Tree,b: Tree}
  Lift{k: J.Step,prev: Tree}

def direct(t: Tree) -> S.Vector:
  match t:
    case Empty{}: []
    case Seed{w,v}: L.mix(L.Scale{w},v,[])
    case Sum{a,b}: L.mix(L.Sum{},direct(a),direct(b))
    case Lift{J.Jet{_,m},x}: J.apply(m,direct(x))

# Walk backwards to the input. The accumulated suffix is applied
# in forward order by J.run. Each seed provides one path.
def emit(t: Tree,+ks: J.Steps,tail: J.Paths) -> J.Paths:
  match t:
    case Empty{}: tail
    case Seed{w,v}: J.PathAt{w,v,ks} <> tail
    case Sum{a,b}: emit(a,ks,emit(b,ks,tail))
    case Lift{k,x}: emit(x,k <> ks,tail)

def paths(t: Tree) -> J.Paths: emit(t,[],[])

def read(b: Bool,i: Nat,xs: J.Paths) -> Nat: L.rail(b,S.sum(i,J.terms(xs)))
def value(b: Bool,i: Nat,ks: J.Steps,t: Tree) -> Nat: L.rail(b,S.at(J.run(ks,direct(t)),i))

def relation(+b: Bool,+i: Nat,+t: Tree,+ks: J.Steps,+tail: J.Paths) ->
  {read(b,i,emit(t,ks,tail)) == Nat.add(value(b,i,ks,t),read(b,i,tail)) : Nat}:
  match t:
    case Empty{}:
      %Equal.sym(Nat,value(b,i,ks,Empty{}),0n,L.image(L.Scale{B.End{}},b,i,ks,[],[])) :
        {read(b,i,tail) == Nat.add(_,read(b,i,tail)) : Nat}
      {==}
    case Seed{+w,+v}:
      +x = S.at(J.run(ks,v),i)
      +y = S.sum(i,J.terms(tail))
      +z = read(b,i,J.PathAt{w,v,ks} <> tail)
      +n = Nat.mul(B.value(w),L.rail(b,x))
      %Equal.sym(Nat,value(b,i,ks,Seed{w,v}),n,L.image(L.Scale{w},b,i,ks,v,[])) :
        {z == Nat.add(_,L.rail(b,y)) : Nat}
      %L.scale(b,w,x) : {z == Nat.add(_,L.rail(b,y)) : Nat}
      L.add(b,D.scale(w,x),y)
    case Sum{+a,+c}:
      +u = value(b,i,ks,a)
      +v = value(b,i,ks,c)
      +xs = emit(c,ks,tail)
      +l = read(b,i,emit(a,ks,xs))
      +w = read(b,i,tail)
      %Equal.sym(Nat,value(b,i,ks,Sum{a,c}),Nat.add(u,v),L.image(L.Sum{},b,i,ks,direct(a),direct(c))) :
        {l == Nat.add(_,w) : Nat}
      %Equal.sym(Nat,Nat.add(Nat.add(u,v),w),Nat.add(u,Nat.add(v,w)),P.assoc(u,v,w)) : {l == _ : Nat}
      %relation(b,i,c,ks,tail) : {l == Nat.add(u,_) : Nat}
      relation(b,i,a,ks,xs)
    case Lift{J.Jet{+k,+m},+x}: relation(b,i,x,J.Jet{k,m} <> ks,tail)

def expand(+b: Bool,+i: Nat,+t: Tree) -> {read(b,i,paths(t)) == L.rail(b,S.at(direct(t),i)) : Nat}:
  +u = value(b,i,[],t)
  +l = read(b,i,paths(t))
  %P.zero(u) : {l == _ : Nat}
  %L.zero(b) : {l == Nat.add(u,_) : Nat}
  relation(b,i,t,[],[])

# One entry per stage, with the latest stage first. n labels the
# classes 0,...,n-1. The fixed translation x determines the data.
def Levels() -> Data: List<&2,Nat>
def depth(ns: Levels) -> Nat: List.length(&2,Nat,ns)
def width(ns: Levels) -> Nat:
  match ns:
    case Nil{}: 1n
    case k <> prev: Nat.mul(k,width(prev))

def column(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
           +ns: Levels,+x: Nat,+w: B.Bits,+h: Nat) -> Tree:
  match ns:
    case Nil{}: Seed{w,seed(h)}
    case 0n <> _: Empty{}
    case (1n+g) <> +prev:
      Sum{Lift{kernel(x,depth(prev),g,h),column(~seed,~kernel,prev,x,w,g)},
        column(~seed,~kernel,g <> prev,x,w,h)}

def Support() -> Data: List<&2,B.Bits>
def mass(ws: Support) -> Nat:
  match ws:
    case Nil{}: 0n
    case w <> tail: Nat.add(B.value(w),mass(tail))

def build(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
           +ns: Levels,ws: Support,+x: Nat,+h: Nat) -> Tree:
  match ws:
    case Nil{}: Empty{}
    case w <> more:
      Sum{column(~seed,~kernel,ns,x,w,h),build(~seed,~kernel,ns,more,1n+x,h)}

# Multiplicity can be checked either on actual weights or on the
# constant 1 to count paths, even when some coefficients are zero.
def ticket(count: Bool,w: B.Bits) -> Nat:
  match count:
    case True{}: 1n
    case False{}: B.value(w)

def total(+count: Bool,t: Tree) -> Nat:
  match t:
    case Empty{}: 0n
    case Seed{w,_}: ticket(count,w)
    case Sum{a,b}: Nat.add(total(count,a),total(count,b))
    case Lift{_,x}: total(count,x)

def amount(+count: Bool,xs: J.Paths) -> Nat:
  match count:
    case False{}: J.weight(xs)
    case True{}: List.length(&2,J.Path,xs)

def price(count: Bool,ws: Support) -> Nat:
  match count:
    case False{}: mass(ws)
    case True{}: List.length(&2,B.Bits,ws)

def added(+t: Tree,+count: Bool,+ks: J.Steps,+tail: J.Paths) ->
  {amount(count,emit(t,ks,tail)) == Nat.add(total(count,t),amount(count,tail)) : Nat}:
  match t:
    case Empty{}: {==}
    case Seed{_,_}:
      match count:
        case True{}: {==}
        case False{}: {==}
    case Lift{+k,+x}: added(x,count,k <> ks,tail)
    case Sum{+a,+b}:
      +l = amount(count,emit(a,ks,emit(b,ks,tail)))
      +u = total(count,a)
      +v = total(count,b)
      +w = amount(count,tail)
      %Equal.sym(Nat,Nat.add(Nat.add(u,v),w),Nat.add(u,Nat.add(v,w)),P.assoc(u,v,w)) : {l == _ : Nat}
      %added(b,count,ks,tail) : {l == Nat.add(u,_) : Nat}
      added(a,count,ks,emit(b,ks,tail))

def size(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
         +count: Bool,+ns: Levels,+x: Nat,+w: B.Bits,+h: Nat) ->
  {total(count,column(~seed,~kernel,ns,x,w,h)) == Nat.mul(width(ns),ticket(count,w)) : Nat}:
  match ns:
    case Nil{}: Equal.sym(Nat,Nat.add(ticket(count,w),0n),ticket(count,w),P.zero(ticket(count,w)))
    case 0n <> _: {==}
    case (1n+g) <> +prev:
      +u = width(prev)
      +v = Nat.mul(g,u)
      +p = ticket(count,w)
      +z = total(count,column(~seed,~kernel,prev,x,w,g))
      +r = total(count,column(~seed,~kernel,g <> prev,x,w,h))
      %Equal.sym(Nat,Nat.mul(Nat.add(u,v),p),Nat.add(Nat.mul(u,p),Nat.mul(v,p)),M.distribute(u,v,p)) :
        {Nat.add(z,r) == _ : Nat}
      %size(~seed,~kernel,count,prev,x,w,g) : {Nat.add(z,r) == Nat.add(_,Nat.mul(v,p)) : Nat}
      %size(~seed,~kernel,count,g <> prev,x,w,h) : {Nat.add(z,r) == Nat.add(z,_) : Nat}
      {==}

def charge(+count: Bool,+w: B.Bits,+ws: Support) ->
  {price(count,w <> ws) == Nat.add(ticket(count,w),price(count,ws)) : Nat}:
  match count:
    case True{}: {==}
    case False{}: {==}

def priced(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
           +ns: Levels,+ws: Support,+count: Bool,+x: Nat,+h: Nat) ->
  {total(count,build(~seed,~kernel,ns,ws,x,h)) == Nat.mul(width(ns),price(count,ws)) : Nat}:
  match ws:
    case Nil{}:
      match count:
        case True{}: Equal.sym(Nat,Nat.mul(width(ns),0n),0n,A.zero(width(ns)))
        case False{}: Equal.sym(Nat,Nat.mul(width(ns),0n),0n,A.zero(width(ns)))
    case +w <> +more:
      +u = width(ns)
      +a = ticket(count,w)
      +b = price(count,more)
      +z = total(count,column(~seed,~kernel,ns,x,w,h))
      +r = total(count,build(~seed,~kernel,ns,more,1n+x,h))
      %Equal.sym(Nat,price(count,w <> more),Nat.add(a,b),charge(count,w,more)) :
        {Nat.add(z,r) == Nat.mul(u,_) : Nat}
      %Equal.sym(Nat,Nat.mul(u,Nat.add(a,b)),Nat.add(Nat.mul(u,a),Nat.mul(u,b)),P.add_right(u,a,b)) :
        {Nat.add(z,r) == _ : Nat}
      %size(~seed,~kernel,count,ns,x,w,h) : {Nat.add(z,r) == Nat.add(_,Nat.mul(u,b)) : Nat}
      %priced(~seed,~kernel,ns,more,count,1n+x,h) : {Nat.add(z,r) == Nat.add(z,_) : Nat}
      {==}

def none(+count: Bool) -> {amount(count,[]) == 0n : Nat}:
  match count:
    case True{}: {==}
    case False{}: {==}

def multiplicity(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
                 +count: Bool,+ns: Levels,+ws: Support,+h: Nat) ->
  {amount(count,paths(build(~seed,~kernel,ns,ws,0n,h))) == Nat.mul(width(ns),price(count,ws)) : Nat}:
  +t = build(~seed,~kernel,ns,ws,0n,h)
  +l = amount(count,paths(t))
  %priced(~seed,~kernel,ns,ws,count,0n,h) : {l == _ : Nat}
  %P.zero(total(count,t)) : {l == _ : Nat}
  %none(count) : {l == Nat.add(total(count,t),_) : Nat}
  added(t,count,[],[])

# The two evaluations have exactly the same signed coordinate,
# before grouping the two copies of b in the quadratic example.
def same(+x: C.Atom,+y: C.Atom,
         h: {L.rail(False{},x) == L.rail(False{},y) : Nat},
         k: {L.rail(True{},x) == L.rail(True{},y) : Nat}) ->
  {D.normal(x) == D.normal(y) : C.Atom}:
  match x y:
    case C.Diff{+p,+q} C.Diff{+u,+v}:
      %h : {D.reduced(B.value(p),B.value(q)) == D.reduced(_,B.value(v)) : C.Atom}
      %k : {D.reduced(B.value(p),B.value(q)) == D.reduced(B.value(p),_) : C.Atom}
      {==}

def coordinate(+i: Nat,+t: Tree) ->
  {D.normal(S.sum(i,J.terms(paths(t)))) == D.normal(S.at(direct(t),i)) : C.Atom}:
  same(S.sum(i,J.terms(paths(t))),S.at(direct(t),i),expand(False{},i,t),expand(True{},i,t))

def magnitude(+i: Nat,+t: Tree) ->
  {D.mag(S.sum(i,J.terms(paths(t)))) == D.mag(S.at(direct(t),i)) : Nat}:
  +x = S.sum(i,J.terms(paths(t)))
  +y = S.at(direct(t),i)
  %D.normal_ok(x) : {_ == D.mag(y) : Nat}
  %D.normal_ok(y) : {D.mag(D.normal(x)) == _ : Nat}
  %coordinate(i,t) : {D.mag(D.normal(x)) == D.mag(_) : Nat}
  {==}

def energy(+d: Nat,+t: Tree) -> {S.energy(d,J.terms(paths(t))) == S.norm(d,direct(t)) : Nat}:
  match d:
    case 0n: {==}
    case 1n+i:
      +ts = J.terms(paths(t))
      +a = D.mag(S.sum(i,ts))
      +l = S.energy(1n+i,ts)
      %magnitude(i,t) : {l == Nat.add(Nat.mul(_,_),S.norm(i,direct(t))) : Nat}
      %energy(i,t) : {l == Nat.add(Nat.mul(a,a),_) : Nat}
      {==}

def larger(+x: Nat,+y: Nat) -> Nat: B.value(Peak.larger(B.encode(x),B.encode(y)))
def left(+x: Nat,+y: Nat) -> M.Le(x,larger(x,y)):
  +u = B.encode(x)
  +v = B.encode(y)
  %P.encode(x) : M.Le(_,larger(x,y))
  Peak.left(u,v,O.le(u,v),Peak.test(u,v))

def right(+x: Nat,+y: Nat) -> M.Le(y,larger(x,y)):
  +u = B.encode(x)
  +v = B.encode(y)
  %P.encode(y) : M.Le(_,larger(x,y))
  Peak.right(u,v,O.le(u,v),Peak.test(u,v))

def cap(t: Tree) -> Nat:
  match t:
    case Empty{}: 0n
    case Seed{_,v}: J.energy(v)
    case Sum{a,b}: larger(cap(a),cap(b))
    case Lift{J.Jet{k,_},p}: Nat.mul(k,cap(p))

def limits(+t: Tree,+ks: J.Steps,+tail: J.Paths,+u: Nat,
           h: M.Le(Nat.mul(J.gain(ks),cap(t)),u),after: J.Limits(tail,u)) ->
  J.Limits(emit(t,ks,tail),u):
  match t:
    case Empty{}: after
    case Seed{_,_}: (h,after)
    case Sum{+a,+b}:
      +k = J.gain(ks)
      +x = cap(a)
      +y = cap(b)
      +z = larger(x,y)
      M.twice(Nat.is_le(Nat.mul(k,z),u),h,J.Limits(emit(a,ks,emit(b,ks,tail)),u),i => j =>
        limits(a,ks,emit(b,ks,tail),u,M.trans(Nat.mul(k,x),Nat.mul(k,z),u,A.left(k,x,z,left(x,y)),i),
          limits(b,ks,tail,u,M.trans(Nat.mul(k,y),Nat.mul(k,z),u,A.left(k,y,z,right(x,y)),j),after)))
    case Lift{J.Jet{+k,+m},+p}:
      +g = J.gain(ks)
      +x = cap(p)
      limits(p,J.Jet{k,m} <> ks,tail,u,
        %Equal.sym(Nat,Nat.mul(Nat.mul(g,k),x),Nat.mul(g,Nat.mul(k,x)),A.assoc(g,k,x)) : M.Le(_,u)
        h,after)

def ceiling(+t: Tree,+u: Nat,+m: Nat,local: M.Le(cap(t),u),mass_ok: M.Le(J.weight(paths(t)),m)) ->
  M.Le(J.budget(paths(t)),Nat.mul(Nat.mul(m,m),u)):
  J.ceiling(paths(t),u,m,limits(t,[],[],u,
    %Equal.sym(Nat,Nat.add(cap(t),0n),cap(t),P.zero(cap(t))) : M.Le(_,u) local,{==}),mass_ok)

def estimate(~seed: Nat -> S.Vector,~kernel: Nat -> Nat -> Nat -> Nat -> J.Step,
             +ns: Levels,+ws: Support,+h: Nat,+u: Nat,+m: Nat,
             local: M.Le(cap(build(~seed,~kernel,ns,ws,0n,h)),u),count: M.Le(Nat.mul(width(ns),mass(ws)),m)) ->
  M.Le(J.budget(paths(build(~seed,~kernel,ns,ws,0n,h))),Nat.mul(Nat.mul(m,m),u)):
  +t = build(~seed,~kernel,ns,ws,0n,h)
  ceiling(t,u,m,local,
    %Equal.sym(Nat,J.weight(paths(t)),Nat.mul(width(ns),mass(ws)),multiplicity(~seed,~kernel,False{},ns,ws,h)) :
      M.Le(_,m)
    count)

def bound(+d: Nat,+t: Tree,+b: Nat,valid: J.Sized(d,paths(t)),price: M.Le(J.budget(paths(t)),b)) ->
  M.Le(S.norm(d,direct(t)),b):
  +e = S.energy(d,J.terms(paths(t)))
  %energy(d,t) : M.Le(_,b)
  M.trans(e,J.budget(paths(t)),b,J.bound(d,paths(t),valid),price)
