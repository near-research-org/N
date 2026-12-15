import Base
import ../rh/words.bend as P
import ../rh/coeff.bend as R
import ../rh/cone.bend as C
import ../adder/proof.bend as N

# Append a cost and hand the observation to the next stage. The previous
# observation contributes the same extra multiplicity to both rails.
def charge(a: P.Poly,c: P.Poly,b: P.Poly) -> P.Poly: P.sub(P.add(a,c),b)
def joined(cap: P.Poly,+a: P.Poly,c: P.Poly,b: P.Poly) -> P.Poly:
  P.add(P.sub(cap,a),charge(a,c,b))

def group(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(a,Nat.add(Nat.add(b,c),d)) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(b,c),d),Nat.add(b,Nat.add(c,d)),N.assoc(b,c,d)) :
    {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(a,_) : Nat}
  N.assoc(a,b,Nat.add(c,d))

def move(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat) ->
  {Nat.add(Nat.add(a,b),Nat.add(Nat.add(c,d),e)) ==
    Nat.add(Nat.add(Nat.add(a,d),e),Nat.add(b,c)) : Nat}:
  +k = Nat.add(b,c)
  +start = Nat.add(Nat.add(a,b),Nat.add(Nat.add(c,d),e))
  %Equal.sym(Nat,Nat.add(Nat.add(Nat.add(a,d),e),k),Nat.add(Nat.add(a,d),Nat.add(e,k)),
    N.assoc(Nat.add(a,d),e,k)) : {start == _ : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(a,d),Nat.add(e,k)),Nat.add(a,Nat.add(Nat.add(d,e),k)),
    group(a,d,e,k)) : {start == _ : Nat}
  %R.comm(k,Nat.add(d,e)) : {start == Nat.add(a,_) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(c,d),e),Nat.add(c,Nat.add(d,e)),N.assoc(c,d,e)) :
    {Nat.add(Nat.add(a,b),_) == Nat.add(a,Nat.add(k,Nat.add(d,e))) : Nat}
  group(a,b,c,Nat.add(d,e))

def count(z: R.Letters,negative: Bool,x: P.Poly) -> Nat:
  match negative:
    case False{}: R.read(z,R.pos(x))
    case True{}: R.read(z,R.neg(x))

def add(+z: R.Letters,+s: Bool,+a: P.Poly,+b: P.Poly) ->
  {count(z,s,P.add(a,b)) == Nat.add(count(z,s,a),count(z,s,b)) : Nat}:
  match s:
    case False{}: R.add_pos(z,a,b)
    case True{}: R.add_neg(z,a,b)

def sub(+z: R.Letters,+s: Bool,+a: P.Poly,+b: P.Poly) ->
  {count(z,s,P.sub(a,b)) == Nat.add(count(z,s,a),count(z,Bool.not(s),b)) : Nat}:
  match s:
    case False{}: R.sub_pos(z,a,b)
    case True{}: R.sub_neg(z,a,b)

def step(+z: R.Letters,+s: Bool,+a: P.Poly,+c: P.Poly,+b: P.Poly) ->
  {count(z,s,charge(a,c,b)) == Nat.add(Nat.add(count(z,s,a),count(z,s,c)),count(z,Bool.not(s),b)) : Nat}:
  %add(z,s,a,c) : {count(z,s,charge(a,c,b)) == Nat.add(_,count(z,Bool.not(s),b)) : Nat}
  sub(z,s,P.add(a,c),b)

def rail(+z: R.Letters,+s: Bool,+cap: P.Poly,+a: P.Poly,+c: P.Poly,+b: P.Poly) ->
  {count(z,s,joined(cap,a,c,b)) ==
    Nat.add(count(z,s,charge(cap,c,b)),Nat.add(count(z,Bool.not(s),a),count(z,s,a))) : Nat}:
  +start = count(z,s,joined(cap,a,c,b))
  +x = count(z,s,cap)
  +y = count(z,Bool.not(s),a)
  +v = count(z,s,a)
  +w = count(z,s,c)
  +u = count(z,Bool.not(s),b)
  %Equal.sym(Nat,count(z,s,charge(cap,c,b)),Nat.add(Nat.add(x,w),u),step(z,s,cap,c,b)) :
    {start == Nat.add(_,Nat.add(y,v)) : Nat}
  %move(x,y,v,w,u) : {start == _ : Nat}
  %sub(z,s,cap,a) : {start == Nat.add(_,Nat.add(Nat.add(v,w),u)) : Nat}
  %step(z,s,a,c,b) : {start == Nat.add(count(z,s,P.sub(cap,a)),_) : Nat}
  add(z,s,P.sub(cap,a),charge(a,c,b))

def cancel(+z: R.Letters,+x: P.Poly,+y: P.Poly,+b: P.Poly,
           positive: {R.read(z,R.pos(y)) ==
             Nat.add(R.read(z,R.pos(x)),Nat.add(R.read(z,R.neg(b)),R.read(z,R.pos(b)))) : Nat},
           negative: {R.read(z,R.neg(y)) ==
             Nat.add(R.read(z,R.neg(x)),Nat.add(R.read(z,R.pos(b)),R.read(z,R.neg(b)))) : Nat}) ->
  R.EqualAt(z,x,y):
  +p = R.read(z,R.pos(x))
  +n = R.read(z,R.neg(x))
  +u = R.read(z,R.pos(b))
  +v = R.read(z,R.neg(b))
  %Equal.sym(Nat,R.read(z,R.neg(y)),Nat.add(n,Nat.add(u,v)),negative) :
    {Nat.add(p,_) == Nat.add(n,R.read(z,R.pos(y))) : Nat}
  %Equal.sym(Nat,R.read(z,R.pos(y)),Nat.add(p,Nat.add(v,u)),positive) :
    {Nat.add(p,Nat.add(n,Nat.add(u,v))) == Nat.add(n,_) : Nat}
  %R.comm(u,v) : {Nat.add(p,Nat.add(n,Nat.add(u,v))) == Nat.add(n,Nat.add(p,_)) : Nat}
  R.swap(p,n,Nat.add(u,v))

def restore(+z: R.Letters,+cap: P.Poly,+a: P.Poly,+c: P.Poly,+b: P.Poly) ->
  R.EqualAt(z,charge(cap,c,b),joined(cap,a,c,b)):
  cancel(z,charge(cap,c,b),joined(cap,a,c,b),a,rail(z,False{},cap,a,c,b),rail(z,True{},cap,a,c,b))

type Steps is Data:
  Stay{}
  Step{cost: P.Poly, next: P.Poly, rest: Steps}

def spent(steps: Steps, cap: P.Poly) -> P.Poly:
  match steps:
    case Stay{}: cap
    case Step{c,_,r}: spent(r,P.add(cap,c))

def end(steps: Steps, a: P.Poly) -> P.Poly:
  match steps:
    case Stay{}: a
    case Step{_,b,r}: end(r,b)

# Each certificate must start at the observation made by its predecessor.
def Walk(A: Data,B: Data,weak: A -> P.Poly,strict: B -> P.Poly,
         steps: Steps,a: P.Poly) -> Type:
  match steps:
    case Stay{}: {a == a : P.Poly}
    case Step{c,b,r}:
      C.Cert<A,B,weak,strict,charge(a,c,b)> & Walk(A,B,weak,strict,r,b)

def follow(-A: Data,-B: Data,-weak: A -> P.Poly,-strict: B -> P.Poly,
           +steps: Steps,+cap: P.Poly,+a: P.Poly, trail: Walk(A,B,weak,strict,steps,a),
           seed: C.Cert<A,B,weak,strict,P.sub(cap,a)>) ->
  C.Cert<A,B,weak,strict,P.sub(spent(steps,cap),end(steps,a))>:
  match steps:
    case Stay{}: seed
    case Step{+c,+b,+r}:
      (gain,remaining) = trail
      follow(A,B,weak,strict,r,P.add(cap,c),b,remaining,
        C.Balance{joined(cap,a,c,b),
          C.Join{P.sub(cap,a),charge(a,c,b),seed,gain,{==}},
          z => restore(z,cap,a,c,b)})

# Combine the final reading with a bound on the total amount spent.
def through(a: P.Poly,+b: P.Poly,c: P.Poly) -> P.Poly: P.add(P.sub(a,b),P.sub(b,c))

def regroup(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(Nat.add(a,d),Nat.add(b,c)) : Nat}:
  %N.zero(Nat.add(c,d)) : {Nat.add(Nat.add(a,b),_) == Nat.add(Nat.add(a,d),Nat.add(b,c)) : Nat}
  %N.zero(Nat.add(a,d)) :
    {Nat.add(Nat.add(a,b),Nat.add(Nat.add(c,d),0n)) == Nat.add(_,Nat.add(b,c)) : Nat}
  move(a,b,c,d,0n)

def cross(+z: R.Letters,+s: Bool,+a: P.Poly,+b: P.Poly,+c: P.Poly) ->
  {count(z,s,through(a,b,c)) ==
    Nat.add(count(z,s,P.sub(a,c)),Nat.add(count(z,Bool.not(s),b),count(z,s,b))) : Nat}:
  +start = count(z,s,through(a,b,c))
  +w = count(z,s,a)
  +x = count(z,Bool.not(s),b)
  +y = count(z,s,b)
  +v = count(z,Bool.not(s),c)
  %Equal.sym(Nat,count(z,s,P.sub(a,c)),Nat.add(w,v),sub(z,s,a,c)) :
    {start == Nat.add(_,Nat.add(x,y)) : Nat}
  %regroup(w,x,y,v) : {start == _ : Nat}
  %sub(z,s,a,b) : {start == Nat.add(_,Nat.add(y,v)) : Nat}
  %sub(z,s,b,c) : {start == Nat.add(count(z,s,P.sub(a,b)),_) : Nat}
  add(z,s,P.sub(a,b),P.sub(b,c))

def relay(+z: R.Letters,+a: P.Poly,+b: P.Poly,+c: P.Poly) ->
  R.EqualAt(z,P.sub(a,c),through(a,b,c)):
  cancel(z,P.sub(a,c),through(a,b,c),b,cross(z,False{},a,b,c),cross(z,True{},a,b,c))

def trans(-A: Data,-B: Data,-weak: A -> P.Poly,-strict: B -> P.Poly,
          +a: P.Poly,+b: P.Poly,+c: P.Poly, ab: C.Cert<A,B,weak,strict,P.sub(a,b)>,
          bc: C.Cert<A,B,weak,strict,P.sub(b,c)>) -> C.Cert<A,B,weak,strict,P.sub(a,c)>:
  C.Balance{through(a,b,c),C.Join{P.sub(a,b),P.sub(b,c),ab,bc,{==}},z => relay(z,a,b,c)}
