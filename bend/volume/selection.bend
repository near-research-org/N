import Base
import ../adder/order.bend as O
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../adder/peak.bend as A
import ../adder/monotone.bend as M
import ../math/rational.bend as Q
import ../math/isqrt.bend as I
import ../math/range.bend as R
import ./slots.bend as U
import ./cover.bend as C
import ./batches.bend as Z
import ./gains.bend as G
import ./threshold.bend as T
import ./cost.bend as K

# A state in the selection has t blocks and remaining deficit r
# in units of the numerator of the inverse tolerance. The predicate
# can carry the actual selected columns and the minor witnessing rank.
def States() -> Type: Nat -> Nat -> Type

def Offer(ok: States,+w: Nat,+v: Nat,+c: Nat) -> Type:
  @+t:Nat -> @+x:Nat -> M.Le(1n+c,x) -> ok(t,Nat.add(c,x)) ->
  &g:Nat -> &r:Nat ->
    ({Nat.add(g,r) == Nat.add(c,x) : Nat} &
    (M.Le(Nat.mul(v,x),Nat.mul(w,g)) & ok(1n+t,r)))

# Callbacks in Bend are affine. Each slot offers a step on ANY live
# state. Nothing in the supply specifies which state is reached.
def Supply(n: Nat,ok: States,+w: Nat,+v: Nat,+c: Nat) -> Type:
  match n:
    case 0n: {0n == 0n : Nat}
    case 1n+k: (Offer(ok,w,v,c) & Supply(k,ok,w,v,c))

def Covered(ok: States,+d: Nat,+v: Nat,p: B.Bits,+e: B.Bits) -> Type:
  &t:Nat -> &r:Nat ->
    (ok(t,r) & (M.Le(r,C.width(C.edge(d,e))) &
      {K.accepts(d,v,t,Q.Ratio{p,B.End{},e},K.batches(d,v,t)) == True{} : Bool}))

def split(+r: Nat,+c: Nat,b: Bool) -> Type:
  match b:
    case True{}: M.Le(r,C.width(c))
    case False{}: &x:Nat -> ({Nat.add(c,x) == r : Nat} & M.Le(1n+c,x))

def greater(+a: Nat,+b: Nat,h: {Nat.is_le(a,b) == False{} : Bool}) -> M.Le(1n+b,a):
  match a b:
    case 0n _: M.impossible(M.Le(1n+b,0n),%h : {_ == True{} : Bool} M.zero(b))
    case 1n+i 0n: M.zero(i)
    case 1n+i 1n+j: greater(i,j,h)

def excess(+r: Nat,+c: Nat,h: M.Le(1n+C.width(c),r)) -> split(r,c,False{}):
  +x = Nat.sub(r,c)
  +b = Nat.add(c,c)
  M.twice(Nat.is_le(1n+b,r),h,split(r,c,False{}),l => k =>
    M.twice(Nat.is_le(c,r),M.trans(c,b,r,M.append(c,c),R.weaken(b,r,l)),
      split(r,c,False{}),i => j =>
      (x,(A.restore(c,r,i),I.cancel(c,1n+c,x,
        %Equal.sym(Nat,Nat.add(c,1n+c),1n+b,P.succ(c,c)) : M.Le(_,Nat.add(c,x))
        %Equal.sym(Nat,Nat.add(c,x),r,A.restore(c,r,j)) : M.Le(1n+b,_)
        k)))))

def classify(+r: Nat,+c: Nat,+b: Bool,h: {Nat.is_le(r,C.width(c)) == b : Bool}) ->
  split(r,c,b):
  match b:
    case True{}: h
    case False{}: excess(r,c,greater(r,C.width(c),h))

def remove(+c: Nat,+a: Nat,+b: Nat,h: {Nat.add(c,a) == Nat.add(c,b) : Nat}) -> {a == b : Nat}:
  match c:
    case 0n: h
    case 1n+k:
      remove(k,a,b,Equal.cong(Nat,Nat,O.pred,1n+Nat.add(k,a),1n+Nat.add(k,b),h))

def debit(+c: Nat,+g: Nat,+x: Nat,+r: Nat,+y: Nat,
          q: {Nat.add(g,r) == Nat.add(c,x) : Nat},a: {Nat.add(c,y) == r : Nat}) ->
  {Nat.add(g,y) == x : Nat}:
  remove(c,Nat.add(g,y),x,
    %P.swap(g,c,y) : {_ == Nat.add(c,x) : Nat}
    %Equal.sym(Nat,Nat.add(c,y),r,a) : {Nat.add(g,_) == Nat.add(c,x) : Nat}
    q)

def Ledger(+gs: G.Gains,+w: Nat,+v: Nat,+c: Nat,y: Nat,+x: Nat) -> Type:
  ({Nat.add(G.first(gs,x),c) == y : Nat} & G.Path(gs,w,v,x))

def Added(+gs: G.Gains,+w: Nat,+v: Nat,+c: Nat,y: Nat,+x: Nat,g: Nat) -> Type:
  ({Nat.add(G.first(gs,x),c) == y : Nat} &
   (M.Le(Nat.mul(v,x),Nat.mul(w,g)) & G.Path(gs,w,v,x)))

def record(+gs: G.Gains,+w: Nat,+v: Nat,+c: Nat,+y: Nat,+x: Nat,+g: Nat,+z: Nat,
           old: Ledger(gs,w,v,c,y,x),gain: M.Le(Nat.mul(v,x),Nat.mul(w,g)),
           eq: {Nat.add(g,z) == x : Nat}) -> Ledger(g <> gs,w,v,c,y,z):
  (start,path) = old
  %Equal.sym(Nat,Nat.add(g,z),x,eq) : Added(gs,w,v,c,y,_,g)
  (start,(gain,path))

# Retain the stronger, pre-rounding column count alongside the
# original acceptance test. The terminal witness still has one history.
def Cost(d: Nat,v: Nat,p: B.Bits,e: B.Bits,t: Nat) -> Type:
  M.Le(Nat.mul(t,v),U.cap(d,p,e))

def Tight(ok: States,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits) -> Type:
  Covered(t => r => (ok(t,r) & Cost(d,v,p,e,t)),d,v,p,e)

def forget(-ok: States,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,
           h: Tight(ok,d,v,p,e)) -> Covered(ok,d,v,p,e):
  (t,part) = h
  (r,both) = part
  (out,old) = both
  (state,_) = out
  (t,r,(state,old))

def Resume(ok: States,n: Nat,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits) -> Type:
  @+gs:G.Gains -> @+x:Nat -> M.Le(1n,d) ->
    M.Le(1n+C.edge(d,e),x) -> U.Left(d,v,p,e,G.count(gs),n) ->
    Ledger(gs,C.width(d),v,C.edge(d,e),Nat.mul(d,B.value(p)),x) ->
    ok(G.count(gs),Nat.add(C.edge(d,e),x)) -> Tight(ok,d,v,p,e)

def Both(+a: Nat,+b: Nat) -> Type: ({a == b : Nat} & {a == b : Nat})
def copy(+a: Nat,+b: Nat,h: {a == b : Nat}) -> Both(a,b):
  %h : Both(a,_)
  ({==},{==})

def use(-T: Type,+a: Nat,+b: Nat,pair: Both(a,b),k: {a == b : Nat} -> {a == b : Nat} -> T) -> T:
  (i,j) = pair
  k(i,j)

def twice(+a: Nat,+b: Nat,h: {a == b : Nat},-T: Type,k: {a == b : Nat} -> {a == b : Nat} -> T) -> T:
  use(T,a,b,copy(a,b,h),k)

def retain(+d: Nat,+v: Nat,+t: Nat,+p: B.Bits,+e: B.Bits,pos: M.Le(1n,d),
           h: (M.Le(2n,T.index(p,e)) & Cost(d,v,p,e,t))) ->
  (Cost(d,v,p,e,t) & {K.accepts(d,v,t,Q.Ratio{p,B.End{},e},K.batches(d,v,t)) == True{} : Bool}):
  (big,cost) = h
  M.twice(Nat.is_le(Nat.mul(t,v),U.cap(d,p,e)),cost,
    (Cost(d,v,p,e,t) & {K.accepts(d,v,t,Q.Ratio{p,B.End{},e},K.batches(d,v,t)) == True{} : Bool}),
    a => b => (a,C.accepted(d,v,t,p,e,pos,(big,b))))

def close(+gs: G.Gains,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,+x: Nat,+g: Nat,+r: Nat,
          pos: M.Le(1n,d),open: M.Le(1n+C.edge(d,e),x),
          ledger: Ledger(gs,C.width(d),v,C.edge(d,e),Nat.mul(d,B.value(p)),x),
          q: {Nat.add(g,r) == Nat.add(C.edge(d,e),x) : Nat},
          gain: M.Le(Nat.mul(v,x),Nat.mul(C.width(d),g))) ->
  (Cost(d,v,p,e,1n+G.count(gs)) &
   {K.accepts(d,v,1n+G.count(gs),Q.Ratio{p,B.End{},e},K.batches(d,v,1n+G.count(gs))) == True{} : Bool}):
  (start,path) = ledger
  +c = C.edge(d,e)
  +t: Nat = 1n+G.count(gs)
  -out = (Cost(d,v,p,e,t) &
      {K.accepts(d,v,t,Q.Ratio{p,B.End{},e},K.batches(d,v,t)) == True{} : Bool})
  M.twice(Nat.is_le(1n,d),pos,out,a => b =>
    retain(d,v,t,p,e,a,C.size(gs,d,v,x,p,e,b,start,open,path,
      G.final_gain(C.width(d),v,x,c,g,gain,
        %P.comm(c,x) : M.Le(g,_)
        %q : M.Le(g,_)
        M.append(g,r)))))

def done(-ok: States,+d: Nat,+v: Nat,+t: Nat,+p: B.Bits,+e: B.Bits,+r: Nat,state: ok(t,r),
         low: M.Le(r,C.width(C.edge(d,e))),
         h: (Cost(d,v,p,e,t) & {K.accepts(d,v,t,Q.Ratio{p,B.End{},e},K.batches(d,v,t)) == True{} : Bool})) ->
  Tight(ok,d,v,p,e):
  (cost,test) = h
  (t,r,((state,cost),(low,test)))

def land(-ok: States,+n: Nat,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,
         +gs: G.Gains,+x: Nat,+g: Nat,+r: Nat,+b: Bool,decide: split(r,C.edge(d,e),b),
         a: M.Le(1n,d),open: M.Le(1n+C.edge(d,e),x),
         fuel: U.Left(d,v,p,e,G.count(gs),1n+n),
         ledger: Ledger(gs,C.width(d),v,C.edge(d,e),Nat.mul(d,B.value(p)),x),
         q: {Nat.add(g,r) == Nat.add(C.edge(d,e),x) : Nat},
         gain: M.Le(Nat.mul(v,x),Nat.mul(C.width(d),g)),state: ok(1n+G.count(gs),r),
         cont: Resume(ok,n,d,v,p,e)) -> Tight(ok,d,v,p,e):
  match b:
    case True{}:
      done(ok,d,v,1n+G.count(gs),p,e,r,state,decide,close(gs,d,v,p,e,x,g,r,a,open,ledger,q,gain))
    case False{}:
      (+z,proof) = decide
      (eq,still) = proof
      +c = C.edge(d,e)
      +w = C.width(d)
      -out = Tight(ok,d,v,p,e)
      twice(Nat.add(c,z),r,eq,out,ea => eb =>
        cont(g <> gs,z,a,still,U.next(d,v,p,e,G.count(gs),n,fuel),
          record(gs,w,v,c,Nat.mul(d,B.value(p)),x,g,z,ledger,gain,debit(c,g,x,r,z,q,ea)),
          %Equal.sym(Nat,Nat.add(c,z),r,eb) : ok(1n+G.count(gs),_)
          state))

def act(-ok: States,+n: Nat,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,
        +gs: G.Gains,+x: Nat,a: M.Le(1n,d),open: M.Le(1n+C.edge(d,e),x),
        fuel: U.Left(d,v,p,e,G.count(gs),1n+n),
        ledger: Ledger(gs,C.width(d),v,C.edge(d,e),Nat.mul(d,B.value(p)),x),
        step: &g:Nat -> &r:Nat ->
          ({Nat.add(g,r) == Nat.add(C.edge(d,e),x) : Nat} &
          (M.Le(Nat.mul(v,x),Nat.mul(C.width(d),g)) & ok(1n+G.count(gs),r))),
        cont: Resume(ok,n,d,v,p,e)) -> Tight(ok,d,v,p,e):
  (+g,proof) = step
  (+r,out) = proof
  (q,data) = out
  (gain,state) = data
  +c = C.edge(d,e)
  +b = Nat.is_le(r,C.width(c))
  land(ok,n,d,v,p,e,gs,x,g,r,b,classify(r,c,b,{==}),a,open,fuel,ledger,q,gain,state,cont)

def spent(-ok: States,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,+gs: G.Gains,+x: Nat,
          a: M.Le(1n,d),open: M.Le(1n+C.edge(d,e),x),fuel: U.Left(d,v,p,e,G.count(gs),0n),
          l: Ledger(gs,C.width(d),v,C.edge(d,e),Nat.mul(d,B.value(p)),x)) -> Tight(ok,d,v,p,e):
  (start,path) = l
  M.impossible(Tight(ok,d,v,p,e),U.empty(gs,x,d,v,p,e,a,open,fuel,start,path))

def loop(-ok: States,+n: Nat,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,
         moves: Supply(n,ok,C.width(d),v,C.edge(d,e))) -> Resume(ok,n,d,v,p,e):
  match n:
    case 0n:
      gs => x => a => open => fuel => ledger => state =>
        spent(ok,d,v,p,e,gs,x,a,open,fuel,ledger)
    case 1n+k:
      (move,rest) = moves
      gs => x => a => open => fuel => ledger => state =>
        M.twice(Nat.is_le(1n+C.edge(d,e),x),open,Tight(ok,d,v,p,e),s => t =>
          act(ok,k,d,v,p,e,gs,x,a,s,fuel,ledger,move(G.count(gs),x,t,state),loop(ok,k,d,v,p,e,rest)))

def begin(-ok: States,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,+b: Bool,
          tested: split(Nat.mul(d,B.value(p)),C.edge(d,e),b),
          a: M.Le(1n,d),j: M.Le(1n,v),seed: ok(0n,Nat.mul(d,B.value(p))),
          cont: Resume(ok,U.count(d,v,p,e),d,v,p,e)) -> Tight(ok,d,v,p,e):
  match b:
    case True{}:
      (0n,Nat.mul(d,B.value(p)),((seed,M.zero(U.cap(d,p,e))),(tested,
        Z.accepts(d,v,0n,Q.Ratio{p,B.End{},e},T.index(p,e),a,
          M.zero(Nat.mul(Nat.mul(3n,d),T.index(p,e))),T.lower(p,e)))))
    case False{}:
      (+x,data) = tested
      (eq,open) = data
      +y = Nat.mul(d,B.value(p))
      +c = C.edge(d,e)
      -out = Tight(ok,d,v,p,e)
      twice(Nat.add(c,x),y,eq,out,u => z =>
        cont([],x,a,open,U.init(d,v,p,e,j),
          (%P.comm(c,x) : {_ == y : Nat}
           u,{==}),
          %Equal.sym(Nat,Nat.add(c,x),y,z) : ok(0n,_)
          seed))

# Each call consumes one offer. The bound on the number of offers
# follows from the gain inequalities, independently of the state type.
def tight(-ok: States,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,
        pos: M.Le(1n,d),cols: M.Le(1n,v),seed: ok(0n,Nat.mul(d,B.value(p))),
        moves: Supply(U.count(d,v,p,e),ok,C.width(d),v,C.edge(d,e))) ->
  Tight(ok,d,v,p,e):
  +y = Nat.mul(d,B.value(p))
  +c = C.edge(d,e)
  +b = Nat.is_le(y,C.width(c))
  begin(ok,d,v,p,e,b,classify(y,c,b,{==}),pos,cols,seed,loop(ok,U.count(d,v,p,e),d,v,p,e,moves))


def few(-ok: States,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,
        pos: M.Le(1n,d),cols: M.Le(1n,v),seed: ok(0n,Nat.mul(d,B.value(p))),
        moves: Supply(U.count(d,v,p,e),ok,C.width(d),v,C.edge(d,e))) ->
  Covered(ok,d,v,p,e):
  forget(ok,d,v,p,e,tight(ok,d,v,p,e,pos,cols,seed,moves))
