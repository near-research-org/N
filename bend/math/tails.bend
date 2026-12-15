import Base
import ../adder/proof.bend as P
import ./rational.bend as Q
import ./cuts.bend as C

# A property holds from a specified index onward. The two starts in
# meet need not agree, nor does either have to be the first such index.
def Tail(test: Nat -> Type) -> Type:
  &start:Nat -> @k:Nat -> test(Nat.add(start,k))

def align(-V: Nat -> Type,+i: Nat,+j: Nat,h: V(Nat.add(j,i))) -> V(Nat.add(i,j)):
  %P.comm(j,i) : V(_)
  h

def meet(-U: Nat -> Type,-V: Nat -> Type,a: Tail(U),b: Tail(V)) ->
  &i:Nat -> (U(i) & V(i)):
  (+i,u) = a
  (+j,v) = b
  (Nat.add(i,j),(u(j),align(V,i,j,v(i))))

def Nonpositive(f: Nat -> Q.Q) -> Type:
  @k:Nat -> Tail(i => C.Below(f(i),Q.unit(k)))

def Positive(f: Nat -> Q.Q) -> Type:
  &k:Nat -> Tail(i => C.Above(f(i),Q.unit(k)))

def Cannot() -> Type: {False{} == True{} : Bool}

# A comparison proved at one observation lifts to arbitrary sequences.
# Only one evaluation of the sequence is needed, even for an infinite tail.
def Ordered(A: Data,x: A -> Q.Q,y: A -> Q.Q) -> Type:
  @+a:A -> @+q:Q.Q -> C.Below(y(a),q) -> C.Above(x(a),q) -> Cannot()

def common(-A: Data,-x: A -> Q.Q,-y: A -> Q.Q,f: Nat -> A,+k: Nat,
           order: Ordered(A,x,y),
           both: &i:Nat -> (C.Below(y(f(i)),Q.unit(k)) & C.Above(x(f(i)),Q.unit(k)))) ->
  Cannot():
  (i,h) = both
  (low,high) = h
  order(f(i),Q.unit(k),low,high)

def exclude(-A: Data,-x: A -> Q.Q,-y: A -> Q.Q,f: Nat -> A,order: Ordered(A,x,y),
            low: Nonpositive(i => y(f(i))),high: Positive(i => x(f(i)))) -> Cannot():
  (+k,h) = high
  common(A,x,y,f,k,order,
    meet(i => C.Below(y(f(i)),Q.unit(k)),i => C.Above(x(f(i)),Q.unit(k)),low(k),h))

# Transport an eventual estimate without changing its threshold.
def apply_at(-A: Nat -> Type,-V: Nat -> Type,+start: Nat,+i: Nat,
             h: @j:Nat -> A(Nat.add(start,j)),f: @+n:Nat -> A(n) -> V(n)) -> V(Nat.add(start,i)):
  f(Nat.add(start,i),h(i))

def map(-A: Nat -> Type,-V: Nat -> Type,h: Tail(A),f: @+n:Nat -> A(n) -> V(n)) -> Tail(V):
  (+start,all) = h
  (start,i => apply_at(A,V,start,i,all,f))
