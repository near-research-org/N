import Base
import ./words.bend as P
import ./cone.bend as C
import ../flow/telescope.bend as T

# Reverse numbering keeps the final kernel sum on the same variable
# regardless of the number of common and off-diagonal stages.
def tiny() -> P.Poly: P.x(24n)
def factor() -> P.Poly: P.add(P.k(1n),tiny())
def base() -> P.Poly: P.mul(factor(),factor())
def cap() -> P.Poly: P.add(base(),tiny())
def point(i: Nat) -> P.Poly: P.x(34n+Nat.double(i))
def price(i: Nat) -> P.Poly: P.x(35n+Nat.double(i))

def steps(+n: Nat) -> T.Steps:
  match n:
    case 0n: T.Stay{}
    case 1n+k: T.Step{price(k),point(k),steps(k)}

def terminal(+n: Nat) -> {T.end(steps(n),point(n)) == point(0n) : P.Poly}:
  match n:
    case 0n: {==}
    case 1n+k: terminal(k)

type Input is Data:
  Bottom{}
  Stage{i: Nat}
  Frequencies{}

def gap(+n: Nat,i: Input) -> P.Poly:
  match i:
    case Bottom{}: P.sub(base(),point(n))
    case Stage{+k}: T.charge(point(1n+k),price(k),point(k))
    case Frequencies{}: P.sub(cap(),T.spent(steps(n),base()))

# Work directly in the caller's context. It must supply the starting
# estimate, the transitions and the frequency sum, never the conclusion.
type Source<-A: Data> is Data:
  Local{i: A}
  Pivot{j: Input}

def read(-A: Data,weak: A -> P.Poly,n: Nat,i: Source<A>) -> P.Poly:
  match i:
    case Local{a}: weak(a)
    case Pivot{j}: gap(n,j)

def trail(-A: Data,-B: Data,-weak: A -> P.Poly,-strict: B -> P.Poly,+k: Nat,+n: Nat) ->
  T.Walk(Source<A>,B,i => read(A,weak,n,i),strict,steps(k),point(k)):
  match k:
    case 0n: {==}
    case 1n+j: (C.Given{Pivot{Stage{j}},{==}},trail(A,B,weak,strict,j,n))

def outcome() -> P.Poly: P.sub(cap(),point(0n))

def bound(-A: Data,-B: Data,-weak: A -> P.Poly,-strict: B -> P.Poly,+n: Nat) ->
  C.Cert<Source<A>,B,i => read(A,weak,n,i),strict,outcome()>:
  %terminal(n) : C.Cert<Source<A>,B,i => read(A,weak,n,i),strict,P.sub(cap(),_)>
  T.trans(Source<A>,B,i => read(A,weak,n,i),strict,cap(),T.spent(steps(n),base()),T.end(steps(n),point(n)),
    C.Given{Pivot{Frequencies{}},{==}},
    T.follow(Source<A>,B,i => read(A,weak,n,i),strict,steps(n),base(),point(n),
      trail(A,B,weak,strict,n,n),C.Given{Pivot{Bottom{}},{==}}))
