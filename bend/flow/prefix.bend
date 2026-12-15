import Base
import ../math/rational.bend as Q

# x is observed by its reciprocal. An arrival supplies 1/r and its
# nonnegative mass phi(M) lambda(r). Keep A and B, the two running sums.
type Pulse is Data:
  Arrival{at: Q.Q, mass: Q.Q}

type Prefix is Data:
  Totals{a: Q.Q, b: Q.Q}

def empty() -> Prefix: Totals{Q.natural(0n),Q.natural(0n)}

def accept(state: Prefix, e: Pulse) -> Prefix:
  match state e:
    case Totals{a,b} Arrival{at,+mass}:
      Totals{Q.add(a,mass),Q.add(b,Q.mul(mass,at))}

def value(state: Prefix, v: Q.Q) -> Q.Q:
  match state:
    case Totals{a,b}: Q.sub(b,Q.mul(a,v))

def consume(events: List<Pulse>, state: Prefix) -> Prefix:
  match events:
    case Nil{}: state
    case event <> rest: consume(rest,accept(state,event))

def larger(ok: Bool, x: Q.Q, y: Q.Q) -> Q.Q:
  match ok:
    case True{}: y
    case False{}: x

def upper(+a: Q.Q, +b: Q.Q) -> Q.Q:
  larger(Q.le(a,b),a,b)

# Independent definitions of the envelope and the direct weighted sum.
def envelope(events: List<&2,Pulse>, +state: Prefix, +v: Q.Q) -> Q.Q:
  match events:
    case Nil{}: value(state,v)
    case e <> tail: upper(value(state,v),envelope(tail,accept(state,e),v))

def direct(events: List<&2,Pulse>, +v: Q.Q) -> Q.Q:
  match events:
    case Nil{}: Q.natural(0n)
    case Arrival{at,mass} <> tail:
      term = Q.mul(mass,upper(Q.natural(0n),Q.sub(at,v)))
      Q.add(term,direct(tail,v))
