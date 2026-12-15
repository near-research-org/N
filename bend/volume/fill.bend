import Base
import ../math/rational.bend as Q
import ../math/complex.bend as C
import ./basis.bend as B
import ./cost.bend as K

# Each translate supplies v columns in dimension d. Permit omitted trailing
# zeros. All column indices in the basis refer to the original flattened list.
def Column() -> Data: List<&2,C.C>
def Block() -> Data: List<&2,Column>
def Family() -> Data: List<&2,Block>

def fits(+d: Nat, block: Block) -> Bool:
  match block:
    case Nil{}: True{}
    case col <> cols: Nat.is_le(List.length(&2,C.C,col),d) && fits(d,cols)

def shape(+d: Nat, +v: Nat, blocks: Family) -> Bool:
  match blocks:
    case Nil{}: True{}
    case +cols <> rest:
      Nat.is_eq(List.length(&2,Column,cols),v) && fits(d,cols) && shape(d,v,rest)

# Inverse tolerance x. Stop when the deficit times x is at most 4d.
def deficit(d: Q.Q, x: Q.Q, r: Nat) -> Q.Q:
  Q.mul(Q.sub(d,Q.natural(r)),x)

def enough(+d: Q.Q, x: Q.Q, r: Nat) -> Bool:
  Q.le(deficit(d,x,r),Q.mul(Q.natural(4n),d))

# The Spread inequality in 3bf9ddd:nc/nt/grh/translate_span.n,
# using the actual before and after ranks for the gain.
def qualifies(+d: Q.Q, v: Q.Q, +x: Q.Q, +before: Nat, after: Nat) -> Bool:
  gain = Q.sub(Q.natural(after),Q.natural(before))
  +twice = Q.mul(Q.natural(2n),d)
  Q.le(Q.mul(v,Q.sub(deficit(d,x,before),twice)),Q.mul(twice,Q.mul(gain,x)))

type Step is Data:
  Missing{}
  Found{index: Nat, span: B.Basis}

def take(ok: Bool, i: Nat, s: B.Basis, rest: Nat -> Step) -> Step:
  match ok:
    case True{}: Found{i,s}
    case False{}: rest(1n+i)

def search(blocks: Family, +i: Nat, +v: Nat, +d: Q.Q, +x: Q.Q, +s: B.Basis) -> Step:
  match blocks:
    case Nil{}: Missing{}
    case cols <> rest:
      +candidate = B.scan(cols,Nat.mul(i,v),s)
      ok = qualifies(d,Q.natural(v),x,B.rank(s),B.rank(candidate))
      take(ok,i,candidate,j => search(rest,j,v,d,x,s))

type Selection is Data:
  Invalid{}
  Stalled{indices: List<&2,Nat>, span: B.Basis}
  Filled{indices: List<&2,Nat>, span: B.Basis}

def advance(step: Step, indices: List<&2,Nat>, s: B.Basis,
            cont: B.Basis -> List<&2,Nat> -> Selection) -> Selection:
  match step:
    case Missing{}: Stalled{indices,s}
    case Found{i,t}: cont(t,i <> indices)

# Before stopping, every qualifying block adds at least one dimension.
def grow(fuel: Nat, done: Bool, +blocks: Family, +v: Nat, +d: Q.Q, +x: Q.Q,
         +s: B.Basis, indices: List<&2,Nat>) -> Selection:
  match fuel done:
    case _ True{}: Filled{indices,s}
    case 0n False{}: Stalled{indices,s}
    case 1n+n False{}:
      advance(search(blocks,0n,v,d,x,s),indices,s,
        +t => js => grow(n,enough(d,x,B.rank(t)),blocks,v,d,x,t,js))

def start(ok: Bool, +d: Nat, v: Nat, +x: Q.Q, blocks: Family) -> Selection:
  match ok:
    case False{}: Invalid{}
    case True{}: grow(d,enough(Q.natural(d),x,0n),blocks,v,Q.natural(d),x,B.empty(),[])

def select(+d: Nat, +v: Nat, +x: Q.Q, +blocks: Family) -> Selection:
  ok = Nat.is_lt(0n,d) && Nat.is_lt(0n,v) && Bool.not(Q.le(x,Q.natural(0n))) && shape(d,v,blocks)
  start(ok,d,v,x,blocks)

# The final rank and cost checks use the returned witness.
def passes(result: Selection, +d: Nat, v: Nat, +x: Q.Q) -> Bool:
  match result:
    case Filled{js,s}:
      enough(Q.natural(d),x,B.rank(s)) && K.check(d,v,List.length(&2,Nat,js),x)
    case _: False{}
