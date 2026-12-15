import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ../adder/order.bend as O

def implies(x: Bool, y: Bool) -> Bool:
  match x:
    case False{}: True{}
    case True{}: y

def trivial(x: Bool) -> {implies(x,True{}) == True{} : Bool}:
  match x:
    case False{}: {==}
    case True{}: {==}

def self(x: Bool) -> {implies(x,x) == True{} : Bool}:
  match x:
    case False{}: {==}
    case True{}: {==}

# Dropping a positive summand from the left preserves the upper bound.
def drop(+a: Nat, +c: Nat, +d: Nat, +hit: Bool) ->
  {implies(implies(Nat.is_le(c,d),hit),implies(Nat.is_le(1n+Nat.add(a,c),d),hit)) == True{} : Bool}:
  match c d:
    case 0n 0n: trivial(hit)
    case 0n 1n+q:
      match hit:
        case True{}: trivial(Nat.is_le(Nat.add(a,0n),q))
        case False{}: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q:
      %Equal.sym(Nat,Nat.add(a,1n+p),1n+Nat.add(a,p),P.succ(a,p)) : {implies(implies(Nat.is_le(p,q),hit),implies(Nat.is_le(_,q),hit)) == True{} : Bool}
      drop(a,p,q,hit)

def step(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +hit: Bool) ->
  {implies(implies(Nat.is_le(c,d),hit),
    implies(Nat.is_le(Nat.add(a,c),Nat.add(b,d)),Nat.is_le(a,b) || hit)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      %Equal.sym(Bool,implies(Nat.is_le(c,d),True{}),True{},trivial(Nat.is_le(c,d))) : {implies(implies(Nat.is_le(c,d),hit),_) == True{} : Bool}
      trivial(implies(Nat.is_le(c,d),hit))
    case 0n 1n+q:
      %Equal.sym(Bool,implies(Nat.is_le(c,1n+Nat.add(q,d)),True{}),True{},trivial(Nat.is_le(c,1n+Nat.add(q,d)))) : {implies(implies(Nat.is_le(c,d),hit),_) == True{} : Bool}
      trivial(implies(Nat.is_le(c,d),hit))
    case 1n+p 0n: drop(p,c,d,hit)
    case 1n+p 1n+q: step(p,q,c,d,hit)

# Nonempty list of pairs. Neither column requires canonical bit words.
type Rows is Data:
  Last{a: B.Bits,b: B.Bits}
  More{a: B.Bits,b: B.Bits,rest: Rows}

def sum_left(rows: Rows) -> B.Bits:
  match rows:
    case Last{a,_}: a
    case More{a,_,r}: B.add(a,sum_left(r))

def sum_right(rows: Rows) -> B.Bits:
  match rows:
    case Last{_,b}: b
    case More{_,b,r}: B.add(b,sum_right(r))

def left(r: Rows) -> Nat: B.value(sum_left(r))
def right(r: Rows) -> Nat: B.value(sum_right(r))

def some(rows: Rows) -> Bool:
  match rows:
    case Last{a,b}: O.le(a,b)
    case More{a,b,r}: O.le(a,b) || some(r)

def bounded(+rows: Rows) -> Bool:
  Nat.is_le(left(rows),right(rows))

def combine(+a: B.Bits, +b: B.Bits, +r: Rows) ->
  {bounded(More{a,b,r}) == Nat.is_le(Nat.add(B.value(a),left(r)),Nat.add(B.value(b),right(r))) : Bool}:
  %P.add(a,sum_left(r)) : {bounded(More{a,b,r}) == Nat.is_le(_,Nat.add(B.value(b),right(r))) : Bool}
  %P.add(b,sum_right(r)) : {bounded(More{a,b,r}) == Nat.is_le(left(More{a,b,r}),_) : Bool}
  {==}

# If the left total is at most the right total, at least one row passes.
def exists_le_of_sum_le(+rows: Rows) ->
  {implies(bounded(rows),some(rows)) == True{} : Bool}:
  match rows:
    case Last{+a,+b}:
      %O.le_ok(a,b) : {implies(_,O.le(a,b)) == True{} : Bool}
      self(O.le(a,b))
    case More{+a,+b,+r}:
      %exists_le_of_sum_le(r) :
        {implies(_,implies(bounded(More{a,b,r}),some(More{a,b,r}))) == True{} : Bool}
      %Equal.sym(Bool,O.le(a,b),Nat.is_le(B.value(a),B.value(b)),O.le_ok(a,b)) :
        {implies(implies(bounded(r),some(r)),implies(bounded(More{a,b,r}),_ || some(r))) == True{} : Bool}
      %Equal.sym(Bool,bounded(More{a,b,r}),
        Nat.is_le(Nat.add(B.value(a),left(r)),Nat.add(B.value(b),right(r))),combine(a,b,r)) :
        {implies(implies(bounded(r),some(r)),implies(_,Nat.is_le(B.value(a),B.value(b)) || some(r))) == True{} : Bool}
      step(B.value(a),B.value(b),left(r),right(r),some(r))

def detect(+rows: Rows, bound: {O.le(sum_left(rows),sum_right(rows)) == True{} : Bool}) ->
  {some(rows) == True{} : Bool}:
  %bound : {implies(_,some(rows)) == True{} : Bool}
  %Equal.sym(Bool,O.le(sum_left(rows),sum_right(rows)),bounded(rows),O.le_ok(sum_left(rows),sum_right(rows))) :
    {implies(_,some(rows)) == True{} : Bool}
  exists_le_of_sum_le(rows)
