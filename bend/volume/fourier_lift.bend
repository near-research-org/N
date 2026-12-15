import Base
import ../adder/binary.bend as B
import ../math/fourier.bend as F
import ../math/pairing.bend as V
import ../math/split_lift.bend as K
import ../math/unit_support.bend as U
import ../math/weyl_loop.bend as L
import ./unit_lift.bend as A

# One fixed corner t, with a finite list of possible upper entries.
# X and Y are the source and target of the lift. A lifted matrix
# acts on X by left and on Y by right. The diagonal actions are
# denoted d and e, and g multiplies by the lift constant.
def Family() -> Data: List<&2,K.Upper>
def valid(~ok: B.Bits -> V.Vec -> K.Upper -> Bool,+p: B.Bits,+t: V.Vec,ys: Family) -> Bool:
  match ys:
    case Nil{}: True{}
    case y <> tail: ok(p,t,y) && valid(~ok,p,t,tail)

def sum(~X: Data,~Y: Data,~add: Y -> Y -> Y,~term: B.Bits -> V.Vec -> K.Upper -> X -> Y,
        +p: B.Bits,+t: V.Vec,+phi: X,z: Y,ys: Family) -> Y:
  match ys:
    case Nil{}: z
    case y <> tail: add(term(p,t,y,phi),sum(~X,~Y,~add,~term,p,t,phi,z,tail))

def lifted(~X: Data,~Y: Data,~test: K.Column -> X -> Y,~e: Y -> Y,
           p: B.Bits,t: V.Vec,y: K.Upper,phi: X) -> Y:
  e(test(K.column(p,t,y),phi))
def target(~X: Data,~Y: Data,~right: B.Bits -> V.Vec -> K.Upper -> Y -> Y,~col: X -> Y,~e: Y -> Y,
           p: B.Bits,t: V.Vec,y: K.Upper,phi: X) -> Y:
  e(right(p,t,y,col(phi)))
def source(~X: Data,~Y: Data,~left: B.Bits -> V.Vec -> K.Upper -> X -> X,~col: X -> Y,~d: X -> X,~g: Y -> Y,
           p: B.Bits,t: V.Vec,y: K.Upper,phi: X) -> Y:
  g(col(d(left(p,t,y,phi))))

# Each route needs only its own equivariance formula. The
# completion proof identifies the matrix image with the test.
def column(~X: Data,~Y: Data,~test: K.Column -> X -> Y,~right: B.Bits -> V.Vec -> K.Upper -> Y -> Y,
           ~col: X -> Y,~e: Y -> Y,
           ~ok: B.Bits -> V.Vec -> K.Upper -> Bool,
           ~equiv: @+p:B.Bits -> @+t:V.Vec -> @+y:K.Upper -> @+v:X -> {ok(p,t,y) == True{} : Bool} -> {U.units(p,t) == True{} : Bool} ->
             {test(K.image(p,t,y),v) == right(p,t,y,col(v)) : Y},
           +p: B.Bits,+t: V.Vec,+y: K.Upper,+v: X,q: {ok(p,t,y) == True{} : Bool},+h: {U.units(p,t) == True{} : Bool}) ->
  {lifted(~X,~Y,~test,~e,p,t,y,v) == target(~X,~Y,~right,~col,~e,p,t,y,v) : Y}:
  %K.complete(p,t,y,h) : {e(test(_,v)) == e(right(p,t,y,col(v))) : Y}
  %equiv(p,t,y,v,q,h) : {e(test(K.image(p,t,y),v)) == e(_) : Y}
  {==}

def row(~X: Data,~Y: Data,~test: K.Column -> X -> Y,~left: B.Bits -> V.Vec -> K.Upper -> X -> X,
        ~row0: X -> Y,~col: X -> Y,~d: X -> X,~e: Y -> Y,~g: Y -> Y,
        ~ok: B.Bits -> V.Vec -> K.Upper -> Bool,
        ~equiv: @+p:B.Bits -> @+t:V.Vec -> @+y:K.Upper -> @+v:X -> {ok(p,t,y) == True{} : Bool} -> {U.units(p,t) == True{} : Bool} ->
          {test(K.image(p,t,y),v) == row0(left(p,t,y,v)) : Y},
        ~diag: @+v:X -> {e(row0(v)) == g(col(d(v))) : Y},
        +p: B.Bits,+t: V.Vec,+y: K.Upper,+v: X,q: {ok(p,t,y) == True{} : Bool},+h: {U.units(p,t) == True{} : Bool}) ->
  {lifted(~X,~Y,~test,~e,p,t,y,v) == source(~X,~Y,~left,~col,~d,~g,p,t,y,v) : Y}:
  +a = left(p,t,y,v)
  %diag(a) : {e(test(K.column(p,t,y),v)) == _ : Y}
  %K.complete(p,t,y,h) : {e(test(_,v)) == e(row0(a)) : Y}
  %equiv(p,t,y,v,q,h) : {e(test(K.image(p,t,y),v)) == e(_) : Y}
  {==}

def rewrite(~X: Data,~Y: Data,~add: Y -> Y -> Y,
            ~f: B.Bits -> V.Vec -> K.Upper -> X -> Y,~r: B.Bits -> V.Vec -> K.Upper -> X -> Y,
            ~ok: B.Bits -> V.Vec -> K.Upper -> Bool,
            ~step: @+p:B.Bits -> @+t:V.Vec -> @+y:K.Upper -> @+v:X -> {ok(p,t,y) == True{} : Bool} -> @+h:{U.units(p,t) == True{} : Bool} ->
              {f(p,t,y,v) == r(p,t,y,v) : Y},
            +p: B.Bits,+t: V.Vec,+v: X,+z: Y,+ys: Family,c: {valid(~ok,p,t,ys) == True{} : Bool},+h: {U.units(p,t) == True{} : Bool}) ->
  {sum(~X,~Y,~add,~f,p,t,v,z,ys) == sum(~X,~Y,~add,~r,p,t,v,z,ys) : Y}:
  match ys:
    case Nil{}: {==}
    case +y <> +tail:
      +l = sum(~X,~Y,~add,~f,p,t,v,z,y <> tail)
      F.both(ok(p,t,y),valid(~ok,p,t,tail),c,{l == sum(~X,~Y,~add,~r,p,t,v,z,y <> tail) : Y},q => m =>
        %step(p,t,y,v,q,h) : {l == add(_,sum(~X,~Y,~add,~r,p,t,v,z,tail)) : Y}
        %rewrite(~X,~Y,~add,~f,~r,~ok,~step,p,t,v,z,tail,m,h) : {l == add(f(p,t,y,v),_) : Y}
        {==})

# For a fixed corner, the indicator is the sum of the indicators
# of its full columns. It is also the sum over its full rows.
# Both decompositions are needed only at a unit corner.
def Both(-Y: Data,+a: Y,+b: Y,+c: Y) -> Type:
  ({a == b : Y} & {a == c : Y})

def transfer(~X: Data,~Y: Data,~add: Y -> Y -> Y,~ok: B.Bits -> V.Vec -> K.Upper -> Bool,
             ~rows: K.Column -> X -> Y,~cols: K.Column -> X -> Y,
             ~left: B.Bits -> V.Vec -> K.Upper -> X -> X,~right: B.Bits -> V.Vec -> K.Upper -> Y -> Y,
             ~row0: X -> Y,~col: X -> Y,~d: X -> X,~e: Y -> Y,~g: Y -> Y,
             ~a: @+p:B.Bits -> @+t:V.Vec -> @+y:K.Upper -> @+v:X -> {ok(p,t,y) == True{} : Bool} ->
               {U.units(p,t) == True{} : Bool} -> {cols(K.image(p,t,y),v) == right(p,t,y,col(v)) : Y},
             ~b: @+p:B.Bits -> @+t:V.Vec -> @+y:K.Upper -> @+v:X -> {ok(p,t,y) == True{} : Bool} ->
               {U.units(p,t) == True{} : Bool} -> {rows(K.image(p,t,y),v) == row0(left(p,t,y,v)) : Y},
             ~diag: @+v:X -> {e(row0(v)) == g(col(d(v))) : Y},
             +p: B.Bits,+t: V.Vec,+v: X,+z: Y,+ys: Family,+value: Y,
             +h: {U.units(p,t) == True{} : Bool},+c: {valid(~ok,p,t,ys) == True{} : Bool},
             split: Both(Y,value,sum(~X,~Y,~add,~(lifted(~X,~Y,~cols,~e)),p,t,v,z,ys),
                                sum(~X,~Y,~add,~(lifted(~X,~Y,~rows,~e)),p,t,v,z,ys))) ->
  Both(Y,value,sum(~X,~Y,~add,~(target(~X,~Y,~right,~col,~e)),p,t,v,z,ys),
               sum(~X,~Y,~add,~(source(~X,~Y,~left,~col,~d,~g)),p,t,v,z,ys)):
  (u,w) = split
  (%rewrite(~X,~Y,~add,~(lifted(~X,~Y,~cols,~e)),~(target(~X,~Y,~right,~col,~e)),~ok,
      ~(column(~X,~Y,~cols,~right,~col,~e,~ok,~a)),p,t,v,z,ys,c,h) : {value == _ : Y} u,
   %rewrite(~X,~Y,~add,~(lifted(~X,~Y,~rows,~e)),~(source(~X,~Y,~left,~col,~d,~g)),~ok,
      ~(row(~X,~Y,~rows,~left,~row0,~col,~d,~e,~g,~ok,~b,~diag)),p,t,v,z,ys,c,h) : {value == _ : Y} w)

# Apply transfer on the surviving groups, and derive the zero on
# the other groups from ramification. Any common character factor
# can then be applied to the two equalities before summation.
def corner(~X: Data,~Y: Data,~G: Data,~res: G -> Nat,~act: Nat -> G -> X -> X,~sub: X -> X -> X,
           ~read: V.Vec -> X -> Y,+p: B.Bits,+t: V.Vec,+v: X,+z: Y,+out: Y,+input: Y,
           field: {F.field(p) == True{} : Bool},ram: A.Ramified(~X,~G,~res,~act,~sub,p,L.width(t),v),
           linear: @+a:X -> @+b:X -> {read(t,b) == read(t,a) : Y} -> {read(t,sub(a,b)) == z : Y},
           equiv: A.Equivariance(~X,~Y,~G,~res,~act,~read,p,t),
           surviving: {U.units(p,t) == True{} : Bool} -> Both(Y,read(t,v),out,input)) ->
  Both(Y,read(t,v),F.select(Y,U.units(p,t),out,z),F.select(Y,U.units(p,t),input,z)):
  +m = U.units(p,t)
  +x = read(t,v)
  F.decide(m,Both(Y,x,F.select(Y,m,out,z),F.select(Y,m,input,z)),
    +q => %Equal.sym(Bool,m,True{},q) : Both(Y,x,F.select(Y,_,out,z),F.select(Y,_,input,z))
      surviving(q),
    +q => %Equal.sym(Bool,m,False{},q) : Both(Y,x,F.select(Y,_,out,z),F.select(Y,_,input,z))
      %Equal.sym(Y,x,z,A.vanish(~X,~Y,~G,~res,~act,~sub,~read,p,t,v,z,ram,U.missing(p,t,field,q),linear,equiv)) :
        Both(Y,_,z,z)
      ({==},{==}))
