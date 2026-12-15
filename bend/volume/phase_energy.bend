import Base
import ../adder/binary.bend as B
import ../math/cyclic.bend as C
import ../math/cyclic_sum.bend as L
import ../math/positive.bend as N
import ./branch_sum.bend as S
import ./inverses.bend as U
import ./phase_distance.bend as D
import ./sign_orbit.bend as Z

# A block stores N-1 signed coefficients. Read the omitted coefficient
# as zero. Turning a block cycles all N slots, then subtracts the new
# last coefficient everywhere. The result need not be materialized.
type Block is Data:
  Start{offset: Nat,values: S.Vector}
  Turn{back: Nat,t: Z.Atom,source: Block}
def slot(omit: Bool,v: S.Vector,i: Nat) -> Z.Atom:
  match omit:
    case True{}: Z.num(0n,0n)
    case False{}: S.at(v,i)
def read(+p: B.Bits,v: Block,+i: Nat) -> Z.Atom:
  match v:
    case Start{offset,values}: slot(Nat.is_eq(i,B.value(p)),values,Nat.add(offset,i))
    case Turn{a,t,u}: Z.sub(read(p,u,C.red(p,Nat.add(a,i))),t)
def offset(+p: B.Bits,+v: Block,a: Nat) -> Z.Atom:
  read(p,v,C.red(p,Nat.add(a,B.value(p))))
def turn(+p: B.Bits,+v: Block,+a: Nat) -> Block: Turn{a,offset(p,v,a),v}

# Sum over ordered pairs to keep the entire calculation integral.
type Row is Data:
  At{p: B.Bits,v: Block,x: Z.Atom}
type Table is Data:
  On{p: B.Bits,v: Block}
def cell(+r: Row,+j: Nat) -> Nat:
  match r:
    case At{p,v,x}: D.distance(x,read(p,v,j))
def line(+p: B.Bits,+v: Block,+x: Z.Atom,a: Nat,n: Nat) -> Nat:
  L.sum(~Row,~cell,p,At{p,v,x},a,n)
def row(+s: Table,+i: Nat) -> Nat:
  match s:
    case On{+p,+v}: line(p,v,read(p,v,i),0n,N.value(p))
def table(+p: B.Bits,+v: Block,a: Nat,n: Nat) -> Nat:
  L.sum(~Table,~row,p,On{p,v},a,n)
def energy(+p: B.Bits,v: Block) -> Nat: table(p,v,0n,N.value(p))

# A certificate checks the signed coefficients, never their energy.
def sample(+p: B.Bits,v: Block,a: Nat,k: Nat) -> Z.Atom:
  read(p,v,C.red(p,Nat.add(a,k)))
def test(+p: B.Bits,+v: Block,+w: Block,+a: Nat,+t: Z.Atom,+k: Nat) -> Bool:
  D.same(sample(p,w,0n,k),Z.sub(sample(p,v,a,k),t))
def check(+p: B.Bits,+v: Block,+w: Block,+a: Nat,+t: Z.Atom,n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n++k: test(p,v,w,a,t,k) && check(p,v,w,a,t,k)

def inner(+p: B.Bits,+v: Block,+w: Block,+a: Nat,+t: Z.Atom,+x: Z.Atom,+y: Z.Atom,+n: Nat,
          +e: {D.same(y,Z.sub(x,t)) == True{} : Bool},h: {check(p,v,w,a,t,n) == True{} : Bool}) ->
  {line(p,w,y,0n,n) == line(p,v,x,a,n) : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      +l = line(p,w,y,0n,1n+k)
      +r = line(p,v,x,a,1n+k)
      U.both(test(p,v,w,a,t,k),check(p,v,w,a,t,k),h,{l == r : Nat},one => more =>
        %D.shifted(y,sample(p,w,0n,k),x,sample(p,v,a,k),t,e,one) :
          {l == Nat.add(_,line(p,v,x,a,k)) : Nat}
        %inner(p,v,w,a,t,x,y,k,e,more) :
          {l == Nat.add(D.distance(y,sample(p,w,0n,k)),_) : Nat}
        {==})

def full(+p: B.Bits,+v: Block,+w: Block,+a: Nat,+t: Z.Atom,+i: Nat,
         e: {test(p,v,w,a,t,i) == True{} : Bool},
         h: {check(p,v,w,a,t,N.value(p)) == True{} : Bool}) ->
  {row(On{p,w},C.red(p,i)) == row(On{p,v},C.red(p,Nat.add(a,i))) : Nat}:
  +x = sample(p,v,a,i)
  %L.rotate(~Row,~cell,p,At{p,v,x},a) : {row(On{p,w},C.red(p,i)) == _ : Nat}
  inner(p,v,w,a,t,x,sample(p,w,0n,i),N.value(p),e,h)

def outer(+p: B.Bits,+v: Block,+w: Block,+a: Nat,+t: Z.Atom,+n: Nat,
          +all: {check(p,v,w,a,t,N.value(p)) == True{} : Bool},h: {check(p,v,w,a,t,n) == True{} : Bool}) ->
  {table(p,w,0n,n) == table(p,v,a,n) : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      +l = table(p,w,0n,1n+k)
      +r = table(p,v,a,1n+k)
      U.both(test(p,v,w,a,t,k),check(p,v,w,a,t,k),h,{l == r : Nat},one => more =>
        %full(p,v,w,a,t,k,one,all) : {l == Nat.add(_,table(p,v,a,k)) : Nat}
        %outer(p,v,w,a,t,k,all,more) : {l == Nat.add(row(On{p,w},C.red(p,k)),_) : Nat}
        {==})

def preserve(+p: B.Bits,+v: Block,+w: Block,+a: Nat,+t: Z.Atom,
             +h: {check(p,v,w,a,t,N.value(p)) == True{} : Bool}) ->
  {energy(p,w) == energy(p,v) : Nat}:
  %L.rotate(~Table,~row,p,On{p,v},a) : {energy(p,w) == _ : Nat}
  outer(p,v,w,a,t,N.value(p),h,h)

def reflexive(+x: Nat) -> {Nat.is_eq(x,x) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+k: reflexive(k)
def identity(+x: Z.Atom) -> {D.same(x,x) == True{} : Bool}:
  reflexive(Nat.add(D.pos(x),D.neg(x)))

def rotated(+p: B.Bits,+v: Block,+a: Nat,+t: Z.Atom,+n: Nat) ->
  {check(p,v,Turn{a,t,v},a,t,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++k:
      +x = Z.sub(sample(p,v,a,k),t)
      +r = check(p,v,Turn{a,t,v},a,t,k)
      %Equal.sym(Bool,r,True{},rotated(p,v,a,t,k)) : {(test(p,v,Turn{a,t,v},a,t,k) && _) == True{} : Bool}
      %Equal.sym(Nat,C.red(p,Nat.add(a,C.red(p,k))),C.red(p,Nat.add(a,k)),C.add_right(p,a,k)) :
        {(D.same(Z.sub(read(p,v,_),t),x) && True{}) == True{} : Bool}
      %Equal.sym(Bool,D.same(x,x),True{},identity(x)) : {(_ && True{}) == True{} : Bool}
      {==}
def invariant(+p: B.Bits,+v: Block,+a: Nat) ->
  {energy(p,turn(p,v,a)) == energy(p,v) : Nat}:
  preserve(p,v,turn(p,v,a),a,offset(p,v,a),rotated(p,v,a,offset(p,v,a),N.value(p)))
