import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/cyclic.bend as C
import ../math/pairing.bend as V
import ../math/positive.bend as N
import ../math/products.bend as A
import ./branch_sum.bend as S
import ./phase_distance.bend as D
import ./phase_energy.bend as E
import ./weyl_field.bend as G

def norm(+p: B.Bits,+v: E.Block,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n++k: Nat.add(D.square(E.sample(p,v,0n,k)),norm(p,v,k))

def total(+p: B.Bits,+v: G.Field,d: Nat,n: Nat,+xs: V.Vec) -> Nat:
  match d:
    case 0n: norm(p,G.block(p,v,xs),B.value(p))
    case 1n++r:
      match n:
        case 0n: 0n
        case 1n++k:
          Nat.add(total(p,v,r,N.value(p),C.red(p,k) <> xs),total(p,v,1n+r,k,xs))

# The field walk fixes the low digits first. Hold that suffix fixed
# while the high digits range over a consecutive interval.
def weight(+p: B.Bits,v: S.Vector,xs: V.Vec,j: Nat) -> Nat:
  norm(p,E.Start{Nat.mul(G.index(p,xs,j),B.value(p)),v},B.value(p))
def stride(+p: B.Bits,+v: S.Vector,+xs: V.Vec,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n++k: Nat.add(weight(p,v,xs,k),stride(p,v,xs,k))
def row(+p: B.Bits,+v: S.Vector,+xs: V.Vec,+r: Nat,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n++k: Nat.add(weight(p,v,k <> xs,r),row(p,v,xs,r,k))
def rows(+p: B.Bits,+v: S.Vector,+xs: V.Vec,r: Nat,+n: Nat) -> Nat:
  match r:
    case 0n: 0n
    case 1n++j: Nat.add(row(p,v,xs,j,n),rows(p,v,xs,j,n))

def blank(+p: B.Bits,+v: S.Vector,+xs: V.Vec,+r: Nat) ->
  {rows(p,v,xs,r,0n) == 0n : Nat}:
  match r:
    case 0n: {==}
    case 1n+j: blank(p,v,xs,j)
def column(+p: B.Bits,+v: S.Vector,+xs: V.Vec,+r: Nat,+n: Nat) ->
  {rows(p,v,xs,r,1n+n) == Nat.add(stride(p,v,n <> xs,r),rows(p,v,xs,r,n)) : Nat}:
  match r:
    case 0n: {==}
    case 1n++j:
      +a = weight(p,v,n <> xs,j)
      +b = row(p,v,xs,j,n)
      +c = stride(p,v,n <> xs,j)
      +d = rows(p,v,xs,j,n)
      +l = rows(p,v,xs,1n+j,1n+n)
      %P.interchange(a,b,c,d) : {l == _ : Nat}
      %column(p,v,xs,j,n) : {l == Nat.add(Nat.add(a,b),_) : Nat}
      {==}

def append_row(+p: B.Bits,+v: S.Vector,+xs: V.Vec,+r: Nat,+n: Nat) ->
  {stride(p,v,xs,Nat.add(Nat.mul(r,N.value(p)),n)) ==
    Nat.add(row(p,v,xs,r,n),stride(p,v,xs,Nat.mul(r,N.value(p)))) : Nat}:
  match n:
    case 0n:
      +a = Nat.mul(r,N.value(p))
      %P.zero(a) : {stride(p,v,xs,Nat.add(a,0n)) == stride(p,v,xs,_) : Nat}
      {==}
    case 1n++k:
      +a = Nat.mul(r,N.value(p))
      +b = weight(p,v,k <> xs,r)
      +c = row(p,v,xs,r,k)
      +d = stride(p,v,xs,a)
      +l = stride(p,v,xs,1n+Nat.add(a,k))
      %Equal.sym(Nat,Nat.add(a,1n+k),1n+Nat.add(a,k),P.succ(a,k)) :
        {stride(p,v,xs,_) == Nat.add(Nat.add(b,c),d) : Nat}
      %Equal.sym(Nat,Nat.add(Nat.add(b,c),d),Nat.add(b,Nat.add(c,d)),P.assoc(b,c,d)) :
        {l == _ : Nat}
      %append_row(p,v,xs,r,k) : {l == Nat.add(b,_) : Nat}
      {==}

def join(+p: B.Bits,+v: S.Vector,+xs: V.Vec,+r: Nat) ->
  {rows(p,v,xs,r,N.value(p)) == stride(p,v,xs,Nat.mul(r,N.value(p))) : Nat}:
  match r:
    case 0n: {==}
    case 1n++j:
      +a = N.value(p)
      +l = rows(p,v,xs,1n+j,a)
      +t = Nat.mul(j,a)
      %P.comm(t,a) : {l == stride(p,v,xs,_) : Nat}
      %Equal.sym(Nat,stride(p,v,xs,Nat.add(t,a)),Nat.add(row(p,v,xs,j,a),stride(p,v,xs,t)),
        append_row(p,v,xs,j,a)) : {l == _ : Nat}
      %join(p,v,xs,j) : {l == Nat.add(row(p,v,xs,j,a),_) : Nat}
      {==}

def part(+p: B.Bits,+v: S.Vector,+xs: V.Vec,d: Nat,n: Nat) -> Nat:
  match d:
    case 0n: weight(p,v,xs,0n)
    case 1n+k: rows(p,v,xs,N.repeat(N.value(p),k),n)

def complete(+p: B.Bits,+v: S.Vector,+xs: V.Vec,+d: Nat) ->
  {part(p,v,xs,d,N.value(p)) == stride(p,v,xs,N.repeat(N.value(p),d)) : Nat}:
  match d:
    case 0n: Equal.sym(Nat,stride(p,v,xs,1n),weight(p,v,xs,0n),P.zero(weight(p,v,xs,0n)))
    case 1n++j:
      +a = N.value(p)
      +r = N.repeat(a,j)
      %A.flip(r,a) : {rows(p,v,xs,r,a) == stride(p,v,xs,_) : Nat}
      join(p,v,xs,r)

def layout(+p: B.Bits,+v: S.Vector,+d: Nat,+n: Nat,+xs: V.Vec,
           +h: {Nat.is_le(n,N.value(p)) == True{} : Bool}) ->
  {total(p,G.Plain{v},d,n,xs) == part(p,v,xs,d,n) : Nat}:
  match d:
    case 0n: {==}
    case 1n++j:
      match n:
        case 0n:
          +r = N.repeat(N.value(p),j)
          Equal.sym(Nat,rows(p,v,xs,r,0n),0n,blank(p,v,xs,r))
        case 1n++k:
          +a = N.value(p)
          +r = N.repeat(a,j)
          +l = total(p,G.Plain{v},1n+j,1n+k,xs)
          +z: V.Vec = C.red(p,k) <> xs
          %Equal.sym(Nat,rows(p,v,xs,r,1n+k),Nat.add(stride(p,v,k <> xs,r),rows(p,v,xs,r,k)),column(p,v,xs,r,k)) : {l == _ : Nat}
          %C.small(p,k,h) : {l == Nat.add(stride(p,v,_ <> xs,r),rows(p,v,xs,r,k)) : Nat}
          %complete(p,v,z,j) : {l == Nat.add(_,rows(p,v,xs,r,k)) : Nat}
          %layout(p,v,j,a,z,M.same(a)) : {l == Nat.add(_,rows(p,v,xs,r,k)) : Nat}
          %layout(p,v,1n+j,k,xs,M.more(k,B.value(p),h)) :
            {l == Nat.add(total(p,G.Plain{v},j,a,z),_) : Nat}
          {==}

# The omitted coordinate is never accessed in the flat vector.
def unequal(+x: Nat,+y: Nat,h: M.Le(1n+x,y)) -> {Nat.is_eq(x,y) == False{} : Bool}:
  match x y:
    case +i 0n: M.impossible({Nat.is_eq(i,0n) == False{} : Bool},h)
    case 0n 1n+j: {==}
    case 1n+i 1n+j: unequal(i,j,h)

def kept(+p: B.Bits,+v: S.Vector,+a: Nat,+k: Nat,+h: {Nat.is_le(1n+k,B.value(p)) == True{} : Bool}) ->
  {D.square(E.sample(p,E.Start{a,v},0n,k)) == D.square(S.at(v,Nat.add(a,k))) : Nat}:
  +l = D.square(E.sample(p,E.Start{a,v},0n,k))
  %unequal(k,B.value(p),h) :
    {l == D.square(E.slot(_,v,Nat.add(a,k))) : Nat}
  %C.small(p,k,M.trans(k,1n+k,B.value(p),M.more(k,k,M.same(k)),h)) :
    {l == D.square(E.read(p,E.Start{a,v},_)) : Nat}
  {==}

def pack(+p: B.Bits,+v: S.Vector,+a: Nat,+n: Nat,+h: {Nat.is_le(n,B.value(p)) == True{} : Bool}) ->
  {Nat.add(norm(p,E.Start{a,v},n),S.norm(a,v)) == S.norm(Nat.add(a,n),v) : Nat}:
  match n:
    case 0n:
      %P.zero(a) : {S.norm(_,v) == S.norm(Nat.add(a,0n),v) : Nat}
      {==}
    case 1n++k:
      +b: E.Block = E.Start{a,v}
      +x = D.square(E.sample(p,b,0n,k))
      +y = norm(p,b,k)
      +z = S.norm(a,v)
      +l = Nat.add(x,Nat.add(y,z))
      %Equal.sym(Nat,Nat.add(Nat.add(x,y),z),l,P.assoc(x,y,z)) : {_ == S.norm(Nat.add(a,1n+k),v) : Nat}
      %Equal.sym(Nat,Nat.add(a,1n+k),1n+Nat.add(a,k),P.succ(a,k)) : {l == S.norm(_,v) : Nat}
      %kept(p,v,a,k,h) : {l == Nat.add(_,S.norm(Nat.add(a,k),v)) : Nat}
      %pack(p,v,a,k,M.trans(k,1n+k,B.value(p),M.more(k,k,M.same(k)),h)) : {l == Nat.add(x,_) : Nat}
      {==}

def unpack(+p: B.Bits,+v: S.Vector,+n: Nat) ->
  {stride(p,v,[],n) == S.norm(Nat.mul(n,B.value(p)),v) : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      +a = Nat.mul(k,B.value(p))
      +b = B.value(p)
      +l = stride(p,v,[],1n+k)
      %P.comm(a,b) : {l == S.norm(_,v) : Nat}
      %pack(p,v,a,b,M.same(b)) : {l == _ : Nat}
      %unpack(p,v,k) : {l == Nat.add(weight(p,v,[],k),_) : Nat}
      {==}

def flat(+p: B.Bits,+v: S.Vector,+d: Nat) ->
  {total(p,G.Plain{v},d,N.value(p),[]) == S.norm(Nat.mul(N.repeat(N.value(p),d),B.value(p)),v) : Nat}:
  +l = total(p,G.Plain{v},d,N.value(p),[])
  %unpack(p,v,N.repeat(N.value(p),d)) : {l == _ : Nat}
  %complete(p,v,[],d) : {l == _ : Nat}
  layout(p,v,d,N.value(p),[],M.same(N.value(p)))
