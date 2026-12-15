import Base
import ../adder/binary.bend as B
import ../adder/proof.bend as P
import ./character.bend as H
import ./cyclic.bend as C
import ./cyclic_pair.bend as R
import ./dual.bend as D
import ./fourier.bend as F
import ./pairing.bend as V
import ./positive.bend as N
import ./weyl.bend as W
import ./weyl_loop.bend as L

# Walk the box, recording the chosen digits in reverse order.
# The direct reader waits until the leaf and performs one move.
type Trail is Data:
  Start{}
  Taken{k: Nat,j: Nat,rest: Trail}
def frequencies(t: Trail,ks: V.Vec) -> V.Vec:
  match t:
    case Start{}: ks
    case Taken{k,_,tail}: frequencies(tail,k <> ks)
def chosen(t: Trail) -> V.Vec:
  match t:
    case Start{}: []
    case Taken{_,j,tail}: j <> chosen(tail)
def digits(t: V.Vec,js: V.Vec) -> V.Vec:
  match t:
    case Nil{}: js
    case j <> tail: digits(tail,j <> js)
def phase(t: Trail,a: Nat) -> Nat:
  match t:
    case Start{}: a
    case Taken{k,j,tail}: Nat.add(phase(tail,a),Nat.mul(k,j))
def exponent(s: W.State) -> Nat:
  match s:
    case W.At{_,r}: r

def direct(+p: B.Bits,+i: Nat,+w: V.Vec,+x: V.Vec,+y: V.Vec,+a: Nat,d: Nat,n: Nat,+t: V.Vec) -> Nat:
  match d:
    case 0n: H.hit(i,exponent(W.act(p,D.move(w,digits(t,[])),W.At{D.delta(p,x,y),a})))
    case 1n++r:
      match n:
        case 0n: 0n
        case 1n++j:
          Nat.add(direct(p,i,w,x,y,a,r,N.value(p),j <> t),direct(p,i,w,x,y,a,1n+r,j,t))

def collect(+t: Trail,+a: Nat,+ks: V.Vec,+js: V.Vec) ->
  {Nat.add(a,V.dot(frequencies(t,ks),digits(chosen(t),js))) == Nat.add(phase(t,a),V.dot(ks,js)) : Nat}:
  match t:
    case Start{}: {==}
    case Taken{+k,+j,+rest}:
      +x = phase(rest,a)
      +y = Nat.mul(k,j)
      +z = V.dot(ks,js)
      %Equal.sym(Nat,Nat.add(Nat.add(x,y),z),Nat.add(x,Nat.add(y,z)),P.assoc(x,y,z)) :
        {Nat.add(a,V.dot(frequencies(rest,k <> ks),digits(chosen(rest),j <> js))) == _ : Nat}
      collect(rest,a,k <> ks,j <> js)

def exact(+p: B.Bits,+i: Nat,+w: V.Vec,+x: V.Vec,+y: V.Vec,+a: Nat,+ks: V.Vec,+n: Nat,+t: Trail,
          +h: {D.steps(p,w,x,y) == frequencies(t,ks) : V.Vec}) ->
  {direct(p,i,w,x,y,a,L.width(ks),n,chosen(t)) == F.count(p,i,ks,phase(t,a),n) : Nat}:
  match ks:
    case Nil{}:
      +j = digits(chosen(t),[])
      +l = direct(p,i,w,x,y,a,0n,n,chosen(t))
      %P.zero(phase(t,a)) : {l == H.hit(i,C.red(p,_)) : Nat}
      %collect(t,a,[],[]) : {l == H.hit(i,C.red(p,_)) : Nat}
      %h : {l == H.hit(i,C.red(p,Nat.add(a,V.dot(_,j)))) : Nat}
      Equal.cong(W.State,Nat,s => H.hit(i,exponent(s)),W.act(p,D.move(w,j),W.At{D.delta(p,x,y),a}),
        W.At{R.reduce(p,D.delta(p,x,y)),C.red(p,Nat.add(a,V.dot(D.steps(p,w,x,y),j)))},D.probe(p,w,j,x,y,a))
    case +k <> +tail:
      match n:
        case 0n: {==}
        case 1n++j:
          +l = direct(p,i,w,x,y,a,1n+L.width(tail),1n+j,chosen(t))
          +u: Trail = Taken{k,j,t}
          %exact(p,i,w,x,y,a,tail,N.value(p),u,h) : {l == Nat.add(_,F.count(p,i,k <> tail,phase(t,a),j)) : Nat}
          %exact(p,i,w,x,y,a,k <> tail,j,t,h) : {l == Nat.add(direct(p,i,w,x,y,a,L.width(tail),N.value(p),chosen(u)),_) : Nat}
          {==}

def replay(+p: B.Bits,+i: Nat,+w: V.Vec,+x: V.Vec,+y: V.Vec,+a: Nat) -> Nat:
  direct(p,i,w,x,y,a,L.width(w),N.value(p),[])
