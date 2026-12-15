import Base
import ../adder/binary.bend as B
import ./cyclic.bend as C
import ./cyclic_sum.bend as L
import ./pairing.bend as V
import ./positive.bend as N

# Iterate a residue box from the least significant coordinate.
def width(ds: V.Vec) -> Nat: List.length(&2,Nat,ds)
def total(~X: Data,~f: @+p:B.Bits -> @+v:X -> @+xs:V.Vec -> Nat,
        +p: B.Bits,+v: X,d: Nat,n: Nat,+xs: V.Vec) -> Nat:
  match d:
    case 0n: f(p,v,xs)
    case 1n++r:
      match n:
        case 0n: 0n
        case 1n++k:
          Nat.add(total(~X,~f,p,v,r,N.value(p),C.red(p,k) <> xs),total(~X,~f,p,v,1n+r,k,xs))

# Present a slice of the box as a cyclic sum with a variable origin.
type Slice<-X: Data> is Data:
  At{p: B.Bits,v: X,d: Nat,xs: V.Vec}
def entry(~X: Data,~f: @+p:B.Bits -> @+v:X -> @+xs:V.Vec -> Nat,
        +s: Slice<X>,+i: Nat) -> Nat:
  match s:
    case At{+p,v,d,xs}: total(~X,~f,p,v,d,N.value(p),i <> xs)
def window(~X: Data,~f: @+p:B.Bits -> @+v:X -> @+xs:V.Vec -> Nat,
        +p: B.Bits,v: X,d: Nat,xs: V.Vec,a: Nat,n: Nat) -> Nat:
  L.sum(~Slice<X>,~(entry(~X,~f)),p,At{p,v,d,xs},a,n)
def base(~X: Data,~f: @+p:B.Bits -> @+v:X -> @+xs:V.Vec -> Nat,
        +p: B.Bits,+v: X,+d: Nat,+xs: V.Vec,+n: Nat) ->
  {window(~X,~f,p,v,d,xs,0n,n) == total(~X,~f,p,v,1n+d,n,xs) : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      %base(~X,~f,p,v,d,xs,k) :
        {window(~X,~f,p,v,d,xs,0n,1n+k) == Nat.add(total(~X,~f,p,v,d,N.value(p),C.red(p,k) <> xs),_) : Nat}
      {==}
def rotated(~X: Data,~f: @+p:B.Bits -> @+v:X -> @+xs:V.Vec -> Nat,
        +p: B.Bits,+v: X,+d: Nat,+xs: V.Vec,+a: Nat) ->
  {window(~X,~f,p,v,d,xs,a,N.value(p)) == total(~X,~f,p,v,1n+d,N.value(p),xs) : Nat}:
  %base(~X,~f,p,v,d,xs,N.value(p)) : {window(~X,~f,p,v,d,xs,a,N.value(p)) == _ : Nat}
  L.rotate(~Slice<X>,~(entry(~X,~f)),p,At{p,v,d,xs},a)

def shifted(~X: Data,~f: @+p:B.Bits -> @+v:X -> @+xs:V.Vec -> Nat,
        +p: B.Bits,+w: X,ds: V.Vec,n: Nat,ys: V.Vec) -> Nat:
  match ds:
    case Nil{}: f(p,w,ys)
    case a <> tail: window(~X,~f,p,w,width(tail),ys,a,n)
def whole(~X: Data,~f: @+p:B.Bits -> @+v:X -> @+xs:V.Vec -> Nat,
        +p: B.Bits,+w: X,+ds: V.Vec,+ys: V.Vec) ->
  {shifted(~X,~f,p,w,ds,N.value(p),ys) == total(~X,~f,p,w,width(ds),N.value(p),ys) : Nat}:
  match ds:
    case Nil{}: {==}
    case +a <> +tail: rotated(~X,~f,p,w,width(tail),ys,a)

# Relate corresponding values before summing. One displacement
# per coordinate. Zero dimensions give one point.
def Corresponds(~X: Data,~f: @+p:B.Bits -> @+v:X -> @+xs:V.Vec -> Nat,
        +p: B.Bits,+v: X,+w: X,ds: V.Vec,n: Nat,+xs: V.Vec,+ys: V.Vec) -> Type:
  match ds:
    case Nil{}: {f(p,w,ys) == f(p,v,xs) : Nat}
    case +a <> +tail:
      match n:
        case 0n: {0n == 0n : Nat}
        case 1n++k:
          (Corresponds(~X,~f,p,v,w,tail,N.value(p),C.red(p,k) <> xs,C.red(p,Nat.add(a,k)) <> ys) &
           Corresponds(~X,~f,p,v,w,a <> tail,k,xs,ys))
# At each digit every target occurs once. The induction needs no
# supplied permutation.
def sound(~X: Data,~f: @+p:B.Bits -> @+v:X -> @+xs:V.Vec -> Nat,
        +p: B.Bits,+v: X,+w: X,+ds: V.Vec,+n: Nat,+xs: V.Vec,+ys: V.Vec,
          h: Corresponds(~X,~f,p,v,w,ds,n,xs,ys)) ->
  {shifted(~X,~f,p,w,ds,n,ys) == total(~X,~f,p,v,width(ds),n,xs) : Nat}:
  match ds:
    case Nil{}: h
    case +a <> +tail:
      match n:
        case 0n: {==}
        case 1n++k:
          (one,more) = h
          +d = width(tail)
          +t = N.value(p)
          +x: V.Vec = C.red(p,k) <> xs
          +y: V.Vec = C.red(p,Nat.add(a,k)) <> ys
          +l = shifted(~X,~f,p,w,a <> tail,1n+k,ys)
          %sound(~X,~f,p,v,w,tail,t,x,y,one) : {l == Nat.add(_,total(~X,~f,p,v,1n+d,k,xs)) : Nat}
          %sound(~X,~f,p,v,w,a <> tail,k,xs,ys,more) :
              {l == Nat.add(shifted(~X,~f,p,w,tail,t,y),_) : Nat}
          %whole(~X,~f,p,w,tail,y) : {Nat.add(_,window(~X,~f,p,w,d,ys,a,k)) == Nat.add(shifted(~X,~f,p,w,tail,t,y),window(~X,~f,p,w,d,ys,a,k)) : Nat}
          {==}

def exchange(~X: Data,~f: @+p:B.Bits -> @+v:X -> @+xs:V.Vec -> Nat,
             +p: B.Bits,+v: X,+w: X,+ds: V.Vec,h: Corresponds(~X,~f,p,v,w,ds,N.value(p),[],[])) ->
  {total(~X,~f,p,w,width(ds),N.value(p),[]) == total(~X,~f,p,v,width(ds),N.value(p),[]) : Nat}:
  %whole(~X,~f,p,w,ds,[]) : {_ == total(~X,~f,p,v,width(ds),N.value(p),[]) : Nat}
  sound(~X,~f,p,v,w,ds,N.value(p),[],[],h)
