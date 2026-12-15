import Base
import ../adder/monotone.bend as M
import ../adder/proof.bend as P

# Preimages through a product of maps, one factor at a time.
# The current subspace meets the image in dimension hit. The preimage
# maps onto that intersection with kernel of dimension kernel.
type Steps is Data:
  Stop{}
  Via{hit: Nat,miss: Nat,kernel: Nat,rest: Steps}

def count(xs: Steps) -> Nat:
  match xs:
    case Stop{}: 0n
    case Via{_,_,_,tail}: 1n+count(tail)

def cost(xs: Steps,cap: Nat) -> Nat: Nat.mul(count(xs),cap)

def Path(xs: Steps,x: Nat,y: Nat,+cap: Nat) -> Type:
  match xs:
    case Stop{}: {x == y : Nat}
    case Via{+hit,miss,+kernel,tail}:
      ({Nat.add(hit,miss) == x : Nat} &
        (M.Le(kernel,cap) & Path(tail,Nat.add(hit,kernel),y,cap)))

def bound(+xs: Steps,+x: Nat,+y: Nat,+cap: Nat,p: Path(xs,x,y,cap)) ->
  M.Le(y,Nat.add(x,cost(xs,cap))):
  match xs:
    case Stop{}:
      %p : M.Le(_,Nat.add(x,0n))
      M.append(x,0n)
    case Via{+hit,+miss,+kernel,+tail}:
      (dim,h) = p
      (small,rest) = h
      +t = cost(tail,cap)
      +z = Nat.add(hit,kernel)
      +w = Nat.add(x,cap)
      M.trans(y,Nat.add(z,t),Nat.add(x,Nat.add(cap,t)),
        bound(tail,z,y,cap,rest),
        %P.assoc(x,cap,t) : M.Le(Nat.add(z,t),_)
        M.sum(z,w,t,t,M.sum(hit,x,kernel,cap,
          %dim : M.Le(hit,_)
          M.append(hit,miss),small),M.same(t)))
