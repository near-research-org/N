import Base
import ../adder/binary.bend as B
import ../math/cyclic.bend as C
import ../math/cyclic_sum.bend as L
import ../math/positive.bend as N
import ./phase_energy.bend as E
import ./phase_product.bend as Q
import ./sign_orbit.bend as Z
import ./signed_sum.bend as S

# The coefficient at lag l in conjugate(v) * w modulo z^N = 1.
type Slots is Data:
  At{p: B.Bits,v: E.Block,w: E.Block,b: Bool,l: Nat}
def term(+s: Slots,+i: Nat) -> Nat:
  match s:
    case At{+p,v,w,b,l}: Q.part(b,E.read(p,v,i),E.read(p,w,C.red(p,Nat.add(l,i))))
def window(+p: B.Bits,v: E.Block,w: E.Block,b: Bool,l: Nat,a: Nat,n: Nat) -> Nat:
  L.sum(~Slots,~term,p,At{p,v,w,b,l},a,n)
def component(+p: B.Bits,+v: E.Block,+w: E.Block,+b: Bool,+l: Nat) -> Nat:
  window(p,v,w,b,l,0n,N.value(p))

# Subtract the same reference coefficient from every slot.
# r=N-1 is the stored basis. Other r directly compare two lags.
def rail(+p: B.Bits,+v: E.Block,+w: E.Block,+b: Bool,+l: Nat,+r: Nat) -> Nat:
  Nat.add(component(p,v,w,b,l),component(p,v,w,Bool.not(b),r))
def coefficient(+p: B.Bits,+v: E.Block,+w: E.Block,+l: Nat,+r: Nat) -> Z.Atom:
  S.reduced(rail(p,v,w,False{},l,r),rail(p,v,w,True{},l,r))
