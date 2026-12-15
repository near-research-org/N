import Base
import ../adder/monotone.bend as M
import ./positive.bend as N
import ./power_laws.bend as W
import ./range.bend as R
import ./log_proof.bend as H

def step(+n: Nat,+m: Nat,+d: Nat,+r: Nat) ->
  {Nat.div.go(Nat.divmod.go(n,m,1n+d,r)) == 1n+Nat.div.go(Nat.divmod.go(n,m,d,r)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+k:
      match m:
        case 0n: step(k,r,1n+d,0n)
        case 1n+j: step(k,j,d,1n+r)

def more(+p: Nat) -> {H.terms(3n+p) == 1n+H.terms(p) : Nat}:
  %step(p,2n,0n,0n) : {H.terms(3n+p) == 1n+_ : Nat}
  {==}

# Adding three precision bits multiplies the scale by eight.
# Every additional Horner term shrinks the tail by at least nine.
def bound(+p: Nat) -> M.Le(R.pow(p),N.repeat(9n,H.terms(p))):
  match p:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n+k:
      %Equal.sym(Nat,H.terms(3n+k),1n+H.terms(k),more(k)) :
        M.Le(R.pow(3n+k),N.repeat(9n,_))
      %Equal.sym(Nat,R.pow(3n+k),Nat.mul(8n,R.pow(k)),W.dyadic(3n,k)) :
        M.Le(_,Nat.mul(9n,N.repeat(9n,H.terms(k))))
      M.product(8n,9n,R.pow(k),N.repeat(9n,H.terms(k)),{==},bound(k))
