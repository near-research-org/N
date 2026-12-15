import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/positive.bend as N
import ../math/power_laws.bend as W
import ../math/products.bend as A

# The j-th basis has one initial block and j blocks of width t.
# The final rank parameter uses k = (r + 1) - m and t + 1.
def rank(r: Nat,t: Nat,j: Nat) -> Nat: Nat.add(r,Nat.mul(j,t))
def last(r: Nat,t: Nat,+m: Nat) -> Nat: rank(Nat.sub(1n+r,m),1n+t,m)
def square(+x: Nat) -> Nat: Nat.mul(x,x)

def restore(+a: Nat,+m: Nat) -> M.Le(a,Nat.add(m,Nat.sub(a,m))):
  match a m:
    case 0n +j: M.zero(Nat.add(j,Nat.sub(0n,j)))
    case 1n+x 0n: M.same(1n+x)
    case 1n+x 1n+j: restore(x,j)

def ceiling(+r: Nat,+t: Nat,+j: Nat,+m: Nat,h: M.Le(j,m)) ->
  M.Le(rank(r,t,j),last(r,t,m)):
  +k = Nat.sub(1n+r,m)
  +u = Nat.mul(m,t)
  +a = rank(r,t,j)
  %Equal.sym(Nat,Nat.mul(m,1n+t),Nat.add(m,u),P.mul_succ(m,t)) : M.Le(a,Nat.add(k,_))
  %P.assoc(k,m,u) : M.Le(a,_)
  %P.comm(m,k) : M.Le(a,Nat.add(_,u))
  M.sum(r,Nat.add(m,k),Nat.mul(j,t),u,
    M.trans(r,1n+r,Nat.add(m,k),M.more(r,r,M.same(r)),restore(1n+r,m)),A.right(j,m,t,h))

def power(+p: B.Bits,+i: Nat,+j: Nat,h: M.Le(i,j)) ->
  M.Le(N.repeat(N.value(p),i),N.repeat(N.value(p),j)):
  match i j:
    case 0n 0n: {==}
    case 0n 1n+k:
      +u = N.repeat(N.value(p),k)
      M.trans(1n,u,Nat.mul(N.value(p),u),power(p,0n,k,M.zero(k)),M.append(u,Nat.mul(B.value(p),u)))
    case 1n+a 0n: M.impossible(M.Le(N.repeat(N.value(p),1n+a),1n),h)
    case 1n+a 1n+b:
      +q = N.value(p)
      A.left(q,N.repeat(q,a),N.repeat(q,b),power(p,a,b,h))

# q = g^f is the number of possible residue labels per entry.
# Positive bases use the predecessor encoding of math/positive.
def cap(g: B.Bits,f: Nat,n: Nat) -> Nat: N.repeat(N.value(g),Nat.mul(f,square(n)))
def rewrite(+g: B.Bits,+f: Nat,+n: Nat) ->
  {N.repeat(N.value(N.power(g,f)),square(n)) == cap(g,f,n) : Nat}:
  +a = N.value(g)
  +d = square(n)
  %A.flip(d,f) : {N.repeat(N.value(N.power(g,f)),d) == N.repeat(a,_) : Nat}
  %W.iterate(a,f,d) : {N.repeat(N.value(N.power(g,f)),d) == _ : Nat}
  %N.power_ok(g,f) : {N.repeat(N.value(N.power(g,f)),d) == N.repeat(_,d) : Nat}
  {==}
