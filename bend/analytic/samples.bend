import Base
import ../adder/binary.bend as B
import ../math/rational.bend as Q
import ../math/complex.bend as Z
import ../math/log.bend as L
import ../math/word_log.bend as W
import ../math/dyadic.bend as Y
import ../primes/class.bend as A
import ../primes/division.bend as D
import ./transform.bend as F
import ./rays.bend as R

def problem() -> F.Problem: F.Level{A.d(),11n,0n}

# The automatic schedule at i=3 visits 3..6. Its five amplitudes
# have numerators 67, 64, 32, 0, 0 over 512.
def small() -> R.Wave: F.read(problem(),3n,F.Direction{Z.one(),Z.i()})
def byte(x: B.Bits,b: Nat) -> B.Bits: B.add(Y.shift(8n,x),B.encode(b))
def expect(a: Nat,b: Nat) -> Q.Q:
  Q.Ratio{byte(B.encode(a),b),B.End{},L.prev(Y.scale(18n))}

def projection() -> Q.same(R.projected(small()),expect(5n,137n)): {==}
def radial() -> Q.same(R.radial(small()),expect(37n,137n)): {==}

# 258721 is the first nonsplit prime in the progression for d=9239.
# Enter one row before the pulse and leave one row after it.
def near() -> F.Sampling:
  F.Window{L.prev(L.prev(A.candidate(14n))),3n,64n,3n,B.encode(1n)}

def root(a: Nat,b: Nat,c: Nat,d: Nat,e: Nat) -> Q.Q:
  x = byte(byte(byte(byte(B.encode(a),b),c),d),e)
  Q.Ratio{x,B.End{},L.prev(Y.scale(64n))}

# The three totals are 1400, 8724 and 27182 in units of 2^-64.
def expected() -> List<&2,Q.Q>:
  [root(37n,106n,164n,149n,194n),root(93n,103n,0n,195n,248n),root(164n,222n,161n,22n,6n)]

def same(x: Q.Q,y: Q.Q) -> Bool:
  match x y:
    case Q.Ratio{a,b,c} Q.Ratio{d,e,f}: D.equal(a,d) && D.equal(b,e) && D.equal(c,f)

def matches(xs: List<&2,Q.Q>,ys: List<&2,Q.Q>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case a <> as1 b <> bs: same(a,b) && matches(as1,bs)
    case _ _: False{}

# The same 243/16 as the reference determinant. At 64 places, the
# powers 243^65 and 16^65 have leading bits at 515 and 260. Their
# shared multiplier is 12786308645202655659.
def reference() -> Q.Q:
  x = byte(byte(byte(byte(byte(byte(byte(byte(byte(B.encode(1n),100n),248n),134n),55n),139n),20n),97n),195n),1n)
  y = byte(byte(byte(byte(byte(byte(byte(byte(B.encode(180n),55n),224n),87n),177n),22n),183n),145n),172n)
  Q.Ratio{x,y,L.prev(Y.shift(64n,B.encode(65n)))}

def norm_log() -> Bool: same(W.ratio(64n,B.encode(242n),B.encode(15n)),reference())

# Full 64-bit samples at runtime. The kernel checks the smaller wave
# above and the logarithm implementation for arbitrary input words.
def main() -> Bool: norm_log() && matches(F.amplitudes(problem(),near()),expected())
