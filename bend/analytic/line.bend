import Base
import ../rh/words.bend as P
import ../rh/coeff.bend as R
import ../rh/cone.bend as C

# With a half-angle spin x+iy, A=x^2+y^2 and B=x^2-y^2.
# The double-frequency reading is 2 B^2 - A^2. Keep both orders
# of the mixed term so the coefficient proof needs no commutation.
def x2() -> P.Poly: P.x(0n)
def y2() -> P.Poly: P.x(1n)
def total() -> P.Poly: P.add(x2(),y2())
def projected() -> P.Poly: P.sub(x2(),y2())
def square(+a: P.Poly) -> P.Poly: P.mul(a,a)
def twice(a: P.Poly) -> P.Poly: P.mul(P.k(2n),a)
def mixed() -> P.Poly:
  twice(P.add(P.mul(total(),projected()),P.mul(projected(),total())))
def harmonic() -> P.Poly: P.sub(twice(square(projected())),square(total()))
def weight() -> P.Poly:
  P.add(P.mul(P.k(3n),square(total())),P.add(mixed(),harmonic()))

def right() -> P.Poly: P.mul(P.k(8n),square(x2()))
def identity() -> P.Closed(P.sub(weight(),right())): {==}

def real_square(b: Unit) -> P.Poly: x2()
def unit(b: Unit) -> P.Poly: P.k(1n)
def Valid(p: P.Poly) -> Type: C.Cert<Unit,Unit,real_square,unit,p>
def nonnegative() -> Valid(weight()):
  C.Balance{right(),
    C.Scale{P.k(8n),square(x2()),C.Count{8n,{==}},
      C.Scale{x2(),x2(),C.Given{Unit{},{==}},C.Given{Unit{},{==}},{==}},{==}},
    R.agree(weight(),right(),identity())}
