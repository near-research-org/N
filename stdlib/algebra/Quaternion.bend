import ../N.bend as N
import ./Arithmetic.bend as A
import ../logic/Equality.bend as Equality
import ../numbers/Integer.bend as Z
import ../numbers/Natural.bend as Count

def quaternion(w: N.Category, x: N.Category, y: N.Category, z: N.Category) -> N.Category:
  N.Parallel{N.Parallel{w, x}, N.Parallel{y, z}}

law Laws.quaternion:
  for w: N.Category
  for x: N.Category
  for y: N.Category
  for z: N.Category
  {quaternion(w, x, y, z) == N.Parallel{N.Parallel{w, x}, N.Parallel{y, z}} : N.Category}

def Laws.quaternion(w, x, y, z):
  {==}

def conjugate(q: N.Category) -> N.Category:
  match q:
    case N.Parallel{N.Parallel{w, x}, N.Parallel{y, z}}:
      quaternion(w, A.negate(x), A.negate(y), A.negate(z))
    case _: N.Refute{}

law Laws.conjugate:
  for w: N.Category
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  for e: N.Category
  for f: N.Category
  {conjugate(conjugate(quaternion(w, N.Parallel{a, b}, N.Parallel{c, d}, N.Parallel{e, f}))) ==
   quaternion(w, N.Parallel{a, b}, N.Parallel{c, d}, N.Parallel{e, f}) : N.Category}

def Laws.conjugate(w, a, b, c, d, e, f):
  {==}

def add(x: N.Category, y: N.Category) -> N.Category:
  match x y:
    case N.Parallel{N.Parallel{a, b}, N.Parallel{c, d}} N.Parallel{N.Parallel{e, f}, N.Parallel{g, h}}:
      quaternion(A.integer_add(a, e), A.integer_add(b, f),
                 A.integer_add(c, g), A.integer_add(d, h))
    case _ _: N.Refute{}

law Laws.add:
  for w: N.Category
  for x: N.Category
  for y: N.Category
  for z: N.Category
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  {add(quaternion(w, x, y, z), quaternion(a, b, c, d)) ==
   quaternion(A.integer_add(w, a), A.integer_add(x, b),
              A.integer_add(y, c), A.integer_add(z, d)) : N.Category}

def Laws.add(w, x, y, z, a, b, c, d):
  {==}

def subtract(x: N.Category, y: N.Category) -> N.Category:
  match x y:
    case N.Parallel{N.Parallel{a, b}, N.Parallel{c, d}} N.Parallel{N.Parallel{e, f}, N.Parallel{g, h}}:
      quaternion(A.integer_subtract(a, e), A.integer_subtract(b, f),
                 A.integer_subtract(c, g), A.integer_subtract(d, h))
    case _ _: N.Refute{}

law Laws.subtract:
  for w: N.Category
  for x: N.Category
  for y: N.Category
  for z: N.Category
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  {subtract(quaternion(w, x, y, z), quaternion(a, b, c, d)) ==
   quaternion(A.integer_subtract(w, a), A.integer_subtract(x, b),
              A.integer_subtract(y, c), A.integer_subtract(z, d)) : N.Category}

def Laws.subtract(w, x, y, z, a, b, c, d):
  {==}

def multiply(x: N.Category, y: N.Category) -> N.Category:
  match x y:
    case N.Parallel{N.Parallel{+a, +b}, N.Parallel{+c, +d}} N.Parallel{N.Parallel{+e, +f}, N.Parallel{+g, +h}}:
      quaternion(
        A.integer_subtract(
          A.integer_subtract(A.integer_multiply(a, e), A.integer_multiply(b, f)),
          A.integer_add(A.integer_multiply(c, g), A.integer_multiply(d, h))),
        A.integer_add(
          A.integer_add(A.integer_multiply(a, f), A.integer_multiply(b, e)),
          A.integer_subtract(A.integer_multiply(c, h), A.integer_multiply(d, g))),
        A.integer_add(
          A.integer_add(A.integer_multiply(a, g), A.integer_multiply(c, e)),
          A.integer_subtract(A.integer_multiply(d, f), A.integer_multiply(b, h))),
        A.integer_add(
          A.integer_add(A.integer_multiply(a, h), A.integer_multiply(d, e)),
          A.integer_subtract(A.integer_multiply(b, g), A.integer_multiply(c, f))))
    case _ _: N.Refute{}

law Laws.multiply:
  {multiply(quaternion(N.Parallel{N.Construct{}, N.Construct{}},
             N.Parallel{N.Tick{N.Construct{}}, N.Construct{}},
             N.Parallel{N.Construct{}, N.Construct{}},
             N.Parallel{N.Construct{}, N.Construct{}}),
            quaternion(N.Parallel{N.Construct{}, N.Construct{}},
             N.Parallel{N.Construct{}, N.Construct{}},
             N.Parallel{N.Tick{N.Construct{}}, N.Construct{}},
             N.Parallel{N.Construct{}, N.Construct{}})) ==
   quaternion(N.Parallel{N.Construct{}, N.Construct{}},
             N.Parallel{N.Construct{}, N.Construct{}},
             N.Parallel{N.Construct{}, N.Construct{}},
             N.Parallel{N.Tick{N.Construct{}}, N.Construct{}}) : N.Category}

def Laws.multiply():
  {==}

def unit(+q: N.Category) -> N.Category:
  +zero = Z.difference(Count.zero(), Count.zero())
  one = Z.difference(Count.successor(Count.zero()), Count.zero())
  Equality.equal(multiply(q, conjugate(q)), quaternion(one, zero, zero, zero))

law Laws.unit:
  {unit(quaternion(N.Parallel{N.Construct{}, N.Construct{}},
                     N.Parallel{N.Tick{N.Construct{}}, N.Construct{}},
                     N.Parallel{N.Construct{}, N.Construct{}},
                     N.Parallel{N.Construct{}, N.Construct{}})) == N.Construct{} : N.Category}

def Laws.unit():
  {==}
