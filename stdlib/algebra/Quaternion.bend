import ../N.bend as N
import ../numbers/Integer.bend as Z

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
      quaternion(w, Z.negate(x), Z.negate(y), Z.negate(z))
    case _: N.Refute{}

law Laws.conjugate:
  for w: N.Category
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  for e: N.Category
  for f: N.Category
  {conjugate(conjugate(quaternion(w, N.Parallel{a,b}, N.Parallel{c,d}, N.Parallel{e,f}))) ==
   quaternion(w, N.Parallel{a,b}, N.Parallel{c,d}, N.Parallel{e,f}) : N.Category}

def Laws.conjugate(w, a, b, c, d, e, f):
  {==}

def add(x: N.Category, y: N.Category) -> N.Category:
  match x y:
    case N.Parallel{N.Parallel{a, b}, N.Parallel{c, d}} N.Parallel{N.Parallel{e, f}, N.Parallel{g, h}}:
      quaternion(Z.add(a, e), Z.add(b, f), Z.add(c, g), Z.add(d, h))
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
   quaternion(Z.add(w,a), Z.add(x,b), Z.add(y,c), Z.add(z,d)) : N.Category}

def Laws.add(w, x, y, z, a, b, c, d):
  {==}

def subtract(x: N.Category, y: N.Category) -> N.Category:
  match x y:
    case N.Parallel{N.Parallel{a, b}, N.Parallel{c, d}} N.Parallel{N.Parallel{e, f}, N.Parallel{g, h}}:
      quaternion(Z.subtract(a, e), Z.subtract(b, f), Z.subtract(c, g), Z.subtract(d, h))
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
   quaternion(Z.subtract(w,a), Z.subtract(x,b), Z.subtract(y,c), Z.subtract(z,d)) : N.Category}

def Laws.subtract(w, x, y, z, a, b, c, d):
  {==}

def multiply(x: N.Category, y: N.Category) -> N.Category:
  match x y:
    case N.Parallel{N.Parallel{+a, +b}, N.Parallel{+c, +d}} N.Parallel{N.Parallel{+e, +f}, N.Parallel{+g, +h}}:
      quaternion(
        Z.subtract(Z.subtract(Z.multiply(a, e), Z.multiply(b, f)), Z.add(Z.multiply(c, g), Z.multiply(d, h))),
        Z.add(Z.add(Z.multiply(a, f), Z.multiply(b, e)), Z.subtract(Z.multiply(c, h), Z.multiply(d, g))),
        Z.add(Z.add(Z.multiply(a, g), Z.multiply(c, e)), Z.subtract(Z.multiply(d, f), Z.multiply(b, h))),
        Z.add(Z.add(Z.multiply(a, h), Z.multiply(d, e)), Z.subtract(Z.multiply(b, g), Z.multiply(c, f))))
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
