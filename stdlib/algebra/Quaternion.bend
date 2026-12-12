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

def opposite(q: N.Category) -> N.Category:
  match q:
    case N.Parallel{N.Parallel{w, x}, N.Parallel{y, z}}:
      quaternion(A.negate(w), A.negate(x), A.negate(y), A.negate(z))
    case _: N.Refute{}

law Laws.opposite:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  for e: N.Category
  for f: N.Category
  for g: N.Category
  for h: N.Category
  {opposite(opposite(quaternion(N.Parallel{a, b}, N.Parallel{c, d}, N.Parallel{e, f}, N.Parallel{g, h}))) ==
    quaternion(N.Parallel{a, b}, N.Parallel{c, d}, N.Parallel{e, f}, N.Parallel{g, h}) : N.Category}

def Laws.opposite(a, b, c, d, e, f, g, h):
  {==}

law Laws.negate_sum:
  for +x: N.Category
  for +y: N.Category
  {A.integer_add(A.negate(x), A.negate(y)) == A.negate(A.integer_add(x, y)) : N.Category}

def Laws.negate_sum(x, y):
  match x y:
    case N.Parallel{+a, +b} N.Parallel{+c, +d}:
      Equality.Laws.symmetry(A.negate(A.integer_add(x, y)), A.integer_add(A.negate(x), A.negate(y)),
        A.Laws.integer_add(a, b, c, d))
    case N.Construct{} _: {==}
    case N.Refute{} _: {==}
    case N.Tick{_} _: {==}
    case N.Pile{_} _: {==}
    case N.Sequence{_, _} _: {==}
    case N.Parallel{_, _} N.Construct{}: {==}
    case N.Parallel{_, _} N.Refute{}: {==}
    case N.Parallel{_, _} N.Tick{_}: {==}
    case N.Parallel{_, _} N.Pile{_}: {==}
    case N.Parallel{_, _} N.Sequence{_, _}: {==}

law Laws.negate_product:
  for +x: N.Category
  for +y: N.Category
  {A.integer_multiply(x, A.negate(y)) == A.negate(A.integer_multiply(x, y)) : N.Category}

def Laws.negate_product(x, y):
  match x y:
    case N.Parallel{+a, +b} N.Parallel{+c, +d}:
      A.Laws.integer_multiply(a, b, c, d)
    case N.Construct{} _: {==}
    case N.Refute{} _: {==}
    case N.Tick{_} _: {==}
    case N.Pile{_} _: {==}
    case N.Sequence{_, _} _: {==}
    case N.Parallel{_, _} N.Construct{}: {==}
    case N.Parallel{_, _} N.Refute{}: {==}
    case N.Parallel{_, _} N.Tick{_}: {==}
    case N.Parallel{_, _} N.Pile{_}: {==}
    case N.Parallel{_, _} N.Sequence{_, _}: {==}

law Laws.opposite_add:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for left: {c == A.negate(a) : N.Category}
  for right: {d == A.negate(b) : N.Category}
  {A.integer_add(c, d) == A.negate(A.integer_add(a, b)) : N.Category}

def Laws.opposite_add(a, b, c, d, left, right):
  %Equality.Laws.symmetry(c, A.negate(a), left) : {A.integer_add(_, d) == A.negate(A.integer_add(a, b)) : N.Category}
  %Equality.Laws.symmetry(d, A.negate(b), right) : {A.integer_add(A.negate(a), _) == A.negate(A.integer_add(a, b)) : N.Category}
  Laws.negate_sum(a, b)

law Laws.opposite_subtract:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for left: {c == A.negate(a) : N.Category}
  for right: {d == A.negate(b) : N.Category}
  {A.integer_subtract(c, d) == A.negate(A.integer_subtract(a, b)) : N.Category}

def Laws.opposite_subtract(a, b, c, d, left, right):
  %Equality.Laws.symmetry(c, A.negate(a), left) : {A.integer_subtract(_, d) == A.negate(A.integer_subtract(a, b)) : N.Category}
  %Equality.Laws.symmetry(d, A.negate(b), right) : {A.integer_subtract(A.negate(a), _) == A.negate(A.integer_subtract(a, b)) : N.Category}
  Laws.negate_sum(a, A.negate(b))

law Laws.conjugate_add:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +e: N.Category
  for +f: N.Category
  for +g: N.Category
  for +h: N.Category
  {conjugate(add(quaternion(a, b, c, d), quaternion(e, f, g, h))) ==
    add(conjugate(quaternion(a, b, c, d)), conjugate(quaternion(e, f, g, h))) : N.Category}

def Laws.conjugate_add(a, b, c, d, e, f, g, h):
  Equality.Laws.symmetry(
    add(conjugate(quaternion(a, b, c, d)), conjugate(quaternion(e, f, g, h))),
    conjugate(add(quaternion(a, b, c, d), quaternion(e, f, g, h))),
    Equality.Laws.map4(quaternion,
      A.integer_add(a, e), A.integer_add(A.negate(b), A.negate(f)),
      A.integer_add(A.negate(c), A.negate(g)), A.integer_add(A.negate(d), A.negate(h)),
      A.integer_add(a, e), A.negate(A.integer_add(b, f)),
      A.negate(A.integer_add(c, g)), A.negate(A.integer_add(d, h)),
      {==}, Laws.negate_sum(b, f),
      Laws.negate_sum(c, g), Laws.negate_sum(d, h)))

law Laws.conjugate_subtract:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +e: N.Category
  for +f: N.Category
  for +g: N.Category
  for +h: N.Category
  {conjugate(subtract(quaternion(a, b, c, d), quaternion(e, f, g, h))) ==
    subtract(conjugate(quaternion(a, b, c, d)), conjugate(quaternion(e, f, g, h))) : N.Category}

def Laws.conjugate_subtract(a, b, c, d, e, f, g, h):
  Equality.Laws.symmetry(
    subtract(conjugate(quaternion(a, b, c, d)), conjugate(quaternion(e, f, g, h))),
    conjugate(subtract(quaternion(a, b, c, d), quaternion(e, f, g, h))),
    Equality.Laws.map4(quaternion,
      A.integer_subtract(a, e), A.integer_subtract(A.negate(b), A.negate(f)),
      A.integer_subtract(A.negate(c), A.negate(g)), A.integer_subtract(A.negate(d), A.negate(h)),
      A.integer_subtract(a, e), A.negate(A.integer_subtract(b, f)),
      A.negate(A.integer_subtract(c, g)), A.negate(A.integer_subtract(d, h)),
      {==}, Laws.negate_sum(b, A.negate(f)),
      Laws.negate_sum(c, A.negate(g)), Laws.negate_sum(d, A.negate(h))))

law Laws.multiply:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +e: N.Category
  for +f: N.Category
  for +g: N.Category
  for +h: N.Category
  {multiply(quaternion(a, b, c, d), opposite(quaternion(e, f, g, h))) ==
    opposite(multiply(quaternion(a, b, c, d), quaternion(e, f, g, h))) : N.Category}

def Laws.multiply(a, b, c, d, e, f, g, h):
  +ae = A.integer_multiply(a, e)
  +nae = A.integer_multiply(a, A.negate(e))
  +bf = A.integer_multiply(b, f)
  +nbf = A.integer_multiply(b, A.negate(f))
  +cg = A.integer_multiply(c, g)
  +ncg = A.integer_multiply(c, A.negate(g))
  +dh = A.integer_multiply(d, h)
  +ndh = A.integer_multiply(d, A.negate(h))
  +af = A.integer_multiply(a, f)
  +naf = A.integer_multiply(a, A.negate(f))
  +be = A.integer_multiply(b, e)
  +nbe = A.integer_multiply(b, A.negate(e))
  +ch = A.integer_multiply(c, h)
  +nch = A.integer_multiply(c, A.negate(h))
  +dg = A.integer_multiply(d, g)
  +ndg = A.integer_multiply(d, A.negate(g))
  +ag = A.integer_multiply(a, g)
  +nag = A.integer_multiply(a, A.negate(g))
  +ce = A.integer_multiply(c, e)
  +nce = A.integer_multiply(c, A.negate(e))
  +df = A.integer_multiply(d, f)
  +ndf = A.integer_multiply(d, A.negate(f))
  +bh = A.integer_multiply(b, h)
  +nbh = A.integer_multiply(b, A.negate(h))
  +ah = A.integer_multiply(a, h)
  +nah = A.integer_multiply(a, A.negate(h))
  +de = A.integer_multiply(d, e)
  +nde = A.integer_multiply(d, A.negate(e))
  +bg = A.integer_multiply(b, g)
  +nbg = A.integer_multiply(b, A.negate(g))
  +cf = A.integer_multiply(c, f)
  +ncf = A.integer_multiply(c, A.negate(f))
  Equality.Laws.map4(quaternion,
    A.integer_subtract(A.integer_subtract(nae, nbf), A.integer_add(ncg, ndh)),
    A.integer_add(A.integer_add(naf, nbe), A.integer_subtract(nch, ndg)),
    A.integer_add(A.integer_add(nag, nce), A.integer_subtract(ndf, nbh)),
    A.integer_add(A.integer_add(nah, nde), A.integer_subtract(nbg, ncf)),
    A.negate(A.integer_subtract(A.integer_subtract(ae, bf), A.integer_add(cg, dh))),
    A.negate(A.integer_add(A.integer_add(af, be), A.integer_subtract(ch, dg))),
    A.negate(A.integer_add(A.integer_add(ag, ce), A.integer_subtract(df, bh))),
    A.negate(A.integer_add(A.integer_add(ah, de), A.integer_subtract(bg, cf))),
    Laws.opposite_subtract(
      A.integer_subtract(ae, bf), A.integer_add(cg, dh),
      A.integer_subtract(nae, nbf), A.integer_add(ncg, ndh),
      Laws.opposite_subtract(ae, bf, nae, nbf, Laws.negate_product(a, e), Laws.negate_product(b, f)),
      Laws.opposite_add(cg, dh, ncg, ndh, Laws.negate_product(c, g), Laws.negate_product(d, h))),
    Laws.opposite_add(
      A.integer_add(af, be), A.integer_subtract(ch, dg),
      A.integer_add(naf, nbe), A.integer_subtract(nch, ndg),
      Laws.opposite_add(af, be, naf, nbe, Laws.negate_product(a, f), Laws.negate_product(b, e)),
      Laws.opposite_subtract(ch, dg, nch, ndg, Laws.negate_product(c, h), Laws.negate_product(d, g))),
    Laws.opposite_add(
      A.integer_add(ag, ce), A.integer_subtract(df, bh),
      A.integer_add(nag, nce), A.integer_subtract(ndf, nbh),
      Laws.opposite_add(ag, ce, nag, nce, Laws.negate_product(a, g), Laws.negate_product(c, e)),
      Laws.opposite_subtract(df, bh, ndf, nbh, Laws.negate_product(d, f), Laws.negate_product(b, h))),
    Laws.opposite_add(
      A.integer_add(ah, de), A.integer_subtract(bg, cf),
      A.integer_add(nah, nde), A.integer_subtract(nbg, ncf),
      Laws.opposite_add(ah, de, nah, nde, Laws.negate_product(a, h), Laws.negate_product(d, e)),
      Laws.opposite_subtract(bg, cf, nbg, ncf, Laws.negate_product(b, g), Laws.negate_product(c, f))))

def unit(+q: N.Category) -> N.Category:
  +zero = Z.difference(Count.zero(), Count.zero())
  one = Z.difference(Count.successor(Count.zero()), Count.zero())
  Equality.equal(multiply(q, conjugate(q)), quaternion(one, zero, zero, zero))

law Laws.unit:
  for +q: N.Category
  for +valid: {unit(q) == N.Construct{} : N.Category}
  {multiply(q, conjugate(q)) ==
    quaternion(Z.difference(N.Tick{N.Construct{}}, N.Construct{}),
      Z.difference(N.Construct{}, N.Construct{}), Z.difference(N.Construct{}, N.Construct{}),
      Z.difference(N.Construct{}, N.Construct{})) : N.Category}

def Laws.unit(q, valid):
  +zero = Z.difference(Count.zero(), Count.zero())
  one = Z.difference(Count.successor(Count.zero()), Count.zero())
  Equality.Laws.reflect(multiply(q, conjugate(q)), quaternion(one, zero, zero, zero), valid)

law Laws.unit_complete:
  for +q: N.Category
  for inverse: {multiply(q, conjugate(q)) ==
    quaternion(Z.difference(N.Tick{N.Construct{}}, N.Construct{}),
      Z.difference(N.Construct{}, N.Construct{}), Z.difference(N.Construct{}, N.Construct{}),
      Z.difference(N.Construct{}, N.Construct{})) : N.Category}
  {unit(q) == N.Construct{} : N.Category}

def Laws.unit_complete(q, inverse):
  %inverse : {Equality.equal(multiply(q, conjugate(q)), _) == N.Construct{} : N.Category}
  Equality.Laws.equal(multiply(q, conjugate(q)))

law Laws.one_times:
  for +a: N.Category
  for +b: N.Category
  for +va: {Count.natural(a) == N.Construct{} : N.Category}
  for +vb: {Count.natural(b) == N.Construct{} : N.Category}
  for norm: {Z.difference(a, b) == N.Parallel{a, b} : N.Category}
  {A.integer_multiply(Z.difference(N.Tick{N.Construct{}}, N.Construct{}), N.Parallel{a, b}) ==
    N.Parallel{a, b} : N.Category}

def Laws.one_times(a, b, va, vb, norm):
  +z = Count.zero()
  +one = Z.difference(N.Tick{z}, z)
  +az = A.add(a, z)
  +bz = A.add(b, z)
  %norm : {A.integer_multiply(one, N.Parallel{a, b}) == _ : N.Category}
  %A.Laws.right_zero(a, va) : {A.integer_multiply(one, N.Parallel{a, b}) == Z.difference(_, b) : N.Category}
  %A.Laws.right_zero(b, vb) : {A.integer_multiply(one, N.Parallel{a, b}) == Z.difference(az, _) : N.Category}
  %A.Laws.right_zero(az, A.Laws.sum(a, z, va, {==})) :
    {A.integer_multiply(one, N.Parallel{a, b}) == Z.difference(_, bz) : N.Category}
  %A.Laws.right_zero(bz, A.Laws.sum(b, z, vb, {==})) :
    {A.integer_multiply(one, N.Parallel{a, b}) == Z.difference(A.add(az, z), _) : N.Category}
  {==}

law Laws.minus_zero:
  for +a: N.Category
  for +b: N.Category
  for va: {Count.natural(a) == N.Construct{} : N.Category}
  for vb: {Count.natural(b) == N.Construct{} : N.Category}
  for norm: {Z.difference(a, b) == N.Parallel{a, b} : N.Category}
  {A.integer_subtract(N.Parallel{a, b}, Z.difference(N.Construct{}, N.Construct{})) ==
    N.Parallel{a, b} : N.Category}

def Laws.minus_zero(a, b, va, vb, norm):
  +z = Z.difference(N.Construct{}, N.Construct{})
  %norm : {A.integer_subtract(N.Parallel{a, b}, z) == _ : N.Category}
  %A.Laws.right_zero(a, va) : {A.integer_subtract(N.Parallel{a, b}, z) == Z.difference(_, b) : N.Category}
  %A.Laws.right_zero(b, vb) : {A.integer_subtract(N.Parallel{a, b}, z) == Z.difference(A.add(a, N.Construct{}), _) : N.Category}
  {==}

law Laws.reverse_normal:
  for +a: N.Category
  for +b: N.Category
  for norm: {Z.difference(a, b) == N.Parallel{a, b} : N.Category}
  {Z.difference(b, a) == N.Parallel{b, a} : N.Category}

def Laws.reverse_normal(a, b, norm):
  %norm : {Z.difference(b, a) == A.negate(_) : N.Category}
  Equality.Laws.symmetry(A.negate(Z.difference(a, b)), Z.difference(b, a), A.Laws.negate(a, b))

law Laws.left_i:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +e: N.Category
  for +f: N.Category
  for +g: N.Category
  for +h: N.Category
  for +va: {Count.natural(a) == N.Construct{} : N.Category}
  for +vb: {Count.natural(b) == N.Construct{} : N.Category}
  for +vc: {Count.natural(c) == N.Construct{} : N.Category}
  for +vd: {Count.natural(d) == N.Construct{} : N.Category}
  for +ve: {Count.natural(e) == N.Construct{} : N.Category}
  for +vf: {Count.natural(f) == N.Construct{} : N.Category}
  for +vg: {Count.natural(g) == N.Construct{} : N.Category}
  for +vh: {Count.natural(h) == N.Construct{} : N.Category}
  for +nw: {Z.difference(a, b) == N.Parallel{a, b} : N.Category}
  for +nx: {Z.difference(c, d) == N.Parallel{c, d} : N.Category}
  for +ny: {Z.difference(e, f) == N.Parallel{e, f} : N.Category}
  for +nz: {Z.difference(g, h) == N.Parallel{g, h} : N.Category}
  {multiply(quaternion(Z.difference(N.Construct{}, N.Construct{}),
      Z.difference(N.Tick{N.Construct{}}, N.Construct{}),
      Z.difference(N.Construct{}, N.Construct{}), Z.difference(N.Construct{}, N.Construct{})),
    quaternion(N.Parallel{a, b}, N.Parallel{c, d}, N.Parallel{e, f}, N.Parallel{g, h})) ==
    quaternion(N.Parallel{d, c}, N.Parallel{a, b}, N.Parallel{h, g}, N.Parallel{e, f}) : N.Category}

def Laws.left_i(a, b, c, d, e, f, g, h, va, vb, vc, vd, ve, vf, vg, vh, nw, nx, ny, nz):
  +zero = Z.difference(N.Construct{}, N.Construct{})
  +one = Z.difference(N.Tick{N.Construct{}}, N.Construct{})
  Equality.Laws.map4(quaternion,
    A.integer_subtract(A.integer_subtract(zero, A.integer_multiply(one, N.Parallel{c, d})), zero),
    A.integer_add(A.integer_add(zero, A.integer_multiply(one, N.Parallel{a, b})), zero),
    A.integer_add(zero, A.integer_subtract(zero, A.integer_multiply(one, N.Parallel{g, h}))),
    A.integer_add(zero, A.integer_subtract(A.integer_multiply(one, N.Parallel{e, f}), zero)),
    N.Parallel{d, c}, N.Parallel{a, b}, N.Parallel{h, g}, N.Parallel{e, f},
    (%Equality.Laws.symmetry(A.integer_multiply(one, N.Parallel{c, d}), N.Parallel{c, d},
       Laws.one_times(c, d, vc, vd, nx)) :
       {A.integer_subtract(A.integer_subtract(zero, _), zero) == N.Parallel{d, c} : N.Category}
     %Equality.Laws.symmetry(Z.difference(d, c), N.Parallel{d, c}, Laws.reverse_normal(c, d, nx)) :
       {A.integer_subtract(_, zero) == N.Parallel{d, c} : N.Category}
     Laws.minus_zero(d, c, vd, vc, Laws.reverse_normal(c, d, nx))),
    (%Equality.Laws.symmetry(A.integer_multiply(one, N.Parallel{a, b}), N.Parallel{a, b},
       Laws.one_times(a, b, va, vb, nw)) :
       {A.integer_add(A.integer_add(zero, _), zero) == N.Parallel{a, b} : N.Category}
     %Equality.Laws.symmetry(Z.difference(a, b), N.Parallel{a, b}, nw) :
       {A.integer_add(_, zero) == N.Parallel{a, b} : N.Category}
     Laws.minus_zero(a, b, va, vb, nw)),
    (%Equality.Laws.symmetry(A.integer_multiply(one, N.Parallel{g, h}), N.Parallel{g, h},
       Laws.one_times(g, h, vg, vh, nz)) :
       {A.integer_add(zero, A.integer_subtract(zero, _)) == N.Parallel{h, g} : N.Category}
     %Equality.Laws.symmetry(A.integer_subtract(zero, N.Parallel{g, h}), N.Parallel{h, g}, Laws.reverse_normal(g, h, nz)) :
       {A.integer_add(zero, _) == N.Parallel{h, g} : N.Category}
     Laws.reverse_normal(g, h, nz)),
    (%Equality.Laws.symmetry(A.integer_multiply(one, N.Parallel{e, f}), N.Parallel{e, f},
       Laws.one_times(e, f, ve, vf, ny)) :
       {A.integer_add(zero, A.integer_subtract(_, zero)) == N.Parallel{e, f} : N.Category}
     %Equality.Laws.symmetry(A.integer_subtract(N.Parallel{e, f}, zero), N.Parallel{e, f}, Laws.minus_zero(e, f, ve, vf, ny)) :
       {A.integer_add(zero, _) == N.Parallel{e, f} : N.Category}
     ny))
