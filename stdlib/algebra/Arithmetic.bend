import ../N.bend as N
import ../numbers/Natural.bend as Natural
import ../logic/Equality.bend as Equality
import ../numbers/Integer.bend as Z

def add(m: N.Category, n: N.Category) -> N.Category:
  match m:
    case N.Construct{}: n
    case N.Tick{p}: N.Tick{add(p, n)}
    case _: N.Refute{}

law Laws.add:
  for m: N.Category
  for n: N.Category
  for p: N.Category
  {add(add(m, n), p) == add(m, add(n, p)) : N.Category}

def Laws.add(m, n, p):
  match m:
    case N.Construct{}: {==}
    case N.Tick{x}:
      %Laws.add(x, n, p) : {add(add(m, n), p) == N.Tick{_} : N.Category}
      {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

def subtract(m: N.Category, n: N.Category) -> N.Category:
  match m n:
    case N.Construct{} _: N.Construct{}
    case N.Tick{x} N.Construct{}: N.Tick{x}
    case N.Tick{x} N.Tick{y}: subtract(x, y)
    case _ _: N.Refute{}

law Laws.subtract:
  for x: N.Category
  for y: N.Category
  {N.Parallel{subtract(N.Tick{x}, N.Tick{y}), subtract(N.Tick{x}, N.Construct{})} ==
   N.Parallel{subtract(x, y), N.Tick{x}} : N.Category}

def Laws.subtract(x, y):
  {==}

def multiply(m: N.Category, +n: N.Category) -> N.Category:
  match m:
    case N.Construct{}: N.Construct{}
    case N.Tick{x}: add(n, multiply(x, n))
    case _: N.Refute{}

law Laws.multiply:
  for m: N.Category
  for n: N.Category
  {N.Parallel{multiply(N.Construct{}, n), multiply(N.Tick{m}, n)} ==
   N.Parallel{N.Construct{}, add(n, multiply(m, n))} : N.Category}

def Laws.multiply(m, n):
  {==}

def distance(+x: N.Category, +y: N.Category) -> N.Category:
  add(subtract(x, y), subtract(y, x))

law Laws.distance:
  for x: N.Category
  for y: N.Category
  {distance(N.Tick{x}, N.Tick{y}) == distance(x, y) : N.Category}

def Laws.distance(x, y):
  {==}

def square(+n: N.Category) -> N.Category:
  multiply(n, n)

law Laws.square:
  for n: N.Category
  {square(N.Tick{n}) == add(N.Tick{n}, multiply(n, N.Tick{n})) : N.Category}

def Laws.square(n):
  {==}

def negate(x: N.Category) -> N.Category:
  match x:
    case N.Parallel{a, b}: N.Parallel{b, a}
    case _: N.Refute{}

law Laws.negate:
  for a: N.Category
  for b: N.Category
  {negate(Z.difference(a, b)) == Z.difference(b, a) : N.Category}

def Laws.negate(a, b):
  match a b:
    case N.Construct{} N.Construct{}: {==}
    case N.Construct{} N.Refute{}: {==}
    case N.Construct{} N.Pile{_}: {==}
    case N.Construct{} N.Tick{_}: {==}
    case N.Construct{} N.Parallel{_, _}: {==}
    case N.Construct{} N.Sequence{_, _}: {==}
    case N.Refute{} N.Construct{}: {==}
    case N.Refute{} N.Refute{}: {==}
    case N.Refute{} N.Pile{_}: {==}
    case N.Refute{} N.Tick{_}: {==}
    case N.Refute{} N.Parallel{_, _}: {==}
    case N.Refute{} N.Sequence{_, _}: {==}
    case N.Pile{_} N.Construct{}: {==}
    case N.Pile{_} N.Refute{}: {==}
    case N.Pile{_} N.Pile{_}: {==}
    case N.Pile{_} N.Tick{_}: {==}
    case N.Pile{_} N.Parallel{_, _}: {==}
    case N.Pile{_} N.Sequence{_, _}: {==}
    case N.Tick{_} N.Construct{}: {==}
    case N.Tick{_} N.Refute{}: {==}
    case N.Tick{_} N.Pile{_}: {==}
    case N.Tick{x} N.Tick{y}: Laws.negate(x, y)
    case N.Tick{_} N.Parallel{_, _}: {==}
    case N.Tick{_} N.Sequence{_, _}: {==}
    case N.Parallel{_, _} N.Construct{}: {==}
    case N.Parallel{_, _} N.Refute{}: {==}
    case N.Parallel{_, _} N.Pile{_}: {==}
    case N.Parallel{_, _} N.Tick{_}: {==}
    case N.Parallel{_, _} N.Parallel{_, _}: {==}
    case N.Parallel{_, _} N.Sequence{_, _}: {==}
    case N.Sequence{_, _} N.Construct{}: {==}
    case N.Sequence{_, _} N.Refute{}: {==}
    case N.Sequence{_, _} N.Pile{_}: {==}
    case N.Sequence{_, _} N.Tick{_}: {==}
    case N.Sequence{_, _} N.Parallel{_, _}: {==}
    case N.Sequence{_, _} N.Sequence{_, _}: {==}

def integer_add(x: N.Category, y: N.Category) -> N.Category:
  match x y:
    case N.Parallel{a, b} N.Parallel{c, d}: Z.difference(add(a, c), add(b, d))
    case _ _: N.Refute{}

law Laws.integer_add:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  {negate(integer_add(N.Parallel{a, b}, N.Parallel{c, d})) ==
   integer_add(N.Parallel{b, a}, N.Parallel{d, c}) : N.Category}

def Laws.integer_add(a, b, c, d):
  Laws.negate(add(a, c), add(b, d))

def integer_subtract(x: N.Category, y: N.Category) -> N.Category:
  integer_add(x, negate(y))

law Laws.integer_subtract:
  for a: N.Category
  for b: N.Category
  for x: N.Category
  {integer_subtract(x, negate(N.Parallel{a, b})) == integer_add(x, N.Parallel{a, b}) : N.Category}

def Laws.integer_subtract(a, b, x):
  {==}

def integer_multiply(x: N.Category, y: N.Category) -> N.Category:
  match x y:
    case N.Parallel{+a, +b} N.Parallel{+c, +d}:
      Z.difference(add(multiply(a, c), multiply(b, d)),
                 add(multiply(a, d), multiply(b, c)))
    case _ _: N.Refute{}

law Laws.integer_multiply:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  {integer_multiply(N.Parallel{a, b}, N.Parallel{d, c}) ==
   negate(integer_multiply(N.Parallel{a, b}, N.Parallel{c, d})) : N.Category}

def Laws.integer_multiply(a, b, c, d):
  Equality.Laws.symmetry(
    negate(integer_multiply(N.Parallel{a, b}, N.Parallel{c, d})),
    integer_multiply(N.Parallel{a, b}, N.Parallel{d, c}),
    Laws.negate(add(multiply(a, c), multiply(b, d)), add(multiply(a, d), multiply(b, c))))

law Laws.shift:
  for a: N.Category
  for b: N.Category
  for valid: {Natural.natural(a) == N.Construct{} : N.Category}
  {add(N.Tick{a}, b) == add(a, N.Tick{b}) : N.Category}

def Laws.shift(a, b, valid):
  match a:
    case N.Construct{}: {==}
    case N.Tick{x}:
      %Laws.shift(x, b, valid) :
        {add(N.Tick{a}, b) == N.Tick{_} : N.Category}
      {==}
    case N.Refute{}: Equality.Laws.contradiction(N.Tick{N.Refute{}}, N.Refute{}, valid)
    case N.Pile{_}: Equality.Laws.contradiction(N.Tick{N.Refute{}}, N.Refute{}, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Tick{N.Refute{}}, N.Refute{}, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(N.Tick{N.Refute{}}, N.Refute{}, valid)

law Laws.left_summand:
  for x: N.Category
  for y: N.Category
  for valid: {Natural.natural(add(x, y)) == N.Construct{} : N.Category}
  {Natural.natural(x) == N.Construct{} : N.Category}

def Laws.left_summand(x, y, valid):
  match x:
    case N.Construct{}: {==}
    case N.Tick{n}: Laws.left_summand(n, y, valid)
    case N.Refute{}: Equality.Laws.contradiction(Natural.natural(x), N.Construct{}, valid)
    case N.Pile{_}: Equality.Laws.contradiction(Natural.natural(x), N.Construct{}, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(Natural.natural(x), N.Construct{}, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(Natural.natural(x), N.Construct{}, valid)

law Laws.right_summand:
  for x: N.Category
  for y: N.Category
  for valid: {Natural.natural(add(x, y)) == N.Construct{} : N.Category}
  {Natural.natural(y) == N.Construct{} : N.Category}

def Laws.right_summand(x, y, valid):
  match x:
    case N.Construct{}: valid
    case N.Tick{n}: Laws.right_summand(n, y, valid)
    case N.Refute{}: Equality.Laws.contradiction(Natural.natural(y), N.Construct{}, valid)
    case N.Pile{_}: Equality.Laws.contradiction(Natural.natural(y), N.Construct{}, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(Natural.natural(y), N.Construct{}, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(Natural.natural(y), N.Construct{}, valid)

law Laws.sum:
  for x: N.Category
  for y: N.Category
  for valid: {Natural.natural(x) == N.Construct{} : N.Category}
  for other: {Natural.natural(y) == N.Construct{} : N.Category}
  {Natural.natural(add(x, y)) == N.Construct{} : N.Category}

def Laws.sum(x, y, valid, other):
  match x:
    case N.Construct{}: other
    case N.Tick{n}: Laws.sum(n, y, valid, other)
    case N.Refute{}: valid
    case N.Pile{_}: valid
    case N.Parallel{_, _}: valid
    case N.Sequence{_, _}: valid

law Laws.exchange:
  for x: N.Category
  for +y: N.Category
  for +z: N.Category
  for valid: {Natural.natural(x) == N.Construct{} : N.Category}
  for +other: {Natural.natural(y) == N.Construct{} : N.Category}
  {add(x, add(y, z)) == add(y, add(x, z)) : N.Category}

def Laws.exchange(x, y, z, valid, other):
  match x:
    case N.Construct{}: {==}
    case N.Tick{+n}:
      %Laws.shift(y, add(n, z), other) :
        {add(x, add(y, z)) == _ : N.Category}
      %Laws.exchange(n, y, z, valid, other) :
        {add(x, add(y, z)) == N.Tick{_} : N.Category}
      {==}
    case N.Refute{}: Equality.Laws.contradiction(add(x, add(y, z)), add(y, add(x, z)), valid)
    case N.Pile{_}: Equality.Laws.contradiction(add(x, add(y, z)), add(y, add(x, z)), valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(add(x, add(y, z)), add(y, add(x, z)), valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(add(x, add(y, z)), add(y, add(x, z)), valid)

law Laws.right_zero:
  for n: N.Category
  for valid: {Natural.natural(n) == N.Construct{} : N.Category}
  {add(n, N.Construct{}) == n : N.Category}

def Laws.right_zero(n, valid):
  match n:
    case N.Construct{}: {==}
    case N.Tick{m}:
      %Laws.right_zero(m, valid) : {add(n, N.Construct{}) == N.Tick{_} : N.Category}
      {==}
    case N.Refute{}: {==}
    case N.Pile{_}: Equality.Laws.contradiction(N.Refute{}, n, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Refute{}, n, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(N.Refute{}, n, valid)

law Laws.commute:
  for +x: N.Category
  for +y: N.Category
  for +valid: {Natural.natural(x) == N.Construct{} : N.Category}
  for +other: {Natural.natural(y) == N.Construct{} : N.Category}
  {add(x, y) == add(y, x) : N.Category}

def Laws.commute(x, y, valid, other):
  %Laws.right_zero(y, other) : {add(x, _) == add(y, x) : N.Category}
  %Laws.right_zero(x, valid) : {add(x, add(y, N.Construct{})) == add(y, _) : N.Category}
  Laws.exchange(x, y, N.Construct{}, valid, other)

law Laws.subtract_zero:
  for x: N.Category
  for valid: {Natural.natural(x) == N.Construct{} : N.Category}
  {subtract(x, N.Construct{}) == x : N.Category}

def Laws.subtract_zero(x, valid):
  match x:
    case N.Construct{}: {==}
    case N.Tick{_}: {==}
    case N.Refute{}: Equality.Laws.contradiction(subtract(x, N.Construct{}), x, valid)
    case N.Pile{_}: Equality.Laws.contradiction(subtract(x, N.Construct{}), x, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(subtract(x, N.Construct{}), x, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(subtract(x, N.Construct{}), x, valid)

law Laws.cancel:
  for x: N.Category
  for +y: N.Category
  for valid: {Natural.natural(x) == N.Construct{} : N.Category}
  for +other: {Natural.natural(y) == N.Construct{} : N.Category}
  {subtract(add(x, y), x) == y : N.Category}

def Laws.cancel(x, y, valid, other):
  match x:
    case N.Construct{}:
      Laws.subtract_zero(y, other)
    case N.Tick{m}: Laws.cancel(m, y, valid, other)
    case N.Refute{}: Equality.Laws.contradiction(subtract(add(x, y), x), y, valid)
    case N.Pile{_}: Equality.Laws.contradiction(subtract(add(x, y), x), y, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(subtract(add(x, y), x), y, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(subtract(add(x, y), x), y, valid)

law Laws.truncate:
  for x: N.Category
  for +y: N.Category
  for valid: {Natural.natural(x) == N.Construct{} : N.Category}
  for +other: {Natural.natural(y) == N.Construct{} : N.Category}
  {subtract(x, add(x, y)) == N.Construct{} : N.Category}

def Laws.truncate(x, y, valid, other):
  match x:
    case N.Construct{}:
      {==}
    case N.Tick{m}: Laws.truncate(m, y, valid, other)
    case N.Refute{}: Equality.Laws.contradiction(subtract(x, add(x, y)), N.Construct{}, valid)
    case N.Pile{_}: Equality.Laws.contradiction(subtract(x, add(x, y)), N.Construct{}, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(subtract(x, add(x, y)), N.Construct{}, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(subtract(x, add(x, y)), N.Construct{}, valid)

law Laws.separation:
  for x: N.Category
  for +y: N.Category
  for valid: {Natural.natural(x) == N.Construct{} : N.Category}
  for +other: {Natural.natural(y) == N.Construct{} : N.Category}
  {distance(x, add(x, y)) == y : N.Category}

def Laws.separation(x, y, valid, other):
  match x:
    case N.Construct{}:
      Laws.subtract_zero(y, other)
    case N.Tick{m}: Laws.separation(m, y, valid, other)
    case N.Refute{}: Equality.Laws.contradiction(distance(x, add(x, y)), y, valid)
    case N.Pile{_}: Equality.Laws.contradiction(distance(x, add(x, y)), y, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(distance(x, add(x, y)), y, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(distance(x, add(x, y)), y, valid)

law Laws.reverse_separation:
  for x: N.Category
  for +y: N.Category
  for valid: {Natural.natural(x) == N.Construct{} : N.Category}
  for +other: {Natural.natural(y) == N.Construct{} : N.Category}
  {distance(add(x, y), x) == y : N.Category}

def Laws.reverse_separation(x, y, valid, other):
  match x:
    case N.Construct{}:
      %Laws.right_zero(y, other) : {distance(y, x) == _ : N.Category}
      %Laws.subtract_zero(y, other) : {distance(y, x) == add(_, N.Construct{}) : N.Category}
      {==}
    case N.Tick{m}: Laws.reverse_separation(m, y, valid, other)
    case N.Refute{}: Equality.Laws.contradiction(distance(add(x, y), x), y, valid)
    case N.Pile{_}: Equality.Laws.contradiction(distance(add(x, y), x), y, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(distance(add(x, y), x), y, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(distance(add(x, y), x), y, valid)

law Laws.product:
  for x: N.Category
  for +y: N.Category
  for valid: {Natural.natural(x) == N.Construct{} : N.Category}
  for +other: {Natural.natural(y) == N.Construct{} : N.Category}
  {Natural.natural(multiply(x, y)) == N.Construct{} : N.Category}

def Laws.product(x, y, valid, other):
  match x:
    case N.Construct{}: {==}
    case N.Tick{+a}: Laws.sum(y, multiply(a, y), other, Laws.product(a, y, valid, other))
    case N.Refute{}: valid
    case N.Pile{_}: valid
    case N.Parallel{_, _}: valid
    case N.Sequence{_, _}: valid

law Laws.distribute:
  for x: N.Category
  for +y: N.Category
  for +z: N.Category
  {multiply(add(x, y), z) == add(multiply(x, z), multiply(y, z)) : N.Category}

def Laws.distribute(x, y, z):
  match x:
    case N.Construct{}: {==}
    case N.Tick{+a}:
      %Equality.Laws.symmetry(add(add(z, multiply(a, z)), multiply(y, z)),
        add(z, add(multiply(a, z), multiply(y, z))), Laws.add(z, multiply(a, z), multiply(y, z))) :
        {multiply(add(x, y), z) == _ : N.Category}
      %Laws.distribute(a, y, z) :
        {multiply(add(x, y), z) == add(z, _) : N.Category}
      {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.diagonal:
  for n: N.Category
  {square(n) == multiply(n, n) : N.Category}

def Laws.diagonal(n):
  {==}

law Laws.integer_inverse:
  for n: N.Category
  for valid: {Natural.natural(n) == N.Construct{} : N.Category}
  {Z.difference(n, n) == N.Parallel{N.Construct{}, N.Construct{}} : N.Category}

def Laws.integer_inverse(n, valid):
  match n:
    case N.Construct{}: {==}
    case N.Tick{m}: Laws.integer_inverse(m, valid)
    case N.Refute{}: Equality.Laws.contradiction(Z.difference(n, n), N.Parallel{N.Construct{}, N.Construct{}}, valid)
    case N.Pile{_}: Equality.Laws.contradiction(Z.difference(n, n), N.Parallel{N.Construct{}, N.Construct{}}, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(Z.difference(n, n), N.Parallel{N.Construct{}, N.Construct{}}, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(Z.difference(n, n), N.Parallel{N.Construct{}, N.Construct{}}, valid)

law Laws.integer_cancel:
  for +a: N.Category
  for +b: N.Category
  for +valid: {Natural.natural(a) == N.Construct{} : N.Category}
  for +other: {Natural.natural(b) == N.Construct{} : N.Category}
  {integer_subtract(N.Parallel{a, b}, N.Parallel{a, b}) == N.Parallel{N.Construct{}, N.Construct{}} : N.Category}

def Laws.integer_cancel(a, b, valid, other):
  %Laws.commute(a, b, valid, other) :
    {Z.difference(add(a, b), _) == N.Parallel{N.Construct{}, N.Construct{}} : N.Category}
  Laws.integer_inverse(add(a, b), Laws.sum(a, b, valid, other))

law Laws.integer_identity:
  for +a: N.Category
  for +b: N.Category
  for valid: {Natural.natural(a) == N.Construct{} : N.Category}
  for other: {Natural.natural(b) == N.Construct{} : N.Category}
  {integer_add(N.Parallel{a, b}, N.Parallel{N.Construct{}, N.Construct{}}) ==
   Z.difference(a, b) : N.Category}

def Laws.integer_identity(a, b, valid, other):
  %Laws.right_zero(a, valid) :
    {integer_add(N.Parallel{a, b}, N.Parallel{N.Construct{}, N.Construct{}}) ==
     Z.difference(_, b) : N.Category}
  %Laws.right_zero(b, other) :
    {integer_add(N.Parallel{a, b}, N.Parallel{N.Construct{}, N.Construct{}}) ==
     Z.difference(add(a, N.Construct{}), _) : N.Category}
  {==}

law Laws.integer_unit:
  for +a: N.Category
  for +b: N.Category
  for +valid: {Natural.natural(a) == N.Construct{} : N.Category}
  for +other: {Natural.natural(b) == N.Construct{} : N.Category}
  {integer_multiply(N.Parallel{N.Tick{N.Construct{}}, N.Construct{}}, N.Parallel{a, b}) ==
   Z.difference(a, b) : N.Category}

def Laws.integer_unit(a, b, valid, other):
  %Laws.right_zero(a, valid) :
    {integer_multiply(N.Parallel{N.Tick{N.Construct{}}, N.Construct{}}, N.Parallel{a, b}) ==
     Z.difference(_, b) : N.Category}
  %Laws.right_zero(b, other) :
    {integer_multiply(N.Parallel{N.Tick{N.Construct{}}, N.Construct{}}, N.Parallel{a, b}) ==
     Z.difference(add(a, N.Construct{}), _) : N.Category}
  Laws.integer_identity(add(a, N.Construct{}), add(b, N.Construct{}),
    Laws.sum(a, N.Construct{}, valid, {==}), Laws.sum(b, N.Construct{}, other, {==}))

law Laws.signed_product:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  {integer_multiply(N.Parallel{a, b}, N.Parallel{c, d}) ==
   integer_add(N.Parallel{multiply(a, c), multiply(a, d)},
               negate(N.Parallel{multiply(b, c), multiply(b, d)})) : N.Category}

def Laws.signed_product(a, b, c, d):
  {==}

law Laws.signed_sum:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  {integer_add(N.Parallel{a, b}, N.Parallel{c, d}) ==
   Z.difference(add(a, c), add(b, d)) : N.Category}

def Laws.signed_sum(a, b, c, d):
  {==}

law Laws.signed_difference:
  for +a: N.Category
  for b: N.Category
  for valid: {Natural.natural(a) == N.Construct{} : N.Category}
  {integer_subtract(N.Parallel{a, N.Construct{}}, N.Parallel{b, N.Construct{}}) ==
   Z.difference(a, b) : N.Category}

def Laws.signed_difference(a, b, valid):
  %Laws.right_zero(a, valid) :
    {integer_subtract(N.Parallel{a, N.Construct{}}, N.Parallel{b, N.Construct{}}) ==
     Z.difference(_, b) : N.Category}
  {==}
