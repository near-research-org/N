import ../logic/Equality.bend as Equality
import ../logic/Boolean.bend as Boolean
import ../N.bend as N
import ./Natural.bend as Natural
import ../collections/Pair.bend as Pair
import ../algebra/Arithmetic.bend as Arithmetic

def less_or_equal(m: N.Category, n: N.Category) -> N.Category:
  match m n:
    case N.Construct{} N.Construct{}:
      N.Construct{}
    case N.Construct{} N.Tick{b}:
      less_or_equal(N.Construct{}, b)
    case N.Tick{a} N.Tick{b}:
      less_or_equal(a, b)
    case _ _:
      N.Refute{}

law Laws.less_or_equal:
  for n: N.Category
  {N.Parallel{less_or_equal(N.Construct{}, N.Construct{}), less_or_equal(n, n)} ==
   N.Parallel{N.Construct{}, less_or_equal(N.Construct{}, n)} : N.Category}

def Laws.less_or_equal(n):
  match n:
    case N.Construct{}: {==}
    case N.Tick{m}: Laws.less_or_equal(m)
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

def less_than(m: N.Category, n: N.Category) -> N.Category:
  less_or_equal(N.Tick{m}, n)

law Laws.less_than:
  for n: N.Category
  {N.Parallel{less_than(n, n), less_than(n, N.Tick{n})} ==
   N.Parallel{N.Refute{}, less_or_equal(n, n)} : N.Category}

def Laws.less_than(n):
  match n:
    case N.Construct{}: {==}
    case N.Tick{m}: Laws.less_than(m)
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

def greater_or_equal(m: N.Category, n: N.Category) -> N.Category:
  less_or_equal(n, m)

law Laws.greater_or_equal:
  for m: N.Category
  for n: N.Category
  {greater_or_equal(m, n) == less_or_equal(n, m) : N.Category}

def Laws.greater_or_equal(m, n):
  {==}

def greater_than(m: N.Category, n: N.Category) -> N.Category:
  less_than(n, m)

law Laws.greater_than:
  for m: N.Category
  for n: N.Category
  {greater_than(m, n) == less_than(n, m) : N.Category}

def Laws.greater_than(m, n):
  {==}

def equal(m: N.Category, n: N.Category) -> N.Category:
  match m n:
    case N.Construct{} N.Construct{}:
      N.Construct{}
    case N.Tick{a} N.Tick{b}:
      equal(a, b)
    case _ _:
      N.Refute{}

law Laws.equal:
  for n: N.Category
  {N.Parallel{equal(n, n), equal(n, N.Tick{n})} ==
   N.Parallel{less_or_equal(n, n), N.Refute{}} : N.Category}

def Laws.equal(n):
  match n:
    case N.Construct{}: {==}
    case N.Tick{m}: Laws.equal(m)
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

def not_equal(m: N.Category, n: N.Category) -> N.Category:
  match m n:
    case N.Construct{} N.Tick{b}:
      less_or_equal(N.Construct{}, b)
    case N.Tick{a} N.Construct{}:
      less_or_equal(N.Construct{}, a)
    case N.Tick{a} N.Tick{b}:
      not_equal(a, b)
    case _ _:
      N.Refute{}

law Laws.not_equal:
  for n: N.Category
  {N.Parallel{not_equal(n, n), not_equal(n, N.Tick{n})} ==
   N.Parallel{N.Refute{}, less_than(n, N.Tick{n})} : N.Category}

def Laws.not_equal(n):
  match n:
    case N.Construct{}: {==}
    case N.Tick{m}: Laws.not_equal(m)
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

def integer_less_than(x: N.Category, y: N.Category) -> N.Category:
  match x y:
    case N.Parallel{a, b} N.Parallel{c, d}: less_than(Arithmetic.add(a, d), Arithmetic.add(c, b))
    case _ _: N.Refute{}

law Laws.integer_less_than:
  for a: N.Category
  for b: N.Category
  {integer_less_than(N.Parallel{a, b}, N.Parallel{a, b}) == N.Refute{} : N.Category}

def Laws.integer_less_than(a, b):
  %Laws.less_than(Arithmetic.add(a, b)) :
    {integer_less_than(N.Parallel{a, b}, N.Parallel{a, b}) == Pair.first(_) : N.Category}
  {==}

law Laws.lower_bound:
  for n: N.Category
  {less_or_equal(N.Construct{}, n) == Natural.natural(n) : N.Category}

def Laws.lower_bound(n):
  match n:
    case N.Construct{}: {==}
    case N.Tick{m}: Laws.lower_bound(m)
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.integer_balance:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  {integer_less_than(N.Parallel{a, b}, N.Parallel{c, d}) ==
   less_than(Arithmetic.add(a, d), Arithmetic.add(c, b)) : N.Category}

def Laws.integer_balance(a, b, c, d):
  {==}
law Laws.positive:
  for n: N.Category
  {Boolean.choose(less_or_equal(N.Construct{}, n), N.Construct{}, N.Refute{}) ==
   Boolean.both(N.Construct{}, Natural.natural(n)) : N.Category}

def Laws.positive(n):
  match n:
    case N.Construct{}: {==}
    case N.Tick{a}: Laws.positive(a)
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.negative:
  for n: N.Category
  {less_or_equal(N.Construct{}, n) ==
   Boolean.both(Natural.natural(n), N.Construct{}) : N.Category}

def Laws.negative(n):
  match n:
    case N.Construct{}: {==}
    case N.Tick{a}: Laws.negative(a)
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.invalid:
  for n: N.Category
  {N.Refute{} ==
   Boolean.both(Natural.natural(n), N.Refute{}) : N.Category}

def Laws.invalid(n):
  match n:
    case N.Construct{}: {==}
    case N.Tick{a}: Laws.invalid(a)
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.trichotomy:
  for m: N.Category
  for n: N.Category
  {Boolean.choose(less_than(m, n),
     Boolean.choose(equal(m, n), N.Refute{}, Boolean.choose(greater_than(m, n), N.Refute{}, N.Construct{})),
     Boolean.choose(equal(m, n), Boolean.choose(greater_than(m, n), N.Refute{}, N.Construct{}), greater_than(m, n))) ==
   Boolean.both(Natural.natural(m), Natural.natural(n)) : N.Category}

def Laws.trichotomy(m, n):
  match m n:
    case N.Construct{} N.Construct{}: {==}
    case N.Construct{} N.Tick{b}: Laws.positive(b)
    case N.Construct{} N.Refute{}: {==}
    case N.Construct{} N.Pile{_}: {==}
    case N.Construct{} N.Parallel{_, _}: {==}
    case N.Construct{} N.Sequence{_, _}: {==}
    case N.Tick{a} N.Construct{}: Laws.negative(a)
    case N.Tick{a} N.Tick{b}: Laws.trichotomy(a, b)
    case N.Tick{a} N.Refute{}: Laws.invalid(a)
    case N.Tick{a} N.Pile{_}: Laws.invalid(a)
    case N.Tick{a} N.Parallel{_, _}: Laws.invalid(a)
    case N.Tick{a} N.Sequence{_, _}: Laws.invalid(a)
    case N.Refute{} N.Construct{}: {==}
    case N.Refute{} N.Tick{b}: {==}
    case N.Refute{} N.Refute{}: {==}
    case N.Refute{} N.Pile{_}: {==}
    case N.Refute{} N.Parallel{_, _}: {==}
    case N.Refute{} N.Sequence{_, _}: {==}
    case N.Pile{_} N.Construct{}: {==}
    case N.Pile{_} N.Tick{b}: {==}
    case N.Pile{_} N.Refute{}: {==}
    case N.Pile{_} N.Pile{_}: {==}
    case N.Pile{_} N.Parallel{_, _}: {==}
    case N.Pile{_} N.Sequence{_, _}: {==}
    case N.Parallel{_, _} N.Construct{}: {==}
    case N.Parallel{_, _} N.Tick{b}: {==}
    case N.Parallel{_, _} N.Refute{}: {==}
    case N.Parallel{_, _} N.Pile{_}: {==}
    case N.Parallel{_, _} N.Parallel{_, _}: {==}
    case N.Parallel{_, _} N.Sequence{_, _}: {==}
    case N.Sequence{_, _} N.Construct{}: {==}
    case N.Sequence{_, _} N.Tick{b}: {==}
    case N.Sequence{_, _} N.Refute{}: {==}
    case N.Sequence{_, _} N.Pile{_}: {==}
    case N.Sequence{_, _} N.Parallel{_, _}: {==}
    case N.Sequence{_, _} N.Sequence{_, _}: {==}

law Laws.before:
  for n: N.Category
  {N.Parallel{equal(N.Construct{}, N.Tick{n}), not_equal(N.Construct{}, N.Tick{n})} ==
   N.Parallel{Boolean.both(less_or_equal(N.Construct{}, N.Tick{n}), greater_or_equal(N.Construct{}, N.Tick{n})),
              Boolean.either(less_than(N.Construct{}, N.Tick{n}), greater_than(N.Construct{}, N.Tick{n}))} : N.Category}

def Laws.before(n):
  match n:
    case N.Construct{}: {==}
    case N.Tick{a}: Laws.before(a)
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.after:
  for n: N.Category
  {N.Parallel{equal(N.Tick{n}, N.Construct{}), not_equal(N.Tick{n}, N.Construct{})} ==
   N.Parallel{Boolean.both(less_or_equal(N.Tick{n}, N.Construct{}), greater_or_equal(N.Tick{n}, N.Construct{})),
              Boolean.either(less_than(N.Tick{n}, N.Construct{}), greater_than(N.Tick{n}, N.Construct{}))} : N.Category}

def Laws.after(n):
  match n:
    case N.Construct{}: {==}
    case N.Tick{a}: Laws.after(a)
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.consistency:
  for m: N.Category
  for n: N.Category
  {N.Parallel{equal(m, n), not_equal(m, n)} ==
   N.Parallel{Boolean.both(less_or_equal(m, n), greater_or_equal(m, n)),
              Boolean.either(less_than(m, n), greater_than(m, n))} : N.Category}

def Laws.consistency(m, n):
  match m n:
    case N.Construct{} N.Construct{}: {==}
    case N.Construct{} N.Tick{b}: Laws.before(b)
    case N.Construct{} N.Refute{}: {==}
    case N.Construct{} N.Pile{_}: {==}
    case N.Construct{} N.Parallel{_, _}: {==}
    case N.Construct{} N.Sequence{_, _}: {==}
    case N.Tick{a} N.Construct{}: Laws.after(a)
    case N.Tick{a} N.Tick{b}: Laws.consistency(a, b)
    case N.Tick{_} N.Refute{}: {==}
    case N.Tick{_} N.Pile{_}: {==}
    case N.Tick{_} N.Parallel{_, _}: {==}
    case N.Tick{_} N.Sequence{_, _}: {==}
    case N.Refute{} N.Construct{}: {==}
    case N.Refute{} N.Tick{b}: {==}
    case N.Refute{} N.Refute{}: {==}
    case N.Refute{} N.Pile{_}: {==}
    case N.Refute{} N.Parallel{_, _}: {==}
    case N.Refute{} N.Sequence{_, _}: {==}
    case N.Pile{_} N.Construct{}: {==}
    case N.Pile{_} N.Tick{b}: {==}
    case N.Pile{_} N.Refute{}: {==}
    case N.Pile{_} N.Pile{_}: {==}
    case N.Pile{_} N.Parallel{_, _}: {==}
    case N.Pile{_} N.Sequence{_, _}: {==}
    case N.Parallel{_, _} N.Construct{}: {==}
    case N.Parallel{_, _} N.Tick{b}: {==}
    case N.Parallel{_, _} N.Refute{}: {==}
    case N.Parallel{_, _} N.Pile{_}: {==}
    case N.Parallel{_, _} N.Parallel{_, _}: {==}
    case N.Parallel{_, _} N.Sequence{_, _}: {==}
    case N.Sequence{_, _} N.Construct{}: {==}
    case N.Sequence{_, _} N.Tick{b}: {==}
    case N.Sequence{_, _} N.Refute{}: {==}
    case N.Sequence{_, _} N.Pile{_}: {==}
    case N.Sequence{_, _} N.Parallel{_, _}: {==}
    case N.Sequence{_, _} N.Sequence{_, _}: {==}

law Laws.integer_embedding:
  for +a: N.Category
  for +b: N.Category
  for valid: {Natural.natural(a) == N.Construct{} : N.Category}
  for other: {Natural.natural(b) == N.Construct{} : N.Category}
  {integer_less_than(N.Parallel{a, N.Construct{}}, N.Parallel{b, N.Construct{}}) ==
   less_than(a, b) : N.Category}

def Laws.integer_embedding(a, b, valid, other):
  %Arithmetic.Laws.right_zero(a, valid) :
    {integer_less_than(N.Parallel{a, N.Construct{}}, N.Parallel{b, N.Construct{}}) ==
     less_than(_, b) : N.Category}
  %Arithmetic.Laws.right_zero(b, other) :
    {integer_less_than(N.Parallel{a, N.Construct{}}, N.Parallel{b, N.Construct{}}) ==
     less_than(Arithmetic.add(a, N.Construct{}), _) : N.Category}
  {==}

law Laws.zero_bound:
  for y: N.Category
  for z: N.Category
  for bound: {less_or_equal(y, z) == N.Construct{} : N.Category}
  {less_or_equal(N.Construct{}, z) == N.Construct{} : N.Category}

def Laws.zero_bound(y, z, bound):
  match y:
    case N.Construct{}: bound
    case N.Tick{b}:
      match z:
        case N.Tick{c}: Laws.zero_bound(b, c, bound)
        case N.Construct{}: {==}
        case N.Refute{}: bound
        case N.Pile{_}: bound
        case N.Parallel{_, _}: bound
        case N.Sequence{_, _}: bound
    case N.Refute{}: Equality.Laws.contradiction(less_or_equal(N.Construct{}, z), N.Construct{}, bound)
    case N.Pile{_}: Equality.Laws.contradiction(less_or_equal(N.Construct{}, z), N.Construct{}, bound)
    case N.Parallel{_, _}: Equality.Laws.contradiction(less_or_equal(N.Construct{}, z), N.Construct{}, bound)
    case N.Sequence{_, _}: Equality.Laws.contradiction(less_or_equal(N.Construct{}, z), N.Construct{}, bound)

law Laws.transitive:
  for x: N.Category
  for y: N.Category
  for z: N.Category
  for first: {less_or_equal(x, y) == N.Construct{} : N.Category}
  for second: {less_or_equal(y, z) == N.Construct{} : N.Category}
  {less_or_equal(x, z) == N.Construct{} : N.Category}

def Laws.transitive(x, y, z, first, second):
  match x:
    case N.Construct{}: Laws.zero_bound(y, z, second)
    case N.Tick{a}:
      match y:
        case N.Tick{b}:
          match z:
            case N.Tick{c}: Laws.transitive(a, b, c, first, second)
            case N.Construct{}: second
            case N.Refute{}: second
            case N.Pile{_}: second
            case N.Parallel{_, _}: second
            case N.Sequence{_, _}: second
        case N.Construct{}: Equality.Laws.contradiction(less_than(a, z), N.Construct{}, first)
        case N.Refute{}: Equality.Laws.contradiction(less_than(a, z), N.Construct{}, first)
        case N.Pile{_}: Equality.Laws.contradiction(less_than(a, z), N.Construct{}, first)
        case N.Parallel{_, _}: Equality.Laws.contradiction(less_than(a, z), N.Construct{}, first)
        case N.Sequence{_, _}: Equality.Laws.contradiction(less_than(a, z), N.Construct{}, first)
    case N.Refute{}: first
    case N.Pile{_}: first
    case N.Parallel{_, _}: first
    case N.Sequence{_, _}: first

law Laws.weaken:
  for x: N.Category
  for y: N.Category
  for valid: {less_or_equal(x, y) == N.Construct{} : N.Category}
  {less_or_equal(x, N.Tick{y}) == N.Construct{} : N.Category}

def Laws.weaken(x, y, valid):
  match x:
    case N.Construct{}: valid
    case N.Tick{a}:
      match y:
        case N.Tick{b}: Laws.weaken(a, b, valid)
        case N.Construct{}: Equality.Laws.contradiction(less_or_equal(a, N.Construct{}), N.Construct{}, valid)
        case N.Refute{}: Equality.Laws.contradiction(less_or_equal(a, N.Refute{}), N.Construct{}, valid)
        case N.Pile{i}: Equality.Laws.contradiction(less_or_equal(a, N.Pile{i}), N.Construct{}, valid)
        case N.Parallel{i, j}: Equality.Laws.contradiction(less_or_equal(a, N.Parallel{i, j}), N.Construct{}, valid)
        case N.Sequence{i, j}: Equality.Laws.contradiction(less_or_equal(a, N.Sequence{i, j}), N.Construct{}, valid)
    case N.Refute{}: valid
    case N.Pile{_}: valid
    case N.Parallel{_, _}: valid
    case N.Sequence{_, _}: valid

law Laws.strict_transitive:
  for +x: N.Category
  for +y: N.Category
  for z: N.Category
  for first: {less_than(x, y) == N.Construct{} : N.Category}
  for second: {less_than(y, z) == N.Construct{} : N.Category}
  {less_than(x, z) == N.Construct{} : N.Category}

def Laws.strict_transitive(x, y, z, first, second):
  Laws.transitive(N.Tick{x}, N.Tick{y}, z, Laws.weaken(N.Tick{x}, y, first), second)

law Laws.lower_natural:
  for x: N.Category
  for y: N.Category
  for bound: {less_or_equal(x, y) == N.Construct{} : N.Category}
  {Natural.natural(x) == N.Construct{} : N.Category}

def Laws.lower_natural(x, y, bound):
  match x:
    case N.Construct{}: {==}
    case N.Tick{p}:
      match y:
        case N.Tick{q}: Laws.lower_natural(p, q, bound)
        case N.Construct{}: Equality.Laws.contradiction(Natural.natural(p), N.Construct{}, bound)
        case N.Refute{}: Equality.Laws.contradiction(Natural.natural(p), N.Construct{}, bound)
        case N.Pile{_}: Equality.Laws.contradiction(Natural.natural(p), N.Construct{}, bound)
        case N.Parallel{_, _}: Equality.Laws.contradiction(Natural.natural(p), N.Construct{}, bound)
        case N.Sequence{_, _}: Equality.Laws.contradiction(Natural.natural(p), N.Construct{}, bound)
    case N.Refute{}: bound
    case N.Pile{_}: bound
    case N.Parallel{_, _}: bound
    case N.Sequence{_, _}: bound

law Laws.upper_natural:
  for +x: N.Category
  for +y: N.Category
  for bound: {less_or_equal(x, y) == N.Construct{} : N.Category}
  {Natural.natural(y) == N.Construct{} : N.Category}

def Laws.upper_natural(x, y, bound):
  %Laws.lower_bound(y) : {_ == N.Construct{} : N.Category}
  Laws.zero_bound(x, y, bound)

law Laws.translate:
  for amount: N.Category
  for +x: N.Category
  for +y: N.Category
  for valid: {Natural.natural(amount) == N.Construct{} : N.Category}
  {less_than(Arithmetic.add(amount, x), Arithmetic.add(amount, y)) == less_than(x, y) : N.Category}

def Laws.translate(amount, x, y, valid):
  match amount:
    case N.Construct{}: {==}
    case N.Tick{p}: Laws.translate(p, x, y, valid)
    case N.Refute{}: Equality.Laws.contradiction(N.Refute{}, less_than(x, y), valid)
    case N.Pile{_}: Equality.Laws.contradiction(N.Refute{}, less_than(x, y), valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Refute{}, less_than(x, y), valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(N.Refute{}, less_than(x, y), valid)

law Laws.exchange:
  for +x: N.Category
  for +y: N.Category
  for +z: N.Category
  for +a: {Natural.natural(x) == N.Construct{} : N.Category}
  for +b: {Natural.natural(y) == N.Construct{} : N.Category}
  for +c: {Natural.natural(z) == N.Construct{} : N.Category}
  {Arithmetic.add(x, Arithmetic.add(y, z)) == Arithmetic.add(z, Arithmetic.add(y, x)) : N.Category}

def Laws.exchange(x, y, z, a, b, c):
  %Arithmetic.Laws.commute(x, y, a, b) :
    {Arithmetic.add(x, Arithmetic.add(y, z)) == Arithmetic.add(z, _) : N.Category}
  %Arithmetic.Laws.exchange(x, z, y, a, c) :
    {Arithmetic.add(x, Arithmetic.add(y, z)) == _ : N.Category}
  %Arithmetic.Laws.commute(y, z, b, c) :
    {Arithmetic.add(x, Arithmetic.add(y, z)) == Arithmetic.add(x, _) : N.Category}
  {==}

law Laws.integer_transitive:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +e: N.Category
  for +f: N.Category
  for +first: {integer_less_than(N.Parallel{a,b}, N.Parallel{c,d}) == N.Construct{} : N.Category}
  for +second: {integer_less_than(N.Parallel{c,d}, N.Parallel{e,f}) == N.Construct{} : N.Category}
  {integer_less_than(N.Parallel{a,b}, N.Parallel{e,f}) == N.Construct{} : N.Category}

def Laws.integer_transitive(a, b, c, d, e, f, first, second):
  +ad = Arithmetic.add(a, d)
  +cb = Arithmetic.add(c, b)
  +cf = Arithmetic.add(c, f)
  +ed = Arithmetic.add(e, d)
  +left = Laws.lower_natural(N.Tick{ad}, cb, first)
  +middle = Laws.upper_natural(N.Tick{ad}, cb, first)
  +right = Laws.upper_natural(N.Tick{cf}, ed, second)
  na = Arithmetic.Laws.left_summand(a, d, left)
  +nb = Arithmetic.Laws.right_summand(c, b, middle)
  nc = Arithmetic.Laws.left_summand(c, b, middle)
  +nd = Arithmetic.Laws.right_summand(a, d, left)
  ne = Arithmetic.Laws.left_summand(e, d, right)
  +nf = Arithmetic.Laws.right_summand(c, f, Laws.lower_natural(N.Tick{cf}, ed, second))
  %Laws.translate(d, Arithmetic.add(a, f), Arithmetic.add(e, b), nd) : {_ == N.Construct{} : N.Category}
  %Laws.exchange(f, a, d, nf, na, nd) :
    {less_than(_, Arithmetic.add(d, Arithmetic.add(e, b))) == N.Construct{} : N.Category}
  %Laws.exchange(b, e, d, nb, ne, nd) :
    {less_than(Arithmetic.add(f, ad), _) == N.Construct{} : N.Category}
  Laws.strict_transitive(Arithmetic.add(f, ad), Arithmetic.add(f, cb), Arithmetic.add(b, ed),
    %Equality.Laws.symmetry(less_than(Arithmetic.add(f, ad), Arithmetic.add(f, cb)), less_than(ad, cb),
                            Laws.translate(f, ad, cb, nf)) : {_ == N.Construct{} : N.Category}; first,
    %Laws.exchange(b, c, f, nb, nc, nf) : {less_than(_, Arithmetic.add(b, ed)) == N.Construct{} : N.Category};
    %Equality.Laws.symmetry(less_than(Arithmetic.add(b, cf), Arithmetic.add(b, ed)), less_than(cf, ed),
                            Laws.translate(b, cf, ed, nb)) : {_ == N.Construct{} : N.Category}; second)
