import ../logic/Boolean.bend as Boolean
import ../logic/Equality.bend as Equality
import ../N.bend as N
import ../numbers/Natural.bend as Natural
import ../algebra/Arithmetic.bend as A
import ../collections/Pair.bend as Pair
import ../collections/List.bend as Items
import ../numbers/Order.bend as Order

def moments(samples: N.Category) -> N.Category:
  match samples:
    case N.Construct{}: N.Parallel{N.Construct{}, N.Construct{}}
    case N.Sequence{+x, xs}:
      +tail = moments(xs)
      N.Parallel{A.add(x, Pair.first(tail)), A.add(A.square(x), Pair.second(tail))}
    case _: N.Refute{}

law Laws.moments:
  for x: N.Category
  for xs: N.Category
  {N.Parallel{moments(N.Construct{}), moments(N.Sequence{x, xs})} ==
   N.Parallel{N.Parallel{N.Construct{}, N.Construct{}},
              N.Parallel{A.add(x, Pair.first(moments(xs))), A.add(A.square(x), Pair.second(moments(xs)))}} : N.Category}

def Laws.moments(x, xs):
  {==}

def population(+samples: N.Category) -> N.Category:
  match samples:
    case N.Sequence{_, xs}:
      +n: N.Category = N.Tick{Items.length(xs)}
      +sums = moments(samples)
      N.Parallel{A.subtract(A.multiply(n, Pair.second(sums)), A.square(Pair.first(sums))), A.square(n)}
    case _: N.Refute{}

law Laws.population:
  for x: N.Category
  for xs: N.Category
  {N.Parallel{population(N.Construct{}), population(N.Sequence{x, xs})} ==
   N.Parallel{N.Refute{},
     N.Parallel{A.subtract(A.multiply(Items.length(N.Sequence{x, xs}), Pair.second(moments(N.Sequence{x, xs}))),
                           A.square(Pair.first(moments(N.Sequence{x, xs})))),
                A.square(Items.length(N.Sequence{x, xs}))}} : N.Category}

def Laws.population(x, xs):
  {==}

def bound(lower: N.Category, upper: N.Category) -> N.Category:
  two: N.Category = N.Tick{N.Tick{N.Construct{}}}
  N.Parallel{A.square(A.distance(lower, upper)), A.square(two)}

law Laws.bound:
  for lower: N.Category
  for upper: N.Category
  {bound(N.Tick{lower}, N.Tick{upper}) == bound(lower, upper) : N.Category}

def Laws.bound(lower, upper):
  %A.Laws.distance(lower, upper) :
    {bound(N.Tick{lower}, N.Tick{upper}) ==
     N.Parallel{A.square(_), A.square(N.Tick{N.Tick{N.Construct{}}})} : N.Category}
  {==}

def within(+lower: N.Category, +upper: N.Category, +x: N.Category) -> N.Category:
  deviation = A.distance(A.add(x, x), A.add(lower, upper))
  Order.less_or_equal(A.square(deviation), Pair.first(bound(lower, upper)))

law Laws.within:
  for width: N.Category
  {within(N.Construct{}, width, N.Construct{}) ==
   Order.less_or_equal(A.square(A.distance(N.Construct{}, width)),
                       A.square(A.distance(N.Construct{}, width))) : N.Category}

def Laws.within(width):
  {==}

def deviations(~sample: N.Category -> N.Category, +lower: N.Category, +upper: N.Category, series: N.Category) -> N.Category:
  match series:
    case N.Construct{}: N.Construct{}
    case N.Sequence{x, xs}:
      +value = sample(x)
      offset = A.distance(A.add(value, value), A.add(lower, upper))
      A.add(A.square(offset), deviations(~sample, lower, upper, xs))
    case _: N.Refute{}

law Laws.deviations:
  for ~sample: N.Category -> N.Category
  for +lower: N.Category
  for +upper: N.Category
  for +x: N.Category
  for xs: N.Category
  {N.Parallel{deviations(~sample, lower, upper, N.Construct{}), deviations(~sample, lower, upper, N.Sequence{x, xs})} ==
   N.Parallel{N.Construct{},
   A.add(A.square(A.distance(A.add(sample(x), sample(x)), A.add(lower, upper))),
         deviations(~sample, lower, upper, xs))} : N.Category}

def Laws.deviations(sample, lower, upper, x, xs):
  {==}

law Laws.translation:
  for +lower: N.Category
  for +upper: N.Category
  for +x: N.Category
  for valid: {Natural.natural(lower) == N.Construct{} : N.Category}
  for other: {Natural.natural(x) == N.Construct{} : N.Category}
  {within(N.Tick{lower}, N.Tick{upper}, N.Tick{x}) == within(lower, upper, x) : N.Category}

def Laws.translation(lower, upper, x, valid, other):
  %A.Laws.shift(x, x, other) :
    {Order.less_or_equal(A.square(A.distance(_, A.add(lower, N.Tick{upper}))), Pair.first(bound(lower, upper))) ==
     within(lower, upper, x) : N.Category}
  %A.Laws.shift(lower, upper, valid) :
    {Order.less_or_equal(A.square(A.distance(A.add(N.Tick{x}, x), _)), Pair.first(bound(lower, upper))) ==
     within(lower, upper, x) : N.Category}
  {==}

def bounded(~sample: N.Category -> N.Category, +lower: N.Category, +upper: N.Category, series: N.Category) -> N.Category:
  match series:
    case N.Construct{}: N.Construct{}
    case N.Sequence{x, xs}:
      Boolean.both(within(lower, upper, sample(x)), bounded(~sample, lower, upper, xs))
    case _: N.Refute{}

law Laws.weaken:
  for x: N.Category
  for y: N.Category
  for valid: {Order.less_or_equal(x, y) == N.Construct{} : N.Category}
  {Order.less_or_equal(x, N.Tick{y}) == N.Construct{} : N.Category}

def Laws.weaken(x, y, valid):
  match x:
    case N.Construct{}: valid
    case N.Tick{a}:
      match y:
        case N.Tick{b}: Laws.weaken(a, b, valid)
        case N.Construct{}: Equality.Laws.contradiction(Order.less_or_equal(a, N.Construct{}), N.Construct{}, valid)
        case N.Refute{}: Equality.Laws.contradiction(Order.less_or_equal(a, N.Refute{}), N.Construct{}, valid)
        case N.Pile{i}: Equality.Laws.contradiction(Order.less_or_equal(a, N.Pile{i}), N.Construct{}, valid)
        case N.Parallel{i, j}: Equality.Laws.contradiction(Order.less_or_equal(a, N.Parallel{i, j}), N.Construct{}, valid)
        case N.Sequence{i, j}: Equality.Laws.contradiction(Order.less_or_equal(a, N.Sequence{i, j}), N.Construct{}, valid)
    case N.Refute{}: valid
    case N.Pile{_}: valid
    case N.Parallel{_, _}: valid
    case N.Sequence{_, _}: valid

law Laws.add_bounds:
  for x: N.Category
  for a: N.Category
  for +y: N.Category
  for +b: N.Category
  for first: {Order.less_or_equal(x, a) == N.Construct{} : N.Category}
  for second: {Order.less_or_equal(y, b) == N.Construct{} : N.Category}
  {Order.less_or_equal(A.add(x, y), A.add(a, b)) == N.Construct{} : N.Category}

def Laws.add_bounds(x, a, y, b, first, second):
  match x:
    case N.Construct{}:
      match a:
        case N.Construct{}: second
        case N.Tick{+n}:
          Laws.weaken(y, A.add(n, b), Laws.add_bounds(N.Construct{}, n, y, b, first, second))
        case N.Refute{}: Equality.Laws.contradiction(Order.less_or_equal(y, N.Refute{}), N.Construct{}, first)
        case N.Pile{_}: Equality.Laws.contradiction(Order.less_or_equal(y, N.Refute{}), N.Construct{}, first)
        case N.Parallel{_, _}: Equality.Laws.contradiction(Order.less_or_equal(y, N.Refute{}), N.Construct{}, first)
        case N.Sequence{_, _}: Equality.Laws.contradiction(Order.less_or_equal(y, N.Refute{}), N.Construct{}, first)
    case N.Tick{m}:
      match a:
        case N.Tick{n}: Laws.add_bounds(m, n, y, b, first, second)
        case N.Construct{}: Equality.Laws.contradiction(Order.less_or_equal(N.Tick{A.add(m, y)}, b), N.Construct{}, first)
        case N.Refute{}: first
        case N.Pile{_}: first
        case N.Parallel{_, _}: first
        case N.Sequence{_, _}: first
    case N.Refute{}: first
    case N.Pile{_}: first
    case N.Parallel{_, _}: first
    case N.Sequence{_, _}: first

law Laws.bounded:
  for ~sample: N.Category -> N.Category
  for +lower: N.Category
  for +upper: N.Category
  for series: N.Category
  for +valid: {bounded(~sample, lower, upper, series) == N.Construct{} : N.Category}
  {Order.less_or_equal(deviations(~sample, lower, upper, series),
                       A.multiply(Items.length(series), Pair.first(bound(lower, upper)))) == N.Construct{} : N.Category}

def Laws.bounded(sample, lower, upper, series, valid):
  match series:
    case N.Construct{}: {==}
    case N.Sequence{+x, +xs}:
      +value = sample(x)
      +head = within(lower, upper, value)
      +tail = bounded(~sample, lower, upper, xs)
      +limit = Pair.first(bound(lower, upper))
      Laws.add_bounds(A.square(A.distance(A.add(value, value), A.add(lower, upper))), limit,
                      deviations(~sample, lower, upper, xs), A.multiply(Items.length(xs), limit),
                      Boolean.Laws.left(head, tail, valid),
                      Laws.bounded(~sample, lower, upper, xs, Boolean.Laws.right(head, tail, valid)))
    case N.Refute{}: valid
    case N.Pile{_}: valid
    case N.Parallel{_, _}: valid
    case N.Tick{_}: valid

law Laws.interval:
  for ~sample: N.Category -> N.Category
  for lower: N.Category
  for upper: N.Category
  for x: N.Category
  for xs: N.Category
  {N.Parallel{bounded(~sample, lower, upper, N.Construct{}),
              bounded(~sample, lower, upper, N.Sequence{x, xs})} ==
   N.Parallel{N.Construct{}, Boolean.both(within(lower, upper, sample(x)), bounded(~sample, lower, upper, xs))} : N.Category}

def Laws.interval(sample, lower, upper, x, xs):
  {==}
