import ../N.bend as N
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
  {Pair.second(moments(N.Sequence{x, xs})) ==
   A.add(A.square(x), Pair.second(moments(xs))) : N.Category}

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
  {Pair.second(population(N.Sequence{x, xs})) == A.square(N.Tick{Items.length(xs)}) : N.Category}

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
