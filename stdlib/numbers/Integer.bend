import ../N.bend as N
import ./Natural.bend as Count
import ./Order.bend as Order
import ../collections/Pair.bend as Pair

def difference(+a: N.Category, +b: N.Category) -> N.Category:
  N.Parallel{Count.subtract(a, b), Count.subtract(b, a)}

law Laws.difference:
  for a: N.Category
  for b: N.Category
  {difference(N.Tick{a}, N.Tick{b}) == difference(a, b) : N.Category}

def Laws.difference(a, b):
  {==}

def negate(x: N.Category) -> N.Category:
  match x:
    case N.Parallel{a, b}: N.Parallel{b, a}
    case _: N.Refute{}

law Laws.negate:
  for a: N.Category
  for b: N.Category
  {negate(difference(a, b)) == difference(b, a) : N.Category}

def Laws.negate(a, b):
  {==}

def add(x: N.Category, y: N.Category) -> N.Category:
  match x y:
    case N.Parallel{a, b} N.Parallel{c, d}: difference(Count.add(a, c), Count.add(b, d))
    case _ _: N.Refute{}

law Laws.add:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  {negate(add(N.Parallel{a, b}, N.Parallel{c, d})) ==
   add(N.Parallel{b, a}, N.Parallel{d, c}) : N.Category}

def Laws.add(a, b, c, d):
  {==}

def subtract(x: N.Category, y: N.Category) -> N.Category:
  add(x, negate(y))

law Laws.subtract:
  for a: N.Category
  for b: N.Category
  for x: N.Category
  {subtract(x, negate(N.Parallel{a, b})) == add(x, N.Parallel{a, b}) : N.Category}

def Laws.subtract(a, b, x):
  {==}

def multiply(x: N.Category, y: N.Category) -> N.Category:
  match x y:
    case N.Parallel{+a, +b} N.Parallel{+c, +d}:
      difference(Count.add(Count.multiply(a, c), Count.multiply(b, d)),
                 Count.add(Count.multiply(a, d), Count.multiply(b, c)))
    case _ _: N.Refute{}

law Laws.multiply:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  {multiply(N.Parallel{a, b}, N.Parallel{d, c}) ==
   negate(multiply(N.Parallel{a, b}, N.Parallel{c, d})) : N.Category}

def Laws.multiply(a, b, c, d):
  {==}

def less_than(x: N.Category, y: N.Category) -> N.Category:
  match x y:
    case N.Parallel{a, b} N.Parallel{c, d}: Order.less_than(Count.add(a, d), Count.add(c, b))
    case _ _: N.Refute{}

law Laws.less_than:
  for a: N.Category
  for b: N.Category
  {less_than(N.Parallel{a, b}, N.Parallel{a, b}) == N.Refute{} : N.Category}

def Laws.less_than(a, b):
  %Order.Laws.less_than(Count.add(a, b)) :
    {less_than(N.Parallel{a, b}, N.Parallel{a, b}) == Pair.first(_) : N.Category}
  {==}
