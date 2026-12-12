import ../N.bend as N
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
