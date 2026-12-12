import ../N.bend as N
import ../logic/Boolean.bend as Boolean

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

def within(x: N.Category, y: N.Category, upper_x: N.Category, upper_y: N.Category) -> N.Category:
  Boolean.both(less_or_equal(x, upper_x), less_or_equal(y, upper_y))

law Laws.within:
  for t: N.Category
  for m: N.Category
  for upper_y: N.Category
  {within(N.Tick{t}, m, t, upper_y) == N.Refute{} : N.Category}

def Laws.within(t, m, upper_y):
  match t:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{x}: Laws.within(x, m, upper_y)
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}
