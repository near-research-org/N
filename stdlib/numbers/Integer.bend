import ../N.bend as N

def difference(a: N.Category, b: N.Category) -> N.Category:
  match a b:
    case N.Tick{x} N.Tick{y}: difference(x, y)
    case N.Construct{} _: N.Parallel{N.Construct{}, b}
    case _ N.Construct{}: N.Parallel{a, N.Construct{}}
    case _ _: N.Refute{}

law Laws.difference:
  for a: N.Category
  for b: N.Category
  {difference(N.Tick{a}, N.Tick{b}) == difference(a, b) : N.Category}

def Laws.difference(a, b):
  {==}

law Laws.axes:
  for n: N.Category
  {N.Parallel{difference(n, N.Construct{}), difference(N.Construct{}, n)} ==
   N.Parallel{N.Parallel{n, N.Construct{}}, N.Parallel{N.Construct{}, n}} : N.Category}

def Laws.axes(n):
  match n:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}
