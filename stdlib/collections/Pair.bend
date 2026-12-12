import ../N.bend as N

def first(pair: N.Category) -> N.Category:
  match pair:
    case N.Parallel{a, _}: a
    case _: N.Refute{}

law Laws.first:
  for a: N.Category
  for b: N.Category
  {first(N.Parallel{a, b}) == a : N.Category}

def Laws.first(a, b):
  {==}

def second(pair: N.Category) -> N.Category:
  match pair:
    case N.Parallel{_, b}: b
    case _: N.Refute{}

law Laws.second:
  for a: N.Category
  for b: N.Category
  {second(N.Parallel{a, b}) == b : N.Category}

def Laws.second(a, b):
  {==}

law Laws.first_invalid:
  for x: N.Category
  for y: N.Category
  {N.Parallel{first(N.Construct{}),
              N.Parallel{first(N.Tick{x}),
              N.Parallel{first(N.Sequence{x, y}),
              N.Parallel{first(N.Pile{x}), first(N.Refute{})}}}} ==
   N.Parallel{N.Refute{}, N.Parallel{N.Refute{}, N.Parallel{N.Refute{}, N.Parallel{N.Refute{}, N.Refute{}}}}} : N.Category}

def Laws.first_invalid(x, y):
  {==}

law Laws.second_invalid:
  for x: N.Category
  for y: N.Category
  {N.Parallel{second(N.Construct{}),
              N.Parallel{second(N.Tick{x}),
              N.Parallel{second(N.Sequence{x, y}),
              N.Parallel{second(N.Pile{x}), second(N.Refute{})}}}} ==
   N.Parallel{N.Refute{}, N.Parallel{N.Refute{}, N.Parallel{N.Refute{}, N.Parallel{N.Refute{}, N.Refute{}}}}} : N.Category}

def Laws.second_invalid(x, y):
  {==}

def uncurry(f: N.Category -> N.Category -> N.Category, pair: N.Category) -> N.Category:
  match pair:
    case N.Parallel{a, b}: f(a, b)
    case _: N.Refute{}

law Laws.uncurry:
  for f: N.Category -> N.Category -> N.Category
  for a: N.Category
  for b: N.Category
  {N.Parallel{uncurry(f, N.Parallel{a, b}), uncurry(f, N.Refute{})} ==
   N.Parallel{f(a, b), N.Refute{}} : N.Category}

def Laws.uncurry(f, a, b):
  {==}
