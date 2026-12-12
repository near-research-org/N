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
