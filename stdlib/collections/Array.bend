import ../N.bend as N
import ../numbers/Natural.bend as Natural
import ../algebra/Monoid.bend as Monoid

def array(category: N.Category) -> N.Category:
  Monoid.monoid(category)

law Laws.array:
  for item: N.Category
  for rest: N.Category
  {N.Parallel{array(N.Construct{}), array(N.Sequence{item, rest})} ==
   N.Parallel{N.Construct{}, array(rest)} : N.Category}

def Laws.array(item, rest):
  Monoid.Laws.monoid(item, rest)

def push(item: N.Category, rest: N.Category) -> N.Category:
  N.Sequence{item, rest}

law Laws.push:
  for item: N.Category
  for rest: N.Category
  {N.polarity(push(item, rest)) == push(N.polarity(rest), N.polarity(item)) : N.Category}

def Laws.push(item, rest):
  {==}

def length(items: N.Category) -> N.Category:
  match items:
    case N.Construct{}:
      Natural.zero()
    case N.Sequence{_, rest}:
      Natural.successor(length(rest))
    case _:
      N.Refute{}

law Laws.length:
  for items: N.Category
  {Natural.natural(length(items)) == array(items) : N.Category}

def Laws.length(items):
  match items:
    case N.Construct{}: {==}
    case N.Sequence{_, rest}: Laws.length(rest)
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

def get(items: N.Category, index: N.Category) -> N.Category:
  match items index:
    case N.Sequence{item, _} N.Construct{}:
      item
    case N.Sequence{_, rest} N.Tick{i}:
      get(rest, i)
    case _ _:
      N.Refute{}

law Laws.get:
  for item: N.Category
  for rest: N.Category
  for index: N.Category
  {N.Parallel{get(push(item, rest), Natural.zero()), get(push(item, rest), Natural.successor(index))} ==
   N.Parallel{item, get(rest, index)} : N.Category}

def Laws.get(item, rest, index):
  {==}

def set(items: N.Category, index: N.Category, value: N.Category) -> N.Category:
  match items index:
    case N.Sequence{_, rest} N.Construct{}:
      N.Sequence{value, rest}
    case N.Sequence{item, rest} N.Tick{i}:
      N.Sequence{item, set(rest, i, value)}
    case _ _:
      N.Refute{}

law Laws.set:
  for item: N.Category
  for rest: N.Category
  for index: N.Category
  for value: N.Category
  {N.Parallel{get(set(push(item, rest), Natural.zero(), value), Natural.zero()),
              get(set(push(item, rest), Natural.successor(index), value), Natural.zero())} ==
   N.Parallel{value, item} : N.Category}

def Laws.set(item, rest, index, value):
  {==}

def concat(left: N.Category, right: N.Category) -> N.Category:
  Monoid.combine(left, right)

law Laws.concat:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  {concat(concat(a, b), c) == concat(a, concat(b, c)) : N.Category}

def Laws.concat(a, b, c):
  Monoid.Laws.combine(a, b, c)
