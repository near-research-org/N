import ../N.bend as N
import ../numbers/Natural.bend as Natural
import ./List.bend as Items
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
  {N.Parallel{get(Items.push(item, rest), Natural.zero()), get(Items.push(item, rest), Natural.successor(index))} ==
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
  {N.Parallel{get(set(Items.push(item, rest), Natural.zero(), value), Natural.zero()),
              get(set(Items.push(item, rest), Natural.successor(index), value), Natural.zero())} ==
   N.Parallel{value, item} : N.Category}

def Laws.set(item, rest, index, value):
  {==}
