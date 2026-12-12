import ../N.bend as N
import ../numbers/Natural.bend as Natural
import ../logic/Equality.bend as Equality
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

def has(items: N.Category, index: N.Category) -> N.Category:
  match items index:
    case N.Sequence{_, _} N.Construct{}: N.Construct{}
    case N.Sequence{_, rest} N.Tick{i}: has(rest, i)
    case _ _: N.Refute{}

law Laws.has:
  for item: N.Category
  for rest: N.Category
  for index: N.Category
  {N.Parallel{has(N.Sequence{item, rest}, N.Construct{}), has(N.Sequence{item, rest}, N.Tick{index})} ==
   N.Parallel{N.Construct{}, has(rest, index)} : N.Category}

def Laws.has(item, rest, index):
  {==}

def set(items: N.Category, index: N.Category, value: N.Category) -> N.Category:
  match items index:
    case N.Sequence{_, rest} N.Construct{}:
      N.Sequence{value, rest}
    case N.Sequence{item, rest} N.Tick{i}:
      N.Sequence{item, set(rest, i, value)}
    case _ _:
      items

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

law Laws.set_missing:
  for items: N.Category
  for index: N.Category
  for value: N.Category
  for missing: {has(items, index) == N.Refute{} : N.Category}
  {set(items, index, value) == items : N.Category}

def Laws.set_missing(items, index, value, missing):
  match items index:
    case N.Sequence{_, _} N.Construct{}:
      Equality.Laws.contradiction(set(items, index, value), items,
        Equality.Laws.symmetry(N.Construct{}, N.Refute{}, missing))
    case N.Sequence{item, rest} N.Tick{i}:
      %Laws.set_missing(rest, i, value, missing) :
        {set(items, index, value) == N.Sequence{item, _} : N.Category}
      {==}
    case N.Sequence{_, _} N.Refute{}: {==}
    case N.Sequence{_, _} N.Pile{_}: {==}
    case N.Sequence{_, _} N.Sequence{_, _}: {==}
    case N.Sequence{_, _} N.Parallel{_, _}: {==}
    case N.Tick{_} _: {==}
    case N.Pile{_} _: {==}
    case N.Parallel{_, _} _: {==}
    case N.Construct{} _: {==}
    case N.Refute{} _: {==}

law Laws.set_found:
  for items: N.Category
  for index: N.Category
  for value: N.Category
  for found: {has(items, index) == N.Construct{} : N.Category}
  {get(set(items, index, value), index) == value : N.Category}

def Laws.set_found(items, index, value, found):
  match items index:
    case N.Sequence{_, _} N.Construct{}: {==}
    case N.Sequence{_, rest} N.Tick{i}: Laws.set_found(rest, i, value, found)
    case N.Sequence{_, _} N.Refute{}:
      Equality.Laws.contradiction(get(set(items, index, value), index), value, found)
    case N.Sequence{_, _} N.Pile{_}:
      Equality.Laws.contradiction(get(set(items, index, value), index), value, found)
    case N.Sequence{_, _} N.Sequence{_, _}:
      Equality.Laws.contradiction(get(set(items, index, value), index), value, found)
    case N.Sequence{_, _} N.Parallel{_, _}:
      Equality.Laws.contradiction(get(set(items, index, value), index), value, found)
    case N.Tick{_} _:
      Equality.Laws.contradiction(get(set(items, index, value), index), value, found)
    case N.Pile{_} _:
      Equality.Laws.contradiction(get(set(items, index, value), index), value, found)
    case N.Parallel{_, _} _:
      Equality.Laws.contradiction(get(set(items, index, value), index), value, found)
    case N.Construct{} _:
      Equality.Laws.contradiction(get(set(items, index, value), index), value, found)
    case N.Refute{} _:
      Equality.Laws.contradiction(get(set(items, index, value), index), value, found)

law Laws.empty:
  for index: N.Category
  {N.Parallel{get(N.Construct{}, index), has(N.Construct{}, index)} ==
   N.Parallel{N.Refute{}, N.Refute{}} : N.Category}

def Laws.empty(index):
  {==}

law Laws.set_structure:
  for item: N.Category
  for rest: N.Category
  for index: N.Category
  for value: N.Category
  {N.Parallel{set(Items.push(item, rest), Natural.zero(), value),
              set(Items.push(item, rest), Natural.successor(index), value)} ==
   N.Parallel{Items.push(value, rest), Items.push(item, set(rest, index, value))} : N.Category}

def Laws.set_structure(item, rest, index, value):
  {==}
