import ../N.bend as N
import ../algebra/Arithmetic.bend as A
import ../encoding/Byte.bend as Byte
import ../numbers/Order.bend as Order

def symbols(held: N.Category, tail: N.Category) -> N.Category:
  match held:
    case N.Construct{}: tail
    case N.Sequence{_, rest}: A.add(Byte.width(), symbols(rest, tail))
    case _: N.Refute{}

law Laws.symbols:
  for state: N.Category
  for rest: N.Category
  for tail: N.Category
  {symbols(N.Sequence{state, rest}, tail) == A.add(Byte.width(), symbols(rest, tail)) : N.Category}

def Laws.symbols(state, rest, tail):
  {==}

def slots(entries: N.Category, tail: N.Category) -> N.Category:
  match entries:
    case N.Construct{}: tail
    case N.Sequence{N.Parallel{_, N.Sequence{_, rest}}, more}:
      A.add(Byte.width(), symbols(rest, slots(more, tail)))
    case N.Sequence{N.Parallel{_, _}, more}: A.add(Byte.width(), slots(more, tail))
    case _: N.Refute{}

law Laws.slots:
  for index: N.Category
  for state: N.Category
  for rest: N.Category
  for more: N.Category
  for tail: N.Category
  {slots(N.Sequence{N.Parallel{index, N.Sequence{state, rest}}, more}, tail) ==
   A.add(Byte.width(), symbols(rest, slots(more, tail))) : N.Category}

def Laws.slots(index, state, rest, more, tail):
  {==}

def fits(active: N.Category, saved: N.Category, space: N.Category) -> N.Category:
  Order.less_or_equal(slots(active, slots(saved, N.Construct{})), space)

law Laws.fits:
  for saved: N.Category
  for space: N.Category
  {fits(N.Construct{}, saved, space) == Order.less_or_equal(slots(saved, N.Construct{}), space) : N.Category}

def Laws.fits(saved, space):
  {==}

def room(held: N.Category, others: N.Category, space: N.Category) -> N.Category:
  Order.less_or_equal(A.add(Byte.width(), symbols(held, slots(others, N.Construct{}))), space)

law Laws.room:
  for index: N.Category
  for state: N.Category
  for held: N.Category
  for others: N.Category
  for space: N.Category
  {N.Parallel{room(held, others, N.Construct{}), room(held, others, space)} ==
   N.Parallel{N.Refute{}, fits(N.Sequence{N.Parallel{index, N.Sequence{state, held}}, others}, N.Construct{}, space)} : N.Category}

def Laws.room(index, state, held, others, space):
  {==}
