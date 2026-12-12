import ../N.bend as N
import ../collections/List.bend as Items
import ../algebra/Monoid.bend as Monoid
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

law Laws.storage:
  for held: N.Category
  for tail: N.Category
  {symbols(held, tail) == A.add(A.multiply(Items.length(held), Byte.width()), tail) : N.Category}

def Laws.storage(held, tail):
  match held:
    case N.Sequence{_, rest}:
      %Laws.storage(rest, tail) :
        {symbols(held, tail) == A.add(Byte.width(), _) : N.Category}
      {==}
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.reserve:
  for index: N.Category
  for more: N.Category
  for tail: N.Category
  {slots(N.Sequence{N.Parallel{index, N.Construct{}}, more}, tail) ==
   A.add(Byte.width(), slots(more, tail)) : N.Category}

def Laws.reserve(index, more, tail):
  {==}

law Laws.merge:
  for active: N.Category
  for saved: N.Category
  for tail: N.Category
  {slots(Monoid.combine(active, saved), tail) == slots(active, slots(saved, tail)) : N.Category}

def Laws.merge(active, saved, tail):
  match active:
    case N.Sequence{N.Parallel{_, N.Sequence{_, held}}, rest}:
      %Laws.merge(rest, saved, tail) :
        {slots(Monoid.combine(active, saved), tail) == A.add(Byte.width(), symbols(held, _)) : N.Category}
      {==}
    case N.Sequence{N.Parallel{_, N.Construct{}}, rest}:
      %Laws.merge(rest, saved, tail) :
        {slots(Monoid.combine(active, saved), tail) == A.add(Byte.width(), _) : N.Category}
      {==}
    case N.Sequence{N.Parallel{_, N.Refute{}}, rest}:
      %Laws.merge(rest, saved, tail) :
        {slots(Monoid.combine(active, saved), tail) == A.add(Byte.width(), _) : N.Category}
      {==}
    case N.Sequence{N.Parallel{_, N.Tick{_}}, rest}:
      %Laws.merge(rest, saved, tail) :
        {slots(Monoid.combine(active, saved), tail) == A.add(Byte.width(), _) : N.Category}
      {==}
    case N.Sequence{N.Parallel{_, N.Pile{_}}, rest}:
      %Laws.merge(rest, saved, tail) :
        {slots(Monoid.combine(active, saved), tail) == A.add(Byte.width(), _) : N.Category}
      {==}
    case N.Sequence{N.Parallel{_, N.Parallel{_, _}}, rest}:
      %Laws.merge(rest, saved, tail) :
        {slots(Monoid.combine(active, saved), tail) == A.add(Byte.width(), _) : N.Category}
      {==}
    case N.Sequence{N.Construct{}, _}: {==}
    case N.Sequence{N.Refute{}, _}: {==}
    case N.Sequence{N.Tick{_}, _}: {==}
    case N.Sequence{N.Pile{_}, _}: {==}
    case N.Sequence{N.Sequence{_, _}, _}: {==}
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.capacity:
  for active: N.Category
  for saved: N.Category
  for space: N.Category
  {fits(active, saved, space) ==
   Order.less_or_equal(slots(Monoid.combine(active, saved), N.Construct{}), space) : N.Category}

def Laws.capacity(active, saved, space):
  %Laws.merge(active, saved, N.Construct{}) :
    {Order.less_or_equal(_, space) ==
     Order.less_or_equal(slots(Monoid.combine(active, saved), N.Construct{}), space) : N.Category}
  {==}
