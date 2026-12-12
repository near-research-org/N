import ../N.bend as N
import ../collections/Pair.bend as Pair
import ../numbers/Order.bend as Order
import ../algebra/Arithmetic.bend as A
import ../logic/Boolean.bend as Boolean

def fits(demand: N.Category, available: N.Category) -> N.Category:
  match demand available:
    case N.Parallel{work, size} N.Parallel{time, space}:
      Boolean.both(Order.less_or_equal(work, time), Order.less_or_equal(size, space))
    case _ _: N.Refute{}

law Laws.fits:
  for work: N.Category
  for size: N.Category
  for space: N.Category
  {fits(N.Parallel{N.Tick{work}, size}, N.Parallel{N.Construct{}, space}) == N.Refute{} : N.Category}

def Laws.fits(work, size, space):
  {==}

def spend(+demand: N.Category, +available: N.Category) -> N.Category:
  match demand available:
    case N.Parallel{work, size} N.Parallel{time, space}:
      Boolean.choose(fits(demand, available), N.Parallel{A.subtract(time, work), A.subtract(space, size)}, N.Refute{})
    case _ _: N.Refute{}

law Laws.spend:
  for work: N.Category
  for size: N.Category
  for time: N.Category
  for space: N.Category
  {spend(N.Parallel{N.Tick{work}, size}, N.Parallel{N.Tick{time}, space}) ==
   spend(N.Parallel{work, size}, N.Parallel{time, space}) : N.Category}

def Laws.spend(work, size, time, space):
  {==}

def release(remaining: N.Category, original: N.Category) -> N.Category:
  match remaining original:
    case N.Parallel{time, _} N.Parallel{_, space}: N.Parallel{time, space}
    case _ _: original

law Laws.release:
  for time: N.Category
  for space: N.Category
  for allocated: N.Category
  {release(N.Parallel{time, allocated}, N.Parallel{time, space}) == N.Parallel{time, space} : N.Category}

def Laws.release(time, space, allocated):
  {==}

def split(time: N.Category, balance: N.Category) -> N.Category:
  match time balance:
    case N.Tick{N.Tick{t}} N.Tick{b}:
      +shares = split(t, b)
      N.Parallel{N.Tick{Pair.first(shares)}, Pair.second(shares)}
    case _ _: N.Parallel{N.Construct{}, balance}

law Laws.split:
  for time: N.Category
  for balance: N.Category
  {A.add(Pair.first(split(time, balance)), Pair.second(split(time, balance))) == balance : N.Category}

def Laws.split(time, balance):
  match time balance:
    case N.Tick{N.Tick{t}} N.Tick{b}:
      %Laws.split(t, b) :
        {A.add(Pair.first(split(time, balance)), Pair.second(split(time, balance))) == N.Tick{_} : N.Category}
      {==}
    case N.Construct{} _: {==}
    case N.Refute{} _: {==}
    case N.Pile{_} _: {==}
    case N.Parallel{_, _} _: {==}
    case N.Sequence{_, _} _: {==}
    case N.Tick{N.Construct{}} _: {==}
    case N.Tick{N.Refute{}} _: {==}
    case N.Tick{N.Pile{_}} _: {==}
    case N.Tick{N.Parallel{_, _}} _: {==}
    case N.Tick{N.Sequence{_, _}} _: {==}
    case N.Tick{N.Tick{_}} N.Construct{}: {==}
    case N.Tick{N.Tick{_}} N.Refute{}: {==}
    case N.Tick{N.Tick{_}} N.Pile{_}: {==}
    case N.Tick{N.Tick{_}} N.Parallel{_, _}: {==}
    case N.Tick{N.Tick{_}} N.Sequence{_, _}: {==}
