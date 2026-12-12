import ../N.bend as N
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
