import ../N.bend as N
import ../numbers/Natural.bend as Natural
import ../logic/Equality.bend as Equality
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

law Laws.spare:
  for +time: N.Category
  for +extra: N.Category
  for +valid: {Natural.natural(time) == N.Construct{} : N.Category}
  {split(time, N.Tick{A.add(time, extra)}) ==
   N.Parallel{Pair.first(split(time, A.add(time, extra))), N.Tick{Pair.second(split(time, A.add(time, extra)))}} : N.Category}

def Laws.spare(time, extra, valid):
  match time:
    case N.Tick{N.Tick{+t}}:
      +balance = A.add(t, N.Tick{extra})
      %Equality.Laws.symmetry(N.Tick{A.add(t, extra)}, balance, A.Laws.shift(t, extra, valid)) :
        {N.Parallel{N.Tick{Pair.first(split(t, N.Tick{_}))}, Pair.second(split(t, N.Tick{_}))} ==
         N.Parallel{N.Tick{Pair.first(split(t, _))}, N.Tick{Pair.second(split(t, _))}} : N.Category}
      %Equality.Laws.symmetry(split(t, N.Tick{balance}),
        N.Parallel{Pair.first(split(t, balance)), N.Tick{Pair.second(split(t, balance))}},
        Laws.spare(t, N.Tick{extra}, valid)) :
        {N.Parallel{N.Tick{Pair.first(_)}, Pair.second(_)} ==
         N.Parallel{N.Tick{Pair.first(split(t, balance))}, N.Tick{Pair.second(split(t, balance))}} : N.Category}
      {==}
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}
    case N.Tick{N.Construct{}}: {==}
    case N.Tick{N.Refute{}}: {==}
    case N.Tick{N.Pile{_}}: {==}
    case N.Tick{N.Parallel{_, _}}: {==}
    case N.Tick{N.Sequence{_, _}}: {==}

law Laws.grow:
  for +t: N.Category
  for +valid: {Natural.natural(t) == N.Construct{} : N.Category}
  {split(N.Tick{N.Tick{t}}, N.Tick{N.Tick{t}}) ==
   N.Parallel{N.Tick{Pair.first(split(t, t))}, N.Tick{Pair.second(split(t, t))}} : N.Category}

def Laws.grow(t, valid):
  %A.Laws.right_zero(t, valid) :
    {N.Parallel{N.Tick{Pair.first(split(t, N.Tick{_}))}, Pair.second(split(t, N.Tick{_}))} ==
     N.Parallel{N.Tick{Pair.first(split(t, _))}, N.Tick{Pair.second(split(t, _))}} : N.Category}
  +balance = A.add(t, N.Construct{})
  %Equality.Laws.symmetry(split(t, N.Tick{balance}),
      N.Parallel{Pair.first(split(t, balance)), N.Tick{Pair.second(split(t, balance))}},
      Laws.spare(t, N.Construct{}, valid)) :
    {N.Parallel{N.Tick{Pair.first(_)}, Pair.second(_)} ==
     N.Parallel{N.Tick{Pair.first(split(t, balance))}, N.Tick{Pair.second(split(t, balance))}} : N.Category}
  {==}

law Laws.fair:
  for +time: N.Category
  for +valid: {Natural.natural(time) == N.Construct{} : N.Category}
  {N.Parallel{Order.less_or_equal(Pair.first(split(time, time)), Pair.second(split(time, time))),
              Order.less_or_equal(Pair.second(split(time, time)), N.Tick{Pair.first(split(time, time))})} ==
   N.Parallel{N.Construct{}, N.Construct{}} : N.Category}

def Laws.fair(time, valid):
  match time:
    case N.Construct{}: {==}
    case N.Tick{N.Construct{}}: {==}
    case N.Tick{N.Tick{+t}}:
      %Equality.Laws.symmetry(split(time, time),
        N.Parallel{N.Tick{Pair.first(split(t, t))}, N.Tick{Pair.second(split(t, t))}}, Laws.grow(t, valid)) :
        {N.Parallel{Order.less_or_equal(Pair.first(_), Pair.second(_)),
                    Order.less_or_equal(Pair.second(_), N.Tick{Pair.first(_)})} ==
         N.Parallel{N.Construct{}, N.Construct{}} : N.Category}
      Laws.fair(t, valid)
    case N.Refute{}: Equality.Laws.contradiction(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Construct{}}, valid)
    case N.Tick{N.Refute{}}: Equality.Laws.contradiction(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Construct{}}, valid)
    case N.Pile{_}: Equality.Laws.contradiction(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Construct{}}, valid)
    case N.Tick{N.Pile{_}}: Equality.Laws.contradiction(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Construct{}}, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Construct{}}, valid)
    case N.Tick{N.Parallel{_, _}}: Equality.Laws.contradiction(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Construct{}}, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Construct{}}, valid)
    case N.Tick{N.Sequence{_, _}}: Equality.Laws.contradiction(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Construct{}}, valid)
