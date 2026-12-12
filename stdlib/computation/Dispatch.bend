import ../N.bend as N
import ../collections/List.bend as Items
import ./Pattern.bend as Pattern
import ./Resources.bend as Resources

def dispatch(~read: N.Category -> N.Category -> N.Category,
             ~write: N.Category -> N.Category -> N.Category -> N.Category,
             remaining: N.Category, past: N.Category, source: N.Category) -> N.Category:
  match remaining:
    case N.Parallel{_, space}:
      Pattern.prefix(~read, ~write, Items.reverse(past), N.Parallel{source, N.Construct{}}, space)
    case _: N.Refute{}

law Laws.dispatch:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for past: N.Category
  for source: N.Category
  {dispatch(~read, ~write, N.Refute{}, past, source) == N.Refute{} : N.Category}

def Laws.dispatch(read, write, past, source):
  {==}

def seek(~read: N.Category -> N.Category -> N.Category,
         ~write: N.Category -> N.Category -> N.Category -> N.Category,
         jobs: N.Category, active: N.Category, +past: N.Category, +available: N.Category) -> N.Category:
  match jobs active:
    case _ N.Parallel{_, N.Parallel{N.Sequence{_, _}, _}}:
      N.Parallel{active, N.Parallel{jobs, available}}
    case N.Sequence{N.Parallel{index, source}, rest} _:
      demand: N.Category = N.Parallel{Items.length(past), N.Construct{}}
      +remaining = Resources.spend(demand, available)
      cursor = dispatch(~read, ~write, remaining, past, source)
      seek(~read, ~write, rest, N.Parallel{index, cursor}, past, Resources.release(remaining, available))
    case _ _: N.Parallel{N.Refute{}, N.Parallel{N.Construct{}, available}}

law Laws.seek:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for jobs: N.Category
  for past: N.Category
  for available: N.Category
  for index: N.Category
  for x: N.Category
  for xs: N.Category
  for state: N.Category
  {seek(~read, ~write, jobs, N.Parallel{index, N.Parallel{N.Sequence{x, xs}, state}}, past, available) ==
   N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{x, xs}, state}}, N.Parallel{jobs, available}} : N.Category}

def Laws.seek(read, write, jobs, past, available, index, x, xs, state):
  match jobs:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{N.Construct{}, _}: {==}
    case N.Sequence{N.Refute{}, _}: {==}
    case N.Sequence{N.Tick{_}, _}: {==}
    case N.Sequence{N.Pile{_}, _}: {==}
    case N.Sequence{N.Parallel{_, _}, _}: {==}
    case N.Sequence{N.Sequence{_, _}, _}: {==}

law Laws.replay:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for time: N.Category
  for space: N.Category
  for past: N.Category
  for source: N.Category
  {dispatch(~read, ~write, N.Parallel{time, space}, past, source) ==
   Pattern.prefix(~read, ~write, Items.reverse(past), N.Parallel{source, N.Construct{}}, space) : N.Category}

def Laws.replay(read, write, time, space, past, source):
  {==}

law Laws.select:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for source: N.Category
  for rest: N.Category
  for past: N.Category
  for time: N.Category
  for space: N.Category
  for left: N.Category
  for item: N.Category
  for tail: N.Category
  for slots: N.Category
  for spent: {N.Parallel{left, space} == Resources.spend(N.Parallel{Items.length(past), N.Construct{}}, N.Parallel{time, space}) : N.Category}
  for pending: {N.Parallel{N.Sequence{item, tail}, slots} ==
    Pattern.prefix(~read, ~write, Items.reverse(past), N.Parallel{source, N.Construct{}}, space) : N.Category}
  {seek(~read, ~write, N.Sequence{N.Parallel{index, source}, rest}, N.Refute{}, past, N.Parallel{time, space}) ==
   N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{item, tail}, slots}}, N.Parallel{rest, N.Parallel{left, space}}} : N.Category}

def Laws.select(read, write, index, source, rest, past, time, space, left, item, tail, slots, spent, pending):
  %spent :
    {seek(~read, ~write, rest, N.Parallel{index, dispatch(~read, ~write, _, past, source)}, past,
          Resources.release(_, N.Parallel{time, space})) ==
     N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{item, tail}, slots}}, N.Parallel{rest, N.Parallel{left, space}}} : N.Category}
  %pending :
    {seek(~read, ~write, rest, N.Parallel{index, _}, past, N.Parallel{left, space}) ==
     N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{item, tail}, slots}}, N.Parallel{rest, N.Parallel{left, space}}} : N.Category}
  Laws.seek(~read, ~write, rest, past, N.Parallel{left, space}, index, item, tail, slots)

law Laws.skip:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for source: N.Category
  for rest: N.Category
  for past: N.Category
  for available: N.Category
  for denied: {N.Refute{} == Resources.spend(N.Parallel{Items.length(past), N.Construct{}}, available) : N.Category}
  {seek(~read, ~write, N.Sequence{N.Parallel{index, source}, rest}, N.Refute{}, past, available) ==
   seek(~read, ~write, rest, N.Parallel{index, N.Refute{}}, past, available) : N.Category}

def Laws.skip(read, write, index, source, rest, past, available, denied):
  %denied :
    {seek(~read, ~write, rest, N.Parallel{index, dispatch(~read, ~write, _, past, source)}, past, Resources.release(_, available)) ==
     seek(~read, ~write, rest, N.Parallel{index, N.Refute{}}, past, available) : N.Category}
  {==}
