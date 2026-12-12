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

def ready(+active: N.Category, available: N.Category) -> N.Category:
  match active:
    case N.Parallel{_, N.Parallel{N.Sequence{N.Tick{_}, _}, _}}:
      match available:
        case N.Parallel{N.Tick{_}, _}: active
        case _: N.Refute{}
    case N.Parallel{_, N.Parallel{N.Sequence{_, _}, _}}: active
    case _: N.Refute{}

law Laws.ready:
  for index: N.Category
  for item: N.Category
  for rest: N.Category
  for slots: N.Category
  for time: N.Category
  for space: N.Category
  {N.Parallel{
     ready(N.Parallel{index, N.Parallel{N.Sequence{N.Tick{item}, rest}, slots}}, N.Parallel{N.Construct{}, space}),
     ready(N.Parallel{index, N.Parallel{N.Sequence{N.Tick{item}, rest}, slots}}, N.Parallel{N.Tick{time}, space})} ==
   N.Parallel{N.Refute{}, N.Parallel{index, N.Parallel{N.Sequence{N.Tick{item}, rest}, slots}}} : N.Category}

def Laws.ready(index, item, rest, slots, time, space):
  {==}

def scan(~read: N.Category -> N.Category -> N.Category,
         ~write: N.Category -> N.Category -> N.Category -> N.Category,
         jobs: N.Category, active: N.Category, +past: N.Category, +available: N.Category) -> N.Category:
  match jobs active:
    case _ N.Parallel{_, _}:
      N.Parallel{active, N.Parallel{jobs, available}}
    case N.Sequence{N.Parallel{index, source}, rest} _:
      demand: N.Category = N.Parallel{Items.length(past), N.Construct{}}
      +remaining = Resources.spend(demand, available)
      cursor = dispatch(~read, ~write, remaining, past, source)
      next: N.Category = N.Parallel{index, cursor}
      +left = Resources.release(remaining, available)
      scan(~read, ~write, rest, ready(next, left), past, left)
    case _ _: N.Parallel{N.Refute{}, N.Parallel{N.Construct{}, available}}

def seek(~read: N.Category -> N.Category -> N.Category,
         ~write: N.Category -> N.Category -> N.Category -> N.Category,
         jobs: N.Category, active: N.Category, past: N.Category, +available: N.Category) -> N.Category:
  scan(~read, ~write, jobs, ready(active, available), past, available)

law Laws.scan:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for jobs: N.Category
  for past: N.Category
  for available: N.Category
  for index: N.Category
  for x: N.Category
  for xs: N.Category
  for state: N.Category
  {scan(~read, ~write, jobs, N.Parallel{index, N.Parallel{N.Sequence{x, xs}, state}}, past, available) ==
   N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{x, xs}, state}}, N.Parallel{jobs, available}} : N.Category}

def Laws.scan(read, write, jobs, past, available, index, x, xs, state):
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

law Laws.seek:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for jobs: N.Category
  for past: N.Category
  for available: N.Category
  for index: N.Category
  for item: N.Category
  for tail: N.Category
  for slots: N.Category
  for eligible: {N.Parallel{index, N.Parallel{N.Sequence{item, tail}, slots}} ==
    ready(N.Parallel{index, N.Parallel{N.Sequence{item, tail}, slots}}, available) : N.Category}
  {seek(~read, ~write, jobs, N.Parallel{index, N.Parallel{N.Sequence{item, tail}, slots}}, past, available) ==
   N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{item, tail}, slots}}, N.Parallel{jobs, available}} : N.Category}

def Laws.seek(read, write, jobs, past, available, index, item, tail, slots, eligible):
  %eligible :
    {scan(~read, ~write, jobs, _, past, available) ==
     N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{item, tail}, slots}}, N.Parallel{jobs, available}} : N.Category}
  Laws.scan(~read, ~write, jobs, past, available, index, item, tail, slots)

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
  for eligible: {N.Parallel{index, N.Parallel{N.Sequence{item, tail}, slots}} == ready(N.Parallel{index, N.Parallel{N.Sequence{item, tail}, slots}}, N.Parallel{left, space}) : N.Category}
  for spent: {N.Parallel{left, space} == Resources.spend(N.Parallel{Items.length(past), N.Construct{}}, N.Parallel{time, space}) : N.Category}
  for pending: {N.Parallel{N.Sequence{item, tail}, slots} ==
    Pattern.prefix(~read, ~write, Items.reverse(past), N.Parallel{source, N.Construct{}}, space) : N.Category}
  {seek(~read, ~write, N.Sequence{N.Parallel{index, source}, rest}, N.Refute{}, past, N.Parallel{time, space}) ==
   N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{item, tail}, slots}}, N.Parallel{rest, N.Parallel{left, space}}} : N.Category}

def Laws.select(read, write, index, source, rest, past, time, space, left, item, tail, slots, eligible, spent, pending):
  %spent :
    {seek(~read, ~write, rest, N.Parallel{index, dispatch(~read, ~write, _, past, source)}, past,
          Resources.release(_, N.Parallel{time, space})) ==
     N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{item, tail}, slots}}, N.Parallel{rest, N.Parallel{left, space}}} : N.Category}
  %pending :
    {seek(~read, ~write, rest, N.Parallel{index, _}, past, N.Parallel{left, space}) ==
     N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{item, tail}, slots}}, N.Parallel{rest, N.Parallel{left, space}}} : N.Category}
  Laws.seek(~read, ~write, rest, past, N.Parallel{left, space}, index, item, tail, slots, eligible)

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

law Laws.fallthrough:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for source: N.Category
  for rest: N.Category
  for past: N.Category
  for time: N.Category
  for space: N.Category
  for item: N.Category
  for tail: N.Category
  for slots: N.Category
  for spent: {N.Parallel{N.Construct{}, space} == Resources.spend(N.Parallel{Items.length(past), N.Construct{}}, N.Parallel{time, space}) : N.Category}
  for pending: {N.Parallel{N.Sequence{N.Tick{item}, tail}, slots} ==
    Pattern.prefix(~read, ~write, Items.reverse(past), N.Parallel{source, N.Construct{}}, space) : N.Category}
  {seek(~read, ~write, N.Sequence{N.Parallel{index, source}, rest}, N.Refute{}, past, N.Parallel{time, space}) ==
   seek(~read, ~write, rest, N.Refute{}, past, N.Parallel{N.Construct{}, space}) : N.Category}

def Laws.fallthrough(read, write, index, source, rest, past, time, space, item, tail, slots, spent, pending):
  %spent :
    {seek(~read, ~write, rest, N.Parallel{index, dispatch(~read, ~write, _, past, source)}, past,
          Resources.release(_, N.Parallel{time, space})) ==
     seek(~read, ~write, rest, N.Refute{}, past, N.Parallel{N.Construct{}, space}) : N.Category}
  %pending :
    {seek(~read, ~write, rest, N.Parallel{index, _}, past, N.Parallel{N.Construct{}, space}) ==
     seek(~read, ~write, rest, N.Refute{}, past, N.Parallel{N.Construct{}, space}) : N.Category}
  {==}
