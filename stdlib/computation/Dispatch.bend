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
