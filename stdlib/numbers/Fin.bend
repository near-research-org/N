import ../N.bend as N
import ./Natural.bend as Natural
import ./Order.bend as Order

def fin(k: N.Category, i: N.Category) -> N.Category:
  Order.less_than(i, k)

law Laws.fin:
  for k: N.Category
  for i: N.Category
  {N.Parallel{N.Parallel{fin(N.Construct{}, i), fin(N.Tick{N.Construct{}}, N.Construct{})},
              fin(N.Tick{k}, N.Tick{i})} ==
   N.Parallel{N.Parallel{N.Refute{}, N.Construct{}}, fin(k, i)} : N.Category}

def Laws.fin(k, i):
  match k:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.bound:
  for k: N.Category
  for i: N.Category
  {fin(k, i) == Order.less_or_equal(N.Tick{i}, k) : N.Category}

def Laws.bound(k, i):
  {==}

law Laws.first:
  for k: N.Category
  {fin(N.Tick{k}, N.Construct{}) == Natural.natural(k) : N.Category}

def Laws.first(k):
  Order.Laws.lower_bound(k)
