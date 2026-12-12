import ../N.bend as N

def fin(k: N.Category, i: N.Category) -> N.Category:
  match k i:
    case N.Tick{n} N.Tick{j}: fin(n, j)
    case N.Tick{N.Construct{}} N.Construct{}: N.Construct{}
    case N.Tick{n} N.Construct{}: fin(n, N.Construct{})
    case _ _: N.Refute{}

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
