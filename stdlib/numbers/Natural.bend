import ../N.bend as N

def zero() -> N.Category:
  N.Construct{}

law Laws.zero:
  {zero() == N.Construct{} : N.Category}

def Laws.zero():
  {==}

def successor(n: N.Category) -> N.Category:
  N.Tick{n}

law Laws.successor:
  for n: N.Category
  {successor(n) == N.Tick{n} : N.Category}

def Laws.successor(n):
  {==}

def natural(category: N.Category) -> N.Category:
  match category:
    case N.Construct{}:
      N.Construct{}
    case N.Tick{n}:
      natural(n)
    case _:
      N.Refute{}

law Laws.natural:
  for m: N.Category
  for n: N.Category
  {N.Parallel{N.Parallel{natural(zero()), natural(successor(n))},
              N.Parallel{N.Parallel{natural(N.Refute{}), natural(N.Pile{n})},
                         N.Parallel{natural(N.Parallel{m, n}), natural(N.Sequence{m, n})}}} ==
   N.Parallel{N.Parallel{N.Construct{}, natural(n)},
              N.Parallel{N.Parallel{N.Refute{}, N.Refute{}},
                         N.Parallel{N.Refute{}, N.Refute{}}}} : N.Category}

def Laws.natural(m, n):
  {==}
