import ../N.bend as N

def present(result: N.Category) -> N.Category:
  match result:
    case N.Pile{_}: N.Construct{}
    case _: N.Refute{}

law Laws.present:
  for x: N.Category
  {N.Parallel{present(N.Pile{x}), present(N.Refute{})} ==
   N.Parallel{N.Construct{}, N.Refute{}} : N.Category}

def Laws.present(x):
  {==}

def value(result: N.Category, fallback: N.Category) -> N.Category:
  match result:
    case N.Pile{x}: x
    case _: fallback

law Laws.value:
  for x: N.Category
  for y: N.Category
  {N.Parallel{value(N.Pile{x}, y), value(N.Refute{}, y)} ==
   N.Parallel{x, y} : N.Category}

def Laws.value(x, y):
  {==}

law Laws.present_invalid:
  for x: N.Category
  for y: N.Category
  {N.Parallel{present(N.Construct{}),
              N.Parallel{present(N.Tick{x}),
              N.Parallel{present(N.Sequence{x, y}), present(N.Parallel{x, y})}}} ==
   N.Parallel{N.Refute{}, N.Parallel{N.Refute{}, N.Parallel{N.Refute{}, N.Refute{}}}} : N.Category}

def Laws.present_invalid(x, y):
  {==}

law Laws.value_invalid:
  for x: N.Category
  for y: N.Category
  for fallback: N.Category
  {N.Parallel{value(N.Construct{}, fallback),
              N.Parallel{value(N.Tick{x}, fallback),
              N.Parallel{value(N.Sequence{x, y}, fallback), value(N.Parallel{x, y}, fallback)}}} ==
   N.Parallel{fallback, N.Parallel{fallback, N.Parallel{fallback, fallback}}} : N.Category}

def Laws.value_invalid(x, y, fallback):
  {==}
