import ../N.bend as N

def both(left: N.Category, right: N.Category) -> N.Category:
  match left right:
    case N.Construct{} N.Construct{}:
      N.Construct{}
    case _ _:
      N.Refute{}

law Laws.both:
  for left: N.Category
  for right: N.Category
  {both(left, right) == both(right, left) : N.Category}

def Laws.both(left, right):
  match left right:
    case N.Construct{} N.Construct{}: {==}
    case N.Construct{} N.Refute{}: {==}
    case N.Construct{} N.Pile{_}: {==}
    case N.Construct{} N.Tick{_}: {==}
    case N.Construct{} N.Parallel{_, _}: {==}
    case N.Construct{} N.Sequence{_, _}: {==}
    case N.Refute{} N.Construct{}: {==}
    case N.Refute{} N.Refute{}: {==}
    case N.Refute{} N.Pile{_}: {==}
    case N.Refute{} N.Tick{_}: {==}
    case N.Refute{} N.Parallel{_, _}: {==}
    case N.Refute{} N.Sequence{_, _}: {==}
    case N.Pile{_} N.Construct{}: {==}
    case N.Pile{_} N.Refute{}: {==}
    case N.Pile{_} N.Pile{_}: {==}
    case N.Pile{_} N.Tick{_}: {==}
    case N.Pile{_} N.Parallel{_, _}: {==}
    case N.Pile{_} N.Sequence{_, _}: {==}
    case N.Tick{_} N.Construct{}: {==}
    case N.Tick{_} N.Refute{}: {==}
    case N.Tick{_} N.Pile{_}: {==}
    case N.Tick{_} N.Tick{_}: {==}
    case N.Tick{_} N.Parallel{_, _}: {==}
    case N.Tick{_} N.Sequence{_, _}: {==}
    case N.Parallel{_, _} N.Construct{}: {==}
    case N.Parallel{_, _} N.Refute{}: {==}
    case N.Parallel{_, _} N.Pile{_}: {==}
    case N.Parallel{_, _} N.Tick{_}: {==}
    case N.Parallel{_, _} N.Parallel{_, _}: {==}
    case N.Parallel{_, _} N.Sequence{_, _}: {==}
    case N.Sequence{_, _} N.Construct{}: {==}
    case N.Sequence{_, _} N.Refute{}: {==}
    case N.Sequence{_, _} N.Pile{_}: {==}
    case N.Sequence{_, _} N.Tick{_}: {==}
    case N.Sequence{_, _} N.Parallel{_, _}: {==}
    case N.Sequence{_, _} N.Sequence{_, _}: {==}

def either(left: N.Category, right: N.Category) -> N.Category:
  match left right:
    case N.Construct{} _: N.Construct{}
    case _ N.Construct{}: N.Construct{}
    case _ _: N.Refute{}

law Laws.either:
  {N.Parallel{either(N.Refute{}, N.Refute{}), either(N.Refute{}, N.Construct{})} ==
   N.Parallel{N.Refute{}, N.Construct{}} : N.Category}

def Laws.either():
  {==}

def choose(test: N.Category, yes: N.Category, no: N.Category) -> N.Category:
  match test:
    case N.Construct{}: yes
    case _: no

law Laws.choose:
  for a: N.Category
  for b: N.Category
  {N.Parallel{choose(N.Construct{}, a, b), choose(N.Refute{}, a, b)} ==
   N.Parallel{a, b} : N.Category}

def Laws.choose(a, b):
  {==}

law Laws.idempotent:
  for test: N.Category
  for x: N.Category
  {choose(test, x, x) == x : N.Category}

def Laws.idempotent(test, x):
  match test:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}
