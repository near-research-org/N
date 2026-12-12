import ../N.bend as N
import ../logic/Equality.bend as Equality

def monoid(category: N.Category) -> N.Category:
  match category:
    case N.Construct{}:
      N.Construct{}
    case N.Sequence{_, rest}:
      monoid(rest)
    case _:
      N.Refute{}

law Laws.monoid:
  for item: N.Category
  for rest: N.Category
  {N.Parallel{monoid(N.Construct{}), monoid(N.Sequence{item, rest})} ==
   N.Parallel{N.Construct{}, monoid(rest)} : N.Category}

def Laws.monoid(item, rest):
  {==}

def combine(left: N.Category, right: N.Category) -> N.Category:
  match left:
    case N.Construct{}:
      right
    case N.Sequence{item, rest}:
      N.Sequence{item, combine(rest, right)}
    case _:
      N.Refute{}

law Laws.combine:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  {combine(combine(a, b), c) == combine(a, combine(b, c)) : N.Category}

def Laws.combine(a, b, c):
  match a:
    case N.Construct{}: {==}
    case N.Sequence{item, rest}:
      %Laws.combine(rest, b, c) :
        {combine(combine(a, b), c) == N.Sequence{item, _} : N.Category}
      {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.closure:
  for a: N.Category
  for b: N.Category
  for left: {monoid(a) == N.Construct{} : N.Category}
  for right: {monoid(b) == N.Construct{} : N.Category}
  {monoid(combine(a, b)) == N.Construct{} : N.Category}

def Laws.closure(a, b, left, right):
  match a:
    case N.Construct{}: right
    case N.Sequence{_, rest}: Laws.closure(rest, b, left, right)
    case N.Refute{}: left
    case N.Pile{_}: left
    case N.Tick{_}: left
    case N.Parallel{_, _}: left

def identity() -> N.Category:
  N.Construct{}

law Laws.identity:
  for x: N.Category
  {combine(identity(), x) == x : N.Category}

def Laws.identity(x):
  {==}

law Laws.right_identity:
  for x: N.Category
  for valid: {monoid(x) == N.Construct{} : N.Category}
  {combine(x, identity()) == x : N.Category}

def Laws.right_identity(x, valid):
  match x:
    case N.Construct{}: {==}
    case N.Sequence{item, rest}:
      %Laws.right_identity(rest, valid) :
        {combine(x, identity()) == N.Sequence{item, _} : N.Category}
      {==}
    case N.Refute{}: {==}
    case N.Tick{_}: Equality.Laws.contradiction(N.Refute{}, x, valid)
    case N.Pile{_}: Equality.Laws.contradiction(N.Refute{}, x, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Refute{}, x, valid)

law Laws.combine_sequence:
  for item: N.Category
  for rest: N.Category
  for right: N.Category
  {combine(N.Sequence{item, rest}, right) ==
   N.Sequence{item, combine(rest, right)} : N.Category}

def Laws.combine_sequence(item, rest, right):
  {==}

law Laws.invalid:
  for x: N.Category
  for y: N.Category
  {N.Parallel{monoid(N.Refute{}),
              N.Parallel{monoid(N.Tick{x}),
              N.Parallel{monoid(N.Pile{x}), monoid(N.Parallel{x, y})}}} ==
   N.Parallel{N.Refute{}, N.Parallel{N.Refute{}, N.Parallel{N.Refute{}, N.Refute{}}}} : N.Category}

def Laws.invalid(x, y):
  {==}

law Laws.combine_invalid:
  for x: N.Category
  for y: N.Category
  for right: N.Category
  {N.Parallel{combine(N.Refute{}, right),
              N.Parallel{combine(N.Tick{x}, right),
              N.Parallel{combine(N.Pile{x}, right), combine(N.Parallel{x, y}, right)}}} ==
   N.Parallel{N.Refute{}, N.Parallel{N.Refute{}, N.Parallel{N.Refute{}, N.Refute{}}}} : N.Category}

def Laws.combine_invalid(x, y, right):
  {==}
