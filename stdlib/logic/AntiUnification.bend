import ../N.bend as N
import ../algebra/Monoid.bend as Monoid
import ../collections/Array.bend as Arr
import ../collections/List.bend as Items
import ../collections/Pair.bend as Pair
import ./Boolean.bend as Boolean
import ./Equality.bend as Equality

def orient(value: N.Category, sign: N.Category) -> N.Category:
  match value:
    case N.Pile{N.Parallel{i, s}}: N.Pile{N.Parallel{i, N.superposition(sign, s)}}
    case _: N.superposition(sign, value)

law Laws.orient:
  for value: N.Category
  {orient(value, N.Construct{}) == value : N.Category}

def Laws.orient(value):
  match value:
    case N.Pile{N.Parallel{_, _}}: {==}
    case N.Pile{N.Construct{}}: {==}
    case N.Pile{N.Refute{}}: {==}
    case N.Pile{N.Pile{_}}: {==}
    case N.Pile{N.Tick{_}}: {==}
    case N.Pile{N.Sequence{_, _}}: {==}
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

def lift(direct: N.Category, dual: N.Category, column: N.Category, +columns: N.Category) -> N.Category:
  match direct:
    case N.Pile{i}: N.Parallel{N.Pile{N.Parallel{i, N.Construct{}}}, columns}
    case _:
      match dual:
        case N.Pile{i}: N.Parallel{N.Pile{N.Parallel{i, N.Refute{}}}, columns}
        case _:
          N.Parallel{N.Pile{N.Parallel{Items.length(columns), N.Construct{}}},
                     Monoid.combine(columns, N.Sequence{column, N.Construct{}})}

law Laws.lift:
  for column: N.Category
  for rest: N.Category
  for dual: N.Category
  {Pair.second(lift(Items.index(N.Sequence{column, rest}, column, N.Construct{}),
                    dual, column, N.Sequence{column, rest})) == N.Sequence{column, rest} : N.Category}

def Laws.lift(column, rest, dual):
  %Items.Laws.index(column, rest, N.Construct{}) :
    {Pair.second(lift(Items.index(N.Sequence{column, rest}, column, N.Construct{}),
                      dual, column, N.Sequence{column, rest})) ==
     Pair.second(lift(_, dual, column, N.Sequence{column, rest})) : N.Category}
  {==}

def share(same: N.Category, +x: N.Category, +y: N.Category, +columns: N.Category) -> N.Category:
  match same:
    case N.Construct{}: N.Parallel{x, columns}
    case _:
      +column: N.Category = N.Parallel{x, y}
      dual: N.Category = N.Parallel{orient(x, N.Refute{}), orient(y, N.Refute{})}
      lift(Items.index(columns, column, N.Construct{}),
           Items.index(columns, dual, N.Construct{}), column, columns)

law Laws.share:
  for x: N.Category
  for columns: N.Category
  {share(Equality.equal(x, x), x, x, columns) == N.Parallel{x, columns} : N.Category}

def Laws.share(x, columns):
  %Equality.Laws.equal(x) :
    {share(Equality.equal(x, x), x, x, columns) == share(_, x, x, columns) : N.Category}
  {==}

def common(x: N.Category, y: N.Category) -> N.Category:
  match x:
    case N.Pile{N.Parallel{_, _}}: N.Refute{}
    case N.Tick{N.Pile{N.Parallel{_, _}}}: N.Refute{}
    case _: Equality.equal(x, y)

law Laws.common:
  for i: N.Category
  for sign: N.Category
  for y: N.Category
  {N.Parallel{common(N.Pile{N.Parallel{i, sign}}, y),
              common(N.Tick{N.Pile{N.Parallel{i, sign}}}, y)} ==
   N.Parallel{N.Refute{}, N.Refute{}} : N.Category}

def Laws.common(i, sign, y):
  {==}

def align(left: N.Category, right: N.Category, columns: N.Category, body: N.Category) -> N.Category:
  match left right:
    case N.Construct{} N.Construct{}: N.Parallel{Items.reverse(body), columns}
    case N.Sequence{+x, xs} N.Sequence{+y, ys}:
      +step = share(common(x, y), x, y, columns)
      align(xs, ys, Pair.second(step), N.Sequence{Pair.first(step), body})
    case _ _: N.Refute{}

law Laws.align:
  for a: N.Category
  for b: N.Category
  for xs: N.Category
  for ys: N.Category
  for columns: N.Category
  for body: N.Category
  {align(N.Sequence{N.Parallel{a, b}, xs}, N.Sequence{N.Parallel{a, b}, ys}, columns, body) ==
   align(xs, ys, columns, N.Sequence{N.Parallel{a, b}, body}) : N.Category}

def Laws.align(a, b, xs, ys, columns, body):
  %Laws.share(N.Parallel{a, b}, columns) :
    {align(N.Sequence{N.Parallel{a, b}, xs}, N.Sequence{N.Parallel{a, b}, ys}, columns, body) ==
     align(xs, ys, Pair.second(_), N.Sequence{Pair.first(_), body}) : N.Category}
  {==}

def factor(left: N.Category, right: N.Category) -> N.Category:
  align(left, right, N.Construct{}, N.Construct{})

law Laws.factor:
  for x: N.Category
  for xs: N.Category
  {factor(N.Sequence{x, xs}, N.Construct{}) == N.Refute{} : N.Category}

def Laws.factor(x, xs):
  {==}

def instance(atom: N.Category, columns: N.Category, side: N.Category) -> N.Category:
  match atom:
    case N.Pile{N.Parallel{i, sign}}:
      +column = Arr.get(columns, i)
      orient(Boolean.choose(side, Pair.first(column), Pair.second(column)), sign)
    case _: atom

law Laws.instance:
  for x: N.Category
  for y: N.Category
  for rest: N.Category
  {instance(N.Pile{N.Parallel{N.Construct{}, N.Construct{}}},
    N.Sequence{N.Parallel{x, y}, rest}, N.Construct{}) == x : N.Category}

def Laws.instance(x, y, rest):
  Laws.orient(x)

def expand(body: N.Category, +columns: N.Category, +side: N.Category) -> N.Category:
  match body:
    case N.Construct{}: N.Construct{}
    case N.Sequence{atom, rest}: N.Sequence{instance(atom, columns, side), expand(rest, columns, side)}
    case _: N.Refute{}

law Laws.expand:
  for x: N.Category
  for y: N.Category
  for rest: N.Category
  for body: N.Category
  {expand(N.Sequence{N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}, body},
    N.Sequence{N.Parallel{x, y}, rest}, N.Construct{}) ==
   N.Sequence{x, expand(body, N.Sequence{N.Parallel{x, y}, rest}, N.Construct{})} : N.Category}

def Laws.expand(x, y, rest, body):
  %Laws.instance(x, y, rest) :
    {expand(N.Sequence{N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}, body},
      N.Sequence{N.Parallel{x, y}, rest}, N.Construct{}) ==
     N.Sequence{_, expand(body, N.Sequence{N.Parallel{x, y}, rest}, N.Construct{})} : N.Category}
  {==}

def preserves(proposal: N.Category, left: N.Category, right: N.Category) -> N.Category:
  match proposal:
    case N.Parallel{+body, +columns}:
      Boolean.both(Equality.equal(expand(body, columns, N.Construct{}), left),
                   Equality.equal(expand(body, columns, N.Refute{}), right))
    case _: N.Refute{}

law Laws.preserves:
  for +body: N.Category
  for +columns: N.Category
  {preserves(N.Parallel{body, columns},
             expand(body, columns, N.Construct{}), expand(body, columns, N.Refute{})) ==
   N.Construct{} : N.Category}

def Laws.preserves(body, columns):
  %Equality.Laws.equal(expand(body, columns, N.Construct{})) :
    {preserves(N.Parallel{body, columns},
               expand(body, columns, N.Construct{}), expand(body, columns, N.Refute{})) ==
     Boolean.both(_, N.Construct{}) : N.Category}
  %Equality.Laws.equal(expand(body, columns, N.Refute{})) :
    {preserves(N.Parallel{body, columns},
               expand(body, columns, N.Construct{}), expand(body, columns, N.Refute{})) ==
     Boolean.both(Equality.equal(expand(body, columns, N.Construct{}), expand(body, columns, N.Construct{})), _) : N.Category}
  {==}
