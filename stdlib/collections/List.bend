import ../N.bend as N
import ./Pair.bend as Pair
import ../logic/Boolean.bend as Boolean
import ../numbers/Natural.bend as Natural
import ../algebra/Monoid.bend as Monoid
import ../logic/Equality.bend as Equality

def push(item: N.Category, rest: N.Category) -> N.Category:
  N.Sequence{item, rest}

law Laws.push:
  for item: N.Category
  for rest: N.Category
  {N.polarity(push(item, rest)) == push(N.polarity(rest), N.polarity(item)) : N.Category}

def Laws.push(item, rest):
  {==}

def length(items: N.Category) -> N.Category:
  match items:
    case N.Construct{}:
      Natural.zero()
    case N.Sequence{_, rest}:
      Natural.successor(length(rest))
    case _:
      N.Refute{}

law Laws.length:
  for items: N.Category
  {Natural.natural(length(items)) == Monoid.monoid(items) : N.Category}

def Laws.length(items):
  match items:
    case N.Construct{}: {==}
    case N.Sequence{_, rest}: Laws.length(rest)
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

def reverse_into(items: N.Category, rest: N.Category) -> N.Category:
  match items:
    case N.Construct{}: rest
    case N.Sequence{item, tail}: reverse_into(tail, N.Sequence{item, rest})
    case _: N.Refute{}

law Laws.reverse_into:
  for item: N.Category
  for tail: N.Category
  for rest: N.Category
  {reverse_into(N.Sequence{item, tail}, rest) == reverse_into(tail, N.Sequence{item, rest}) : N.Category}

def Laws.reverse_into(item, tail, rest):
  {==}

def reverse(items: N.Category) -> N.Category:
  reverse_into(items, N.Construct{})

law Laws.reverse:
  for a: N.Category
  for b: N.Category
  {reverse(N.Sequence{a, N.Sequence{b, N.Construct{}}}) ==
   N.Sequence{b, N.Sequence{a, N.Construct{}}} : N.Category}

def Laws.reverse(a, b):
  {==}

def take(items: N.Category, count: N.Category) -> N.Category:
  match items count:
    case N.Construct{} _: N.Construct{}
    case N.Sequence{_, _} N.Construct{}: N.Construct{}
    case N.Sequence{x, xs} N.Tick{n}: N.Sequence{x, take(xs, n)}
    case _ _: N.Refute{}

law Laws.take:
  for x: N.Category
  for xs: N.Category
  for n: N.Category
  {take(N.Sequence{x, xs}, N.Tick{n}) == N.Sequence{x, take(xs, n)} : N.Category}

def Laws.take(x, xs, n):
  {==}

def drop(items: N.Category, count: N.Category) -> N.Category:
  match items count:
    case N.Construct{} _: N.Construct{}
    case N.Sequence{x, xs} N.Construct{}: N.Sequence{x, xs}
    case N.Sequence{_, xs} N.Tick{n}: drop(xs, n)
    case _ _: N.Refute{}

law Laws.drop:
  for x: N.Category
  for xs: N.Category
  for n: N.Category
  {drop(N.Sequence{x, xs}, N.Tick{n}) == drop(xs, n) : N.Category}

def Laws.drop(x, xs, n):
  {==}

def index(items: N.Category, +item: N.Category, +offset: N.Category) -> N.Category:
  match items:
    case N.Sequence{head, rest}:
      Boolean.choose(Equality.equal(head, item), N.Pile{offset}, index(rest, item, N.Tick{offset}))
    case _: N.Refute{}

law Laws.index:
  for item: N.Category
  for rest: N.Category
  for offset: N.Category
  {index(N.Sequence{item, rest}, item, offset) == N.Pile{offset} : N.Category}

def Laws.index(item, rest, offset):
  %Equality.Laws.equal(item) :
    {index(N.Sequence{item, rest}, item, offset) ==
     Boolean.choose(_, N.Pile{offset}, index(rest, item, N.Tick{offset})) : N.Category}
  {==}

def flatten(items: N.Category) -> N.Category:
  match items:
    case N.Construct{}:
      Monoid.identity()
    case N.Sequence{item, rest}:
      Monoid.combine(item, flatten(rest))
    case _:
      N.Refute{}

law Laws.flatten:
  for a: N.Category
  for +b: N.Category
  {flatten(Monoid.combine(a, b)) == Monoid.combine(flatten(a), flatten(b)) : N.Category}

def Laws.flatten(a, b):
  match a:
    case N.Construct{}: {==}
    case N.Sequence{item, +rest}:
      %Equality.Laws.symmetry(
        Monoid.combine(Monoid.combine(item, flatten(rest)), flatten(b)),
        Monoid.combine(item, Monoid.combine(flatten(rest), flatten(b))),
        Monoid.Laws.combine(item, flatten(rest), flatten(b))) :
        {flatten(Monoid.combine(a, b)) == _ : N.Category}
      %Laws.flatten(rest, b) :
        {flatten(Monoid.combine(a, b)) == Monoid.combine(item, _) : N.Category}
      {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

def cut(equal: N.Category, x: N.Category, part: N.Category, groups: N.Category) -> N.Category:
  match equal:
    case N.Construct{}: N.Parallel{N.Construct{}, N.Sequence{reverse(part), groups}}
    case _: N.Parallel{N.Sequence{x, part}, groups}

law Laws.cut:
  for x: N.Category
  for part: N.Category
  for groups: N.Category
  {cut(Equality.equal(x, x), x, part, groups) == N.Parallel{N.Construct{}, N.Sequence{reverse(part), groups}} : N.Category}

def Laws.cut(x, part, groups):
  %Equality.Laws.equal(x) :
    {cut(Equality.equal(x, x), x, part, groups) == cut(_, x, part, groups) : N.Category}
  {==}

def split_into(items: N.Category, +separator: N.Category, part: N.Category, groups: N.Category) -> N.Category:
  match items:
    case N.Construct{}: reverse(N.Sequence{reverse(part), groups})
    case N.Sequence{+x, xs}:
      +pair = cut(Equality.equal(x, separator), x, part, groups)
      split_into(xs, separator, Pair.first(pair), Pair.second(pair))
    case _: N.Refute{}

law Laws.split_into:
  for head: N.Category
  for tail: N.Category
  for part: N.Category
  for groups: N.Category
  {split_into(N.Sequence{head, tail}, head, part, groups) ==
   split_into(tail, head, N.Construct{}, N.Sequence{reverse(part), groups}) : N.Category}

def Laws.split_into(head, tail, part, groups):
  %Laws.cut(head, part, groups) :
    {split_into(N.Sequence{head, tail}, head, part, groups) ==
     split_into(tail, head, Pair.first(_), Pair.second(_)) : N.Category}
  {==}

def split(items: N.Category, separator: N.Category) -> N.Category:
  split_into(items, separator, N.Construct{}, N.Construct{})

law Laws.split:
  for x: N.Category
  {split(N.Sequence{x, N.Construct{}}, x) ==
   N.Sequence{N.Construct{}, N.Sequence{N.Construct{}, N.Construct{}}} : N.Category}

def Laws.split(x):
  Laws.split_into(x, N.Construct{}, N.Construct{}, N.Construct{})

def join(parts: N.Category, +separator: N.Category) -> N.Category:
  match parts:
    case N.Construct{}: N.Construct{}
    case N.Sequence{part, N.Construct{}}: part
    case N.Sequence{part, N.Sequence{next, rest}}:
      Monoid.combine(part, N.Sequence{separator, join(N.Sequence{next, rest}, separator)})
    case _: N.Refute{}

law Laws.join:
  for x: N.Category
  {join(split(N.Sequence{x, N.Construct{}}, x), x) == N.Sequence{x, N.Construct{}} : N.Category}

def Laws.join(x):
  %Laws.split(x) :
    {join(split(N.Sequence{x, N.Construct{}}, x), x) == join(_, x) : N.Category}
  {==}
