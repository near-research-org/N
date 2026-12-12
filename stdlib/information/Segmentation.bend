import ../N.bend as N
import ../algebra/Monoid.bend as Monoid
import ../collections/List.bend as Items
import ../collections/Pair.bend as Pair
import ../collections/Option.bend as Option
import ../logic/AntiUnification.bend as AU
import ../logic/Boolean.bend as Boolean
import ../logic/Equality.bend as Equality

def separators(sample: N.Category, +other: N.Category, +seen: N.Category) -> N.Category:
  match sample:
    case N.Sequence{+x, xs}:
      shared = Option.present(Items.index(other, x, N.Construct{}))
      fresh = N.polarity(Option.present(Items.index(seen, x, N.Construct{})))
      next = Boolean.choose(Boolean.both(shared, fresh), N.Sequence{x, seen}, seen)
      separators(xs, other, next)
    case _: seen

law Laws.separators:
  for x: N.Category
  for xs: N.Category
  {separators(N.Sequence{x, N.Construct{}}, N.Sequence{x, xs}, N.Construct{}) ==
   N.Sequence{x, N.Construct{}} : N.Category}

def Laws.separators(x, xs):
  %Items.Laws.index(x, xs, N.Construct{}) :
    {separators(N.Sequence{x, N.Construct{}}, N.Sequence{x, xs}, N.Construct{}) ==
     Boolean.choose(Boolean.both(Option.present(_), N.Construct{}),
                    N.Sequence{x, N.Construct{}}, N.Construct{}) : N.Category}
  {==}

def fragment(part: N.Category) -> N.Category:
  match part:
    case N.Pile{_}: N.Sequence{N.Tick{part}, N.Construct{}}
    case _: part

law Laws.fragment:
  for p: N.Category
  {fragment(N.Pile{p}) == N.Sequence{N.Tick{N.Pile{p}}, N.Construct{}} : N.Category}

def Laws.fragment(p):
  {==}

def fragments(parts: N.Category) -> N.Category:
  match parts:
    case N.Construct{}: N.Construct{}
    case N.Sequence{part, rest}: N.Sequence{fragment(part), fragments(rest)}
    case _: N.Refute{}

law Laws.fragments:
  for p: N.Category
  for rest: N.Category
  {fragments(N.Sequence{N.Pile{p}, rest}) ==
   N.Sequence{N.Sequence{N.Tick{N.Pile{p}}, N.Construct{}}, fragments(rest)} : N.Category}

def Laws.fragments(p, rest):
  {==}

def expand(body: N.Category, +columns: N.Category, +side: N.Category) -> N.Category:
  match body:
    case N.Construct{}: N.Construct{}
    case N.Sequence{N.Tick{N.Pile{ref}}, rest}:
      Monoid.combine(AU.instance(N.Pile{ref}, columns, side), expand(rest, columns, side))
    case N.Sequence{N.Parallel{x, y}, rest}:
      N.Sequence{N.Parallel{x, y}, expand(rest, columns, side)}
    case _: N.Refute{}

law Laws.expand:
  for x: N.Category
  for y: N.Category
  for tail: N.Category
  for columns: N.Category
  for side: N.Category
  {expand(N.Sequence{N.Parallel{x, y}, tail}, columns, side) ==
   N.Sequence{N.Parallel{x, y}, expand(tail, columns, side)} : N.Category}

def Laws.expand(x, y, tail, columns, side):
  {==}

def verify(proposal: N.Category, separator: N.Category, left: N.Category, right: N.Category) -> N.Category:
  match proposal:
    case N.Parallel{parts, +columns}:
      +body = Items.join(fragments(parts), separator)
      valid = Boolean.both(Equality.equal(expand(body, columns, N.Construct{}), left),
                           Equality.equal(expand(body, columns, N.Refute{}), right))
      Boolean.choose(valid, N.Parallel{body, columns}, N.Refute{})
    case _: N.Refute{}

law Laws.verify:
  for separator: N.Category
  for left: N.Category
  for right: N.Category
  {verify(N.Refute{}, separator, left, right) == N.Refute{} : N.Category}

def Laws.verify(separator, left, right):
  {==}

def factor(+left: N.Category, +right: N.Category, +separator: N.Category) -> N.Category:
  parts = AU.factor(Items.split(left, separator), Items.split(right, separator))
  verify(parts, separator, left, right)

law Laws.factor:
  for separator: N.Category
  {factor(N.Construct{}, N.Construct{}, separator) ==
   N.Parallel{N.Construct{}, N.Construct{}} : N.Category}

def Laws.factor(separator):
  {==}

law Laws.separators_step:
  for x: N.Category
  for xs: N.Category
  for other: N.Category
  for seen: N.Category
  {separators(N.Sequence{x, xs}, other, seen) ==
   separators(xs, other,
     Boolean.choose(Boolean.both(Option.present(Items.index(other, x, N.Construct{})),
                                 N.polarity(Option.present(Items.index(seen, x, N.Construct{})))),
                    N.Sequence{x, seen}, seen)) : N.Category}

def Laws.separators_step(x, xs, other, seen):
  {==}

law Laws.separators_end:
  for other: N.Category
  for seen: N.Category
  {separators(N.Construct{}, other, seen) ==
   seen : N.Category}

def Laws.separators_end(other, seen):
  {==}

law Laws.literal:
  for x: N.Category
  for xs: N.Category
  {fragment(N.Sequence{x, xs}) ==
   N.Sequence{x, xs} : N.Category}

def Laws.literal(x, xs):
  {==}

law Laws.fragments_step:
  for part: N.Category
  for rest: N.Category
  {fragments(N.Sequence{part, rest}) ==
   N.Sequence{fragment(part), fragments(rest)} : N.Category}

def Laws.fragments_step(part, rest):
  {==}

law Laws.splice:
  for i: N.Category
  for sign: N.Category
  for rest: N.Category
  for columns: N.Category
  for side: N.Category
  {expand(N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, columns, side) ==
   Monoid.combine(AU.instance(N.Pile{N.Parallel{i, sign}}, columns, side), expand(rest, columns, side)) : N.Category}

def Laws.splice(i, sign, rest, columns, side):
  {==}

law Laws.ends:
  for columns: N.Category
  for side: N.Category
  {N.Parallel{fragment(N.Construct{}), N.Parallel{fragments(N.Construct{}), expand(N.Construct{}, columns, side)}} ==
   N.Parallel{N.Construct{}, N.Parallel{N.Construct{}, N.Construct{}}} : N.Category}

def Laws.ends(columns, side):
  {==}

law Laws.factor_split:
  for left: N.Category
  for right: N.Category
  for separator: N.Category
  {factor(left, right, separator) ==
   verify(AU.factor(Items.split(left, separator), Items.split(right, separator)), separator, left, right) : N.Category}

def Laws.factor_split(left, right, separator):
  {==}

law Laws.reconstruction:
  for +parts: N.Category
  for +columns: N.Category
  for +separator: N.Category
  for +left: N.Category
  for +right: N.Category
  for body: N.Category
  for args: N.Category
  for ok: {verify(N.Parallel{parts, columns}, separator, left, right) == N.Parallel{body, args} : N.Category}
  {N.Parallel{expand(Items.join(fragments(parts), separator), columns, N.Construct{}),
              expand(Items.join(fragments(parts), separator), columns, N.Refute{})} ==
   N.Parallel{left, right} : N.Category}

def Laws.reconstruction(parts, columns, separator, left, right, body, args, ok):
  +joined = Items.join(fragments(parts), separator)
  +a = expand(joined, columns, N.Construct{})
  +b = expand(joined, columns, N.Refute{})
  Equality.Laws.reflect(N.Parallel{a, b}, N.Parallel{left, right},
    AU.Laws.accepted(Boolean.both(Equality.equal(a, left), Equality.equal(b, right)), joined, columns, body, args, ok))

law Laws.verify_success:
  for +parts: N.Category
  for +columns: N.Category
  for +separator: N.Category
  {verify(N.Parallel{parts, columns}, separator,
          expand(Items.join(fragments(parts), separator), columns, N.Construct{}),
          expand(Items.join(fragments(parts), separator), columns, N.Refute{})) ==
   N.Parallel{Items.join(fragments(parts), separator), columns} : N.Category}

def Laws.verify_success(parts, columns, separator):
  +body = Items.join(fragments(parts), separator)
  +a = expand(body, columns, N.Construct{})
  +b = expand(body, columns, N.Refute{})
  %Equality.Laws.equal(N.Parallel{a, b}) :
    {verify(N.Parallel{parts, columns}, separator, a, b) == Boolean.choose(_, N.Parallel{body, columns}, N.Refute{}) : N.Category}
  {==}

law Laws.verified:
  for proposal: N.Category
  for +separator: N.Category
  for +left: N.Category
  for +right: N.Category
  for +body: N.Category
  for +args: N.Category
  for +ok: {verify(proposal, separator, left, right) == N.Parallel{body, args} : N.Category}
  {N.Parallel{expand(body, args, N.Construct{}), expand(body, args, N.Refute{})} ==
   N.Parallel{left, right} : N.Category}

def Laws.verified(proposal, separator, left, right, body, args, ok):
  match proposal:
    case N.Parallel{+parts, +columns}:
      +joined = Items.join(fragments(parts), separator)
      +valid = Boolean.both(Equality.equal(expand(joined, columns, N.Construct{}), left),
                            Equality.equal(expand(joined, columns, N.Refute{}), right))
      %Equality.Laws.symmetry(N.Parallel{body, args}, N.Parallel{joined, columns},
        AU.Laws.chosen(valid, joined, columns, body, args, ok)) :
        {N.Parallel{expand(Pair.first(_), Pair.second(_), N.Construct{}), expand(Pair.first(_), Pair.second(_), N.Refute{})} ==
         N.Parallel{left, right} : N.Category}
      Laws.reconstruction(parts, columns, separator, left, right, body, args, ok)
    case N.Construct{}: Equality.Laws.contradiction(N.Parallel{expand(body, args, N.Construct{}), expand(body, args, N.Refute{})},
      N.Parallel{left, right}, AU.Laws.impossible_pair(body, args, ok))
    case N.Refute{}: Equality.Laws.contradiction(N.Parallel{expand(body, args, N.Construct{}), expand(body, args, N.Refute{})},
      N.Parallel{left, right}, AU.Laws.impossible_pair(body, args, ok))
    case N.Pile{_}: Equality.Laws.contradiction(N.Parallel{expand(body, args, N.Construct{}), expand(body, args, N.Refute{})},
      N.Parallel{left, right}, AU.Laws.impossible_pair(body, args, ok))
    case N.Tick{_}: Equality.Laws.contradiction(N.Parallel{expand(body, args, N.Construct{}), expand(body, args, N.Refute{})},
      N.Parallel{left, right}, AU.Laws.impossible_pair(body, args, ok))
    case N.Sequence{_, _}: Equality.Laws.contradiction(N.Parallel{expand(body, args, N.Construct{}), expand(body, args, N.Refute{})},
      N.Parallel{left, right}, AU.Laws.impossible_pair(body, args, ok))

law Laws.factor_reconstruction:
  for +left: N.Category
  for +right: N.Category
  for +separator: N.Category
  for body: N.Category
  for args: N.Category
  for ok: {factor(left, right, separator) == N.Parallel{body, args} : N.Category}
  {N.Parallel{expand(body, args, N.Construct{}), expand(body, args, N.Refute{})} ==
   N.Parallel{left, right} : N.Category}

def Laws.factor_reconstruction(left, right, separator, body, args, ok):
  Laws.verified(AU.factor(Items.split(left, separator), Items.split(right, separator)),
    separator, left, right, body, args, ok)
