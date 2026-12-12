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

def strip(+left: N.Category, +right: N.Category, +shared: N.Category) -> N.Category:
  match left right:
    case N.Sequence{+x, xs} N.Sequence{y, ys}:
      end: N.Category = N.Parallel{shared, N.Parallel{Items.reverse(left), Items.reverse(right)}}
      Boolean.choose(Equality.equal(x, y), strip(xs, ys, N.Sequence{x, shared}), end)
    case _ _: N.Parallel{shared, N.Parallel{Items.reverse(left), Items.reverse(right)}}

def clear(suffix: N.Category, middle: N.Category) -> N.Category:
  match suffix:
    case N.Sequence{stop, _}: N.polarity(Option.present(Items.index(middle, stop, N.Construct{})))
    case N.Construct{}: N.Construct{}
    case _: N.Refute{}

def frame(prefix: N.Category, +suffix: N.Category, +x: N.Category, +y: N.Category) -> N.Category:
  available = Boolean.both(clear(suffix, x), clear(suffix, y))
  slot: N.Category = N.Tick{N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}}
  body = Items.reverse_into(prefix, N.Sequence{slot, suffix})
  columns: N.Category = N.Sequence{N.Parallel{x, y}, N.Construct{}}
  Boolean.choose(available, N.Parallel{N.Sequence{body, N.Construct{}}, columns}, N.Refute{})

def boundaries(+front: N.Category) -> N.Category:
  +remains = Pair.second(front)
  +back = strip(Pair.first(remains), Pair.second(remains), N.Construct{})
  +middle = Pair.second(back)
  frame(Pair.first(front), Pair.first(back), Pair.first(middle), Pair.second(middle))

def edges(+left: N.Category, +right: N.Category) -> N.Category:
  verify(boundaries(strip(left, right, N.Construct{})), N.Construct{}, left, right)

law Laws.edges:
  for +left: N.Category
  for +right: N.Category
  for body: N.Category
  for args: N.Category
  for ok: {edges(left, right) == N.Parallel{body, args} : N.Category}
  {N.Parallel{expand(body, args, N.Construct{}), expand(body, args, N.Refute{})} ==
   N.Parallel{left, right} : N.Category}

def Laws.edges(left, right, body, args, ok):
  Laws.verified(boundaries(strip(left, right, N.Construct{})), N.Construct{}, left, right, body, args, ok)

law Laws.strip:
  for +x: N.Category
  for +xs: N.Category
  for +ys: N.Category
  for +shared: N.Category
  {strip(N.Sequence{x, xs}, N.Sequence{x, ys}, shared) == strip(xs, ys, N.Sequence{x, shared}) : N.Category}

def Laws.strip(x, xs, ys, shared):
  %Equality.Laws.equal(x) :
    {strip(N.Sequence{x, xs}, N.Sequence{x, ys}, shared) ==
     Boolean.choose(_, strip(xs, ys, N.Sequence{x, shared}),
       N.Parallel{shared, N.Parallel{Items.reverse(N.Sequence{x, xs}), Items.reverse(N.Sequence{x, ys})}}) : N.Category}
  {==}

law Laws.strip_distinct:
  for +x: N.Category
  for +y: N.Category
  for +xs: N.Category
  for +ys: N.Category
  for +shared: N.Category
  for different: {Equality.equal(x, y) == N.Refute{} : N.Category}
  {strip(N.Sequence{x, xs}, N.Sequence{y, ys}, shared) ==
   N.Parallel{shared, N.Parallel{Items.reverse(N.Sequence{x, xs}), Items.reverse(N.Sequence{y, ys})}} : N.Category}

def Laws.strip_distinct(x, y, xs, ys, shared, different):
  %different :
    {strip(N.Sequence{x, xs}, N.Sequence{y, ys}, shared) ==
     Boolean.choose(_, strip(xs, ys, N.Sequence{x, shared}),
       N.Parallel{shared, N.Parallel{Items.reverse(N.Sequence{x, xs}), Items.reverse(N.Sequence{y, ys})}}) : N.Category}
  {==}

law Laws.clear:
  for +stop: N.Category
  for rest: N.Category
  for xs: N.Category
  {clear(N.Sequence{stop, rest}, N.Sequence{stop, xs}) == N.Refute{} : N.Category}

def Laws.clear(stop, rest, xs):
  %Items.Laws.index(stop, xs, N.Construct{}) :
    {clear(N.Sequence{stop, rest}, N.Sequence{stop, xs}) == N.polarity(Option.present(_)) : N.Category}
  {==}

law Laws.frame:
  for prefix: N.Category
  for +stop: N.Category
  for rest: N.Category
  for xs: N.Category
  for y: N.Category
  {frame(prefix, N.Sequence{stop, rest}, N.Sequence{stop, xs}, y) == N.Refute{} : N.Category}

def Laws.frame(prefix, stop, rest, xs, y):
  %Laws.clear(stop, rest, xs) :
    {frame(prefix, N.Sequence{stop, rest}, N.Sequence{stop, xs}, y) ==
     Boolean.choose(Boolean.both(_, clear(N.Sequence{stop, rest}, y)),
       N.Parallel{N.Sequence{Items.reverse_into(prefix,
         N.Sequence{N.Tick{N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}}, N.Sequence{stop, rest}}), N.Construct{}},
         N.Sequence{N.Parallel{N.Sequence{stop, xs}, y}, N.Construct{}}}, N.Refute{}) : N.Category}
  {==}

law Laws.boundaries:
  for +prefix: N.Category
  for +stop: N.Category
  for +x: N.Category
  for different: {Equality.equal(x, stop) == N.Refute{} : N.Category}
  {boundaries(N.Parallel{prefix, N.Parallel{N.Sequence{stop, N.Construct{}}, N.Sequence{stop, N.Sequence{x, N.Construct{}}}}}) ==
   N.Parallel{N.Sequence{Items.reverse_into(prefix, N.Sequence{N.Tick{N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}},
     N.Sequence{stop, N.Construct{}}}), N.Construct{}}, N.Sequence{N.Parallel{N.Construct{}, N.Sequence{x, N.Construct{}}}, N.Construct{}}} : N.Category}

def Laws.boundaries(prefix, stop, x, different):
  +suffix: N.Category = N.Sequence{stop, N.Construct{}}
  +middle: N.Category = N.Sequence{x, N.Construct{}}
  +front: N.Category = N.Parallel{prefix, N.Parallel{suffix, N.Sequence{stop, middle}}}
  +body = Items.reverse_into(prefix, N.Sequence{N.Tick{N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}}, suffix})
  +proposal: N.Category = N.Parallel{N.Sequence{body, N.Construct{}}, N.Sequence{N.Parallel{N.Construct{}, middle}, N.Construct{}}}
  %Equality.Laws.symmetry(strip(suffix, N.Sequence{stop, middle}, N.Construct{}), N.Parallel{suffix, N.Parallel{N.Construct{}, middle}},
    Laws.strip(stop, N.Construct{}, middle, N.Construct{})) :
    {frame(prefix, Pair.first(_), Pair.first(Pair.second(_)), Pair.second(Pair.second(_))) == proposal : N.Category}
  %Equality.Laws.symmetry(Equality.equal(x, stop), N.Refute{}, different) :
    {Boolean.choose(Boolean.both(N.Construct{}, N.polarity(Option.present(Boolean.choose(_, N.Pile{N.Construct{}}, N.Refute{})))),
       proposal, N.Refute{}) == proposal : N.Category}
  {==}

law Laws.edges_insertion:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +x: N.Category
  for +different: {Equality.equal(x, N.Parallel{c, d}) == N.Refute{} : N.Category}
  {edges(N.Sequence{N.Parallel{a, b}, N.Sequence{N.Parallel{c, d}, N.Construct{}}},
         N.Sequence{N.Parallel{a, b}, N.Sequence{x, N.Sequence{N.Parallel{c, d}, N.Construct{}}}}) ==
   N.Parallel{N.Sequence{N.Parallel{a, b}, N.Sequence{N.Tick{N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}},
     N.Sequence{N.Parallel{c, d}, N.Construct{}}}}, N.Sequence{N.Parallel{N.Construct{}, N.Sequence{x, N.Construct{}}}, N.Construct{}}} : N.Category}

def Laws.edges_insertion(a, b, c, d, x, different):
  +head: N.Category = N.Parallel{a, b}
  +stop: N.Category = N.Parallel{c, d}
  +prefix: N.Category = N.Sequence{head, N.Construct{}}
  +suffix: N.Category = N.Sequence{stop, N.Construct{}}
  +tail: N.Category = N.Sequence{x, suffix}
  +left: N.Category = N.Sequence{head, suffix}
  +right: N.Category = N.Sequence{head, tail}
  +middle: N.Category = N.Sequence{x, N.Construct{}}
  +front: N.Category = N.Parallel{prefix, N.Parallel{suffix, N.Sequence{stop, middle}}}
  +body: N.Category = N.Sequence{head, N.Sequence{N.Tick{N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}}, suffix}}
  +columns: N.Category = N.Sequence{N.Parallel{N.Construct{}, middle}, N.Construct{}}
  +parts: N.Category = N.Sequence{body, N.Construct{}}
  +proposal: N.Category = N.Parallel{body, columns}
  %Equality.Laws.symmetry(strip(left, right, N.Construct{}), strip(suffix, tail, prefix),
    Laws.strip(head, suffix, tail, N.Construct{})) :
    {verify(boundaries(_), N.Construct{}, left, right) == proposal : N.Category}
  %Equality.Laws.symmetry(strip(suffix, tail, prefix), front,
    Laws.strip_distinct(stop, x, N.Construct{}, suffix, prefix,
      Equality.Laws.transitive(Equality.equal(stop, x), Equality.equal(x, stop), N.Refute{}, Equality.Laws.equal_symmetric(stop, x), different))) :
    {verify(boundaries(_), N.Construct{}, left, right) == proposal : N.Category}
  %Equality.Laws.symmetry(boundaries(front), N.Parallel{parts, columns}, Laws.boundaries(prefix, stop, x, different)) :
    {verify(_, N.Construct{}, left, right) == proposal : N.Category}
  Laws.verify_success(parts, columns, N.Construct{})
