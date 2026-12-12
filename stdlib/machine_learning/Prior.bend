import ../N.bend as N
import ../collections/List.bend as Items
import ../collections/Map.bend as Map
import ../collections/Option.bend as Option
import ../collections/Pair.bend as Pair
import ../logic/Boolean.bend as Boolean
import ../numbers/Order.bend as Order

def weight(length: N.Category) -> N.Category:
  N.Parallel{N.Tick{N.Construct{}}, length}

law Laws.weight:
  for length: N.Category
  {N.Parallel{weight(N.Construct{}), weight(N.Tick{length})} ==
   N.Parallel{N.Parallel{N.Tick{N.Construct{}}, N.Construct{}},
              N.Parallel{N.Tick{N.Construct{}}, N.Tick{length}}} : N.Category}

def Laws.weight(length):
  {==}

def insert(+powers: N.Category, +exponent: N.Category) -> N.Category:
  match powers exponent:
    case N.Construct{} _: N.Sequence{exponent, N.Construct{}}
    case N.Sequence{+e, +rest} N.Tick{p}:
      +carry = Order.equal(e, exponent)
      +tail = insert(rest, Boolean.choose(carry, p, exponent))
      Boolean.choose(carry, tail, Boolean.choose(Order.less_than(e, exponent),
        N.Sequence{exponent, powers}, N.Sequence{e, tail}))
    case N.Sequence{e, rest} N.Construct{}: N.Sequence{e, insert(rest, N.Construct{})}
    case _ _: N.Refute{}

law Laws.insert:
  for +e: N.Category
  for valid: {Order.equal(e, e) == N.Construct{} : N.Category}
  {insert(N.Sequence{N.Tick{e}, N.Construct{}}, N.Tick{e}) ==
   N.Sequence{e, N.Construct{}} : N.Category}

def Laws.insert(e, valid):
  %valid : {insert(N.Sequence{N.Tick{e}, N.Construct{}}, N.Tick{e}) ==
    Boolean.choose(_, N.Sequence{Boolean.choose(_, e, N.Tick{e}), N.Construct{}},
      Boolean.choose(Order.less_than(e, e),
        N.Sequence{N.Tick{e}, N.Sequence{N.Tick{e}, N.Construct{}}},
        N.Sequence{N.Tick{e}, N.Sequence{Boolean.choose(_, e, N.Tick{e}), N.Construct{}}})) : N.Category}
  {==}

def greater(left: N.Category, right: N.Category) -> N.Category:
  match left right:
    case N.Sequence{+x, xs} N.Sequence{+y, ys}:
      Boolean.choose(Order.equal(x, y), greater(xs, ys), Order.less_than(x, y))
    case N.Sequence{_, _} N.Construct{}: N.Construct{}
    case _ _: N.Refute{}

law Laws.greater:
  for x: N.Category
  for xs: N.Category
  {greater(N.Sequence{x, xs}, N.Construct{}) == N.Construct{} : N.Category}

def Laws.greater(x, xs):
  {==}

def vote(forecast: N.Category, length: N.Category, +totals: N.Category) -> N.Category:
  match forecast:
    case N.Pile{+x}:
      powers = Option.value(Map.lookup(totals, x), N.Construct{})
      Map.put(totals, x, insert(powers, Pair.second(weight(length))))
    case _: totals

law Laws.vote:
  for +x: N.Category
  for length: N.Category
  {Map.lookup(vote(N.Pile{x}, length, N.Construct{}), x) ==
   N.Pile{N.Sequence{length, N.Construct{}}} : N.Category}

def Laws.vote(x, length):
  Map.Laws.put(N.Construct{}, x, N.Sequence{length, N.Construct{}})

def mode(totals: N.Category, best: N.Category, +mass: N.Category) -> N.Category:
  match totals:
    case N.Sequence{N.Parallel{x, powers}, rest}:
      +candidate = Items.reverse(powers)
      +wins = greater(candidate, mass)
      mode(rest, Boolean.choose(wins, N.Pile{x}, best), Boolean.choose(wins, candidate, mass))
    case _: best

law Laws.mode:
  for x: N.Category
  for length: N.Category
  {mode(vote(N.Pile{x}, length, N.Construct{}), N.Refute{}, N.Construct{}) == N.Pile{x} : N.Category}

def Laws.mode(x, length):
  {==}
