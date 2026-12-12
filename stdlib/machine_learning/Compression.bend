import ../N.bend as N
import ../collections/Option.bend as Option
import ../computation/Resources.bend as Resources
import ../economics/Auction.bend as Auction
import ../information/Segmentation.bend as Segmentation
import ../logic/Equality.bend as Equality
import ../collections/List.bend as Items
import ../collections/Pair.bend as Pair
import ../algebra/Arithmetic.bend as Arithmetic
import ../numbers/Order.bend as Order
import ../logic/AntiUnification.bend as AntiUnification
import ../logic/Boolean.bend as Boolean
import ./Selection.bend as Selection
import ../information/PrefixCode.bend as PrefixCode
import ../information/Factorization.bend as Factorization

def cost(+body: N.Category, +width: N.Category) -> N.Category:
  Arithmetic.add(PrefixCode.length(body, width), Factorization.work(body))

law Laws.cost:
  for +width: N.Category
  for a: N.Category
  for b: N.Category
  for +rest: N.Category
  {cost(N.Sequence{N.Parallel{a, b}, rest}, width) ==
   Arithmetic.add(PrefixCode.atom(N.Parallel{a, b}, width),
                  Arithmetic.add(PrefixCode.length(rest, width), N.Tick{Factorization.work(rest)})) : N.Category}

def Laws.cost(width, a, b, rest):
  Arithmetic.Laws.add(PrefixCode.atom(N.Parallel{a, b}, width), PrefixCode.length(rest, width),
                      N.Tick{Factorization.work(rest)})

def literal(+body: N.Category, width: N.Category) -> N.Category:
  Arithmetic.add(PrefixCode.verbatim(body, width), Factorization.work(body))

law Laws.literal:
  for body: N.Category
  for width: N.Category
  for rest: N.Category
  {Arithmetic.add(literal(body, width), rest) ==
   Arithmetic.add(PrefixCode.verbatim(body, width), Arithmetic.add(Factorization.work(body), rest)) : N.Category}

def Laws.literal(body, width, rest):
  +row = body
  Arithmetic.Laws.add(PrefixCode.verbatim(row, width), Factorization.work(row), rest)

def structural(factored: N.Category, +width: N.Category) -> N.Category:
  match factored:
    case N.Parallel{+body, +columns}:
      +work = Factorization.work(body)
      description = Arithmetic.add(PrefixCode.length(body, width), PrefixCode.arguments(columns, width))
      execution = Arithmetic.add(work, work)
      Arithmetic.add(description, execution)
    case _: N.Refute{}

law Laws.structural:
  for width: N.Category
  {structural(N.Parallel{N.Construct{}, N.Construct{}}, width) == Arithmetic.add(cost(N.Construct{}, width), cost(N.Construct{}, width)) : N.Category}

def Laws.structural(width):
  {==}

def joint(+factored: N.Category, width: N.Category) -> N.Category:
  match factored:
    case N.Parallel{body, columns}:
      Arithmetic.add(Factorization.copies(body, columns), structural(factored, width))
    case _: N.Refute{}

law Laws.joint:
  for columns: N.Category
  for width: N.Category
  {joint(N.Parallel{N.Construct{}, columns}, width) == structural(N.Parallel{N.Construct{}, columns}, width) : N.Category}

def Laws.joint(columns, width):
  {==}

def accept(+proposal: N.Category, +left: N.Category, +right: N.Category, +width: N.Category) -> N.Category:
  Selection.improves(AntiUnification.preserves(proposal, left, right), Arithmetic.add(cost(left, width), cost(right, width)), structural(proposal, width))

law Laws.accept:
  for +width: N.Category
  for left: N.Category
  for right: N.Category
  {accept(N.Refute{}, left, right, width) == N.Refute{} : N.Category}

def Laws.accept(width, left, right):
  Boolean.Laws.both(Order.less_than(N.Refute{}, Arithmetic.add(cost(left, width), cost(right, width))), N.Refute{})

def compress(+left: N.Category, +right: N.Category, +width: N.Category) -> N.Category:
  +proposal = AntiUnification.factor(left, right)
  Boolean.choose(accept(proposal, left, right, width), proposal, N.Refute{})

law Laws.compress:
  for width: N.Category
  {compress(N.Construct{}, N.Construct{}, width) == N.Refute{} : N.Category}

def Laws.compress(width):
  {==}

def fold(sources: N.Category, root: N.Category, arguments: N.Category, +width: N.Category) -> N.Category:
  match sources root:
    case _ N.Refute{}: N.Refute{}
    case N.Construct{} _: N.Parallel{root, arguments}
    case N.Sequence{source, rest} _:
      +shared = compress(root, source, width)
      fold(rest, Pair.first(shared), N.Sequence{Pair.second(shared), arguments}, width)
    case _ _: N.Refute{}

law Laws.fold:
  for width: N.Category
  for source: N.Category
  for arguments: N.Category
  {fold(N.Sequence{source, N.Construct{}}, N.Refute{}, arguments, width) == N.Refute{} : N.Category}

def Laws.fold(width, source, arguments):
  {==}

def recursive(sources: N.Category, width: N.Category) -> N.Category:
  match sources:
    case N.Sequence{+source, +rest}:
      Factorization.verify(fold(rest, source, N.Construct{}, width), N.Sequence{source, rest})
    case _: N.Refute{}

law Laws.recursive:
  for width: N.Category
  for x: N.Category
  for xs: N.Category
  {recursive(N.Sequence{N.Sequence{x, xs}, N.Construct{}}, width) ==
   N.Parallel{N.Sequence{x, xs}, N.Construct{}} : N.Category}

def Laws.recursive(width, x, xs):
  Factorization.Laws.verify(N.Sequence{x, xs}, N.Construct{})

def extend(proposal: N.Category, previous: N.Category, rest: N.Category, fallback: N.Category) -> N.Category:
  match proposal:
    case N.Parallel{root, columns}: N.Sequence{N.Parallel{root, N.Sequence{columns, previous}}, rest}
    case _: fallback

law Laws.extend:
  for previous: N.Category
  for rest: N.Category
  for fallback: N.Category
  {extend(N.Refute{}, previous, rest, fallback) == fallback : N.Category}

def Laws.extend(previous, rest, fallback):
  {==}

def insert(+source: N.Category, +forest: N.Category, +width: N.Category) -> N.Category:
  match forest:
    case N.Construct{}: N.Sequence{N.Parallel{source, N.Construct{}}, N.Construct{}}
    case N.Sequence{N.Parallel{root, arguments}, rest}:
      +raw: N.Category = N.Sequence{N.Parallel{source, N.Construct{}}, forest}
      +next = extend(compress(root, source, width), arguments, rest, raw)
      Boolean.choose(Equality.equal(Factorization.expand(next), N.Sequence{source, Factorization.expand(forest)}),
                     next, raw)
    case _: N.Refute{}

law Laws.insert:
  for source: N.Category
  for width: N.Category
  {Factorization.expand(insert(source, N.Construct{}, width)) == N.Sequence{source, N.Construct{}} : N.Category}

def Laws.insert(source, width):
  {==}

def prefer(+candidate: N.Category, +incumbent: N.Category, +width: N.Category) -> N.Category:
  match candidate incumbent:
    case N.Parallel{_, _} N.Refute{}: candidate
    case N.Parallel{_, _} N.Parallel{_, _}:
      Boolean.choose(Order.less_than(joint(candidate, width), joint(incumbent, width)), candidate, incumbent)
    case _ _: incumbent

law Laws.prefer:
  for incumbent: N.Category
  for width: N.Category
  {prefer(N.Refute{}, incumbent, width) == incumbent : N.Category}

def Laws.prefer(incumbent, width):
  {==}

def segmented(separators: N.Category, +left: N.Category, +right: N.Category, +width: N.Category, incumbent: N.Category) -> N.Category:
  match separators:
    case N.Sequence{separator, rest}:
      +proposal = Segmentation.factor(left, right, separator)
      better = Order.less_than(joint(proposal, width), Arithmetic.add(literal(left, width), literal(right, width)))
      candidate = Boolean.choose(better, proposal, N.Refute{})
      segmented(rest, left, right, width, prefer(candidate, incumbent, width))
    case _: incumbent

law Laws.segmented:
  for separator: N.Category
  for width: N.Category
  for incumbent: N.Category
  {segmented(N.Sequence{separator, N.Construct{}}, N.Construct{}, N.Construct{}, width, incumbent) ==
   incumbent : N.Category}

def Laws.segmented(separator, width, incumbent):
  {==}

def induce(+previous: N.Category, +observed: N.Category, time: N.Category, +width: N.Category) -> N.Category:
  match previous observed time:
    case N.Sequence{_, _} N.Sequence{_, _} N.Tick{remaining}:
      direct = compress(previous, observed, width)
      candidates = Items.take(Segmentation.separators(previous, observed, N.Construct{}), remaining)
      +proposal = segmented(candidates, previous, observed, width, direct)
      baseline = Arithmetic.add(literal(previous, width), literal(observed, width))
      Boolean.choose(Order.less_than(joint(proposal, width), baseline), proposal, N.Refute{})
    case _ _ _: N.Refute{}

law Laws.induce:
  for observed: N.Category
  for time: N.Category
  for width: N.Category
  {induce(N.Refute{}, observed, time, width) == N.Refute{} : N.Category}

def Laws.induce(observed, time, width):
  {==}

def demand(+source: N.Category, width: N.Category) -> N.Category:
  +work = Factorization.work(source)
  N.Parallel{Arithmetic.add(work, work), PrefixCode.length(source, width)}

law Laws.demand:
  for +source: N.Category
  for width: N.Category
  {Arithmetic.add(cost(source, width), Factorization.work(source)) ==
   Arithmetic.add(Pair.second(demand(source, width)), Pair.first(demand(source, width))) : N.Category}

def Laws.demand(source, width):
  Arithmetic.Laws.add(PrefixCode.length(source, width), Factorization.work(source), Factorization.work(source))

def admit(available: N.Category, proposal: N.Category, +forest: N.Category, +width: N.Category) -> N.Category:
  match available proposal:
    case N.Parallel{N.Tick{_}, N.Tick{_}} N.Parallel{+source, _}:
      +next = insert(source, forest, width)
      required: N.Category = N.Parallel{Factorization.work(source), Factorization.size(next, width)}
      seen = Items.index(Factorization.expand(forest), source, N.Construct{})
      fresh = N.polarity(Option.present(seen))
      Boolean.choose(Boolean.both(fresh, Resources.fits(required, available)),
                     N.Parallel{next, N.Pile{demand(source, width)}}, N.Parallel{forest, N.Refute{}})
    case _ _: N.Parallel{forest, N.Refute{}}

law Laws.admit:
  for proposal: N.Category
  for forest: N.Category
  for space: N.Category
  for width: N.Category
  {admit(N.Parallel{N.Construct{}, space}, proposal, forest, width) ==
   N.Parallel{forest, N.Refute{}} : N.Category}

def Laws.admit(proposal, forest, space, width):
  {==}

def compare(+proposal: N.Category, +previous: N.Category, incumbent: N.Category, +width: N.Category) -> N.Category:
  match proposal:
    case N.Parallel{_, _}:
      offer = Auction.bid(joint(proposal, width), literal(previous, width), N.Parallel{proposal, previous})
      Auction.best(offer, incumbent)
    case _: incumbent

law Laws.compare:
  for previous: N.Category
  for incumbent: N.Category
  for width: N.Category
  {compare(N.Refute{}, previous, incumbent, width) == incumbent : N.Category}

def Laws.compare(previous, incumbent, width):
  {==}

def commitment(winner: N.Category) -> N.Category:
  match winner:
    case N.Parallel{N.Parallel{source, _}, _}: Factorization.work(source)
    case _: N.Construct{}

law Laws.commitment:
  for source: N.Category
  for columns: N.Category
  for sample: N.Category
  {N.Parallel{commitment(N.Refute{}), commitment(N.Parallel{N.Parallel{source, columns}, sample})} ==
   N.Parallel{N.Construct{}, Factorization.work(source)} : N.Category}

def Laws.commitment(source, columns, sample):
  {==}

def search(samples: N.Category, +observed: N.Category, +available: N.Category,
           +incumbent: N.Category, +width: N.Category) -> N.Category:
  match samples available:
    case N.Sequence{+previous, rest} N.Parallel{N.Tick{_}, N.Tick{_}}:
      work = Arithmetic.add(Items.length(previous), Items.length(observed))
      +remaining = Resources.spend(N.Parallel{work, N.Construct{}}, available)
      proposal = induce(previous, observed, Pair.first(remaining), width)
      +offer = compare(proposal, previous, incumbent, width)
      funded = Resources.fits(N.Parallel{commitment(Pair.second(offer)), N.Construct{}}, remaining)
      best = Boolean.choose(funded, offer, incumbent)
      proceed = Resources.fits(N.Parallel{commitment(Pair.second(incumbent)), N.Construct{}}, remaining)
      Boolean.choose(proceed, search(rest, observed, remaining, best, width),
                     N.Parallel{Pair.second(incumbent), available})
    case _ _: N.Parallel{Pair.second(incumbent), available}

law Laws.search:
  for samples: N.Category
  for observed: N.Category
  for space: N.Category
  for incumbent: N.Category
  for width: N.Category
  {search(samples, observed, N.Parallel{N.Construct{}, space}, incumbent, width) ==
   N.Parallel{Pair.second(incumbent), N.Parallel{N.Construct{}, space}} : N.Category}

def Laws.search(samples, observed, space, incumbent, width):
  match samples:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}
