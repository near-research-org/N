import ../N.bend as N
import ../collections/Option.bend as Option
import ../computation/Resources.bend as Resources
import ../economics/Auction.bend as Auction
import ../information/Segmentation.bend as Segmentation
import ../logic/Equality.bend as Equality
import ../collections/List.bend as Items
import ../collections/Pair.bend as Pair
import ../algebra/Monoid.bend as Monoid
import ../algebra/Arithmetic.bend as Arithmetic
import ../numbers/Order.bend as Order
import ../logic/AntiUnification.bend as AntiUnification
import ../logic/Boolean.bend as Boolean
import ./Selection.bend as Selection
import ./Memory.bend as Memory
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
    case N.Construct{} N.Refute{}: N.Refute{}
    case N.Sequence{_, _} N.Refute{}: N.Refute{}
    case N.Construct{} _: N.Parallel{root, arguments}
    case N.Sequence{source, rest} _:
      +shared = compress(root, source, width)
      fold(rest, Pair.first(shared), N.Sequence{Pair.second(shared), arguments}, width)
    case _ _: N.Refute{}

law Laws.fold:
  for sources: N.Category
  for arguments: N.Category
  for width: N.Category
  {fold(sources, N.Refute{}, arguments, width) == N.Refute{} : N.Category}

def Laws.fold(sources, arguments, width):
  match sources:
    case N.Construct{}: {==}
    case N.Sequence{_, _}: {==}
    case N.Parallel{_, _}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}

def recursive(sources: N.Category, width: N.Category) -> N.Category:
  match sources:
    case N.Sequence{source, rest}: fold(rest, source, N.Construct{}, width)
    case _: N.Refute{}

law Laws.recursive:
  for width: N.Category
  for x: N.Category
  for xs: N.Category
  {recursive(N.Sequence{N.Sequence{x, xs}, N.Construct{}}, width) ==
   N.Parallel{N.Sequence{x, xs}, N.Construct{}} : N.Category}

def Laws.recursive(width, x, xs):
  {==}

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
    case N.Parallel{N.Tick{_}, N.Tick{_}} N.Parallel{+source, columns}:
      +next = insert(source, forest, width)
      required: N.Category = N.Parallel{Factorization.work(source), Factorization.size(next, width)}
      seen = Items.index(Factorization.expand(forest), source, N.Construct{})
      fresh = N.polarity(Option.present(seen))
      Boolean.choose(Boolean.both(fresh, Memory.holds(columns, required, available)),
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

def contend(+proposal: N.Category, previous: N.Category, +incumbent: N.Category,
            remaining: N.Category, forest: N.Category, +width: N.Category) -> N.Category:
  decision = Pair.second(admit(remaining, proposal, forest, width))
  Boolean.choose(Option.present(decision), compare(proposal, previous, incumbent, width), incumbent)

law Laws.contend:
  for proposal: N.Category
  for previous: N.Category
  for incumbent: N.Category
  for remaining: N.Category
  for forest: N.Category
  for width: N.Category
  for declined: {Pair.second(admit(remaining, proposal, forest, width)) == N.Refute{} : N.Category}
  {contend(proposal, previous, incumbent, remaining, forest, width) == incumbent : N.Category}

def Laws.contend(proposal, previous, incumbent, remaining, forest, width, declined):
  %declined :
    {contend(proposal, previous, incumbent, remaining, forest, width) ==
     Boolean.choose(Option.present(_), compare(proposal, previous, incumbent, width), incumbent) : N.Category}
  {==}

law Laws.duplicate:
  for +source: N.Category
  for columns: N.Category
  for previous: N.Category
  for incumbent: N.Category
  for time: N.Category
  for space: N.Category
  for +forest: N.Category
  for +width: N.Category
  for index: N.Category
  for seen: {Items.index(Factorization.expand(forest), source, N.Construct{}) == N.Pile{index} : N.Category}
  {contend(N.Parallel{source, columns}, previous, incumbent, N.Parallel{N.Tick{time}, N.Tick{space}}, forest, width) ==
   incumbent : N.Category}

def Laws.duplicate(source, columns, previous, incumbent, time, space, forest, width, index, seen):
  +available: N.Category = N.Parallel{N.Tick{time}, N.Tick{space}}
  +next = insert(source, forest, width)
  required: N.Category = N.Parallel{Factorization.work(source), Factorization.size(next, width)}
  Laws.contend(N.Parallel{source, columns}, previous, incumbent, available, forest, width,
    %seen : {Pair.second(admit(available, N.Parallel{source, columns}, forest, width)) ==
      Pair.second(Boolean.choose(Boolean.both(N.polarity(Option.present(_)), Memory.holds(columns, required, available)),
        N.Parallel{next, N.Pile{demand(source, width)}}, N.Parallel{forest, N.Refute{}})) : N.Category}; {==})

def recovers(+proposal: N.Category, +left: N.Category, +right: N.Category) -> N.Category:
  match proposal:
    case N.Refute{}: N.Construct{}
    case N.Parallel{+body, +columns}:
      Boolean.choose(AntiUnification.preserves(proposal, left, right), N.Construct{},
                     Boolean.both(Equality.equal(Segmentation.expand(body, columns, N.Construct{}), left),
                                  Equality.equal(Segmentation.expand(body, columns, N.Refute{}), right)))
    case _: N.Refute{}

law Laws.direct:
  for +proposal: N.Category
  for +left: N.Category
  for +right: N.Category
  for valid: {AntiUnification.preserves(proposal, left, right) == N.Construct{} : N.Category}
  {recovers(proposal, left, right) == N.Construct{} : N.Category}

def Laws.direct(proposal, left, right, valid):
  match proposal:
    case N.Parallel{body, columns}:
      %valid : {recovers(proposal, left, right) ==
        Boolean.choose(_, N.Construct{}, Boolean.both(Equality.equal(Segmentation.expand(body, columns, N.Construct{}), left),
                                      Equality.equal(Segmentation.expand(body, columns, N.Refute{}), right))) : N.Category}
      {==}
    case N.Refute{}: {==}
    case N.Construct{}: valid
    case N.Pile{_}: valid
    case N.Tick{_}: valid
    case N.Sequence{_, _}: valid

law Laws.recovery:
  for +left: N.Category
  for +right: N.Category
  for +width: N.Category
  {recovers(compress(left, right, width), left, right) == N.Construct{} : N.Category}

def Laws.recovery(left, right, width):
  +proposal = AntiUnification.factor(left, right)
  Boolean.Laws.choice(x => recovers(x, left, right), accept(proposal, left, right, width), proposal, N.Refute{},
    ok => Laws.direct(proposal, left, right,
      Boolean.Laws.right(Order.less_than(structural(proposal, width), Arithmetic.add(cost(left, width), cost(right, width))),
                           AntiUnification.preserves(proposal, left, right), ok)), {==})

law Laws.fragment_recovery:
  for +body: N.Category
  for +columns: N.Category
  for +left: N.Category
  for +right: N.Category
  for valid: {Boolean.both(Equality.equal(Segmentation.expand(body, columns, N.Construct{}), left), Equality.equal(Segmentation.expand(body, columns, N.Refute{}), right)) == N.Construct{} : N.Category}
  {recovers(N.Parallel{body, columns}, left, right) == N.Construct{} : N.Category}

def Laws.fragment_recovery(body, columns, left, right, valid):
  %Equality.Laws.symmetry(Boolean.both(Equality.equal(Segmentation.expand(body, columns, N.Construct{}), left),
                                       Equality.equal(Segmentation.expand(body, columns, N.Refute{}), right)), N.Construct{}, valid) :
    {Boolean.choose(AntiUnification.preserves(N.Parallel{body, columns}, left, right), N.Construct{}, _) == N.Construct{} : N.Category}
  Boolean.Laws.idempotent(AntiUnification.preserves(N.Parallel{body, columns}, left, right), N.Construct{})

law Laws.verified:
  for +proposal: N.Category
  for +separator: N.Category
  for +left: N.Category
  for +right: N.Category
  {recovers(Segmentation.verify(proposal, separator, left, right), left, right) == N.Construct{} : N.Category}

def Laws.verified(proposal, separator, left, right):
  match proposal:
    case N.Parallel{parts, +columns}:
      +body = Items.join(Segmentation.fragments(parts), separator)
      valid = Boolean.both(Equality.equal(Segmentation.expand(body, columns, N.Construct{}), left),
                           Equality.equal(Segmentation.expand(body, columns, N.Refute{}), right))
      Boolean.Laws.choice(x => recovers(x, left, right), valid, N.Parallel{body, columns}, N.Refute{},
        ok => Laws.fragment_recovery(body, columns, left, right, ok), {==})
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Sequence{_, _}: {==}

law Laws.preference:
  for +candidate: N.Category
  for +incumbent: N.Category
  for +width: N.Category
  for +left: N.Category
  for +right: N.Category
  for first: {recovers(candidate, left, right) == N.Construct{} : N.Category}
  for second: {recovers(incumbent, left, right) == N.Construct{} : N.Category}
  {recovers(prefer(candidate, incumbent, width), left, right) == N.Construct{} : N.Category}

def Laws.preference(candidate, incumbent, width, left, right, first, second):
  match candidate incumbent:
    case N.Parallel{_, _} N.Parallel{_, _}:
      Boolean.Laws.choice(x => recovers(x, left, right), Order.less_than(joint(candidate, width), joint(incumbent, width)),
                            candidate, incumbent, ok => first, second)
    case N.Parallel{_, _} N.Refute{}: first
    case N.Parallel{_, _} N.Construct{}: second
    case N.Parallel{_, _} N.Pile{_}: second
    case N.Parallel{_, _} N.Tick{_}: second
    case N.Parallel{_, _} N.Sequence{_, _}: second
    case N.Construct{} _: second
    case N.Refute{} _: second
    case N.Pile{_} _: second
    case N.Tick{_} _: second
    case N.Sequence{_, _} _: second

law Laws.segmentation:
  for +separators: N.Category
  for +left: N.Category
  for +right: N.Category
  for +width: N.Category
  for +incumbent: N.Category
  for valid: {recovers(incumbent, left, right) == N.Construct{} : N.Category}
  {recovers(segmented(separators, left, right, width, incumbent), left, right) == N.Construct{} : N.Category}

def Laws.segmentation(separators, left, right, width, incumbent, valid):
  match separators:
    case N.Sequence{+separator, +rest}:
      +proposal = Segmentation.factor(left, right, separator)
      +better = Order.less_than(joint(proposal, width), Arithmetic.add(literal(left, width), literal(right, width)))
      +candidate = Boolean.choose(better, proposal, N.Refute{})
      parts = AntiUnification.factor(Items.split(left, separator), Items.split(right, separator))
      recovered = Boolean.Laws.choice(x => recovers(x, left, right), better, proposal, N.Refute{},
                                        ok => Laws.verified(parts, separator, left, right), {==})
      Laws.segmentation(rest, left, right, width, prefer(candidate, incumbent, width),
                        Laws.preference(candidate, incumbent, width, left, right, recovered, valid))
    case N.Construct{}: valid
    case N.Refute{}: valid
    case N.Pile{_}: valid
    case N.Tick{_}: valid
    case N.Parallel{_, _}: valid

def cheaper(+proposal: N.Category, +left: N.Category, +right: N.Category, +width: N.Category) -> N.Category:
  match proposal:
    case N.Refute{}: N.Construct{}
    case _: Order.less_than(joint(proposal, width), Arithmetic.add(literal(left, width), literal(right, width)))

def sound(+proposal: N.Category, +left: N.Category, +right: N.Category, +width: N.Category) -> N.Category:
  Boolean.choose(recovers(proposal, left, right), cheaper(proposal, left, right, width), N.Refute{})

law Laws.cheaper:
  for +proposal: N.Category
  for +left: N.Category
  for +right: N.Category
  for +width: N.Category
  for valid: {recovers(proposal, left, right) == N.Construct{} : N.Category}
  {sound(proposal, left, right, width) == cheaper(proposal, left, right, width) : N.Category}

def Laws.cheaper(proposal, left, right, width, valid):
  %valid : {sound(proposal, left, right, width) == Boolean.choose(_, cheaper(proposal, left, right, width), N.Refute{}) : N.Category}
  {==}

def fragments(separators: N.Category, +left: N.Category, +right: N.Category) -> N.Category:
  match separators:
    case N.Sequence{separator, rest}:
      N.Sequence{Segmentation.factor(left, right, separator), fragments(rest, left, right)}
    case _: N.Construct{}

def splits(+previous: N.Category, +observed: N.Category, +time: N.Category) -> N.Category:
  match time:
    case N.Tick{_}:
      separators = Items.take(Segmentation.separators(previous, observed, N.Construct{}), time)
      N.Sequence{Segmentation.edges(previous, observed), fragments(separators, previous, observed)}
    case _: N.Construct{}

def alternatives(+previous: N.Category, +observed: N.Category, time: N.Category, width: N.Category) -> N.Category:
  match previous observed time:
    case N.Sequence{_, _} N.Sequence{_, _} N.Tick{remaining}:
      N.Sequence{compress(previous, observed, width), splits(previous, observed, remaining)}
    case _ _ _: N.Construct{}

def rank(~eligible: @+p: N.Category -> @+l: N.Category -> @+r: N.Category -> @+w: N.Category -> N.Category,
         proposals: N.Category, +previous: N.Category, +observed: N.Category, +incumbent: N.Category,
         +remaining: N.Category, +forest: N.Category, +width: N.Category) -> N.Category:
  match proposals:
    case N.Sequence{+proposal, rest}:
      next = Boolean.choose(eligible(proposal, previous, observed, width),
                            contend(proposal, previous, incumbent, remaining, forest, width), incumbent)
      rank(~eligible, rest, previous, observed, next, remaining, forest, width)
    case _: incumbent

def bids(proposals: N.Category, previous: N.Category, observed: N.Category, incumbent: N.Category,
         remaining: N.Category, forest: N.Category, width: N.Category) -> N.Category:
  rank(~sound, proposals, previous, observed, incumbent, remaining, forest, width)

def round(+previous: N.Category, +observed: N.Category, incumbent: N.Category,
          +remaining: N.Category, forest: N.Category, +width: N.Category) -> N.Category:
  rank(~cheaper, alternatives(previous, observed, Pair.first(remaining), width), previous, observed,
       incumbent, remaining, forest, width)

law Laws.rank_fragments:
  for +separators: N.Category
  for +left: N.Category
  for +right: N.Category
  for +incumbent: N.Category
  for +remaining: N.Category
  for +forest: N.Category
  for +width: N.Category
  {rank(~cheaper, fragments(separators, left, right), left, right, incumbent, remaining, forest, width) ==
   bids(fragments(separators, left, right), left, right, incumbent, remaining, forest, width) : N.Category}

def Laws.rank_fragments(separators, left, right, incumbent, remaining, forest, width):
  match separators:
    case N.Sequence{+separator, +rest}:
      parts = AntiUnification.factor(Items.split(left, separator), Items.split(right, separator))
      +proposal = Segmentation.factor(left, right, separator)
      +offer = contend(proposal, left, incumbent, remaining, forest, width)
      +next = Boolean.choose(sound(proposal, left, right, width), offer, incumbent)
      +tail = fragments(rest, left, right)
      %Laws.cheaper(proposal, left, right, width, Laws.verified(parts, separator, left, right)) :
        {rank(~cheaper, tail, left, right, Boolean.choose(_, offer, incumbent), remaining, forest, width) ==
         bids(tail, left, right, next, remaining, forest, width) : N.Category}
      Laws.rank_fragments(rest, left, right, next, remaining, forest, width)
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.rank_splits:
  for +left: N.Category
  for +right: N.Category
  for +time: N.Category
  for +incumbent: N.Category
  for +remaining: N.Category
  for +forest: N.Category
  for +width: N.Category
  {rank(~cheaper, splits(left, right, time), left, right, incumbent, remaining, forest, width) ==
   bids(splits(left, right, time), left, right, incumbent, remaining, forest, width) : N.Category}

def Laws.rank_splits(left, right, time, incumbent, remaining, forest, width):
  match time:
    case N.Tick{_}:
      parts = Segmentation.boundaries(Segmentation.strip(left, right, N.Construct{}))
      +proposal = Segmentation.edges(left, right)
      +offer = contend(proposal, left, incumbent, remaining, forest, width)
      +next = Boolean.choose(sound(proposal, left, right, width), offer, incumbent)
      +separators = Items.take(Segmentation.separators(left, right, N.Construct{}), time)
      +tail = fragments(separators, left, right)
      %Laws.cheaper(proposal, left, right, width, Laws.verified(parts, N.Construct{}, left, right)) :
        {rank(~cheaper, tail, left, right, Boolean.choose(_, offer, incumbent), remaining, forest, width) ==
         bids(tail, left, right, next, remaining, forest, width) : N.Category}
      Laws.rank_fragments(separators, left, right, next, remaining, forest, width)
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Sequence{_, _}: {==}
    case N.Parallel{_, _}: {==}

law Laws.rank:
  for +left: N.Category
  for +right: N.Category
  for +time: N.Category
  for +incumbent: N.Category
  for +remaining: N.Category
  for +forest: N.Category
  for +width: N.Category
  {rank(~cheaper, alternatives(left, right, time, width), left, right, incumbent, remaining, forest, width) ==
   bids(alternatives(left, right, time, width), left, right, incumbent, remaining, forest, width) : N.Category}

def Laws.rank(left, right, time, incumbent, remaining, forest, width):
  match left right time:
    case N.Sequence{_, _} N.Sequence{_, _} N.Tick{+rest}:
      +proposal = compress(left, right, width)
      +offer = contend(proposal, left, incumbent, remaining, forest, width)
      +next = Boolean.choose(sound(proposal, left, right, width), offer, incumbent)
      +tail = splits(left, right, rest)
      %Laws.cheaper(proposal, left, right, width, Laws.recovery(left, right, width)) :
        {rank(~cheaper, tail, left, right, Boolean.choose(_, offer, incumbent), remaining, forest, width) ==
         bids(tail, left, right, next, remaining, forest, width) : N.Category}
      Laws.rank_splits(left, right, rest, next, remaining, forest, width)
    case N.Construct{} _ _: {==}
    case N.Refute{} _ _: {==}
    case N.Pile{_} _ _: {==}
    case N.Tick{_} _ _: {==}
    case N.Parallel{_, _} _ _: {==}
    case N.Sequence{_, _} N.Construct{} _: {==}
    case N.Sequence{_, _} N.Refute{} _: {==}
    case N.Sequence{_, _} N.Pile{_} _: {==}
    case N.Sequence{_, _} N.Tick{_} _: {==}
    case N.Sequence{_, _} N.Parallel{_, _} _: {==}
    case N.Sequence{_, _} N.Sequence{_, _} N.Construct{}: {==}
    case N.Sequence{_, _} N.Sequence{_, _} N.Refute{}: {==}
    case N.Sequence{_, _} N.Sequence{_, _} N.Pile{_}: {==}
    case N.Sequence{_, _} N.Sequence{_, _} N.Parallel{_, _}: {==}
    case N.Sequence{_, _} N.Sequence{_, _} N.Sequence{_, _}: {==}

def search(samples: N.Category, +observed: N.Category, +available: N.Category,
           +incumbent: N.Category, +forest: N.Category, +width: N.Category) -> N.Category:
  match samples available:
    case N.Sequence{+previous, rest} N.Parallel{N.Tick{_}, N.Tick{_}}:
      work = Arithmetic.add(Items.length(previous), Items.length(observed))
      +remaining = Resources.spend(N.Parallel{work, N.Construct{}}, available)
      +offer = round(previous, observed, incumbent, remaining, forest, width)
      funded = Resources.fits(N.Parallel{commitment(Pair.second(offer)), N.Construct{}}, remaining)
      +best = Boolean.choose(funded, offer, incumbent)
      proceed = Resources.fits(N.Parallel{commitment(Pair.second(best)), N.Construct{}}, remaining)
      Boolean.choose(proceed, search(rest, observed, remaining, best, forest, width),
                     N.Parallel{Pair.second(incumbent), available})
    case _ _: N.Parallel{Pair.second(incumbent), available}

law Laws.search:
  for samples: N.Category
  for observed: N.Category
  for space: N.Category
  for incumbent: N.Category
  for forest: N.Category
  for width: N.Category
  {search(samples, observed, N.Parallel{N.Construct{}, space}, incumbent, forest, width) ==
   N.Parallel{Pair.second(incumbent), N.Parallel{N.Construct{}, space}} : N.Category}

def Laws.search(samples, observed, space, incumbent, forest, width):
  match samples:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.sound:
  for +proposal: N.Category
  for +left: N.Category
  for +right: N.Category
  for +width: N.Category
  for valid: {recovers(proposal, left, right) == N.Construct{} : N.Category}
  for strict: {Order.less_than(joint(proposal, width), Arithmetic.add(literal(left, width), literal(right, width))) == N.Construct{} : N.Category}
  {sound(proposal, left, right, width) == N.Construct{} : N.Category}

def Laws.sound(proposal, left, right, width, valid, strict):
  match proposal:
    case N.Refute{}: {==}
    case N.Parallel{_, _}:
      %strict : {sound(proposal, left, right, width) == _ : N.Category}
      Laws.cheaper(proposal, left, right, width, valid)
    case N.Construct{}: valid
    case N.Pile{_}: valid
    case N.Tick{_}: valid
    case N.Sequence{_, _}: valid

law Laws.induction:
  for +previous: N.Category
  for +observed: N.Category
  for +time: N.Category
  for +width: N.Category
  {sound(induce(previous, observed, time, width), previous, observed, width) == N.Construct{} : N.Category}

def Laws.induction(previous, observed, time, width):
  match previous observed time:
    case N.Sequence{_, _} N.Sequence{_, _} N.Tick{remaining}:
      +direct = compress(previous, observed, width)
      +candidates = Items.take(Segmentation.separators(previous, observed, N.Construct{}), remaining)
      +proposal = segmented(candidates, previous, observed, width, direct)
      valid = Laws.segmentation(candidates, previous, observed, width, direct, Laws.recovery(previous, observed, width))
      Boolean.Laws.choice(x => sound(x, previous, observed, width),
        Order.less_than(joint(proposal, width), Arithmetic.add(literal(previous, width), literal(observed, width))),
        proposal, N.Refute{}, strict => Laws.sound(proposal, previous, observed, width, valid, strict), {==})
    case N.Construct{} _ _: {==}
    case N.Refute{} _ _: {==}
    case N.Pile{_} _ _: {==}
    case N.Tick{_} _ _: {==}
    case N.Parallel{_, _} _ _: {==}
    case N.Sequence{_, _} N.Construct{} _: {==}
    case N.Sequence{_, _} N.Refute{} _: {==}
    case N.Sequence{_, _} N.Pile{_} _: {==}
    case N.Sequence{_, _} N.Tick{_} _: {==}
    case N.Sequence{_, _} N.Parallel{_, _} _: {==}
    case N.Sequence{_, _} N.Sequence{_, _} N.Construct{}: {==}
    case N.Sequence{_, _} N.Sequence{_, _} N.Refute{}: {==}
    case N.Sequence{_, _} N.Sequence{_, _} N.Pile{_}: {==}
    case N.Sequence{_, _} N.Sequence{_, _} N.Parallel{_, _}: {==}
    case N.Sequence{_, _} N.Sequence{_, _} N.Sequence{_, _}: {==}

def stored(next: N.Category, source: N.Category, forest: N.Category) -> N.Category:
  Equality.equal(Factorization.expand(next), N.Sequence{source, Factorization.expand(forest)})

law Laws.stored:
  for +source: N.Category
  for +forest: N.Category
  for +width: N.Category
  for +space: N.Category
  for fit: {Order.less_or_equal(Factorization.size(insert(source, forest, width), width), N.Tick{space}) == N.Construct{} : N.Category}
  {stored(insert(source, forest, width), source, forest) == N.Construct{} : N.Category}

def Laws.stored(source, forest, width, space, fit):
  match forest:
    case N.Construct{}: Equality.Laws.equal(N.Sequence{source, N.Construct{}})
    case N.Sequence{N.Parallel{root, arguments}, rest}:
      +raw: N.Category = N.Sequence{N.Parallel{source, N.Construct{}}, forest}
      +next = extend(compress(root, source, width), arguments, rest, raw)
      Boolean.Laws.choice(x => stored(x, source, forest), stored(next, source, forest), next, raw,
                            ok => ok, Equality.Laws.equal(N.Sequence{source, Factorization.expand(forest)}))
    case N.Refute{}: fit
    case N.Pile{_}: fit
    case N.Tick{_}: fit
    case N.Parallel{_, _}: fit
    case N.Sequence{N.Construct{}, _}: fit
    case N.Sequence{N.Refute{}, _}: fit
    case N.Sequence{N.Pile{_}, _}: fit
    case N.Sequence{N.Tick{_}, _}: fit
    case N.Sequence{N.Sequence{_, _}, _}: fit

def authorized(result: N.Category, +available: N.Category, +proposal: N.Category, +forest: N.Category, +width: N.Category) -> N.Category:
  match result:
    case N.Parallel{next, N.Refute{}}: Equality.equal(next, forest)
    case N.Parallel{+next, N.Pile{receipt}}:
      +source = Pair.first(proposal)
      columns = Pair.second(proposal)
      required: N.Category = N.Parallel{Factorization.work(source), Factorization.size(next, width)}
      fresh = N.polarity(Option.present(Items.index(Factorization.expand(forest), source, N.Construct{})))
      Boolean.both(Boolean.both(fresh, Memory.holds(columns, required, available)),
                   Boolean.both(stored(next, source, forest), Equality.equal(receipt, demand(source, width))))
    case _: N.Refute{}

law Laws.authorization:
  for +source: N.Category
  for +columns: N.Category
  for +forest: N.Category
  for +width: N.Category
  for +time: N.Category
  for +space: N.Category
  for +ok: {Boolean.both(N.polarity(Option.present(Items.index(Factorization.expand(forest), source, N.Construct{}))), Memory.holds(columns, N.Parallel{Factorization.work(source), Factorization.size(insert(source, forest, width), width)}, N.Parallel{N.Tick{time}, N.Tick{space}})) == N.Construct{} : N.Category}
  {authorized(N.Parallel{insert(source, forest, width), N.Pile{demand(source, width)}},
              N.Parallel{N.Tick{time}, N.Tick{space}}, N.Parallel{source, columns}, forest, width) == N.Construct{} : N.Category}

def Laws.authorization(source, columns, forest, width, time, space, ok):
  +next = insert(source, forest, width)
  +fresh = N.polarity(Option.present(Items.index(Factorization.expand(forest), source, N.Construct{})))
  +within = Order.less_or_equal(Factorization.size(next, width), N.Tick{space})
  +work = Order.less_or_equal(Factorization.work(source), N.Tick{time})
  +required: N.Category = N.Parallel{Factorization.work(source), Factorization.size(next, width)}
  +available: N.Category = N.Parallel{N.Tick{time}, N.Tick{space}}
  +holds = Memory.holds(columns, required, available)
  +accepted = Boolean.both(fresh, holds)
  fit = Boolean.Laws.right(work, within, Memory.Laws.holds(columns, required, available, Boolean.Laws.right(fresh, holds, ok)))
  +audit = authorized(N.Parallel{next, N.Pile{demand(source, width)}}, N.Parallel{N.Tick{time}, N.Tick{space}},
                      N.Parallel{source, columns}, forest, width)
  %ok : {audit == Boolean.both(_, Boolean.both(N.Construct{}, N.Construct{})) : N.Category}
  %Laws.stored(source, forest, width, space, fit) :
    {audit == Boolean.both(accepted, Boolean.both(_, N.Construct{})) : N.Category}
  %Equality.Laws.equal(demand(source, width)) :
    {audit == Boolean.both(accepted, Boolean.both(stored(next, source, forest), _)) : N.Category}
  {==}

law Laws.admission:
  for +available: N.Category
  for +proposal: N.Category
  for +forest: N.Category
  for +width: N.Category
  {authorized(admit(available, proposal, forest, width), available, proposal, forest, width) == N.Construct{} : N.Category}

def Laws.admission(available, proposal, forest, width):
  match available proposal:
    case N.Parallel{N.Tick{time}, N.Tick{space}} N.Parallel{source, columns}:
      +next = insert(source, forest, width)
      fresh = N.polarity(Option.present(Items.index(Factorization.expand(forest), source, N.Construct{})))
      required: N.Category = N.Parallel{Factorization.work(source), Factorization.size(next, width)}
      Boolean.Laws.choice(x => authorized(x, available, proposal, forest, width),
        Boolean.both(fresh, Memory.holds(columns, required, available)), N.Parallel{next, N.Pile{demand(source, width)}},
        N.Parallel{forest, N.Refute{}}, ok => Laws.authorization(source, columns, forest, width, time, space, ok),
        Equality.Laws.equal(forest))
    case N.Construct{} _: Equality.Laws.equal(forest)
    case N.Refute{} _: Equality.Laws.equal(forest)
    case N.Pile{_} _: Equality.Laws.equal(forest)
    case N.Tick{_} _: Equality.Laws.equal(forest)
    case N.Sequence{_, _} _: Equality.Laws.equal(forest)
    case N.Parallel{N.Construct{}, _} _: Equality.Laws.equal(forest)
    case N.Parallel{N.Refute{}, _} _: Equality.Laws.equal(forest)
    case N.Parallel{N.Pile{_}, _} _: Equality.Laws.equal(forest)
    case N.Parallel{N.Parallel{_, _}, _} _: Equality.Laws.equal(forest)
    case N.Parallel{N.Sequence{_, _}, _} _: Equality.Laws.equal(forest)
    case N.Parallel{N.Tick{_}, N.Construct{}} _: Equality.Laws.equal(forest)
    case N.Parallel{N.Tick{_}, N.Refute{}} _: Equality.Laws.equal(forest)
    case N.Parallel{N.Tick{_}, N.Pile{_}} _: Equality.Laws.equal(forest)
    case N.Parallel{N.Tick{_}, N.Parallel{_, _}} _: Equality.Laws.equal(forest)
    case N.Parallel{N.Tick{_}, N.Sequence{_, _}} _: Equality.Laws.equal(forest)
    case N.Parallel{N.Tick{_}, N.Tick{_}} N.Construct{}: Equality.Laws.equal(forest)
    case N.Parallel{N.Tick{_}, N.Tick{_}} N.Refute{}: Equality.Laws.equal(forest)
    case N.Parallel{N.Tick{_}, N.Tick{_}} N.Pile{_}: Equality.Laws.equal(forest)
    case N.Parallel{N.Tick{_}, N.Tick{_}} N.Tick{_}: Equality.Laws.equal(forest)
    case N.Parallel{N.Tick{_}, N.Tick{_}} N.Sequence{_, _}: Equality.Laws.equal(forest)

def funded(winner: N.Category, available: N.Category) -> N.Category:
  match winner:
    case N.Refute{}: N.Construct{}
    case _: Resources.fits(N.Parallel{commitment(winner), N.Construct{}}, available)

def balance(samples: N.Category, +observed: N.Category, +available: N.Category, +remaining: N.Category) -> N.Category:
  match samples:
    case N.Sequence{previous, rest}:
      +charge: N.Category = N.Parallel{Arithmetic.add(Items.length(previous), Items.length(observed)), N.Construct{}}
      Boolean.choose(Equality.equal(remaining, available), N.Construct{},
                     Boolean.both(Resources.fits(charge, available),
                                  balance(rest, observed, Resources.spend(charge, available), remaining)))
    case _: Equality.equal(remaining, available)

def audit(+result: N.Category, samples: N.Category, observed: N.Category, available: N.Category) -> N.Category:
  Boolean.both(funded(Pair.first(result), Pair.second(result)),
               balance(samples, observed, available, Pair.second(result)))

law Laws.funded:
  for +winner: N.Category
  for +available: N.Category
  for fit: {Resources.fits(N.Parallel{commitment(winner), N.Construct{}}, available) == N.Construct{} : N.Category}
  {funded(winner, available) == N.Construct{} : N.Category}

def Laws.funded(winner, available, fit):
  match winner:
    case N.Refute{}: {==}
    case N.Construct{}: fit
    case N.Pile{_}: fit
    case N.Tick{_}: fit
    case N.Parallel{_, _}: fit
    case N.Sequence{_, _}: fit

law Laws.balance:
  for +samples: N.Category
  for +observed: N.Category
  for +available: N.Category
  {balance(samples, observed, available, available) == N.Construct{} : N.Category}

def Laws.balance(samples, observed, available):
  match samples:
    case N.Sequence{previous, rest}:
      +charge: N.Category = N.Parallel{Arithmetic.add(Items.length(previous), Items.length(observed)), N.Construct{}}
      %Equality.Laws.equal(available) :
        {balance(samples, observed, available, available) ==
         Boolean.choose(_, N.Construct{}, Boolean.both(Resources.fits(charge, available),
          balance(rest, observed, Resources.spend(charge, available), available))) : N.Category}
      {==}
    case N.Construct{}: Equality.Laws.equal(available)
    case N.Refute{}: Equality.Laws.equal(available)
    case N.Pile{_}: Equality.Laws.equal(available)
    case N.Tick{_}: Equality.Laws.equal(available)
    case N.Parallel{_, _}: Equality.Laws.equal(available)

law Laws.stop:
  for +samples: N.Category
  for +observed: N.Category
  for +available: N.Category
  for +incumbent: N.Category
  for valid: {funded(Pair.second(incumbent), available) == N.Construct{} : N.Category}
  {audit(N.Parallel{Pair.second(incumbent), available}, samples, observed, available) == N.Construct{} : N.Category}

def Laws.stop(samples, observed, available, incumbent, valid):
  %valid : {audit(N.Parallel{Pair.second(incumbent), available}, samples, observed, available) ==
            Boolean.both(_, N.Construct{}) : N.Category}
  %Laws.balance(samples, observed, available) :
    {audit(N.Parallel{Pair.second(incumbent), available}, samples, observed, available) ==
     Boolean.both(funded(Pair.second(incumbent), available), _) : N.Category}
  {==}

law Laws.paid:
  for +flag: N.Category
  for +next: N.Category
  for +winner: N.Category
  for proceed: {Resources.fits(N.Parallel{commitment(winner), N.Construct{}}, Boolean.choose(flag, next, N.Refute{})) == N.Construct{} : N.Category}
  {flag == N.Construct{} : N.Category}

def Laws.paid(flag, next, winner, proceed):
  match flag:
    case N.Construct{}: {==}
    case N.Refute{}: Equality.Laws.contradiction(flag, N.Construct{}, proceed)
    case N.Pile{_}: Equality.Laws.contradiction(flag, N.Construct{}, proceed)
    case N.Tick{_}: Equality.Laws.contradiction(flag, N.Construct{}, proceed)
    case N.Parallel{_, _}: Equality.Laws.contradiction(flag, N.Construct{}, proceed)
    case N.Sequence{_, _}: Equality.Laws.contradiction(flag, N.Construct{}, proceed)

law Laws.advance:
  for +previous: N.Category
  for +rest: N.Category
  for +observed: N.Category
  for +time: N.Category
  for +space: N.Category
  for +winner: N.Category
  for +result: N.Category
  for proceed: {Resources.fits(N.Parallel{commitment(winner), N.Construct{}}, Resources.spend(N.Parallel{Arithmetic.add(Items.length(previous), Items.length(observed)), N.Construct{}}, N.Parallel{N.Tick{time}, N.Tick{space}})) == N.Construct{} : N.Category}
  for +valid: {audit(result, rest, observed, Resources.spend(N.Parallel{Arithmetic.add(Items.length(previous), Items.length(observed)), N.Construct{}}, N.Parallel{N.Tick{time}, N.Tick{space}})) == N.Construct{} : N.Category}
  {audit(result, N.Sequence{previous, rest}, observed, N.Parallel{N.Tick{time}, N.Tick{space}}) == N.Construct{} : N.Category}

def Laws.advance(previous, rest, observed, time, space, winner, result, proceed, valid):
  +available: N.Category = N.Parallel{N.Tick{time}, N.Tick{space}}
  +work = Arithmetic.add(Items.length(previous), Items.length(observed))
  +charge: N.Category = N.Parallel{work, N.Construct{}}
  +left = Resources.spend(charge, available)
  +covered = funded(Pair.first(result), Pair.second(result))
  +tail = balance(rest, observed, left, Pair.second(result))
  +test = Equality.equal(Pair.second(result), available)
  +check = audit(result, N.Sequence{previous, rest}, observed, available)
  paid = Laws.paid(Resources.fits(charge, available), N.Parallel{Arithmetic.subtract(N.Tick{time}, work), N.Tick{space}},
                   winner, proceed)
  %Boolean.Laws.left(covered, tail, valid) : {check == Boolean.both(_, N.Construct{}) : N.Category}
  %Boolean.Laws.idempotent(test, N.Construct{}) : {check == Boolean.both(covered, _) : N.Category}
  %paid : {check == Boolean.both(covered, Boolean.choose(test, N.Construct{}, Boolean.both(_, N.Construct{}))) : N.Category}
  %Boolean.Laws.right(covered, tail, valid) :
    {check == Boolean.both(covered, Boolean.choose(test, N.Construct{}, Boolean.both(Resources.fits(charge, available), _))) : N.Category}
  {==}

law Laws.search_audit:
  for +samples: N.Category
  for +observed: N.Category
  for +available: N.Category
  for +incumbent: N.Category
  for +forest: N.Category
  for +width: N.Category
  for valid: {funded(Pair.second(incumbent), available) == N.Construct{} : N.Category}
  {audit(search(samples, observed, available, incumbent, forest, width), samples, observed, available) == N.Construct{} : N.Category}

def Laws.search_audit(samples, observed, available, incumbent, forest, width, valid):
  match samples available:
    case N.Sequence{+previous, +rest} N.Parallel{N.Tick{+time}, N.Tick{+space}}:
      work = Arithmetic.add(Items.length(previous), Items.length(observed))
      +remaining = Resources.spend(N.Parallel{work, N.Construct{}}, available)
      +offer = round(previous, observed, incumbent, remaining, forest, width)
      +covered = Resources.fits(N.Parallel{commitment(Pair.second(offer)), N.Construct{}}, remaining)
      +best = Boolean.choose(covered, offer, incumbent)
      proceed = Resources.fits(N.Parallel{commitment(Pair.second(best)), N.Construct{}}, remaining)
      +result = search(rest, observed, remaining, best, forest, width)
      Boolean.Laws.choice(x => audit(x, samples, observed, available), proceed, result,
        N.Parallel{Pair.second(incumbent), available},
        +ok => Laws.advance(previous, rest, observed, time, space, Pair.second(best), result, ok,
          Laws.search_audit(rest, observed, remaining, best, forest, width,
            Laws.funded(Pair.second(best), remaining, ok))),
        Laws.stop(samples, observed, available, incumbent, valid))
    case N.Construct{} _: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Refute{} _: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Pile{_} _: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Tick{_} _: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Parallel{_, _} _: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Construct{}: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Refute{}: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Pile{_}: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Tick{_}: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Sequence{_, _}: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Parallel{N.Construct{}, _}: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Parallel{N.Refute{}, _}: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Parallel{N.Pile{_}, _}: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Parallel{N.Parallel{_, _}, _}: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Parallel{N.Sequence{_, _}, _}: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Construct{}}: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Refute{}}: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Pile{_}}: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Parallel{_, _}}: Laws.stop(samples, observed, available, incumbent, valid)
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Sequence{_, _}}: Laws.stop(samples, observed, available, incumbent, valid)

law Laws.budget:
  for +samples: N.Category
  for +observed: N.Category
  for +available: N.Category
  for +forest: N.Category
  for +width: N.Category
  {audit(search(samples, observed, available, N.Refute{}, forest, width), samples, observed, available) == N.Construct{} : N.Category}

def Laws.budget(samples, observed, available, forest, width):
  Laws.search_audit(samples, observed, available, N.Refute{}, forest, width, {==})

def justified(+winner: N.Category, observed: N.Category, width: N.Category) -> N.Category:
  sound(Pair.first(winner), Pair.second(winner), observed, width)

law Laws.comparison:
  for +proposal: N.Category
  for +previous: N.Category
  for +incumbent: N.Category
  for +observed: N.Category
  for +width: N.Category
  for new: {sound(proposal, previous, observed, width) == N.Construct{} : N.Category}
  for old: {justified(Pair.second(incumbent), observed, width) == N.Construct{} : N.Category}
  {justified(Pair.second(compare(proposal, previous, incumbent, width)), observed, width) == N.Construct{} : N.Category}

def Laws.comparison(proposal, previous, incumbent, observed, width, new, old):
  match proposal incumbent:
    case N.Parallel{_, _} N.Parallel{price, _}:
      +costs: N.Category = N.Parallel{joint(proposal, width), literal(previous, width)}
      Boolean.Laws.choice(x => justified(Pair.second(x), observed, width),
                            Order.integer_less_than(costs, price), N.Parallel{costs, N.Parallel{proposal, previous}},
                            incumbent, ok => new, old)
    case N.Parallel{_, _} N.Refute{}: new
    case N.Parallel{_, _} N.Construct{}: old
    case N.Parallel{_, _} N.Pile{_}: old
    case N.Parallel{_, _} N.Tick{_}: old
    case N.Parallel{_, _} N.Sequence{_, _}: old
    case N.Construct{} _: old
    case N.Refute{} _: old
    case N.Pile{_} _: old
    case N.Tick{_} _: old
    case N.Sequence{_, _} _: old

law Laws.bids:
  for +proposals: N.Category
  for +previous: N.Category
  for +observed: N.Category
  for +incumbent: N.Category
  for +remaining: N.Category
  for +forest: N.Category
  for +width: N.Category
  for +valid: {justified(Pair.second(incumbent), observed, width) == N.Construct{} : N.Category}
  {justified(Pair.second(bids(proposals, previous, observed, incumbent, remaining, forest, width)), observed, width) ==
   N.Construct{} : N.Category}

def Laws.bids(proposals, previous, observed, incumbent, remaining, forest, width, valid):
  match proposals:
    case N.Sequence{+proposal, +rest}:
      +decision = Option.present(Pair.second(admit(remaining, proposal, forest, width)))
      +offer = contend(proposal, previous, incumbent, remaining, forest, width)
      +strict = sound(proposal, previous, observed, width)
      next = Boolean.choose(strict, offer, incumbent)
      held = Boolean.Laws.choice(x => justified(Pair.second(x), observed, width), strict, offer, incumbent,
        ok => Boolean.Laws.choice(x => justified(Pair.second(x), observed, width), decision,
          compare(proposal, previous, incumbent, width), incumbent,
          approved => Laws.comparison(proposal, previous, incumbent, observed, width, ok, valid), valid), valid)
      Laws.bids(rest, previous, observed, next, remaining, forest, width, held)
    case N.Construct{}: valid
    case N.Refute{}: valid
    case N.Pile{_}: valid
    case N.Tick{_}: valid
    case N.Parallel{_, _}: valid

law Laws.selection:
  for +samples: N.Category
  for +observed: N.Category
  for +available: N.Category
  for +incumbent: N.Category
  for +forest: N.Category
  for +width: N.Category
  for +valid: {justified(Pair.second(incumbent), observed, width) == N.Construct{} : N.Category}
  {justified(Pair.first(search(samples, observed, available, incumbent, forest, width)), observed, width) == N.Construct{} : N.Category}

def Laws.selection(samples, observed, available, incumbent, forest, width, valid):
  match samples available:
    case N.Sequence{+previous, +rest} N.Parallel{N.Tick{_}, N.Tick{_}}:
      work = Arithmetic.add(Items.length(previous), Items.length(observed))
      +remaining = Resources.spend(N.Parallel{work, N.Construct{}}, available)
      +offer = round(previous, observed, incumbent, remaining, forest, width)
      +covered = Resources.fits(N.Parallel{commitment(Pair.second(offer)), N.Construct{}}, remaining)
      +best = Boolean.choose(covered, offer, incumbent)
      proceed = Resources.fits(N.Parallel{commitment(Pair.second(best)), N.Construct{}}, remaining)
      +proposals = alternatives(previous, observed, Pair.first(remaining), width)
      better = Equality.Laws.transitive(justified(Pair.second(offer), observed, width),
        justified(Pair.second(bids(proposals, previous, observed, incumbent, remaining, forest, width)), observed, width),
        N.Construct{},
        %Laws.rank(previous, observed, Pair.first(remaining), incumbent, remaining, forest, width) :
          {justified(Pair.second(offer), observed, width) == justified(Pair.second(_), observed, width) : N.Category}; {==},
        Laws.bids(proposals, previous, observed, incumbent, remaining, forest, width, valid))
      held = Boolean.Laws.choice(x => justified(Pair.second(x), observed, width), covered, offer, incumbent,
                                   ok => better, valid)
      Boolean.Laws.choice(x => justified(Pair.first(x), observed, width), proceed,
                            search(rest, observed, remaining, best, forest, width), N.Parallel{Pair.second(incumbent), available},
                            ok => Laws.selection(rest, observed, remaining, best, forest, width, held), valid)
    case N.Construct{} _: valid
    case N.Refute{} _: valid
    case N.Pile{_} _: valid
    case N.Tick{_} _: valid
    case N.Parallel{_, _} _: valid
    case N.Sequence{_, _} N.Construct{}: valid
    case N.Sequence{_, _} N.Refute{}: valid
    case N.Sequence{_, _} N.Pile{_}: valid
    case N.Sequence{_, _} N.Tick{_}: valid
    case N.Sequence{_, _} N.Sequence{_, _}: valid
    case N.Sequence{_, _} N.Parallel{N.Construct{}, _}: valid
    case N.Sequence{_, _} N.Parallel{N.Refute{}, _}: valid
    case N.Sequence{_, _} N.Parallel{N.Pile{_}, _}: valid
    case N.Sequence{_, _} N.Parallel{N.Parallel{_, _}, _}: valid
    case N.Sequence{_, _} N.Parallel{N.Sequence{_, _}, _}: valid
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Construct{}}: valid
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Refute{}}: valid
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Pile{_}}: valid
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Parallel{_, _}}: valid
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Sequence{_, _}}: valid

law Laws.commit:
  for +winner: N.Category
  for +decision: N.Category
  for +observed: N.Category
  for +width: N.Category
  for valid: {justified(winner, observed, width) == N.Construct{} : N.Category}
  {justified(Selection.commit(winner, decision), observed, width) == N.Construct{} : N.Category}

def Laws.commit(winner, decision, observed, width, valid):
  match winner decision:
    case _ N.Pile{_}: valid
    case _ N.Construct{}: {==}
    case _ N.Refute{}: {==}
    case _ N.Tick{_}: {==}
    case _ N.Parallel{_, _}: {==}
    case _ N.Sequence{_, _}: {==}

law Laws.accepted:
  for +samples: N.Category
  for +observed: N.Category
  for +available: N.Category
  for +forest: N.Category
  for +width: N.Category
  {justified(Selection.commit(Pair.first(search(samples, observed, available, N.Refute{}, forest, width)),
      Pair.second(admit(Pair.second(search(samples, observed, available, N.Refute{}, forest, width)),
                        Pair.first(Pair.first(search(samples, observed, available, N.Refute{}, forest, width))), forest, width))),
    observed, width) == N.Construct{} : N.Category}

def Laws.accepted(samples, observed, available, forest, width):
  +result = search(samples, observed, available, N.Refute{}, forest, width)
  +winner = Pair.first(result)
  admission = admit(Pair.second(result), Pair.first(winner), forest, width)
  Laws.commit(winner, Pair.second(admission), observed, width,
              Laws.selection(samples, observed, available, N.Refute{}, forest, width, {==}))

law Laws.accounting:
  for +body: N.Category
  for +columns: N.Category
  for +width: N.Category
  {joint(N.Parallel{body, columns}, width) ==
   Arithmetic.add(Factorization.copies(body, columns),
     Arithmetic.add(PrefixCode.length(body, width),
       Arithmetic.add(PrefixCode.arguments(columns, width),
         Arithmetic.add(Factorization.work(body), Factorization.work(body))))) : N.Category}

def Laws.accounting(body, columns, width):
  +work = Factorization.work(body)
  %Arithmetic.Laws.add(PrefixCode.length(body, width), PrefixCode.arguments(columns, width), Arithmetic.add(work, work)) :
    {joint(N.Parallel{body, columns}, width) == Arithmetic.add(Factorization.copies(body, columns), _) : N.Category}
  {==}

law Laws.profitable:
  for +left: N.Category
  for +right: N.Category
  for +width: N.Category
  for valid: {AntiUnification.preserves(AntiUnification.factor(left, right), left, right) == N.Construct{} : N.Category}
  for cheaper: {Order.less_than(structural(AntiUnification.factor(left, right), width),
                                Arithmetic.add(cost(left, width), cost(right, width))) == N.Construct{} : N.Category}
  {compress(left, right, width) == AntiUnification.factor(left, right) : N.Category}

def Laws.profitable(left, right, width, valid, cheaper):
  +proposal = AntiUnification.factor(left, right)
  %cheaper : {compress(left, right, width) ==
    Boolean.choose(Boolean.both(_, N.Construct{}), proposal, N.Refute{}) : N.Category}
  %valid : {compress(left, right, width) ==
    Boolean.choose(Boolean.both(Order.less_than(structural(proposal, width),
      Arithmetic.add(cost(left, width), cost(right, width))), _), proposal, N.Refute{}) : N.Category}
  {==}

law Laws.accumulate:
  for +head: N.Category
  for +tail: N.Category
  for +source: N.Category
  for +rest: N.Category
  for +arguments: N.Category
  for +width: N.Category
  for +root: N.Category
  for +columns: N.Category
  for +shared: {compress(N.Sequence{head, tail}, source, width) == N.Parallel{root, columns} : N.Category}
  {fold(N.Sequence{source, rest}, N.Sequence{head, tail}, arguments, width) ==
   fold(rest, root, N.Sequence{columns, arguments}, width) : N.Category}

def Laws.accumulate(head, tail, source, rest, arguments, width, root, columns, shared):
  %shared : {fold(N.Sequence{source, rest}, N.Sequence{head, tail}, arguments, width) ==
    fold(rest, Pair.first(_), N.Sequence{columns, arguments}, width) : N.Category}
  %shared : {fold(N.Sequence{source, rest}, N.Sequence{head, tail}, arguments, width) ==
    fold(rest, Pair.first(compress(N.Sequence{head, tail}, source, width)), N.Sequence{Pair.second(_), arguments}, width) : N.Category}
  {==}

law Laws.failed_branch:
  for +sources: N.Category
  for +arguments: N.Category
  for +width: N.Category
  for +body: N.Category
  for +columns: N.Category
  for graph: {fold(sources, N.Refute{}, arguments, width) == N.Parallel{body, columns} : N.Category}
  {N.Refute{} == N.Construct{} : N.Category}

def Laws.failed_branch(sources, arguments, width, body, columns, graph):
  AntiUnification.Laws.impossible_pair(body, columns,
    %Laws.fold(sources, arguments, width) : {_ == N.Parallel{body, columns} : N.Category}; graph)

law Laws.continues:
  for +sources: N.Category
  for +flag: N.Category
  for +proposal: N.Category
  for +arguments: N.Category
  for +width: N.Category
  for +body: N.Category
  for +columns: N.Category
  for graph: {fold(sources, Pair.first(Boolean.choose(flag, proposal, N.Refute{})), arguments, width) ==
              N.Parallel{body, columns} : N.Category}
  {flag == N.Construct{} : N.Category}

def Laws.continues(sources, flag, proposal, arguments, width, body, columns, graph):
  match flag:
    case N.Construct{}: {==}
    case N.Refute{}: Equality.Laws.contradiction(flag, N.Construct{}, Laws.failed_branch(sources, arguments, width, body, columns, graph))
    case N.Tick{_}: Equality.Laws.contradiction(flag, N.Construct{}, Laws.failed_branch(sources, arguments, width, body, columns, graph))
    case N.Pile{_}: Equality.Laws.contradiction(flag, N.Construct{}, Laws.failed_branch(sources, arguments, width, body, columns, graph))
    case N.Sequence{_, _}: Equality.Laws.contradiction(flag, N.Construct{}, Laws.failed_branch(sources, arguments, width, body, columns, graph))
    case N.Parallel{_, _}: Equality.Laws.contradiction(flag, N.Construct{}, Laws.failed_branch(sources, arguments, width, body, columns, graph))

law Laws.merge_replay:
  for +proposal: N.Category
  for +left: N.Category
  for +right: N.Category
  for +history: N.Category
  for +tail: N.Category
  for valid: {AntiUnification.preserves(proposal, left, right) == N.Construct{} : N.Category}
  {Factorization.replay(N.Sequence{Pair.second(proposal), history}, Pair.first(proposal), tail) ==
   Factorization.replay(history, left, N.Sequence{right, tail}) : N.Category}

def Laws.merge_replay(proposal, left, right, history, tail, valid):
  match proposal:
    case N.Parallel{+body, +columns}:
      +after = Factorization.replay(N.Sequence{columns, history}, body, tail)
      +exact = AntiUnification.Laws.reconstruction(body, columns, left, right, valid)
      %exact : {after == Factorization.replay(history, Pair.first(_), N.Sequence{right, tail}) : N.Category}
      %exact : {after == Factorization.replay(history, AntiUnification.expand(body, columns, N.Construct{}),
                                               N.Sequence{Pair.second(_), tail}) : N.Category}
      {==}
    case N.Refute{}: Equality.Laws.contradiction(Factorization.replay(N.Sequence{N.Refute{}, history}, N.Refute{}, tail),
      Factorization.replay(history, left, N.Sequence{right, tail}), valid)
    case N.Construct{}: Equality.Laws.contradiction(Factorization.replay(N.Sequence{N.Refute{}, history}, N.Refute{}, tail),
      Factorization.replay(history, left, N.Sequence{right, tail}), valid)
    case N.Tick{_}: Equality.Laws.contradiction(Factorization.replay(N.Sequence{N.Refute{}, history}, N.Refute{}, tail),
      Factorization.replay(history, left, N.Sequence{right, tail}), valid)
    case N.Pile{_}: Equality.Laws.contradiction(Factorization.replay(N.Sequence{N.Refute{}, history}, N.Refute{}, tail),
      Factorization.replay(history, left, N.Sequence{right, tail}), valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(Factorization.replay(N.Sequence{N.Refute{}, history}, N.Refute{}, tail),
      Factorization.replay(history, left, N.Sequence{right, tail}), valid)

law Laws.fold_step:
  for +source: N.Category
  for +rest: N.Category
  for +root: N.Category
  for +history: N.Category
  for +width: N.Category
  for +body: N.Category
  for +columns: N.Category
  for graph: {fold(N.Sequence{source, rest}, root, history, width) == N.Parallel{body, columns} : N.Category}
  {fold(rest, Pair.first(compress(root, source, width)),
        N.Sequence{Pair.second(compress(root, source, width)), history}, width) == N.Parallel{body, columns} : N.Category}

def Laws.fold_step(source, rest, root, history, width, body, columns, graph):
  match root:
    case N.Refute{}:
      +shared = compress(root, source, width)
      Equality.Laws.contradiction(fold(rest, Pair.first(shared), N.Sequence{Pair.second(shared), history}, width),
        N.Parallel{body, columns}, AntiUnification.Laws.impossible_pair(body, columns, graph))
    case N.Construct{}: graph
    case N.Tick{_}: graph
    case N.Pile{_}: graph
    case N.Parallel{_, _}: graph
    case N.Sequence{_, _}: graph

law Laws.fold_end:
  for +root: N.Category
  for +history: N.Category
  for width: N.Category
  for +body: N.Category
  for +columns: N.Category
  for graph: {fold(N.Construct{}, root, history, width) == N.Parallel{body, columns} : N.Category}
  {N.Parallel{root, history} == N.Parallel{body, columns} : N.Category}

def Laws.fold_end(root, history, width, body, columns, graph):
  match root:
    case N.Refute{}:
      Equality.Laws.contradiction(N.Parallel{root, history}, N.Parallel{body, columns},
        AntiUnification.Laws.impossible_pair(body, columns, graph))
    case N.Construct{}: graph
    case N.Tick{_}: graph
    case N.Pile{_}: graph
    case N.Parallel{_, _}: graph
    case N.Sequence{_, _}: graph

law Laws.fold_replay:
  for +sources: N.Category
  for +root: N.Category
  for +history: N.Category
  for +width: N.Category
  for +body: N.Category
  for +columns: N.Category
  for graph: {fold(sources, root, history, width) == N.Parallel{body, columns} : N.Category}
  {Factorization.replay(columns, body, N.Construct{}) == Factorization.replay(history, root, sources) : N.Category}

def Laws.fold_replay(sources, root, history, width, body, columns, graph):
  match sources:
    case N.Construct{}:
      +end = Laws.fold_end(root, history, width, body, columns, graph)
      +initial = Factorization.replay(history, root, sources)
      %end : {Factorization.replay(Pair.second(_), body, N.Construct{}) == initial : N.Category}
      %end : {Factorization.replay(history, Pair.first(_), N.Construct{}) == initial : N.Category}
      {==}
    case N.Sequence{+source, +rest}:
      +proposal = AntiUnification.factor(root, source)
      +flag = accept(proposal, root, source, width)
      +shared = compress(root, source, width)
      +next: N.Category = N.Sequence{Pair.second(shared), history}
      +step = Laws.fold_step(source, rest, root, history, width, body, columns, graph)
      +accepted = Laws.continues(rest, flag, proposal, next, width, body, columns, step)
      valid = Boolean.Laws.right(Order.less_than(structural(proposal, width), Arithmetic.add(cost(root, width), cost(source, width))),
                                 AntiUnification.preserves(proposal, root, source), accepted)
      %Laws.merge_replay(shared, root, source, history, rest,
        %Equality.Laws.symmetry(flag, N.Construct{}, accepted) :
          {AntiUnification.preserves(Boolean.choose(_, proposal, N.Refute{}), root, source) == N.Construct{} : N.Category}; valid) :
        {Factorization.replay(columns, body, N.Construct{}) == _ : N.Category}
      Laws.fold_replay(rest, Pair.first(shared), next, width, body, columns, step)
    case N.Refute{}: Equality.Laws.contradiction(Factorization.replay(columns, body, N.Construct{}),
      Factorization.replay(history, root, sources), AntiUnification.Laws.impossible_pair(body, columns, graph))
    case N.Tick{_}: Equality.Laws.contradiction(Factorization.replay(columns, body, N.Construct{}),
      Factorization.replay(history, root, sources), AntiUnification.Laws.impossible_pair(body, columns, graph))
    case N.Pile{_}: Equality.Laws.contradiction(Factorization.replay(columns, body, N.Construct{}),
      Factorization.replay(history, root, sources), AntiUnification.Laws.impossible_pair(body, columns, graph))
    case N.Parallel{_, _}: Equality.Laws.contradiction(Factorization.replay(columns, body, N.Construct{}),
      Factorization.replay(history, root, sources), AntiUnification.Laws.impossible_pair(body, columns, graph))

law Laws.replay:
  for +source: N.Category
  for +rest: N.Category
  for +width: N.Category
  for +root: N.Category
  for +arguments: N.Category
  for +graph: {fold(rest, source, N.Construct{}, width) == N.Parallel{root, arguments} : N.Category}
  {recursive(N.Sequence{source, rest}, width) == N.Parallel{root, arguments} : N.Category}

def Laws.replay(source, rest, width, root, arguments, graph):
  graph

law Laws.reconstruction:
  for +source: N.Category
  for +rest: N.Category
  for +width: N.Category
  for +root: N.Category
  for +arguments: N.Category
  for graph: {recursive(N.Sequence{source, rest}, width) == N.Parallel{root, arguments} : N.Category}
  {Factorization.replay(arguments, root, N.Construct{}) == N.Sequence{source, rest} : N.Category}

def Laws.reconstruction(source, rest, width, root, arguments, graph):
  Laws.fold_replay(rest, source, N.Construct{}, width, root, arguments, graph)

law Laws.merge:
  for +source: N.Category
  for +root: N.Category
  for +arguments: N.Category
  for +rest: N.Category
  for +width: N.Category
  for +body: N.Category
  for +columns: N.Category
  for +shared: {compress(root, source, width) == N.Parallel{body, columns} : N.Category}
  for exact: {stored(N.Sequence{N.Parallel{body, N.Sequence{columns, arguments}}, rest}, source,
                     N.Sequence{N.Parallel{root, arguments}, rest}) == N.Construct{} : N.Category}
  {insert(source, N.Sequence{N.Parallel{root, arguments}, rest}, width) ==
   N.Sequence{N.Parallel{body, N.Sequence{columns, arguments}}, rest} : N.Category}

def Laws.merge(source, root, arguments, rest, width, body, columns, shared, exact):
  +forest: N.Category = N.Sequence{N.Parallel{root, arguments}, rest}
  +raw: N.Category = N.Sequence{N.Parallel{source, N.Construct{}}, forest}
  +merged: N.Category = N.Sequence{N.Parallel{body, N.Sequence{columns, arguments}}, rest}
  %exact : {insert(source, forest, width) == Boolean.choose(_, merged, raw) : N.Category}
  %shared : {insert(source, forest, width) ==
    Boolean.choose(stored(extend(_, arguments, rest, raw), source, forest), merged, raw) : N.Category}
  %shared : {insert(source, forest, width) ==
    Boolean.choose(stored(extend(compress(root, source, width), arguments, rest, raw), source, forest),
      extend(_, arguments, rest, raw), raw) : N.Category}
  {==}

law Laws.fresh:
  for +source: N.Category
  for +columns: N.Category
  for +forest: N.Category
  for +width: N.Category
  for +time: N.Category
  for +space: N.Category
  for unseen: {Items.index(Factorization.expand(forest), source, N.Construct{}) == N.Refute{} : N.Category}
  for fits: {Memory.holds(columns, N.Parallel{Factorization.work(source), Factorization.size(insert(source, forest, width), width)},
                            N.Parallel{N.Tick{time}, N.Tick{space}}) == N.Construct{} : N.Category}
  {admit(N.Parallel{N.Tick{time}, N.Tick{space}}, N.Parallel{source, columns}, forest, width) ==
   N.Parallel{insert(source, forest, width), N.Pile{N.Parallel{
     Arithmetic.add(Factorization.work(source), Factorization.work(source)), PrefixCode.length(source, width)}}} : N.Category}

def Laws.fresh(source, columns, forest, width, time, space, unseen, fits):
  +available: N.Category = N.Parallel{N.Tick{time}, N.Tick{space}}
  +result = admit(available, N.Parallel{source, columns}, forest, width)
  +next = insert(source, forest, width)
  +success: N.Category = N.Parallel{next, N.Pile{demand(source, width)}}
  +failure: N.Category = N.Parallel{forest, N.Refute{}}
  required: N.Category = N.Parallel{Factorization.work(source), Factorization.size(next, width)}
  %fits : {result == Boolean.choose(Boolean.both(N.Construct{}, _), success, failure) : N.Category}
  %unseen : {result == Boolean.choose(Boolean.both(N.polarity(Option.present(_)), Memory.holds(columns, required, available)),
                                     success, failure) : N.Category}
  {==}

law Laws.offer:
  for +body: N.Category
  for +columns: N.Category
  for +previous: N.Category
  for +remaining: N.Category
  for +forest: N.Category
  for +width: N.Category
  for receipt: N.Category
  for approved: {Pair.second(admit(remaining, N.Parallel{body, columns}, forest, width)) == N.Pile{receipt} : N.Category}
  {contend(N.Parallel{body, columns}, previous, N.Refute{}, remaining, forest, width) ==
   N.Parallel{N.Parallel{joint(N.Parallel{body, columns}, width), literal(previous, width)},
              N.Parallel{N.Parallel{body, columns}, previous}} : N.Category}

def Laws.offer(body, columns, previous, remaining, forest, width, receipt, approved):
  +proposal: N.Category = N.Parallel{body, columns}
  %approved : {contend(proposal, previous, N.Refute{}, remaining, forest, width) ==
    Boolean.choose(Option.present(_), compare(proposal, previous, N.Refute{}, width), N.Refute{}) : N.Category}
  {==}

law Laws.progress:
  for +previous: N.Category
  for +observed: N.Category
  for +time: N.Category
  for +space: N.Category
  for +incumbent: N.Category
  for +forest: N.Category
  for +width: N.Category
  for +remaining: N.Category
  for +paid: {Resources.spend(N.Parallel{Arithmetic.add(Items.length(previous), Items.length(observed)), N.Construct{}},
                            N.Parallel{N.Tick{time}, N.Tick{space}}) == remaining : N.Category}
  for proceed: {Resources.fits(N.Parallel{commitment(Pair.second(incumbent)), N.Construct{}}, remaining) == N.Construct{} : N.Category}
  {Pair.second(search(N.Sequence{previous, N.Construct{}}, observed, N.Parallel{N.Tick{time}, N.Tick{space}},
                      incumbent, forest, width)) == remaining : N.Category}

def Laws.progress(previous, observed, time, space, incumbent, forest, width, remaining, paid, proceed):
  +available: N.Category = N.Parallel{N.Tick{time}, N.Tick{space}}
  +charge: N.Category = N.Parallel{Arithmetic.add(Items.length(previous), Items.length(observed)), N.Construct{}}
  +left = Resources.spend(charge, available)
  +offer = round(previous, observed, incumbent, left, forest, width)
  +covered = Resources.fits(N.Parallel{commitment(Pair.second(offer)), N.Construct{}}, left)
  +best = Boolean.choose(covered, offer, incumbent)
  +next = search(N.Construct{}, observed, left, best, forest, width)
  +stop: N.Category = N.Parallel{Pair.second(incumbent), available}
  +result = search(N.Sequence{previous, N.Construct{}}, observed, available, incumbent, forest, width)
  held: {Resources.fits(N.Parallel{commitment(Pair.second(incumbent)), N.Construct{}}, left) == N.Construct{} : N.Category} =
    %Equality.Laws.symmetry(left, remaining, paid) : {Resources.fits(N.Parallel{commitment(Pair.second(incumbent)), N.Construct{}}, _) == N.Construct{} : N.Category}
    proceed
  fit = Boolean.Laws.choice(x => Resources.fits(N.Parallel{commitment(Pair.second(x)), N.Construct{}}, left),
                            covered, offer, incumbent, ok => ok, held)
  %paid : {Pair.second(result) == _ : N.Category}
  %fit : {Pair.second(result) == Pair.second(Boolean.choose(_, next, stop)) : N.Category}
  {==}

law Laws.improvement:
  for +body: N.Category
  for +columns: N.Category
  for +root: N.Category
  for +arguments: N.Category
  for +width: N.Category
  for cheaper: {Order.less_than(joint(N.Parallel{body, columns}, width), joint(N.Parallel{root, arguments}, width)) == N.Construct{} : N.Category}
  {prefer(N.Parallel{body, columns}, N.Parallel{root, arguments}, width) == N.Parallel{body, columns} : N.Category}

def Laws.improvement(body, columns, root, arguments, width, cheaper):
  +candidate: N.Category = N.Parallel{body, columns}
  +incumbent: N.Category = N.Parallel{root, arguments}
  %cheaper : {prefer(candidate, incumbent, width) == Boolean.choose(_, candidate, incumbent) : N.Category}
  {==}

law Laws.segment:
  for +separator: N.Category
  for +rest: N.Category
  for +left: N.Category
  for +right: N.Category
  for +width: N.Category
  for +incumbent: N.Category
  for cheaper: {Order.less_than(joint(Segmentation.factor(left, right, separator), width),
      Arithmetic.add(literal(left, width), literal(right, width))) == N.Construct{} : N.Category}
  {segmented(N.Sequence{separator, rest}, left, right, width, incumbent) ==
   segmented(rest, left, right, width, prefer(Segmentation.factor(left, right, separator), incumbent, width)) : N.Category}

def Laws.segment(separator, rest, left, right, width, incumbent, cheaper):
  +proposal = Segmentation.factor(left, right, separator)
  %cheaper : {segmented(N.Sequence{separator, rest}, left, right, width, incumbent) ==
    segmented(rest, left, right, width, prefer(Boolean.choose(_, proposal, N.Refute{}), incumbent, width)) : N.Category}
  {==}

law Laws.induced:
  for +x: N.Category
  for +xs: N.Category
  for +y: N.Category
  for +ys: N.Category
  for +time: N.Category
  for +width: N.Category
  for +proposal: N.Category
  for +chosen: {segmented(Items.take(Segmentation.separators(N.Sequence{x, xs}, N.Sequence{y, ys}, N.Construct{}), time),
                          N.Sequence{x, xs}, N.Sequence{y, ys}, width, compress(N.Sequence{x, xs}, N.Sequence{y, ys}, width)) ==
               proposal : N.Category}
  for cheaper: {Order.less_than(joint(proposal, width),
      Arithmetic.add(literal(N.Sequence{x, xs}, width), literal(N.Sequence{y, ys}, width))) == N.Construct{} : N.Category}
  {induce(N.Sequence{x, xs}, N.Sequence{y, ys}, N.Tick{time}, width) == proposal : N.Category}

def Laws.induced(x, xs, y, ys, time, width, proposal, chosen, cheaper):
  +left: N.Category = N.Sequence{x, xs}
  +right: N.Category = N.Sequence{y, ys}
  +result = induce(left, right, N.Tick{time}, width)
  +baseline = Arithmetic.add(literal(left, width), literal(right, width))
  +best = segmented(Items.take(Segmentation.separators(left, right, N.Construct{}), time), left, right, width,
                    compress(left, right, width))
  %cheaper : {result == Boolean.choose(_, proposal, N.Refute{}) : N.Category}
  %chosen : {result == Boolean.choose(Order.less_than(joint(_, width), baseline), proposal, N.Refute{}) : N.Category}
  %chosen : {result == Boolean.choose(Order.less_than(joint(best, width), baseline), _, N.Refute{}) : N.Category}
  {==}

law Laws.failed_fold:
  for +source: N.Category
  for +rest: N.Category
  for +width: N.Category
  for failed: {fold(rest, source, N.Construct{}, width) == N.Refute{} : N.Category}
  {recursive(N.Sequence{source, rest}, width) == N.Refute{} : N.Category}

def Laws.failed_fold(source, rest, width, failed):
  failed

law Laws.eligible:
  for +proposal: N.Category
  for +rest: N.Category
  for +previous: N.Category
  for +observed: N.Category
  for +incumbent: N.Category
  for +remaining: N.Category
  for +forest: N.Category
  for +width: N.Category
  for receipt: N.Category
  for valid: {recovers(proposal, previous, observed) == N.Construct{} : N.Category}
  for cheaper: {Order.less_than(joint(proposal, width), Arithmetic.add(literal(previous, width), literal(observed, width))) == N.Construct{} : N.Category}
  for approved: {Pair.second(admit(remaining, proposal, forest, width)) == N.Pile{receipt} : N.Category}
  {bids(N.Sequence{proposal, rest}, previous, observed, incumbent, remaining, forest, width) ==
   bids(rest, previous, observed, compare(proposal, previous, incumbent, width), remaining, forest, width) : N.Category}

def Laws.eligible(proposal, rest, previous, observed, incumbent, remaining, forest, width, receipt, valid, cheaper, approved):
  +result = bids(N.Sequence{proposal, rest}, previous, observed, incumbent, remaining, forest, width)
  +better = compare(proposal, previous, incumbent, width)
  %approved : {result == bids(rest, previous, observed, Boolean.choose(Option.present(_), better, incumbent),
                              remaining, forest, width) : N.Category}
  %Laws.sound(proposal, previous, observed, width, valid, cheaper) :
    {result == bids(rest, previous, observed,
      Boolean.choose(_, contend(proposal, previous, incumbent, remaining, forest, width), incumbent),
      remaining, forest, width) : N.Category}
  {==}

law Laws.declined:
  for +proposal: N.Category
  for +rest: N.Category
  for +previous: N.Category
  for +observed: N.Category
  for +incumbent: N.Category
  for +remaining: N.Category
  for +forest: N.Category
  for +width: N.Category
  for refused: {Pair.second(admit(remaining, proposal, forest, width)) == N.Refute{} : N.Category}
  {bids(N.Sequence{proposal, rest}, previous, observed, incumbent, remaining, forest, width) ==
   bids(rest, previous, observed, incumbent, remaining, forest, width) : N.Category}

def Laws.declined(proposal, rest, previous, observed, incumbent, remaining, forest, width, refused):
  +result = bids(N.Sequence{proposal, rest}, previous, observed, incumbent, remaining, forest, width)
  +strict = sound(proposal, previous, observed, width)
  %Boolean.Laws.idempotent(strict, incumbent) :
    {result == bids(rest, previous, observed, _, remaining, forest, width) : N.Category}
  %Laws.contend(proposal, previous, incumbent, remaining, forest, width, refused) :
    {result == bids(rest, previous, observed, Boolean.choose(strict, _, incumbent), remaining, forest, width) : N.Category}
  {==}

law Laws.competing:
  for +body: N.Category
  for +columns: N.Category
  for +previous: N.Category
  for +price: N.Category
  for +winner: N.Category
  for +width: N.Category
  for lower: {Order.integer_less_than(N.Parallel{joint(N.Parallel{body, columns}, width), literal(previous, width)}, price) == N.Construct{} : N.Category}
  {compare(N.Parallel{body, columns}, previous, N.Parallel{price, winner}, width) ==
   Auction.bid(joint(N.Parallel{body, columns}, width), literal(previous, width), N.Parallel{N.Parallel{body, columns}, previous}) : N.Category}

def Laws.competing(body, columns, previous, price, winner, width, lower):
  +proposal: N.Category = N.Parallel{body, columns}
  +incumbent: N.Category = N.Parallel{price, winner}
  offer = Auction.bid(joint(proposal, width), literal(previous, width), N.Parallel{proposal, previous})
  %lower : {compare(proposal, previous, incumbent, width) == Boolean.choose(_, offer, incumbent) : N.Category}
  {==}

law Laws.funded_step:
  for +previous: N.Category
  for +rest: N.Category
  for +observed: N.Category
  for +time: N.Category
  for +space: N.Category
  for +incumbent: N.Category
  for +forest: N.Category
  for +width: N.Category
  for +remaining: N.Category
  for +offer: N.Category
  for +paid: {Resources.spend(N.Parallel{Arithmetic.add(Items.length(previous), Items.length(observed)), N.Construct{}},
                            N.Parallel{N.Tick{time}, N.Tick{space}}) == remaining : N.Category}
  for +ranked: {round(previous, observed, incumbent, remaining, forest, width) == offer : N.Category}
  for covered: {Resources.fits(N.Parallel{commitment(Pair.second(offer)), N.Construct{}}, remaining) == N.Construct{} : N.Category}
  {search(N.Sequence{previous, rest}, observed, N.Parallel{N.Tick{time}, N.Tick{space}}, incumbent, forest, width) ==
   search(rest, observed, remaining, offer, forest, width) : N.Category}

def Laws.funded_step(previous, rest, observed, time, space, incumbent, forest, width, remaining, offer, paid, ranked, covered):
  +available: N.Category = N.Parallel{N.Tick{time}, N.Tick{space}}
  +charge: N.Category = N.Parallel{Arithmetic.add(Items.length(previous), Items.length(observed)), N.Construct{}}
  +left = Resources.spend(charge, available)
  +result = search(N.Sequence{previous, rest}, observed, available, incumbent, forest, width)
  +stop: N.Category = N.Parallel{Pair.second(incumbent), available}
  +bid = round(previous, observed, incumbent, left, forest, width)
  +fit = Resources.fits(N.Parallel{commitment(Pair.second(bid)), N.Construct{}}, left)
  +best = Boolean.choose(fit, bid, incumbent)
  +next = search(rest, observed, left, best, forest, width)
  +chosen: {bid == offer : N.Category} =
    %Equality.Laws.symmetry(left, remaining, paid) :
      {round(previous, observed, incumbent, _, forest, width) == offer : N.Category}
    ranked
  +affordable: {fit == N.Construct{} : N.Category} =
    %Equality.Laws.symmetry(bid, offer, chosen) :
      {Resources.fits(N.Parallel{commitment(Pair.second(_)), N.Construct{}}, left) == N.Construct{} : N.Category}
    %Equality.Laws.symmetry(left, remaining, paid) :
      {Resources.fits(N.Parallel{commitment(Pair.second(offer)), N.Construct{}}, _) == N.Construct{} : N.Category}
    covered
  %paid : {result == search(rest, observed, _, offer, forest, width) : N.Category}
  %chosen : {result == search(rest, observed, left, _, forest, width) : N.Category}
  %affordable : {result == search(rest, observed, left, Boolean.choose(_, bid, incumbent), forest, width) : N.Category}
  %affordable : {result == Boolean.choose(_, next, stop) : N.Category}
  %affordable : {result == Boolean.choose(Resources.fits(N.Parallel{commitment(Pair.second(Boolean.choose(_, bid, incumbent))), N.Construct{}}, left), next, stop) : N.Category}
  {==}

law Laws.fragments:
  for separator: N.Category
  for rest: N.Category
  for +left: N.Category
  for +right: N.Category
  {fragments(N.Sequence{separator, rest}, left, right) ==
   N.Sequence{Segmentation.factor(left, right, separator), fragments(rest, left, right)} : N.Category}

def Laws.fragments(separator, rest, left, right):
  {==}

law Laws.alternatives:
  for +x: N.Category
  for +xs: N.Category
  for +y: N.Category
  for +ys: N.Category
  for +time: N.Category
  for +width: N.Category
  {alternatives(N.Sequence{x, xs}, N.Sequence{y, ys}, N.Tick{N.Tick{time}}, width) ==
   N.Sequence{compress(N.Sequence{x, xs}, N.Sequence{y, ys}, width),
     N.Sequence{Segmentation.edges(N.Sequence{x, xs}, N.Sequence{y, ys}),
       fragments(Items.take(Segmentation.separators(N.Sequence{x, xs}, N.Sequence{y, ys}, N.Construct{}), N.Tick{time}),
                 N.Sequence{x, xs}, N.Sequence{y, ys})}} : N.Category}

def Laws.alternatives(x, xs, y, ys, time, width):
  {==}

law Laws.round:
  for +previous: N.Category
  for +observed: N.Category
  for +incumbent: N.Category
  for +remaining: N.Category
  for +forest: N.Category
  for +width: N.Category
  for proposals: N.Category
  for generated: {alternatives(previous, observed, Pair.first(remaining), width) == proposals : N.Category}
  {round(previous, observed, incumbent, remaining, forest, width) ==
   bids(proposals, previous, observed, incumbent, remaining, forest, width) : N.Category}

def Laws.round(previous, observed, incumbent, remaining, forest, width, proposals, generated):
  %generated : {round(previous, observed, incumbent, remaining, forest, width) ==
    bids(_, previous, observed, incumbent, remaining, forest, width) : N.Category}
  Laws.rank(previous, observed, Pair.first(remaining), incumbent, remaining, forest, width)

law Laws.close:
  for previous: N.Category
  for observed: N.Category
  for incumbent: N.Category
  for remaining: N.Category
  for forest: N.Category
  for width: N.Category
  {bids(N.Construct{}, previous, observed, incumbent, remaining, forest, width) == incumbent : N.Category}

def Laws.close(previous, observed, incumbent, remaining, forest, width):
  {==}

law Laws.unprofitable:
  for +proposal: N.Category
  for +rest: N.Category
  for +previous: N.Category
  for +observed: N.Category
  for +incumbent: N.Category
  for +remaining: N.Category
  for +forest: N.Category
  for +width: N.Category
  for invalid: {sound(proposal, previous, observed, width) == N.Refute{} : N.Category}
  {bids(N.Sequence{proposal, rest}, previous, observed, incumbent, remaining, forest, width) ==
   bids(rest, previous, observed, incumbent, remaining, forest, width) : N.Category}

def Laws.unprofitable(proposal, rest, previous, observed, incumbent, remaining, forest, width, invalid):
  %invalid : {bids(N.Sequence{proposal, rest}, previous, observed, incumbent, remaining, forest, width) ==
    bids(rest, previous, observed, Boolean.choose(_, contend(proposal, previous, incumbent, remaining, forest, width),
      incumbent), remaining, forest, width) : N.Category}
  {==}

def fit(samples: N.Category, observed: N.Category, available: N.Category,
        +forest: N.Category, +width: N.Category) -> N.Category:
  +result = search(samples, observed, available, N.Refute{}, forest, width)
  +winner = Pair.first(result)
  +remaining = Pair.second(result)
  +admission = admit(remaining, Pair.first(winner), forest, width)
  N.Parallel{admission, N.Parallel{Selection.commit(winner, Pair.second(admission)), remaining}}

law Laws.fit:
  for samples: N.Category
  for observed: N.Category
  for available: N.Category
  for forest: N.Category
  for width: N.Category
  {justified(Pair.first(Pair.second(fit(samples, observed, available, forest, width))), observed, width) ==
   N.Construct{} : N.Category}

def Laws.fit(samples, observed, available, forest, width):
  Laws.accepted(samples, observed, available, forest, width)

law Laws.compare_price:
  for +cost: N.Category
  for +credit: N.Category
  for +proposal: N.Category
  for +previous: N.Category
  for +incumbent: N.Category
  for +width: N.Category
  for lower: {Auction.outbids(N.Parallel{cost, credit}, compare(proposal, previous, incumbent, width)) == N.Construct{} : N.Category}
  {Auction.outbids(N.Parallel{cost, credit}, incumbent) == N.Construct{} : N.Category}

def Laws.compare_price(cost, credit, proposal, previous, incumbent, width, lower):
  match proposal:
    case N.Parallel{_, _}:
      Auction.Laws.outbids(cost, credit, joint(proposal, width), literal(previous, width), N.Parallel{proposal, previous}, incumbent, lower)
    case N.Construct{}: lower
    case N.Refute{}: lower
    case N.Pile{_}: lower
    case N.Tick{_}: lower
    case N.Sequence{_, _}: lower

law Laws.bid_price:
  for +proposals: N.Category
  for +previous: N.Category
  for +observed: N.Category
  for +incumbent: N.Category
  for +remaining: N.Category
  for +forest: N.Category
  for +width: N.Category
  for +cost: N.Category
  for +credit: N.Category
  for lower: {Auction.outbids(N.Parallel{cost, credit},
    bids(proposals, previous, observed, incumbent, remaining, forest, width)) == N.Construct{} : N.Category}
  {Auction.outbids(N.Parallel{cost, credit}, incumbent) == N.Construct{} : N.Category}

def Laws.bid_price(proposals, previous, observed, incumbent, remaining, forest, width, cost, credit, lower):
  match proposals:
    case N.Sequence{+proposal, +rest}:
      +price: N.Category = N.Parallel{cost, credit}
      +offer = contend(proposal, previous, incumbent, remaining, forest, width)
      +eligible = sound(proposal, previous, observed, width)
      next = Boolean.choose(eligible, offer, incumbent)
      held = Laws.bid_price(rest, previous, observed, next, remaining, forest, width, cost, credit, lower)
      Boolean.Laws.eliminate(x => Auction.outbids(price, x), Auction.outbids(price, incumbent),
        eligible, offer, incumbent,
        ok => proof => Boolean.Laws.eliminate(x => Auction.outbids(price, x), Auction.outbids(price, incumbent),
          Option.present(Pair.second(admit(remaining, proposal, forest, width))),
          compare(proposal, previous, incumbent, width), incumbent,
          yes => win => Laws.compare_price(cost, credit, proposal, previous, incumbent, width, win), no => no, proof),
        old => old, held)
    case N.Construct{}: lower
    case N.Refute{}: lower
    case N.Pile{_}: lower
    case N.Tick{_}: lower
    case N.Parallel{_, _}: lower

law Laws.minimum:
  for +before: N.Category
  for +body: N.Category
  for +columns: N.Category
  for +after: N.Category
  for +previous: N.Category
  for +observed: N.Category
  for +incumbent: N.Category
  for +remaining: N.Category
  for +forest: N.Category
  for +width: N.Category
  for +receipt: N.Category
  for list: {Monoid.monoid(before) == N.Construct{} : N.Category}
  for valid: {recovers(N.Parallel{body, columns}, previous, observed) == N.Construct{} : N.Category}
  for strict: {Order.less_than(joint(N.Parallel{body, columns}, width),
    Arithmetic.add(literal(previous, width), literal(observed, width))) == N.Construct{} : N.Category}
  for approved: {Pair.second(admit(remaining, N.Parallel{body, columns}, forest, width)) == N.Pile{receipt} : N.Category}
  for lower: {Auction.outbids(N.Parallel{joint(N.Parallel{body, columns}, width), literal(previous, width)},
    bids(Monoid.combine(before, N.Sequence{N.Parallel{body, columns}, after}),
         previous, observed, incumbent, remaining, forest, width)) == N.Construct{} : N.Category}
  {N.Refute{} == N.Construct{} : N.Category}

def Laws.minimum(before, body, columns, after, previous, observed, incumbent, remaining, forest, width,
                 receipt, list, valid, strict, approved, lower):
  match before:
    case N.Construct{}:
      +proposal: N.Category = N.Parallel{body, columns}
      +cost = joint(proposal, width)
      +credit = literal(previous, width)
      +next = compare(proposal, previous, incumbent, width)
      same = Laws.eligible(proposal, after, previous, observed, incumbent, remaining, forest, width,
                           receipt, valid, strict, approved)
      Auction.Laws.unbeaten(cost, credit, N.Parallel{proposal, previous}, incumbent,
        Laws.bid_price(after, previous, observed, next, remaining, forest, width, cost, credit,
          %same : {Auction.outbids(N.Parallel{cost, credit}, _) == N.Construct{} : N.Category}; lower))
    case N.Sequence{+first, rest}:
      offer = contend(first, previous, incumbent, remaining, forest, width)
      next = Boolean.choose(sound(first, previous, observed, width), offer, incumbent)
      Laws.minimum(rest, body, columns, after, previous, observed, next, remaining, forest, width, receipt,
                   list, valid, strict, approved, lower)
    case N.Refute{}: list
    case N.Pile{_}: list
    case N.Tick{_}: list
    case N.Parallel{_, _}: list

law Laws.optimal:
  for +previous: N.Category
  for +observed: N.Category
  for +incumbent: N.Category
  for +remaining: N.Category
  for +forest: N.Category
  for +width: N.Category
  for +before: N.Category
  for +body: N.Category
  for +columns: N.Category
  for +after: N.Category
  for +receipt: N.Category
  for list: {Monoid.monoid(before) == N.Construct{} : N.Category}
  for generated: {alternatives(previous, observed, Pair.first(remaining), width) ==
    Monoid.combine(before, N.Sequence{N.Parallel{body, columns}, after}) : N.Category}
  for valid: {recovers(N.Parallel{body, columns}, previous, observed) == N.Construct{} : N.Category}
  for strict: {Order.less_than(joint(N.Parallel{body, columns}, width),
    Arithmetic.add(literal(previous, width), literal(observed, width))) == N.Construct{} : N.Category}
  for approved: {Pair.second(admit(remaining, N.Parallel{body, columns}, forest, width)) == N.Pile{receipt} : N.Category}
  {Boolean.choose(Auction.outbids(N.Parallel{joint(N.Parallel{body, columns}, width), literal(previous, width)},
    round(previous, observed, incumbent, remaining, forest, width)), N.Construct{}, N.Refute{}) == N.Refute{} : N.Category}

def Laws.optimal(previous, observed, incumbent, remaining, forest, width, before, body, columns, after,
                 receipt, list, generated, valid, strict, approved):
  +proposal: N.Category = N.Parallel{body, columns}
  +price: N.Category = N.Parallel{joint(proposal, width), literal(previous, width)}
  +proposals = Monoid.combine(before, N.Sequence{proposal, after})
  +winner = bids(proposals, previous, observed, incumbent, remaining, forest, width)
  +ranked = round(previous, observed, incumbent, remaining, forest, width)
  %Equality.Laws.symmetry(ranked, winner, Laws.round(previous, observed, incumbent, remaining, forest, width,
                                                     proposals, generated)) :
    {Boolean.choose(Auction.outbids(price, _), N.Construct{}, N.Refute{}) == N.Refute{} : N.Category}
  Boolean.Laws.rejection(Auction.outbids(price, winner),
    lower => Laws.minimum(before, body, columns, after, previous, observed, incumbent, remaining, forest, width,
                          receipt, list, valid, strict, approved, lower))

def price(winner: N.Category, +width: N.Category) -> N.Category:
  match winner:
    case N.Parallel{+proposal, +previous}:
      Auction.bid(joint(proposal, width), literal(previous, width), N.Parallel{proposal, previous})
    case _: N.Refute{}

law Laws.price:
  for +proposal: N.Category
  for +previous: N.Category
  for +width: N.Category
  {Pair.second(price(N.Parallel{proposal, previous}, width)) == N.Parallel{proposal, previous} : N.Category}

def Laws.price(proposal, previous, width):
  {==}

def priced(+offer: N.Category, width: N.Category) -> N.Category:
  Equality.equal(price(Pair.second(offer), width), offer)

law Laws.priced:
  for +proposal: N.Category
  for +previous: N.Category
  for +incumbent: N.Category
  for +width: N.Category
  for old: {priced(incumbent, width) == N.Construct{} : N.Category}
  {priced(compare(proposal, previous, incumbent, width), width) == N.Construct{} : N.Category}

def Laws.priced(proposal, previous, incumbent, width, old):
  match proposal incumbent:
    case N.Parallel{_, _} N.Parallel{+cost, _}:
      +offer = price(N.Parallel{proposal, previous}, width)
      Boolean.Laws.choice(x => priced(x, width), Order.integer_less_than(Pair.first(offer), cost),
                          offer, incumbent, ok => Equality.Laws.equal(offer), old)
    case N.Parallel{_, _} N.Refute{}: Equality.Laws.equal(price(N.Parallel{proposal, previous}, width))
    case N.Parallel{_, _} N.Construct{}: old
    case N.Parallel{_, _} N.Pile{_}: old
    case N.Parallel{_, _} N.Tick{_}: old
    case N.Parallel{_, _} N.Sequence{_, _}: old
    case N.Construct{} _: old
    case N.Refute{} _: old
    case N.Pile{_} _: old
    case N.Tick{_} _: old
    case N.Sequence{_, _} _: old

law Laws.quoted:
  for +proposals: N.Category
  for +previous: N.Category
  for +observed: N.Category
  for +incumbent: N.Category
  for +remaining: N.Category
  for +forest: N.Category
  for +width: N.Category
  for +old: {priced(incumbent, width) == N.Construct{} : N.Category}
  {priced(bids(proposals, previous, observed, incumbent, remaining, forest, width), width) == N.Construct{} : N.Category}

def Laws.quoted(proposals, previous, observed, incumbent, remaining, forest, width, old):
  match proposals:
    case N.Sequence{+proposal, +rest}:
      +decision = Option.present(Pair.second(admit(remaining, proposal, forest, width)))
      +offer = contend(proposal, previous, incumbent, remaining, forest, width)
      +eligible = sound(proposal, previous, observed, width)
      next = Boolean.choose(eligible, offer, incumbent)
      valid = Boolean.Laws.choice(x => priced(x, width), eligible, offer, incumbent,
        ok => Boolean.Laws.choice(x => priced(x, width), decision, compare(proposal, previous, incumbent, width),
          incumbent, approved => Laws.priced(proposal, previous, incumbent, width, old), old), old)
      Laws.quoted(rest, previous, observed, next, remaining, forest, width, valid)
    case N.Construct{}: old
    case N.Refute{}: old
    case N.Pile{_}: old
    case N.Tick{_}: old
    case N.Parallel{_, _}: old

law Laws.round_price:
  for +previous: N.Category
  for +observed: N.Category
  for +incumbent: N.Category
  for +remaining: N.Category
  for +forest: N.Category
  for +width: N.Category
  for old: {priced(incumbent, width) == N.Construct{} : N.Category}
  {priced(round(previous, observed, incumbent, remaining, forest, width), width) == N.Construct{} : N.Category}

def Laws.round_price(previous, observed, incumbent, remaining, forest, width, old):
  +proposals = alternatives(previous, observed, Pair.first(remaining), width)
  +winner = bids(proposals, previous, observed, incumbent, remaining, forest, width)
  +ranked = round(previous, observed, incumbent, remaining, forest, width)
  %Equality.Laws.symmetry(ranked, winner, Laws.rank(previous, observed, Pair.first(remaining), incumbent, remaining, forest, width)) :
    {priced(_, width) == N.Construct{} : N.Category}
  Laws.quoted(proposals, previous, observed, incumbent, remaining, forest, width, old)

law Laws.original_price:
  for +incumbent: N.Category
  for +width: N.Category
  for +probe: N.Category
  for old: {priced(incumbent, width) == N.Construct{} : N.Category}
  for lower: {Auction.outbids(probe, price(Pair.second(incumbent), width)) == N.Construct{} : N.Category}
  {Auction.outbids(probe, incumbent) == N.Construct{} : N.Category}

def Laws.original_price(incumbent, width, probe, old, lower):
  %Equality.Laws.reflect(price(Pair.second(incumbent), width), incumbent, old) :
    {Auction.outbids(probe, _) == N.Construct{} : N.Category}
  lower

law Laws.search_price:
  for +samples: N.Category
  for +observed: N.Category
  for +available: N.Category
  for +incumbent: N.Category
  for +forest: N.Category
  for +width: N.Category
  for +cost: N.Category
  for +credit: N.Category
  for +old: {priced(incumbent, width) == N.Construct{} : N.Category}
  for lower: {Auction.outbids(N.Parallel{cost, credit},
    price(Pair.first(search(samples, observed, available, incumbent, forest, width)), width)) == N.Construct{} : N.Category}
  {Auction.outbids(N.Parallel{cost, credit}, incumbent) == N.Construct{} : N.Category}

def Laws.search_price(samples, observed, available, incumbent, forest, width, cost, credit, old, lower):
  match samples available:
    case N.Sequence{+previous, +rest} N.Parallel{N.Tick{_}, N.Tick{_}}:
      +probe: N.Category = N.Parallel{cost, credit}
      +original = Auction.outbids(probe, incumbent)
      +work = Arithmetic.add(Items.length(previous), Items.length(observed))
      +remaining = Resources.spend(N.Parallel{work, N.Construct{}}, available)
      +offer = round(previous, observed, incumbent, remaining, forest, width)
      +covered = Resources.fits(N.Parallel{commitment(Pair.second(offer)), N.Construct{}}, remaining)
      +best = Boolean.choose(covered, offer, incumbent)
      +proceed = Resources.fits(N.Parallel{commitment(Pair.second(best)), N.Construct{}}, remaining)
      +proposals = alternatives(previous, observed, Pair.first(remaining), width)
      held = Boolean.Laws.choice(x => priced(x, width), covered, offer, incumbent,
        yes => Laws.round_price(previous, observed, incumbent, remaining, forest, width, old), old)
      Boolean.Laws.eliminate(x => Auction.outbids(probe, price(Pair.first(x), width)), original, proceed,
        search(rest, observed, remaining, best, forest, width), N.Parallel{Pair.second(incumbent), available},
        yes => cheaper => Boolean.Laws.eliminate(x => Auction.outbids(probe, x), original, covered, offer, incumbent,
          won => under => Laws.bid_price(proposals, previous, observed, incumbent, remaining, forest, width, cost, credit,
            %Laws.rank(previous, observed, Pair.first(remaining), incumbent, remaining, forest, width) :
              {Auction.outbids(probe, _) == N.Construct{} : N.Category}; under),
          no => no, Laws.search_price(rest, observed, remaining, best, forest, width, cost, credit, held, cheaper)),
        stopped => Laws.original_price(incumbent, width, probe, old, stopped), lower)
    case N.Construct{} _: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Refute{} _: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Pile{_} _: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Tick{_} _: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Parallel{_, _} _: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Construct{}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Refute{}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Pile{_}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Tick{_}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Sequence{_, _}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Parallel{N.Construct{}, _}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Parallel{N.Refute{}, _}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Parallel{N.Pile{_}, _}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Parallel{N.Parallel{_, _}, _}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Parallel{N.Sequence{_, _}, _}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Construct{}}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Refute{}}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Pile{_}}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Parallel{_, _}}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Sequence{_, _}}: Laws.original_price(incumbent, width, N.Parallel{cost, credit}, old, lower)

law Laws.search_optimal:
  for +previous: N.Category
  for +rest: N.Category
  for +observed: N.Category
  for +time: N.Category
  for +space: N.Category
  for +incumbent: N.Category
  for +forest: N.Category
  for +width: N.Category
  for +remaining: N.Category
  for +before: N.Category
  for +body: N.Category
  for +columns: N.Category
  for +after: N.Category
  for +receipt: N.Category
  for old: {priced(incumbent, width) == N.Construct{} : N.Category}
  for +paid: {Resources.spend(N.Parallel{Arithmetic.add(Items.length(previous), Items.length(observed)), N.Construct{}},
    N.Parallel{N.Tick{time}, N.Tick{space}}) == remaining : N.Category}
  for covered: {Resources.fits(N.Parallel{commitment(Pair.second(round(previous, observed, incumbent, remaining, forest, width))),
    N.Construct{}}, remaining) == N.Construct{} : N.Category}
  for list: {Monoid.monoid(before) == N.Construct{} : N.Category}
  for generated: {alternatives(previous, observed, Pair.first(remaining), width) ==
    Monoid.combine(before, N.Sequence{N.Parallel{body, columns}, after}) : N.Category}
  for valid: {recovers(N.Parallel{body, columns}, previous, observed) == N.Construct{} : N.Category}
  for strict: {Order.less_than(joint(N.Parallel{body, columns}, width),
    Arithmetic.add(literal(previous, width), literal(observed, width))) == N.Construct{} : N.Category}
  for approved: {Pair.second(admit(remaining, N.Parallel{body, columns}, forest, width)) == N.Pile{receipt} : N.Category}
  for lower: {Auction.outbids(N.Parallel{joint(N.Parallel{body, columns}, width), literal(previous, width)},
    price(Pair.first(search(N.Sequence{previous, rest}, observed, N.Parallel{N.Tick{time}, N.Tick{space}},
                            incumbent, forest, width)), width)) == N.Construct{} : N.Category}
  {N.Refute{} == N.Construct{} : N.Category}

def Laws.search_optimal(previous, rest, observed, time, space, incumbent, forest, width, remaining, before,
                        body, columns, after, receipt, old, paid, covered, list, generated, valid, strict, approved, lower):
  +proposal: N.Category = N.Parallel{body, columns}
  +cost = joint(proposal, width)
  +credit = literal(previous, width)
  +probe: N.Category = N.Parallel{cost, credit}
  +offer = round(previous, observed, incumbent, remaining, forest, width)
  step = Laws.funded_step(previous, rest, observed, time, space, incumbent, forest, width, remaining,
                          offer, paid, {==}, covered)
  better = Laws.search_price(rest, observed, remaining, offer, forest, width, cost, credit,
    Laws.round_price(previous, observed, incumbent, remaining, forest, width, old),
    %step : {Auction.outbids(probe, price(Pair.first(_), width)) == N.Construct{} : N.Category}; lower)
  %Laws.optimal(previous, observed, incumbent, remaining, forest, width, before, body, columns, after, receipt,
                list, generated, valid, strict, approved) : {_ == N.Construct{} : N.Category}
  %Equality.Laws.symmetry(Auction.outbids(probe, offer), N.Construct{}, better) :
    {Boolean.choose(_, N.Construct{}, N.Refute{}) == N.Construct{} : N.Category}
  {==}
