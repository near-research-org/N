import ../N.bend as N
import ../algebra/Arithmetic.bend as Arithmetic
import ../numbers/Order.bend as Order
import ../numbers/Natural.bend as Natural
import ../algebra/Monoid.bend as Monoid
import ../collections/List.bend as Items
import ../collections/Option.bend as Option
import ../computation/Resources.bend as Resources
import ../encoding/String.bend as String
import ../information/PrefixCode.bend as PrefixCode
import ../logic/Boolean.bend as Boolean
import ../logic/Equality.bend as Equality

def pack(samples: N.Category, +remaining: N.Category, +matched: N.Category,
         +kept: N.Category, +width: N.Category) -> N.Category:
  match samples remaining:
    case N.Sequence{+x, xs} N.Parallel{_, N.Tick{_}}:
      bytes = PrefixCode.length(x, width)
      +next = Resources.spend(N.Parallel{N.Construct{}, bytes}, remaining)
      keep = N.polarity(Equality.equal(x, matched))
      +fits = Boolean.both(keep, Resources.fits(N.Parallel{N.Construct{}, N.Construct{}}, next))
      pack(xs, Boolean.choose(fits, next, remaining), matched, Boolean.choose(fits, N.Sequence{x, kept}, kept), width)
    case _ _: Items.reverse(kept)

law Laws.pack:
  for samples: N.Category
  for matched: N.Category
  for kept: N.Category
  for width: N.Category
  {pack(samples, N.Refute{}, matched, kept, width) == Items.reverse(kept) : N.Category}

def Laws.pack(samples, matched, kept, width):
  match samples:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Sequence{_, _}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

def novel(+observed: N.Category, samples: N.Category, sources: N.Category) -> N.Category:
  queued = Option.present(Items.index(samples, observed, N.Construct{}))
  learned = Option.present(Items.index(sources, observed, N.Construct{}))
  Boolean.choose(queued, N.Refute{}, Boolean.choose(learned, N.Refute{}, observed))

law Laws.novel:
  for +observed: N.Category
  for items: N.Category
  for other: N.Category
  for index: N.Category
  for present: {N.Pile{index} == Items.index(items, observed, N.Construct{}) : N.Category}
  {N.Parallel{novel(observed, items, other), novel(observed, other, items)} ==
   N.Parallel{N.Refute{}, N.Refute{}} : N.Category}

def Laws.novel(observed, items, other, index, present):
  %present :
    {N.Parallel{Boolean.choose(Option.present(_), N.Refute{}, novel(observed, N.Construct{}, other)),
                Boolean.choose(Option.present(Items.index(other, observed, N.Construct{})), N.Refute{},
                               Boolean.choose(Option.present(_), N.Refute{}, observed))} ==
     N.Parallel{N.Refute{}, N.Refute{}} : N.Category}
  %Boolean.Laws.idempotent(Option.present(Items.index(other, observed, N.Construct{})), N.Refute{}) :
    {N.Parallel{N.Refute{}, Boolean.choose(Option.present(Items.index(other, observed, N.Construct{})), N.Refute{}, N.Refute{})} ==
     N.Parallel{N.Refute{}, _} : N.Category}
  {==}

def literals(sources: N.Category, +observed: N.Category) -> N.Category:
  match sources:
    case N.Sequence{+row, rest}:
      +tail = literals(rest, observed)
      eligible = Boolean.both(String.string(row), N.polarity(Equality.equal(row, observed)))
      Boolean.choose(eligible, N.Sequence{row, tail}, tail)
    case _: N.Construct{}

law Laws.literals:
  for row: N.Category
  for sources: N.Category
  for observed: N.Category
  for valid: {N.Construct{} == String.string(row) : N.Category}
  for distinct: {N.Refute{} == Equality.equal(row, observed) : N.Category}
  {literals(N.Sequence{row, sources}, observed) == N.Sequence{row, literals(sources, observed)} : N.Category}

def Laws.literals(row, sources, observed, valid, distinct):
  %valid :
    {Boolean.choose(Boolean.both(_, N.polarity(Equality.equal(row, observed))),
        N.Sequence{row, literals(sources, observed)}, literals(sources, observed)) ==
     N.Sequence{row, literals(sources, observed)} : N.Category}
  %distinct :
    {Boolean.choose(Boolean.both(N.Construct{}, N.polarity(_)),
        N.Sequence{row, literals(sources, observed)}, literals(sources, observed)) ==
     N.Sequence{row, literals(sources, observed)} : N.Category}
  {==}

def evidence(samples: N.Category, sources: N.Category, observed: N.Category) -> N.Category:
  Monoid.combine(samples, literals(sources, observed))

law Laws.evidence:
  for samples: N.Category
  for +row: N.Category
  for +sources: N.Category
  for +observed: N.Category
  for list: {Monoid.monoid(samples) == N.Construct{} : N.Category}
  for valid: {N.Construct{} == String.string(row) : N.Category}
  for distinct: {N.Refute{} == Equality.equal(row, observed) : N.Category}
  {Items.drop(evidence(samples, N.Sequence{row, sources}, observed), Items.length(samples)) ==
   N.Sequence{row, literals(sources, observed)} : N.Category}

def Laws.evidence(samples, row, sources, observed, list, valid, distinct):
  match samples:
    case N.Construct{}:
      %Equality.Laws.symmetry(literals(N.Sequence{row, sources}, observed),
        N.Sequence{row, literals(sources, observed)}, Laws.literals(row, sources, observed, valid, distinct)) :
        {Items.drop(_, N.Construct{}) == N.Sequence{row, literals(sources, observed)} : N.Category}
      {==}
    case N.Sequence{_, xs}: Laws.evidence(xs, row, sources, observed, list, valid, distinct)
    case N.Refute{}: Equality.Laws.contradiction(N.Refute{}, N.Sequence{row, literals(sources, observed)}, list)
    case N.Tick{_}: Equality.Laws.contradiction(N.Refute{}, N.Sequence{row, literals(sources, observed)}, list)
    case N.Pile{_}: Equality.Laws.contradiction(N.Refute{}, N.Sequence{row, literals(sources, observed)}, list)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Refute{}, N.Sequence{row, literals(sources, observed)}, list)

def comparisons(rows: N.Category, +length: N.Category, +time: N.Category) -> N.Category:
  match rows:
    case N.Sequence{+row, rest}:
      +work = Arithmetic.add(Items.length(row), length)
      +paid = Order.less_or_equal(work, time)
      +tail = comparisons(rest, length, Boolean.choose(paid, Arithmetic.subtract(time, work), time))
      Boolean.choose(paid, N.Sequence{row, tail}, tail)
    case _: N.Construct{}

law Laws.comparisons:
  for +row: N.Category
  for +rest: N.Category
  for +length: N.Category
  for +time: N.Category
  for denied: {N.Refute{} == Order.less_or_equal(Arithmetic.add(Items.length(row), length), time) : N.Category}
  {comparisons(N.Sequence{row, rest}, length, time) == comparisons(rest, length, time) : N.Category}

def Laws.comparisons(row, rest, length, time, denied):
  +left = Arithmetic.subtract(time, Arithmetic.add(Items.length(row), length))
  %denied :
    {Boolean.choose(_, N.Sequence{row, comparisons(rest, length, Boolean.choose(_, left, time))},
                     comparisons(rest, length, Boolean.choose(_, left, time))) == comparisons(rest, length, time) : N.Category}
  {==}

law Laws.affordable:
  for +row: N.Category
  for +rest: N.Category
  for +length: N.Category
  for +time: N.Category
  for paid: {N.Construct{} == Order.less_or_equal(Arithmetic.add(Items.length(row), length), time) : N.Category}
  {comparisons(N.Sequence{row, rest}, length, time) ==
   N.Sequence{row, comparisons(rest, length, Arithmetic.subtract(time, Arithmetic.add(Items.length(row), length)))} : N.Category}

def Laws.affordable(row, rest, length, time, paid):
  +left = Arithmetic.subtract(time, Arithmetic.add(Items.length(row), length))
  %paid :
    {Boolean.choose(_, N.Sequence{row, comparisons(rest, length, Boolean.choose(_, left, time))},
                     comparisons(rest, length, Boolean.choose(_, left, time))) ==
     N.Sequence{row, comparisons(rest, length, left)} : N.Category}
  {==}

def provision(fresh: N.Category, time: N.Category) -> N.Category:
  match fresh:
    case N.Sequence{_, xs}: Arithmetic.subtract(time, N.Tick{Items.length(xs)})
    case _: time

law Laws.provision:
  for x: N.Category
  for +xs: N.Category
  for time: N.Category
  for valid: {Monoid.monoid(xs) == N.Construct{} : N.Category}
  for clock: {Natural.natural(time) == N.Construct{} : N.Category}
  {provision(N.Sequence{x, xs}, Arithmetic.add(N.Tick{Items.length(xs)}, time)) == time : N.Category}

def Laws.provision(x, xs, time, valid, clock):
  Arithmetic.Laws.cancel(Items.length(xs), time,
    Equality.Laws.transitive(Natural.natural(Items.length(xs)), Monoid.monoid(xs), N.Construct{}, Items.Laws.length(xs), valid), clock)

def pending(winner: N.Category, +observed: N.Category, samples: N.Category,
            +available: N.Category, +width: N.Category) -> N.Category:
  match winner observed:
    case N.Parallel{_, matched} _: pack(samples, available, matched, N.Construct{}, width)
    case _ N.Sequence{_, _}:
      +next = Resources.spend(N.Parallel{Items.length(observed), PrefixCode.length(observed, width)}, available)
      +fits = Resources.fits(N.Parallel{N.Construct{}, N.Construct{}}, next)
      pack(samples, Boolean.choose(fits, next, available), N.Refute{},
           Boolean.choose(fits, N.Sequence{observed, N.Construct{}}, N.Construct{}), width)
    case _ _: pack(samples, available, N.Refute{}, N.Construct{}, width)

law Laws.pending:
  for proposal: N.Category
  for observed: N.Category
  for samples: N.Category
  for matched: N.Category
  for width: N.Category
  {pending(N.Parallel{proposal, matched}, observed, samples, N.Refute{}, width) == N.Construct{} : N.Category}

def Laws.pending(proposal, observed, samples, matched, width):
  match observed:
    case N.Construct{}: Laws.pack(samples, matched, N.Construct{}, width)
    case N.Refute{}: Laws.pack(samples, matched, N.Construct{}, width)
    case N.Sequence{_, _}: Laws.pack(samples, matched, N.Construct{}, width)
    case N.Pile{_}: Laws.pack(samples, matched, N.Construct{}, width)
    case N.Tick{_}: Laws.pack(samples, matched, N.Construct{}, width)
    case N.Parallel{_, _}: Laws.pack(samples, matched, N.Construct{}, width)

law Laws.retain:
  for x: N.Category
  for xs: N.Category
  for time: N.Category
  for space: N.Category
  for matched: N.Category
  for kept: N.Category
  for width: N.Category
  for next: N.Category
  for distinct: {N.Refute{} == Equality.equal(x, matched) : N.Category}
  for spent: {next == Resources.spend(N.Parallel{N.Construct{}, PrefixCode.length(x, width)},
                                     N.Parallel{time, N.Tick{space}}) : N.Category}
  for fits: {N.Construct{} == Resources.fits(N.Parallel{N.Construct{}, N.Construct{}}, next) : N.Category}
  {pack(N.Sequence{x, xs}, N.Parallel{time, N.Tick{space}}, matched, kept, width) ==
   pack(xs, next, matched, N.Sequence{x, kept}, width) : N.Category}

def Laws.retain(x, xs, time, space, matched, kept, width, next, distinct, spent, fits):
  %spent :
    {pack(xs, Boolean.choose(Boolean.both(N.polarity(Equality.equal(x, matched)),
       Resources.fits(N.Parallel{N.Construct{}, N.Construct{}}, _)), _, N.Parallel{time, N.Tick{space}}),
       matched, Boolean.choose(Boolean.both(N.polarity(Equality.equal(x, matched)),
       Resources.fits(N.Parallel{N.Construct{}, N.Construct{}}, _)), N.Sequence{x, kept}, kept), width) ==
     pack(xs, next, matched, N.Sequence{x, kept}, width) : N.Category}
  %distinct :
    {pack(xs, Boolean.choose(Boolean.both(N.polarity(_),
       Resources.fits(N.Parallel{N.Construct{}, N.Construct{}}, next)), next, N.Parallel{time, N.Tick{space}}),
       matched, Boolean.choose(Boolean.both(N.polarity(_),
       Resources.fits(N.Parallel{N.Construct{}, N.Construct{}}, next)), N.Sequence{x, kept}, kept), width) ==
     pack(xs, next, matched, N.Sequence{x, kept}, width) : N.Category}
  %fits :
    {pack(xs, Boolean.choose(Boolean.both(N.Construct{}, _), next, N.Parallel{time, N.Tick{space}}),
       matched, Boolean.choose(Boolean.both(N.Construct{}, _), N.Sequence{x, kept}, kept), width) ==
     pack(xs, next, matched, N.Sequence{x, kept}, width) : N.Category}
  {==}

law Laws.enqueue:
  for x: N.Category
  for xs: N.Category
  for samples: N.Category
  for available: N.Category
  for width: N.Category
  for next: N.Category
  for spent: {next == Resources.spend(N.Parallel{N.Tick{Items.length(xs)}, PrefixCode.length(N.Sequence{x, xs}, width)},
                                     available) : N.Category}
  for fits: {N.Construct{} == Resources.fits(N.Parallel{N.Construct{}, N.Construct{}}, next) : N.Category}
  {pending(N.Refute{}, N.Sequence{x, xs}, samples, available, width) ==
   pack(samples, next, N.Refute{}, N.Sequence{N.Sequence{x, xs}, N.Construct{}}, width) : N.Category}

def Laws.enqueue(x, xs, samples, available, width, next, spent, fits):
  %spent :
    {pack(samples, Boolean.choose(Resources.fits(N.Parallel{N.Construct{}, N.Construct{}}, _), _, available), N.Refute{},
          Boolean.choose(Resources.fits(N.Parallel{N.Construct{}, N.Construct{}}, _),
                         N.Sequence{N.Sequence{x, xs}, N.Construct{}}, N.Construct{}), width) ==
     pack(samples, next, N.Refute{}, N.Sequence{N.Sequence{x, xs}, N.Construct{}}, width) : N.Category}
  %fits :
    {pack(samples, Boolean.choose(_, next, available), N.Refute{},
          Boolean.choose(_, N.Sequence{N.Sequence{x, xs}, N.Construct{}}, N.Construct{}), width) ==
     pack(samples, next, N.Refute{}, N.Sequence{N.Sequence{x, xs}, N.Construct{}}, width) : N.Category}
  {==}

law Laws.exhausted:
  for x: N.Category
  for xs: N.Category
  for samples: N.Category
  for space: N.Category
  for width: N.Category
  {pending(N.Refute{}, N.Sequence{x, xs}, samples, N.Parallel{N.Construct{}, space}, width) ==
   pending(N.Refute{}, N.Refute{}, samples, N.Parallel{N.Construct{}, space}, width) : N.Category}

def Laws.exhausted(x, xs, samples, space, width):
  {==}

law Laws.fresh:
  for observed: N.Category
  for samples: N.Category
  for sources: N.Category
  for unqueued: {N.Refute{} == Items.index(samples, observed, N.Construct{}) : N.Category}
  for unseen: {N.Refute{} == Items.index(sources, observed, N.Construct{}) : N.Category}
  {novel(observed, samples, sources) == observed : N.Category}

def Laws.fresh(observed, samples, sources, unqueued, unseen):
  %unqueued :
    {Boolean.choose(Option.present(_), N.Refute{},
      Boolean.choose(Option.present(Items.index(sources, observed, N.Construct{})), N.Refute{}, observed)) == observed : N.Category}
  %unseen : {Boolean.choose(Option.present(_), N.Refute{}, observed) == observed : N.Category}
  {==}

law Laws.empty_sources:
  for samples: N.Category
  for observed: N.Category
  {evidence(samples, N.Construct{}, observed) == Monoid.combine(samples, N.Construct{}) : N.Category}

def Laws.empty_sources(samples, observed):
  {==}

law Laws.consume:
  for +x: N.Category
  for xs: N.Category
  for time: N.Category
  for space: N.Category
  for kept: N.Category
  for width: N.Category
  {pack(N.Sequence{x, xs}, N.Parallel{time, N.Tick{space}}, x, kept, width) ==
   pack(xs, N.Parallel{time, N.Tick{space}}, x, kept, width) : N.Category}

def Laws.consume(x, xs, time, space, kept, width):
  +available: N.Category = N.Parallel{time, N.Tick{space}}
  +next = Resources.spend(N.Parallel{N.Construct{}, PrefixCode.length(x, width)}, available)
  +fits = Resources.fits(N.Parallel{N.Construct{}, N.Construct{}}, next)
  %Equality.Laws.equal(x) :
    {pack(N.Sequence{x, xs}, available, x, kept, width) ==
     pack(xs, Boolean.choose(Boolean.both(N.polarity(_), fits), next, available), x,
              Boolean.choose(Boolean.both(N.polarity(_), fits), N.Sequence{x, kept}, kept), width) : N.Category}
  {==}

law Laws.preserve:
  for +x: N.Category
  for +xs: N.Category
  for space: N.Category
  for width: N.Category
  for next: N.Category
  for spent: {next == Resources.spend(N.Parallel{N.Construct{}, PrefixCode.length(N.Sequence{x, xs}, width)},
                                     N.Parallel{N.Construct{}, N.Tick{space}}) : N.Category}
  for fits: {N.Construct{} == Resources.fits(N.Parallel{N.Construct{}, N.Construct{}}, next) : N.Category}
  {pending(N.Refute{}, N.Refute{}, N.Sequence{N.Sequence{x, xs}, N.Construct{}},
           N.Parallel{N.Construct{}, N.Tick{space}}, width) ==
   N.Sequence{N.Sequence{x, xs}, N.Construct{}} : N.Category}

def Laws.preserve(x, xs, space, width, next, spent, fits):
  Laws.retain(N.Sequence{x, xs}, N.Construct{}, N.Construct{}, space, N.Refute{}, N.Construct{}, width,
              next, {==}, spent, fits)

law Laws.full:
  for samples: N.Category
  for time: N.Category
  for matched: N.Category
  for kept: N.Category
  for width: N.Category
  {pack(samples, N.Parallel{time, N.Construct{}}, matched, kept, width) == Items.reverse(kept) : N.Category}

def Laws.full(samples, time, matched, kept, width):
  match samples:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Sequence{_, _}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
