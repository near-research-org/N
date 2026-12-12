import ../N.bend as N
import ../collections/List.bend as Items
import ../collections/Option.bend as Option
import ../computation/Resources.bend as Resources
import ../information/PrefixCode.bend as PrefixCode
import ../logic/Boolean.bend as Boolean
import ../logic/Equality.bend as Equality

def pack(samples: N.Category, +remaining: N.Category, +matched: N.Category,
         +kept: N.Category, +width: N.Category) -> N.Category:
  match samples remaining:
    case N.Sequence{+x, xs} N.Parallel{N.Tick{_}, N.Tick{_}}:
      bytes = PrefixCode.length(x, width)
      +next = Resources.spend(N.Parallel{Items.length(x), bytes}, remaining)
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
  for observed: N.Category
  for items: N.Category
  for index: N.Category
  for present: {N.Pile{index} == Items.index(items, observed, N.Construct{}) : N.Category}
  {N.Parallel{novel(observed, items, N.Construct{}), novel(observed, N.Construct{}, items)} ==
   N.Parallel{N.Refute{}, N.Refute{}} : N.Category}

def Laws.novel(observed, items, index, present):
  %present :
    {N.Parallel{Boolean.choose(Option.present(_), N.Refute{}, observed),
                Boolean.choose(Option.present(_), N.Refute{}, observed)} ==
     N.Parallel{N.Refute{}, N.Refute{}} : N.Category}
  {==}

def pending(winner: N.Category, observed: N.Category, samples: N.Category,
            available: N.Category, width: N.Category) -> N.Category:
  match winner observed:
    case N.Parallel{_, matched} _: pack(samples, available, matched, N.Construct{}, width)
    case _ N.Sequence{_, _}: pack(N.Sequence{observed, samples}, available, N.Refute{}, N.Construct{}, width)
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
