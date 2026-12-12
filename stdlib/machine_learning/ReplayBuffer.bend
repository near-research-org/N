import ../N.bend as N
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
