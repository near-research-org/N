import ../N.bend as N
import ../algebra/Arithmetic.bend as A
import ../numbers/Integer.bend as Z
import ../logic/Equality.bend as Equality
import ../logic/Boolean.bend as Boolean
import ./Alphabet.bend as Alphabet

def digit(low: N.Category, high: N.Category) -> N.Category:
  match low high:
    case N.Refute{} N.Refute{}: N.Construct{}
    case N.Construct{} N.Refute{}: N.Tick{N.Construct{}}
    case N.Refute{} N.Construct{}: N.Tick{N.Tick{N.Construct{}}}
    case N.Construct{} N.Construct{}: N.Tick{N.Tick{N.Tick{N.Construct{}}}}
    case _ _: N.Refute{}

law Laws.digit:
  for low: N.Category
  for valid: {Alphabet.bit(low) == N.Construct{} : N.Category}
  {digit(low, N.Construct{}) == N.Tick{N.Tick{digit(low, N.Refute{})}} : N.Category}

def Laws.digit(low, valid):
  match low:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: Equality.Laws.contradiction(N.Refute{}, N.Tick{N.Tick{N.Refute{}}}, valid)
    case N.Tick{_}: Equality.Laws.contradiction(N.Refute{}, N.Tick{N.Tick{N.Refute{}}}, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Refute{}, N.Tick{N.Tick{N.Refute{}}}, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(N.Refute{}, N.Tick{N.Tick{N.Refute{}}}, valid)

def bits(value: N.Category) -> N.Category:
  match value:
    case N.Construct{}: N.Parallel{N.Refute{}, N.Refute{}}
    case N.Tick{N.Construct{}}: N.Parallel{N.Construct{}, N.Refute{}}
    case N.Tick{N.Tick{N.Construct{}}}: N.Parallel{N.Refute{}, N.Construct{}}
    case N.Tick{N.Tick{N.Tick{N.Construct{}}}}: N.Parallel{N.Construct{}, N.Construct{}}
    case _: N.Refute{}

law Laws.bits:
  for low: N.Category
  for high: N.Category
  {bits(digit(low, high)) ==
   Boolean.choose(Boolean.both(Alphabet.bit(low), Alphabet.bit(high)), N.Parallel{low, high}, N.Refute{}) : N.Category}

def Laws.bits(low, high):
  match low high:
    case N.Construct{} N.Construct{}: {==}
    case N.Construct{} N.Refute{}: {==}
    case N.Construct{} N.Pile{_}: {==}
    case N.Construct{} N.Tick{_}: {==}
    case N.Construct{} N.Parallel{_, _}: {==}
    case N.Construct{} N.Sequence{_, _}: {==}
    case N.Refute{} N.Construct{}: {==}
    case N.Refute{} N.Refute{}: {==}
    case N.Refute{} N.Pile{_}: {==}
    case N.Refute{} N.Tick{_}: {==}
    case N.Refute{} N.Parallel{_, _}: {==}
    case N.Refute{} N.Sequence{_, _}: {==}
    case N.Pile{_} _: {==}
    case N.Tick{_} _: {==}
    case N.Parallel{_, _} _: {==}
    case N.Sequence{_, _} _: {==}

def bipolar(pair: N.Category) -> N.Category:
  match pair:
    case N.Parallel{a, b}:
      +d = digit(a, b)
      Z.difference(A.add(d, d), N.Tick{N.Tick{N.Tick{N.Construct{}}}})
    case _: N.Refute{}

law Laws.bipolar:
  {bipolar(N.Parallel{N.Refute{}, N.Refute{}}) ==
   A.negate(bipolar(N.Parallel{N.Construct{}, N.Construct{}})) : N.Category}

def Laws.bipolar():
  {==}

def from_bipolar(value: N.Category) -> N.Category:
  match value:
    case N.Parallel{N.Construct{}, N.Tick{N.Tick{N.Tick{N.Construct{}}}}}: bits(N.Construct{})
    case N.Parallel{N.Construct{}, N.Tick{N.Construct{}}}: bits(N.Tick{N.Construct{}})
    case N.Parallel{N.Tick{N.Construct{}}, N.Construct{}}: bits(N.Tick{N.Tick{N.Construct{}}})
    case N.Parallel{N.Tick{N.Tick{N.Tick{N.Construct{}}}}, N.Construct{}}: bits(N.Tick{N.Tick{N.Tick{N.Construct{}}}})
    case _: N.Refute{}

law Laws.from_bipolar:
  for a: N.Category
  for b: N.Category
  {from_bipolar(bipolar(N.Parallel{a, b})) == bits(digit(a, b)) : N.Category}

def Laws.from_bipolar(a, b):
  match a b:
    case N.Construct{} N.Construct{}: {==}
    case N.Construct{} N.Refute{}: {==}
    case N.Construct{} N.Pile{_}: {==}
    case N.Construct{} N.Tick{_}: {==}
    case N.Construct{} N.Parallel{_, _}: {==}
    case N.Construct{} N.Sequence{_, _}: {==}
    case N.Refute{} N.Construct{}: {==}
    case N.Refute{} N.Refute{}: {==}
    case N.Refute{} N.Pile{_}: {==}
    case N.Refute{} N.Tick{_}: {==}
    case N.Refute{} N.Parallel{_, _}: {==}
    case N.Refute{} N.Sequence{_, _}: {==}
    case N.Pile{_} _: {==}
    case N.Tick{_} _: {==}
    case N.Parallel{_, _} _: {==}
    case N.Sequence{_, _} _: {==}
