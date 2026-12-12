import ../N.bend as N
import ../numbers/Fin.bend as Fin
import ../algebra/Arithmetic.bend as Arithmetic
import ../logic/Boolean.bend as Boolean

def symbol(alphabet: N.Category, item: N.Category) -> N.Category:
  match alphabet item:
    case N.Construct{} N.Construct{}: N.Construct{}
    case N.Construct{} N.Refute{}: N.Construct{}
    case N.Pile{k} _: Fin.fin(k, item)
    case N.Parallel{a, b} N.Parallel{x, y}:
      Boolean.both(symbol(a, x), symbol(b, y))
    case _ _: N.Refute{}

law Laws.symbol:
  for k: N.Category
  for i: N.Category
  for a: N.Category
  for b: N.Category
  for x: N.Category
  for y: N.Category
  {N.Parallel{symbol(N.Pile{k}, i), symbol(N.Parallel{a, b}, N.Parallel{x, y})} ==
   N.Parallel{Fin.fin(k, i), Boolean.both(symbol(a, x), symbol(b, y))} : N.Category}

def Laws.symbol(k, i, a, b, x, y):
  {==}

def square(+alphabet: N.Category) -> N.Category:
  N.Parallel{alphabet, alphabet}

law Laws.square:
  for a: N.Category
  for x: N.Category
  for y: N.Category
  {symbol(square(a), N.Parallel{x, y}) == Boolean.both(symbol(a, x), symbol(a, y)) : N.Category}

def Laws.square(a, x, y):
  {==}

def bit(category: N.Category) -> N.Category:
  symbol(N.Construct{}, category)

law Laws.bit:
  for b: N.Category
  {bit(N.polarity(b)) == bit(b) : N.Category}

def Laws.bit(b):
  match b:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

def binary_width(alphabet: N.Category) -> N.Category:
  match alphabet:
    case N.Construct{}: N.Tick{N.Construct{}}
    case N.Parallel{a, b}: Arithmetic.add(binary_width(a), binary_width(b))
    case _: N.Refute{}

law Laws.binary_width:
  for a: N.Category
  {binary_width(square(a)) == Arithmetic.add(binary_width(a), binary_width(a)) : N.Category}

def Laws.binary_width(a):
  {==}
