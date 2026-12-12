import ../numbers/Natural.bend as Natural
import ../logic/Equality.bend as Equality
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

law Laws.binary_polarity:
  for a: N.Category
  for x: N.Category
  for +valid: {Natural.natural(binary_width(a)) == N.Construct{} : N.Category}
  {symbol(a, N.polarity(x)) == symbol(a, x) : N.Category}

def Laws.binary_polarity(a, x, valid):
  match a:
    case N.Construct{}: Laws.bit(x)
    case N.Parallel{+l, +r}:
      match x:
        case N.Parallel{u, v}:
          %Laws.binary_polarity(l, u, Arithmetic.Laws.left_summand(binary_width(l), binary_width(r), valid)) :
            {symbol(a, N.polarity(x)) == Boolean.both(_, symbol(r, v)) : N.Category}
          %Laws.binary_polarity(r, v, Arithmetic.Laws.right_summand(binary_width(l), binary_width(r), valid)) :
            {symbol(a, N.polarity(x)) == Boolean.both(symbol(l, N.polarity(u)), _) : N.Category}
          {==}
        case N.Construct{}: {==}
        case N.Refute{}: {==}
        case N.Tick{_}: {==}
        case N.Pile{_}: {==}
        case N.Sequence{_, _}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: Equality.Laws.contradiction(symbol(a, N.polarity(x)), symbol(a, x), valid)
    case N.Tick{_}: {==}
    case N.Sequence{_, _}: {==}

law Laws.binary_self:
  for a: N.Category
  for +valid: {Natural.natural(binary_width(a)) == N.Construct{} : N.Category}
  {symbol(a, a) == N.Construct{} : N.Category}

def Laws.binary_self(a, valid):
  match a:
    case N.Construct{}: {==}
    case N.Parallel{+l, +r}:
      %Laws.binary_self(l, Arithmetic.Laws.left_summand(binary_width(l), binary_width(r), valid)) :
        {symbol(a, a) == Boolean.both(_, N.Construct{}) : N.Category}
      %Laws.binary_self(r, Arithmetic.Laws.right_summand(binary_width(l), binary_width(r), valid)) :
        {symbol(a, a) == Boolean.both(symbol(l, l), _) : N.Category}
      {==}
    case N.Refute{}: valid
    case N.Pile{_}: Equality.Laws.contradiction(symbol(a, a), N.Construct{}, valid)
    case N.Tick{_}: valid
    case N.Sequence{_, _}: valid

law Laws.bit_domain:
  for x: N.Category
  {bit(x) == Boolean.either(Equality.equal(x, N.Construct{}), Equality.equal(x, N.Refute{})) : N.Category}

def Laws.bit_domain(x):
  match x:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.self_binary:
  for a: N.Category
  for +valid: {symbol(a, a) == N.Construct{} : N.Category}
  {Natural.natural(binary_width(a)) == N.Construct{} : N.Category}

def Laws.self_binary(a, valid):
  match a:
    case N.Construct{}: {==}
    case N.Parallel{+l, +r}:
      Arithmetic.Laws.sum(binary_width(l), binary_width(r),
        Laws.self_binary(l, Boolean.Laws.left(symbol(l, l), symbol(r, r), valid)),
        Laws.self_binary(r, Boolean.Laws.right(symbol(l, l), symbol(r, r), valid)))
    case N.Pile{k}:
      match k:
        case N.Construct{}: valid
        case N.Refute{}: valid
        case N.Pile{_}: valid
        case N.Tick{_}: valid
        case N.Parallel{_, _}: valid
        case N.Sequence{_, _}: valid
    case N.Refute{}: valid
    case N.Tick{_}: valid
    case N.Sequence{_, _}: valid

law Laws.extend_width:
  for a: N.Category
  {binary_width(N.Parallel{N.Construct{}, a}) == N.Tick{binary_width(a)} : N.Category}

def Laws.extend_width(a):
  {==}

law Laws.product_shape:
  for a: N.Category
  for b: N.Category
  for x: N.Category
  for y: N.Category
  {N.Parallel{symbol(N.Parallel{a, b}, N.Sequence{x, y}),
     N.Parallel{N.Parallel{symbol(N.Parallel{a, b}, N.Tick{x}), symbol(N.Parallel{a, b}, N.Pile{x})},
                N.Parallel{symbol(N.Parallel{a, b}, N.Construct{}), symbol(N.Parallel{a, b}, N.Refute{})}}} ==
   N.Parallel{N.Refute{}, N.Parallel{N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Refute{}, N.Refute{}}}} : N.Category}

def Laws.product_shape(a, b, x, y):
  {==}
