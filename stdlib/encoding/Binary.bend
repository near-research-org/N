import ../collections/Pair.bend as Pair
import ../numbers/Fin.bend as Fin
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

law Laws.bipolar:
  for p: N.Category
  {bipolar(N.polarity(p)) == A.negate(bipolar(p)) : N.Category}

def Laws.bipolar(p):
  match p:
    case N.Parallel{low, high}:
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
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Sequence{_, _}: {==}

law Laws.weight:
  for low: N.Category
  for high: N.Category
  {digit(low, high) ==
   Boolean.choose(Boolean.both(Alphabet.bit(low), Alphabet.bit(high)),
     A.add(Boolean.choose(low, N.Tick{N.Construct{}}, N.Construct{}),
           Boolean.choose(high, N.Tick{N.Tick{N.Construct{}}}, N.Construct{})), N.Refute{}) : N.Category}

def Laws.weight(low, high):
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

law Laws.range:
  for n: N.Category
  {Alphabet.symbol(Alphabet.square(N.Construct{}), bits(n)) ==
   Fin.fin(N.Tick{N.Tick{N.Tick{N.Tick{N.Construct{}}}}}, n) : N.Category}

def Laws.range(n):
  match n:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}
    case N.Tick{N.Construct{}}: {==}
    case N.Tick{N.Refute{}}: {==}
    case N.Tick{N.Pile{_}}: {==}
    case N.Tick{N.Parallel{_, _}}: {==}
    case N.Tick{N.Sequence{_, _}}: {==}
    case N.Tick{N.Tick{N.Construct{}}}: {==}
    case N.Tick{N.Tick{N.Refute{}}}: {==}
    case N.Tick{N.Tick{N.Pile{_}}}: {==}
    case N.Tick{N.Tick{N.Parallel{_, _}}}: {==}
    case N.Tick{N.Tick{N.Sequence{_, _}}}: {==}
    case N.Tick{N.Tick{N.Tick{N.Construct{}}}}: {==}
    case N.Tick{N.Tick{N.Tick{N.Refute{}}}}: {==}
    case N.Tick{N.Tick{N.Tick{N.Pile{_}}}}: {==}
    case N.Tick{N.Tick{N.Tick{N.Parallel{_, _}}}}: {==}
    case N.Tick{N.Tick{N.Tick{N.Sequence{_, _}}}}: {==}
    case N.Tick{N.Tick{N.Tick{N.Tick{_}}}}: {==}

law Laws.encode_decoded:
  for x: N.Category
  for valid: {Alphabet.symbol(Alphabet.square(N.Construct{}), from_bipolar(x)) == N.Construct{} : N.Category}
  {bipolar(from_bipolar(x)) == x : N.Category}

def Laws.encode_decoded(x, valid):
  match x:
    case N.Construct{}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Refute{}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Pile{_}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Tick{_}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Construct{}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Refute{}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Pile{_}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Parallel{_, _}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Sequence{_, _}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Tick{N.Construct{}}}: {==}
    case N.Parallel{N.Construct{}, N.Tick{N.Refute{}}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Tick{N.Pile{_}}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Tick{N.Parallel{_, _}}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Tick{N.Sequence{_, _}}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Tick{N.Tick{N.Construct{}}}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Tick{N.Tick{N.Refute{}}}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Tick{N.Tick{N.Pile{_}}}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Tick{N.Tick{N.Parallel{_, _}}}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Tick{N.Tick{N.Sequence{_, _}}}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Tick{N.Tick{N.Tick{N.Construct{}}}}}: {==}
    case N.Parallel{N.Construct{}, N.Tick{N.Tick{N.Tick{N.Refute{}}}}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Tick{N.Tick{N.Tick{N.Pile{_}}}}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Tick{N.Tick{N.Tick{N.Tick{_}}}}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Tick{N.Tick{N.Tick{N.Parallel{_, _}}}}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Construct{}, N.Tick{N.Tick{N.Tick{N.Sequence{_, _}}}}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Refute{}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Pile{_}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Parallel{_, _}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Sequence{_, _}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Construct{}}, N.Construct{}}: {==}
    case N.Parallel{N.Tick{N.Construct{}}, N.Refute{}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Construct{}}, N.Pile{_}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Construct{}}, N.Tick{_}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Construct{}}, N.Parallel{_, _}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Construct{}}, N.Sequence{_, _}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Refute{}}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Pile{_}}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Parallel{_, _}}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Sequence{_, _}}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Construct{}}}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Refute{}}}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Pile{_}}}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Parallel{_, _}}}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Sequence{_, _}}}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Tick{N.Construct{}}}}, N.Construct{}}: {==}
    case N.Parallel{N.Tick{N.Tick{N.Tick{N.Construct{}}}}, N.Refute{}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Tick{N.Construct{}}}}, N.Pile{_}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Tick{N.Construct{}}}}, N.Tick{_}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Tick{N.Construct{}}}}, N.Parallel{_, _}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Tick{N.Construct{}}}}, N.Sequence{_, _}}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Tick{N.Refute{}}}}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Tick{N.Pile{_}}}}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Tick{N.Tick{_}}}}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Tick{N.Parallel{_, _}}}}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)
    case N.Parallel{N.Tick{N.Tick{N.Tick{N.Sequence{_, _}}}}, _}: Equality.Laws.contradiction(bipolar(from_bipolar(x)), x, valid)

law Laws.decode_encoded:
  for p: N.Category
  for valid: {Alphabet.symbol(Alphabet.square(N.Construct{}), p) == N.Construct{} : N.Category}
  {from_bipolar(bipolar(p)) == p : N.Category}

def Laws.decode_encoded(p, valid):
  match p:
    case N.Parallel{+a, +b}:
      %valid : {from_bipolar(bipolar(p)) == Boolean.choose(_, p, N.Refute{}) : N.Category}
      %Laws.bits(a, b) : {from_bipolar(bipolar(p)) == _ : N.Category}
      Laws.from_bipolar(a, b)
    case N.Construct{}: Equality.Laws.contradiction(from_bipolar(bipolar(p)), p, valid)
    case N.Refute{}: Equality.Laws.contradiction(from_bipolar(bipolar(p)), p, valid)
    case N.Pile{_}: Equality.Laws.contradiction(from_bipolar(bipolar(p)), p, valid)
    case N.Tick{_}: Equality.Laws.contradiction(from_bipolar(bipolar(p)), p, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(from_bipolar(bipolar(p)), p, valid)

law Laws.digit_roundtrip:
  for n: N.Category
  for valid: {Fin.fin(N.Tick{N.Tick{N.Tick{N.Tick{N.Construct{}}}}}, n) == N.Construct{} : N.Category}
  {digit(Pair.first(bits(n)), Pair.second(bits(n))) == n : N.Category}

def Laws.digit_roundtrip(n, valid):
  match n:
    case N.Construct{}: {==}
    case N.Refute{}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Pile{_}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Tick{N.Construct{}}: {==}
    case N.Tick{N.Refute{}}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Tick{N.Pile{_}}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Tick{N.Parallel{_, _}}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Tick{N.Sequence{_, _}}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Tick{N.Tick{N.Construct{}}}: {==}
    case N.Tick{N.Tick{N.Refute{}}}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Tick{N.Tick{N.Pile{_}}}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Tick{N.Tick{N.Parallel{_, _}}}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Tick{N.Tick{N.Sequence{_, _}}}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Tick{N.Tick{N.Tick{N.Construct{}}}}: {==}
    case N.Tick{N.Tick{N.Tick{N.Refute{}}}}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Tick{N.Tick{N.Tick{N.Pile{_}}}}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Tick{N.Tick{N.Tick{N.Tick{_}}}}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Tick{N.Tick{N.Tick{N.Parallel{_, _}}}}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
    case N.Tick{N.Tick{N.Tick{N.Sequence{_, _}}}}: Equality.Laws.contradiction(digit(Pair.first(bits(n)), Pair.second(bits(n))), n, valid)
