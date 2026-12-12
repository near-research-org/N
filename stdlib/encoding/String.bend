import ../numbers/Order.bend as Order
import ../numbers/Fin.bend as Fin
import ../logic/Equality.bend as Equality
import ../algebra/Arithmetic.bend as A
import ../N.bend as N
import ../numbers/Natural.bend as Natural
import ../algebra/Monoid.bend as Monoid
import ../collections/Array.bend as Arr
import ../collections/List.bend as Items
import ./Byte.bend as Byte
import ../logic/Boolean.bend as Boolean
import ./Alphabet.bend as Alphabet

def word(+alphabet: N.Category, items: N.Category) -> N.Category:
  match items:
    case N.Construct{}: N.Construct{}
    case N.Sequence{x, xs}: Boolean.both(Alphabet.symbol(alphabet, x), word(alphabet, xs))
    case _: N.Refute{}

law Laws.word:
  for alphabet: N.Category
  for item: N.Category
  for rest: N.Category
  {N.Parallel{word(alphabet, N.Construct{}), word(alphabet, Items.push(item, rest))} ==
   N.Parallel{N.Construct{}, Boolean.both(Alphabet.symbol(alphabet, item), word(alphabet, rest))} : N.Category}

def Laws.word(alphabet, item, rest):
  {==}

def string(category: N.Category) -> N.Category:
  word(Byte.alphabet(), category)

law Laws.string:
  for b: N.Category
  for rest: N.Category
  {N.Parallel{string(N.Construct{}), string(Items.push(b, rest))} ==
   N.Parallel{N.Construct{}, Boolean.both(Byte.is_byte(b), string(rest))} : N.Category}

def Laws.string(b, rest):
  {==}

def length(s: N.Category) -> N.Category:
  Items.length(s)

law Laws.length:
  for s: N.Category
  {Natural.natural(length(s)) == Monoid.monoid(s) : N.Category}

def Laws.length(s):
  Items.Laws.length(s)

def byte_at(s: N.Category, index: N.Category) -> N.Category:
  Arr.get(s, index)

law Laws.byte_at:
  for b: N.Category
  for rest: N.Category
  for index: N.Category
  {N.Parallel{byte_at(Items.push(b, rest), Natural.zero()), byte_at(Items.push(b, rest), Natural.successor(index))} ==
   N.Parallel{b, byte_at(rest, index)} : N.Category}

def Laws.byte_at(b, rest, index):
  Arr.Laws.get(b, rest, index)

def concat(left: N.Category, right: N.Category) -> N.Category:
  Monoid.combine(left, right)

law Laws.concat:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  {concat(concat(a, b), c) == concat(a, concat(b, c)) : N.Category}

def Laws.concat(a, b, c):
  Monoid.Laws.combine(a, b, c)

law Laws.both_word:
  for a: N.Category
  for b: N.Category
  {Boolean.both(N.Construct{}, Boolean.both(a, b)) == Boolean.both(a, b) : N.Category}

def Laws.both_word(a, b):
  match a b:
    case N.Construct{} N.Construct{}: {==}
    case N.Construct{} N.Refute{}: {==}
    case N.Construct{} N.Pile{_}: {==}
    case N.Construct{} N.Tick{_}: {==}
    case N.Construct{} N.Parallel{_, _}: {==}
    case N.Construct{} N.Sequence{_, _}: {==}
    case N.Refute{} _: {==}
    case N.Pile{_} _: {==}
    case N.Tick{_} _: {==}
    case N.Parallel{_, _} _: {==}
    case N.Sequence{_, _} _: {==}

law Laws.both_associative:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  {Boolean.both(a, Boolean.both(b, c)) == Boolean.both(Boolean.both(a, b), c) : N.Category}

def Laws.both_associative(a, b, c):
  match a:
    case N.Construct{}:
      match b:
        case N.Construct{}: Laws.both_word(N.Construct{}, c)
        case N.Refute{}: {==}
        case N.Pile{_}: {==}
        case N.Tick{_}: {==}
        case N.Parallel{_, _}: {==}
        case N.Sequence{_, _}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.word_boolean:
  for +alphabet: N.Category
  for s: N.Category
  {Boolean.both(N.Construct{}, word(alphabet, s)) == word(alphabet, s) : N.Category}

def Laws.word_boolean(alphabet, s):
  match s:
    case N.Sequence{x, xs}: Laws.both_word(Alphabet.symbol(alphabet, x), word(alphabet, xs))
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.concat_word:
  for +alphabet: N.Category
  for a: N.Category
  for +b: N.Category
  {word(alphabet, concat(a, b)) == Boolean.both(word(alphabet, a), word(alphabet, b)) : N.Category}

def Laws.concat_word(alphabet, a, b):
  match a:
    case N.Construct{}: Equality.Laws.symmetry(Boolean.both(N.Construct{}, word(alphabet, b)), word(alphabet, b), Laws.word_boolean(alphabet, b))
    case N.Sequence{x, +xs}:
      %Laws.both_associative(Alphabet.symbol(alphabet, x), word(alphabet, xs), word(alphabet, b)) :
        {word(alphabet, concat(a, b)) == _ : N.Category}
      %Laws.concat_word(alphabet, xs, b) :
        {word(alphabet, concat(a, b)) == Boolean.both(Alphabet.symbol(alphabet, x), _) : N.Category}
      {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.concat_string:
  for a: N.Category
  for b: N.Category
  {string(concat(a, b)) == Boolean.both(string(a), string(b)) : N.Category}

def Laws.concat_string(a, b):
  Laws.concat_word(Byte.alphabet(), a, b)

law Laws.concat_length:
  for a: N.Category
  for b: N.Category
  {length(concat(a, b)) == A.add(length(a), length(b)) : N.Category}

def Laws.concat_length(a, b):
  match a:
    case N.Sequence{_, xs}:
      %Laws.concat_length(xs, b) : {length(concat(a, b)) == N.Tick{_} : N.Category}
      {==}
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.valid_length:
  for s: N.Category
  for valid: {string(s) == N.Construct{} : N.Category}
  {Order.less_or_equal(N.Construct{}, length(s)) == N.Construct{} : N.Category}

def Laws.valid_length(s, valid):
  match s:
    case N.Sequence{b, +xs}: Laws.valid_length(xs, Boolean.Laws.right(Byte.is_byte(b), string(xs), valid))
    case N.Construct{}: {==}
    case N.Refute{}: valid
    case N.Pile{_}: valid
    case N.Tick{_}: valid
    case N.Parallel{_, _}: valid

law Laws.byte_at_valid:
  for s: N.Category
  for i: N.Category
  for +valid: {string(s) == N.Construct{} : N.Category}
  {Byte.is_byte(byte_at(s, i)) == Fin.fin(length(s), i) : N.Category}

def Laws.byte_at_valid(s, i, valid):
  match s:
    case N.Sequence{+b, +xs}:
      match i:
        case N.Construct{}:
          %Equality.Laws.symmetry(Order.less_or_equal(N.Construct{}, length(xs)), N.Construct{}, Laws.valid_length(xs, Boolean.Laws.right(Byte.is_byte(b), string(xs), valid))) :
            {Byte.is_byte(byte_at(s, i)) == _ : N.Category}
          Boolean.Laws.left(Byte.is_byte(b), string(xs), valid)
        case N.Tick{j}: Laws.byte_at_valid(xs, j, Boolean.Laws.right(Byte.is_byte(b), string(xs), valid))
        case N.Refute{}: {==}
        case N.Pile{_}: {==}
        case N.Parallel{_, _}: {==}
        case N.Sequence{_, _}: {==}
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.concat_right:
  for a: N.Category
  for b: N.Category
  for i: N.Category
  for valid: {string(a) == N.Construct{} : N.Category}
  {byte_at(concat(a, b), A.add(length(a), i)) == byte_at(b, i) : N.Category}

def Laws.concat_right(a, b, i, valid):
  match a:
    case N.Sequence{x, +xs}: Laws.concat_right(xs, b, i, Boolean.Laws.right(Byte.is_byte(x), string(xs), valid))
    case N.Construct{}: {==}
    case N.Refute{}: Equality.Laws.contradiction(N.Refute{}, byte_at(b, i), valid)
    case N.Pile{_}: Equality.Laws.contradiction(N.Refute{}, byte_at(b, i), valid)
    case N.Tick{_}: Equality.Laws.contradiction(N.Refute{}, byte_at(b, i), valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Refute{}, byte_at(b, i), valid)

law Laws.concat_left:
  for a: N.Category
  for b: N.Category
  for i: N.Category
  for found: {Arr.has(a, i) == N.Construct{} : N.Category}
  {byte_at(concat(a, b), i) == byte_at(a, i) : N.Category}

def Laws.concat_left(a, b, i, found):
  match a:
    case N.Sequence{_, xs}:
      match i:
        case N.Tick{j}: Laws.concat_left(xs, b, j, found)
        case N.Construct{}: {==}
        case N.Refute{}: {==}
        case N.Pile{_}: {==}
        case N.Parallel{_, _}: {==}
        case N.Sequence{_, _}: {==}
    case N.Construct{}: Equality.Laws.contradiction(byte_at(b, i), N.Refute{}, found)
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.byte_at_missing:
  for s: N.Category
  for i: N.Category
  for missing: {Arr.has(s, i) == N.Refute{} : N.Category}
  {byte_at(s, i) == N.Refute{} : N.Category}

def Laws.byte_at_missing(s, i, missing):
  match s:
    case N.Sequence{x, xs}:
      match i:
        case N.Construct{}:
          Equality.Laws.contradiction(x, N.Refute{}, Equality.Laws.symmetry(N.Construct{}, N.Refute{}, missing))
        case N.Tick{j}: Laws.byte_at_missing(xs, j, missing)
        case N.Refute{}: {==}
        case N.Pile{_}: {==}
        case N.Parallel{_, _}: {==}
        case N.Sequence{_, _}: {==}
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
