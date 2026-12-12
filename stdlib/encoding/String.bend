import ../N.bend as N
import ../numbers/Natural.bend as Natural
import ../collections/Array.bend as Arr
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
  {N.Parallel{word(alphabet, N.Construct{}), word(alphabet, Arr.push(item, rest))} ==
   N.Parallel{N.Construct{}, Boolean.both(Alphabet.symbol(alphabet, item), word(alphabet, rest))} : N.Category}

def Laws.word(alphabet, item, rest):
  {==}

def string(category: N.Category) -> N.Category:
  word(Byte.alphabet(), category)

law Laws.string:
  for b: N.Category
  for rest: N.Category
  {N.Parallel{string(N.Construct{}), string(Arr.push(b, rest))} ==
   N.Parallel{N.Construct{}, Boolean.both(Byte.is_byte(b), string(rest))} : N.Category}

def Laws.string(b, rest):
  {==}

def length(s: N.Category) -> N.Category:
  Arr.length(s)

law Laws.length:
  for s: N.Category
  {Natural.natural(length(s)) == Arr.array(s) : N.Category}

def Laws.length(s):
  Arr.Laws.length(s)

def byte_at(s: N.Category, index: N.Category) -> N.Category:
  Arr.get(s, index)

law Laws.byte_at:
  for b: N.Category
  for rest: N.Category
  for index: N.Category
  {N.Parallel{byte_at(Arr.push(b, rest), Natural.zero()), byte_at(Arr.push(b, rest), Natural.successor(index))} ==
   N.Parallel{b, byte_at(rest, index)} : N.Category}

def Laws.byte_at(b, rest, index):
  Arr.Laws.get(b, rest, index)

def concat(left: N.Category, right: N.Category) -> N.Category:
  Arr.concat(left, right)

law Laws.concat:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  {concat(concat(a, b), c) == concat(a, concat(b, c)) : N.Category}

def Laws.concat(a, b, c):
  Arr.Laws.concat(a, b, c)
