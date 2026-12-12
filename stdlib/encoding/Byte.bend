import ../N.bend as N
import ../logic/Boolean.bend as Boolean
import ../logic/Equality.bend as Equality
import ./Alphabet.bend as Alphabet
import ./Binary.bend as Binary
import ../algebra/Quaternion.bend as Q

def byte(b0: N.Category, b1: N.Category, b2: N.Category, b3: N.Category, b4: N.Category, b5: N.Category, b6: N.Category, b7: N.Category) -> N.Category:
  N.Parallel{
    N.Parallel{N.Parallel{b0, b1}, N.Parallel{b2, b3}},
    N.Parallel{N.Parallel{b4, b5}, N.Parallel{b6, b7}}
  }

law Laws.byte:
  for b0: N.Category
  for b1: N.Category
  for b2: N.Category
  for b3: N.Category
  for b4: N.Category
  for b5: N.Category
  for b6: N.Category
  for b7: N.Category
  {N.polarity(byte(b0, b1, b2, b3, b4, b5, b6, b7)) ==
   byte(N.polarity(b0), N.polarity(b1), N.polarity(b2), N.polarity(b3),
        N.polarity(b4), N.polarity(b5), N.polarity(b6), N.polarity(b7)) : N.Category}

def Laws.byte(b0, b1, b2, b3, b4, b5, b6, b7):
  {==}

def is_pair(category: N.Category) -> N.Category:
  Alphabet.symbol(Alphabet.square(N.Construct{}), category)

law Laws.is_pair:
  for p: N.Category
  {is_pair(N.polarity(p)) == is_pair(p) : N.Category}

def Laws.is_pair(p):
  match p:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{a, b}:
      %Alphabet.Laws.bit(a) : {is_pair(N.polarity(p)) == Boolean.both(_, Alphabet.bit(b)) : N.Category}
      %Alphabet.Laws.bit(b) : {is_pair(N.polarity(p)) == Boolean.both(Alphabet.bit(N.polarity(a)), _) : N.Category}
      {==}
    case N.Sequence{_, _}: {==}

def is_nibble(category: N.Category) -> N.Category:
  Alphabet.symbol(Alphabet.square(Alphabet.square(N.Construct{})), category)

law Laws.is_nibble:
  for n: N.Category
  {is_nibble(N.polarity(n)) == is_nibble(n) : N.Category}

def Laws.is_nibble(n):
  match n:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{hi, lo}:
      %Laws.is_pair(hi) : {is_nibble(N.polarity(n)) == Boolean.both(_, is_pair(lo)) : N.Category}
      %Laws.is_pair(lo) : {is_nibble(N.polarity(n)) == Boolean.both(is_pair(N.polarity(hi)), _) : N.Category}
      {==}
    case N.Sequence{_, _}: {==}

def alphabet() -> N.Category:
  Alphabet.square(Alphabet.square(Alphabet.square(N.Construct{})))

law Laws.alphabet:
  {alphabet() == byte(N.Construct{}, N.Construct{}, N.Construct{}, N.Construct{},
                      N.Construct{}, N.Construct{}, N.Construct{}, N.Construct{}) : N.Category}

def Laws.alphabet():
  {==}

def is_byte(category: N.Category) -> N.Category:
  Alphabet.symbol(alphabet(), category)

law Laws.is_byte:
  for b: N.Category
  {is_byte(N.polarity(b)) == is_byte(b) : N.Category}

def Laws.is_byte(b):
  match b:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{hi, lo}:
      %Laws.is_nibble(hi) : {is_byte(N.polarity(b)) == Boolean.both(_, is_nibble(lo)) : N.Category}
      %Laws.is_nibble(lo) : {is_byte(N.polarity(b)) == Boolean.both(is_nibble(N.polarity(hi)), _) : N.Category}
      {==}
    case N.Sequence{_, _}: {==}

def invert(b: N.Category) -> N.Category:
  N.polarity(b)

law Laws.invert:
  for b: N.Category
  {invert(invert(b)) == b : N.Category}

def Laws.invert(b):
  N.Laws.polarity(b)

def equal(+a: N.Category, +b: N.Category) -> N.Category:
  Boolean.both(Equality.equal(a, b), Boolean.both(is_byte(a), is_byte(b)))

law Laws.equal:
  for +a: N.Category
  for +b: N.Category
  {equal(a, b) == equal(b, a) : N.Category}

def Laws.equal(a, b):
  %Equality.Laws.equal_symmetric(a, b) :
    {equal(a, b) == Boolean.both(_, Boolean.both(is_byte(b), is_byte(a))) : N.Category}
  %Boolean.Laws.both(is_byte(a), is_byte(b)) :
    {equal(a, b) == Boolean.both(Equality.equal(a, b), _) : N.Category}
  {==}

def width() -> N.Category:
  Alphabet.binary_width(alphabet())

law Laws.width:
  {width() == N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{N.Construct{}}}}}}}}} : N.Category}

def Laws.width():
  {==}

def to_quaternion(byte: N.Category) -> N.Category:
  match byte:
    case N.Parallel{N.Parallel{a, b}, N.Parallel{c, d}}:
      Q.quaternion(Binary.bipolar(a), Binary.bipolar(b), Binary.bipolar(c), Binary.bipolar(d))
    case _: N.Refute{}

law Laws.to_quaternion:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  {to_quaternion(N.Parallel{N.Parallel{a, b}, N.Parallel{c, d}}) ==
   Q.quaternion(Binary.bipolar(a), Binary.bipolar(b), Binary.bipolar(c), Binary.bipolar(d)) : N.Category}

def Laws.to_quaternion(a, b, c, d):
  {==}

def from_quaternion(q: N.Category) -> N.Category:
  match q:
    case N.Parallel{N.Parallel{a, b}, N.Parallel{c, d}}:
      N.Parallel{N.Parallel{Binary.from_bipolar(a), Binary.from_bipolar(b)}, N.Parallel{Binary.from_bipolar(c), Binary.from_bipolar(d)}}
    case _: N.Refute{}

law Laws.from_quaternion:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  {from_quaternion(to_quaternion(N.Parallel{N.Parallel{a, b}, N.Parallel{c, d}})) ==
   N.Parallel{N.Parallel{Binary.from_bipolar(Binary.bipolar(a)), Binary.from_bipolar(Binary.bipolar(b))},
              N.Parallel{Binary.from_bipolar(Binary.bipolar(c)), Binary.from_bipolar(Binary.bipolar(d))}} : N.Category}

def Laws.from_quaternion(a, b, c, d):
  {==}
