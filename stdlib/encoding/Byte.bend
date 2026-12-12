import ../N.bend as N
import ../logic/Boolean.bend as Boolean
import ./Alphabet.bend as Alphabet

def bit(category: N.Category) -> N.Category:
  Alphabet.symbol(N.Construct{}, category)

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
      %Laws.bit(a) : {is_pair(N.polarity(p)) == Boolean.both(_, bit(b)) : N.Category}
      %Laws.bit(b) : {is_pair(N.polarity(p)) == Boolean.both(bit(N.polarity(a)), _) : N.Category}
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

def equal(a: N.Category, b: N.Category) -> N.Category:
  match a b:
    case N.Construct{} N.Construct{}:
      N.Construct{}
    case N.Refute{} N.Refute{}:
      N.Construct{}
    case N.Parallel{a0, a1} N.Parallel{b0, b1}:
      Boolean.both(equal(a0, b0), equal(a1, b1))
    case _ _:
      N.Refute{}

law Laws.equal:
  for a: N.Category
  for b: N.Category
  {equal(a, b) == equal(b, a) : N.Category}

def Laws.equal(a, b):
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
    case N.Pile{_} N.Construct{}: {==}
    case N.Pile{_} N.Refute{}: {==}
    case N.Pile{_} N.Pile{_}: {==}
    case N.Pile{_} N.Tick{_}: {==}
    case N.Pile{_} N.Parallel{_, _}: {==}
    case N.Pile{_} N.Sequence{_, _}: {==}
    case N.Tick{_} N.Construct{}: {==}
    case N.Tick{_} N.Refute{}: {==}
    case N.Tick{_} N.Pile{_}: {==}
    case N.Tick{_} N.Tick{_}: {==}
    case N.Tick{_} N.Parallel{_, _}: {==}
    case N.Tick{_} N.Sequence{_, _}: {==}
    case N.Parallel{_, _} N.Construct{}: {==}
    case N.Parallel{_, _} N.Refute{}: {==}
    case N.Parallel{_, _} N.Pile{_}: {==}
    case N.Parallel{_, _} N.Tick{_}: {==}
    case N.Parallel{a0, a1} N.Parallel{b0, b1}:
      %Laws.equal(a0, b0) : {equal(a, b) == Boolean.both(_, equal(b1, a1)) : N.Category}
      %Laws.equal(a1, b1) : {equal(a, b) == Boolean.both(equal(a0, b0), _) : N.Category}
      {==}
    case N.Parallel{_, _} N.Sequence{_, _}: {==}
    case N.Sequence{_, _} N.Construct{}: {==}
    case N.Sequence{_, _} N.Refute{}: {==}
    case N.Sequence{_, _} N.Pile{_}: {==}
    case N.Sequence{_, _} N.Tick{_}: {==}
    case N.Sequence{_, _} N.Parallel{_, _}: {==}
    case N.Sequence{_, _} N.Sequence{_, _}: {==}

def width() -> N.Category:
  N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{N.Construct{}}}}}}}}}

law Laws.width:
  {width() == N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{N.Construct{}}}}}}}}} : N.Category}

def Laws.width():
  {==}
