import ../algebra/Arithmetic.bend as A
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

law Laws.byte_roundtrip:
  for x: N.Category
  for +valid: {is_byte(x) == N.Construct{} : N.Category}
  {from_quaternion(to_quaternion(x)) == x : N.Category}

def Laws.byte_roundtrip(x, valid):
  match x:
    case N.Parallel{N.Parallel{+a, +b}, N.Parallel{+c, +d}}:
      %Binary.Laws.decode_encoded(a, Boolean.Laws.left(is_pair(a), is_pair(b),
        Boolean.Laws.left(is_nibble(N.Parallel{a, b}), is_nibble(N.Parallel{c, d}), valid))) :
        {from_quaternion(to_quaternion(x)) == N.Parallel{N.Parallel{_, b}, N.Parallel{c, d}} : N.Category}
      %Binary.Laws.decode_encoded(b, Boolean.Laws.right(is_pair(a), is_pair(b),
        Boolean.Laws.left(is_nibble(N.Parallel{a, b}), is_nibble(N.Parallel{c, d}), valid))) :
        {from_quaternion(to_quaternion(x)) == N.Parallel{N.Parallel{Binary.from_bipolar(Binary.bipolar(a)), _}, N.Parallel{c, d}} : N.Category}
      %Binary.Laws.decode_encoded(c, Boolean.Laws.left(is_pair(c), is_pair(d),
        Boolean.Laws.right(is_nibble(N.Parallel{a, b}), is_nibble(N.Parallel{c, d}), valid))) :
        {from_quaternion(to_quaternion(x)) == N.Parallel{N.Parallel{Binary.from_bipolar(Binary.bipolar(a)), Binary.from_bipolar(Binary.bipolar(b))}, N.Parallel{_, d}} : N.Category}
      %Binary.Laws.decode_encoded(d, Boolean.Laws.right(is_pair(c), is_pair(d),
        Boolean.Laws.right(is_nibble(N.Parallel{a, b}), is_nibble(N.Parallel{c, d}), valid))) :
        {from_quaternion(to_quaternion(x)) == N.Parallel{N.Parallel{Binary.from_bipolar(Binary.bipolar(a)), Binary.from_bipolar(Binary.bipolar(b))}, N.Parallel{Binary.from_bipolar(Binary.bipolar(c)), _}} : N.Category}
      {==}
    case N.Construct{}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, valid)
    case N.Refute{}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, valid)
    case N.Pile{_}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, valid)
    case N.Tick{_}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, valid)
    case N.Parallel{N.Construct{}, _}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, valid)
    case N.Parallel{N.Refute{}, _}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, valid)
    case N.Parallel{N.Pile{_}, _}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, valid)
    case N.Parallel{N.Tick{_}, _}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, valid)
    case N.Parallel{N.Sequence{_, _}, _}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, valid)
    case N.Parallel{N.Parallel{a, b}, N.Construct{}}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, Boolean.Laws.right(is_nibble(N.Parallel{a, b}), N.Refute{}, valid))
    case N.Parallel{N.Parallel{a, b}, N.Refute{}}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, Boolean.Laws.right(is_nibble(N.Parallel{a, b}), N.Refute{}, valid))
    case N.Parallel{N.Parallel{a, b}, N.Pile{_}}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, Boolean.Laws.right(is_nibble(N.Parallel{a, b}), N.Refute{}, valid))
    case N.Parallel{N.Parallel{a, b}, N.Tick{_}}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, Boolean.Laws.right(is_nibble(N.Parallel{a, b}), N.Refute{}, valid))
    case N.Parallel{N.Parallel{a, b}, N.Sequence{_, _}}: Equality.Laws.contradiction(from_quaternion(to_quaternion(x)), x, Boolean.Laws.right(is_nibble(N.Parallel{a, b}), N.Refute{}, valid))

law Laws.quaternion_roundtrip:
  for x: N.Category
  for +valid: {is_byte(from_quaternion(x)) == N.Construct{} : N.Category}
  {to_quaternion(from_quaternion(x)) == x : N.Category}

def Laws.quaternion_roundtrip(x, valid):
  match x:
    case N.Parallel{N.Parallel{+a, +b}, N.Parallel{+c, +d}}:
      %Binary.Laws.encode_decoded(a, Boolean.Laws.left(is_pair(Binary.from_bipolar(a)), is_pair(Binary.from_bipolar(b)),
        Boolean.Laws.left(is_nibble(N.Parallel{Binary.from_bipolar(a), Binary.from_bipolar(b)}), is_nibble(N.Parallel{Binary.from_bipolar(c), Binary.from_bipolar(d)}), valid))) :
        {to_quaternion(from_quaternion(x)) == N.Parallel{N.Parallel{_, b}, N.Parallel{c, d}} : N.Category}
      %Binary.Laws.encode_decoded(b, Boolean.Laws.right(is_pair(Binary.from_bipolar(a)), is_pair(Binary.from_bipolar(b)),
        Boolean.Laws.left(is_nibble(N.Parallel{Binary.from_bipolar(a), Binary.from_bipolar(b)}), is_nibble(N.Parallel{Binary.from_bipolar(c), Binary.from_bipolar(d)}), valid))) :
        {to_quaternion(from_quaternion(x)) == N.Parallel{N.Parallel{Binary.bipolar(Binary.from_bipolar(a)), _}, N.Parallel{c, d}} : N.Category}
      %Binary.Laws.encode_decoded(c, Boolean.Laws.left(is_pair(Binary.from_bipolar(c)), is_pair(Binary.from_bipolar(d)),
        Boolean.Laws.right(is_nibble(N.Parallel{Binary.from_bipolar(a), Binary.from_bipolar(b)}), is_nibble(N.Parallel{Binary.from_bipolar(c), Binary.from_bipolar(d)}), valid))) :
        {to_quaternion(from_quaternion(x)) == N.Parallel{N.Parallel{Binary.bipolar(Binary.from_bipolar(a)), Binary.bipolar(Binary.from_bipolar(b))}, N.Parallel{_, d}} : N.Category}
      %Binary.Laws.encode_decoded(d, Boolean.Laws.right(is_pair(Binary.from_bipolar(c)), is_pair(Binary.from_bipolar(d)),
        Boolean.Laws.right(is_nibble(N.Parallel{Binary.from_bipolar(a), Binary.from_bipolar(b)}), is_nibble(N.Parallel{Binary.from_bipolar(c), Binary.from_bipolar(d)}), valid))) :
        {to_quaternion(from_quaternion(x)) == N.Parallel{N.Parallel{Binary.bipolar(Binary.from_bipolar(a)), Binary.bipolar(Binary.from_bipolar(b))}, N.Parallel{Binary.bipolar(Binary.from_bipolar(c)), _}} : N.Category}
      {==}
    case N.Construct{}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)
    case N.Refute{}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)
    case N.Pile{_}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)
    case N.Tick{_}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)
    case N.Parallel{N.Construct{}, _}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)
    case N.Parallel{N.Refute{}, _}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)
    case N.Parallel{N.Pile{_}, _}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)
    case N.Parallel{N.Tick{_}, _}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)
    case N.Parallel{N.Sequence{_, _}, _}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)
    case N.Parallel{N.Parallel{_, _}, N.Construct{}}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)
    case N.Parallel{N.Parallel{_, _}, N.Refute{}}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)
    case N.Parallel{N.Parallel{_, _}, N.Pile{_}}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)
    case N.Parallel{N.Parallel{_, _}, N.Tick{_}}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)
    case N.Parallel{N.Parallel{_, _}, N.Sequence{_, _}}: Equality.Laws.contradiction(to_quaternion(from_quaternion(x)), x, valid)


law Laws.equal_reflect:
  for +x: N.Category
  for +y: N.Category
  for same: {equal(x, y) == N.Construct{} : N.Category}
  {x == y : N.Category}

def Laws.equal_reflect(x, y, same):
  Equality.Laws.reflect(x, y, Boolean.Laws.left(Equality.equal(x, y), Boolean.both(is_byte(x), is_byte(y)), same))

law Laws.equal_self:
  for x: N.Category
  for +valid: {is_byte(x) == N.Construct{} : N.Category}
  {equal(x, x) == N.Construct{} : N.Category}

def Laws.equal_self(x, valid):
  %Equality.Laws.equal(x) : {equal(x, x) == Boolean.both(_, Boolean.both(N.Construct{}, N.Construct{})) : N.Category}
  %valid : {equal(x, x) == Boolean.both(Equality.equal(x, x), Boolean.both(_, N.Construct{})) : N.Category}
  %valid : {equal(x, x) == Boolean.both(Equality.equal(x, x), Boolean.both(is_byte(x), _)) : N.Category}
  {==}

law Laws.equal_valid:
  for +x: N.Category
  for +y: N.Category
  for same: {equal(x, y) == N.Construct{} : N.Category}
  {is_byte(x) == N.Construct{} : N.Category}

def Laws.equal_valid(x, y, same):
  Boolean.Laws.left(is_byte(x), is_byte(y),
    Boolean.Laws.right(Equality.equal(x, y), Boolean.both(is_byte(x), is_byte(y)), same))

law Laws.invert_quaternion:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  {to_quaternion(invert(N.Parallel{N.Parallel{a, b}, N.Parallel{c, d}})) ==
   Q.quaternion(A.negate(Binary.bipolar(a)), A.negate(Binary.bipolar(b)),
                A.negate(Binary.bipolar(c)), A.negate(Binary.bipolar(d))) : N.Category}

def Laws.invert_quaternion(a, b, c, d):
  %Binary.Laws.bipolar(a) :
    {to_quaternion(invert(N.Parallel{N.Parallel{a, b}, N.Parallel{c, d}})) ==
     Q.quaternion(_, A.negate(Binary.bipolar(b)), A.negate(Binary.bipolar(c)), A.negate(Binary.bipolar(d))) : N.Category}
  %Binary.Laws.bipolar(b) :
    {to_quaternion(invert(N.Parallel{N.Parallel{a, b}, N.Parallel{c, d}})) ==
     Q.quaternion(Binary.bipolar(N.polarity(a)), _, A.negate(Binary.bipolar(c)), A.negate(Binary.bipolar(d))) : N.Category}
  %Binary.Laws.bipolar(c) :
    {to_quaternion(invert(N.Parallel{N.Parallel{a, b}, N.Parallel{c, d}})) ==
     Q.quaternion(Binary.bipolar(N.polarity(a)), Binary.bipolar(N.polarity(b)), _, A.negate(Binary.bipolar(d))) : N.Category}
  %Binary.Laws.bipolar(d) :
    {to_quaternion(invert(N.Parallel{N.Parallel{a, b}, N.Parallel{c, d}})) ==
     Q.quaternion(Binary.bipolar(N.polarity(a)), Binary.bipolar(N.polarity(b)), Binary.bipolar(N.polarity(c)), _) : N.Category}
  {==}

law Laws.pair_cases:
  for -f: N.Category -> N.Category
  for -g: N.Category -> N.Category
  for p: N.Category
  for valid: {is_pair(p) == N.Construct{} : N.Category}
  for rr: {f(N.Parallel{N.Refute{}, N.Refute{}}) == g(N.Parallel{N.Refute{}, N.Refute{}}) : N.Category}
  for cr: {f(N.Parallel{N.Construct{}, N.Refute{}}) == g(N.Parallel{N.Construct{}, N.Refute{}}) : N.Category}
  for rc: {f(N.Parallel{N.Refute{}, N.Construct{}}) == g(N.Parallel{N.Refute{}, N.Construct{}}) : N.Category}
  for cc: {f(N.Parallel{N.Construct{}, N.Construct{}}) ==
    g(N.Parallel{N.Construct{}, N.Construct{}}) : N.Category}
  {f(p) == g(p) : N.Category}

def Laws.pair_cases(f, g, p, valid, rr, cr, rc, cc):
  match p:
    case N.Parallel{a, b}:
      match a b:
        case N.Construct{} N.Construct{}: cc
        case N.Construct{} N.Refute{}: cr
        case N.Refute{} N.Construct{}: rc
        case N.Refute{} N.Refute{}: rr
        case N.Construct{} N.Pile{_}: Equality.Laws.contradiction(f(p), g(p), valid)
        case N.Construct{} N.Tick{_}: Equality.Laws.contradiction(f(p), g(p), valid)
        case N.Construct{} N.Parallel{_, _}: Equality.Laws.contradiction(f(p), g(p), valid)
        case N.Construct{} N.Sequence{_, _}: Equality.Laws.contradiction(f(p), g(p), valid)
        case N.Refute{} N.Pile{_}: Equality.Laws.contradiction(f(p), g(p), valid)
        case N.Refute{} N.Tick{_}: Equality.Laws.contradiction(f(p), g(p), valid)
        case N.Refute{} N.Parallel{_, _}: Equality.Laws.contradiction(f(p), g(p), valid)
        case N.Refute{} N.Sequence{_, _}: Equality.Laws.contradiction(f(p), g(p), valid)
        case N.Pile{_} _: Equality.Laws.contradiction(f(p), g(p), valid)
        case N.Tick{_} _: Equality.Laws.contradiction(f(p), g(p), valid)
        case N.Parallel{_, _} _: Equality.Laws.contradiction(f(p), g(p), valid)
        case N.Sequence{_, _} _: Equality.Laws.contradiction(f(p), g(p), valid)
    case N.Construct{}: Equality.Laws.contradiction(f(p), g(p), valid)
    case N.Refute{}: Equality.Laws.contradiction(f(p), g(p), valid)
    case N.Pile{_}: Equality.Laws.contradiction(f(p), g(p), valid)
    case N.Tick{_}: Equality.Laws.contradiction(f(p), g(p), valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(f(p), g(p), valid)

law Laws.byte_cases:
  for -f: N.Category -> N.Category
  for -g: N.Category -> N.Category
  for +byte: N.Category
  for +valid: {is_byte(byte) == N.Construct{} : N.Category}
  for branch: (@a: N.Category ->
    @b: N.Category ->
    @c: N.Category ->
    @d: N.Category ->
    @va: {is_pair(a) == N.Construct{} : N.Category} ->
    @vb: {is_pair(b) == N.Construct{} : N.Category} ->
    @vc: {is_pair(c) == N.Construct{} : N.Category} ->
    @vd: {is_pair(d) == N.Construct{} : N.Category} ->
    {f(Q.quaternion(a, b, c, d)) == g(Q.quaternion(a, b, c, d)) : N.Category})
  {f(byte) == g(byte) : N.Category}

def Laws.byte_cases(f, g, byte, valid, branch):
  match byte:
    case N.Parallel{left, right}:
      match left:
        case N.Parallel{a, b}:
          match right:
            case N.Parallel{c, d}:
              +left_ok = Boolean.Laws.left(is_nibble(left), is_nibble(right), valid)
              +right_ok = Boolean.Laws.right(is_nibble(left), is_nibble(right), valid)
              branch(a, b, c, d,
                Boolean.Laws.left(is_pair(a), is_pair(b), left_ok),
                Boolean.Laws.right(is_pair(a), is_pair(b), left_ok),
                Boolean.Laws.left(is_pair(c), is_pair(d), right_ok),
                Boolean.Laws.right(is_pair(c), is_pair(d), right_ok))
            case N.Construct{}: Equality.Laws.contradiction(f(byte), g(byte),
              Boolean.Laws.right(is_nibble(left), is_nibble(right), valid))
            case N.Refute{}: Equality.Laws.contradiction(f(byte), g(byte),
              Boolean.Laws.right(is_nibble(left), is_nibble(right), valid))
            case N.Pile{_}: Equality.Laws.contradiction(f(byte), g(byte),
              Boolean.Laws.right(is_nibble(left), is_nibble(right), valid))
            case N.Tick{_}: Equality.Laws.contradiction(f(byte), g(byte),
              Boolean.Laws.right(is_nibble(left), is_nibble(right), valid))
            case N.Sequence{_, _}: Equality.Laws.contradiction(f(byte), g(byte),
              Boolean.Laws.right(is_nibble(left), is_nibble(right), valid))
        case N.Construct{}: Equality.Laws.contradiction(f(byte), g(byte),
          Boolean.Laws.left(is_nibble(left), is_nibble(right), valid))
        case N.Refute{}: Equality.Laws.contradiction(f(byte), g(byte),
          Boolean.Laws.left(is_nibble(left), is_nibble(right), valid))
        case N.Pile{_}: Equality.Laws.contradiction(f(byte), g(byte),
          Boolean.Laws.left(is_nibble(left), is_nibble(right), valid))
        case N.Tick{_}: Equality.Laws.contradiction(f(byte), g(byte),
          Boolean.Laws.left(is_nibble(left), is_nibble(right), valid))
        case N.Sequence{_, _}: Equality.Laws.contradiction(f(byte), g(byte),
          Boolean.Laws.left(is_nibble(left), is_nibble(right), valid))
    case N.Construct{}: Equality.Laws.contradiction(f(byte), g(byte), valid)
    case N.Refute{}: Equality.Laws.contradiction(f(byte), g(byte), valid)
    case N.Pile{_}: Equality.Laws.contradiction(f(byte), g(byte), valid)
    case N.Tick{_}: Equality.Laws.contradiction(f(byte), g(byte), valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(f(byte), g(byte), valid)

law Laws.invert_pair:
  for p: N.Category
  for valid: {is_pair(p) == N.Construct{} : N.Category}
  {is_pair(N.polarity(p)) == N.Construct{} : N.Category}

def Laws.invert_pair(p, valid):
  Equality.Laws.transitive(is_pair(N.polarity(p)), is_pair(p), N.Construct{}, Laws.is_pair(p), valid)
