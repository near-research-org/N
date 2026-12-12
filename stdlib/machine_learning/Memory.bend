import ../N.bend as N
import ../algebra/Quaternion.bend as Q
import ../logic/Boolean.bend as Boolean
import ../logic/Equality.bend as Equality
import ../algebra/Arithmetic.bend as A
import ../encoding/Byte.bend as Byte
import ../encoding/Binary.bend as Binary
import ../encoding/Alphabet.bend as Alphabet
import ../collections/Pair.bend as Pair
import ../numbers/Integer.bend as Z

def observe(+state: N.Category, +key: N.Category, +value: N.Category) -> N.Category:
  +predicted = Q.multiply(state, key)
  error = Q.subtract(value, predicted)
  corrected = Q.add(state, Q.multiply(error, Q.conjugate(key)))
  Boolean.choose(Equality.equal(predicted, value), state,
    Boolean.choose(Q.unit(key), corrected, state))

law Laws.observe:
  for +state: N.Category
  for +key: N.Category
  {observe(state, key, Q.multiply(state, key)) == state : N.Category}

def Laws.observe(state, key):
  %Equality.Laws.equal(Q.multiply(state, key)) :
    {observe(state, key, Q.multiply(state, key)) ==
     Boolean.choose(_, state, Boolean.choose(Q.unit(key),
       Q.add(state, Q.multiply(Q.subtract(Q.multiply(state, key), Q.multiply(state, key)),
                               Q.conjugate(key))), state)) : N.Category}
  {==}

law Laws.nonunit:
  for +state: N.Category
  for +key: N.Category
  for +value: N.Category
  for invalid: {Q.unit(key) == N.Refute{} : N.Category}
  {observe(state, key, value) == state : N.Category}

def Laws.nonunit(state, key, value, invalid):
  +predicted = Q.multiply(state, key)
  %Boolean.Laws.idempotent(Equality.equal(predicted, value), state) :
    {observe(state, key, value) == _ : N.Category}
  %invalid :
    {observe(state, key, value) ==
     Boolean.choose(Equality.equal(predicted, value), state,
       Boolean.choose(_, Q.add(state, Q.multiply(Q.subtract(value, predicted), Q.conjugate(key))), state)) : N.Category}
  {==}

def key(sign: N.Category) -> N.Category:
  +zero = Z.difference(N.Construct{}, N.Construct{})
  +one = Z.difference(N.Tick{N.Construct{}}, N.Construct{})
  Q.quaternion(zero, Boolean.choose(sign, one, A.negate(one)), zero, zero)

law Laws.key:
  for +sign: N.Category
  for valid: {Alphabet.bit(sign) == N.Construct{} : N.Category}
  {Q.conjugate(key(sign)) == key(N.polarity(sign)) : N.Category}

def Laws.key(sign, valid):
  match sign:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: Equality.Laws.contradiction(Q.conjugate(key(sign)), key(N.polarity(sign)), valid)
    case N.Tick{_}: Equality.Laws.contradiction(Q.conjugate(key(sign)), key(N.polarity(sign)), valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(Q.conjugate(key(sign)), key(N.polarity(sign)), valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(Q.conjugate(key(sign)), key(N.polarity(sign)), valid)

law Laws.key_unit:
  for sign: N.Category
  {Q.unit(key(sign)) == N.Construct{} : N.Category}

def Laws.key_unit(sign):
  match sign:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

def read(state: N.Category, sign: N.Category) -> N.Category:
  Byte.from_quaternion(Q.multiply(state, key(sign)))

law Laws.read:
  for +state: N.Category
  for +sign: N.Category
  {read(observe(state, key(sign), Q.multiply(state, key(sign))), sign) == read(state, sign) : N.Category}

def Laws.read(state, sign):
  %Laws.observe(state, key(sign)) :
    {read(observe(state, key(sign), Q.multiply(state, key(sign))), sign) == read(_, sign) : N.Category}
  {==}

def write(previous: N.Category, sign: N.Category, byte: N.Category) -> N.Category:
  match previous:
    case N.Refute{}:
      +zero = Z.difference(N.Construct{}, N.Construct{})
      observe(Q.quaternion(zero, zero, zero, zero), key(sign), Byte.to_quaternion(byte))
    case _: observe(previous, key(sign), Byte.to_quaternion(byte))

law Laws.annihilate:
  for +a: N.Category
  for +va: {Byte.is_pair(a) == N.Construct{} : N.Category}
  {A.integer_multiply(Binary.bipolar(a), Z.difference(N.Construct{}, N.Construct{})) ==
    Z.difference(N.Construct{}, N.Construct{}) : N.Category}

def Laws.annihilate(a, va):
  +zero = Z.difference(N.Construct{}, N.Construct{})
  Byte.Laws.pair_cases(p => A.integer_multiply(Binary.bipolar(p), zero), p => zero, a, va, {==}, {==}, {==}, {==})

law Laws.rotate_positive:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +va: {Byte.is_pair(a) == N.Construct{} : N.Category}
  for +vb: {Byte.is_pair(b) == N.Construct{} : N.Category}
  for +vc: {Byte.is_pair(c) == N.Construct{} : N.Category}
  for +vd: {Byte.is_pair(d) == N.Construct{} : N.Category}
  {Q.multiply(Byte.to_quaternion(Q.quaternion(a, b, c, d)), key(N.Construct{})) ==
    Byte.to_quaternion(Q.quaternion(N.polarity(b), a, d, N.polarity(c))) : N.Category}

def Laws.rotate_positive(a, b, c, d, va, vb, vc, vd):
  +zero = Z.difference(N.Construct{}, N.Construct{})
  +factor = Z.difference(N.Tick{N.Construct{}}, N.Construct{})
  +af = A.integer_multiply(Binary.bipolar(a), factor)
  +bf = A.integer_multiply(Binary.bipolar(b), factor)
  +cf = A.integer_multiply(Binary.bipolar(c), factor)
  +df = A.integer_multiply(Binary.bipolar(d), factor)
  reduce = Equality.Laws.map4(+w => +x => +y => +z => Q.quaternion(
      A.integer_subtract(A.integer_subtract(w, bf), A.integer_add(y, z)),
      A.integer_add(A.integer_add(af, x), A.integer_subtract(y, z)),
      A.integer_add(A.integer_add(w, y), A.integer_subtract(df, x)),
      A.integer_add(A.integer_add(w, z), A.integer_subtract(x, cf))),
    A.integer_multiply(Binary.bipolar(a), zero),
      A.integer_multiply(Binary.bipolar(b), zero),
      A.integer_multiply(Binary.bipolar(c), zero),
      A.integer_multiply(Binary.bipolar(d), zero),
    zero, zero, zero, zero,
    Laws.annihilate(a, va),
    Laws.annihilate(b, vb),
    Laws.annihilate(c, vc),
    Laws.annihilate(d, vd))
  Equality.Laws.transitive(Q.multiply(Byte.to_quaternion(Q.quaternion(a, b, c, d)), key(N.Construct{})),
    Q.quaternion(A.integer_subtract(A.integer_subtract(zero, bf), zero),
      A.integer_add(A.integer_add(af, zero), zero),
      A.integer_add(zero, A.integer_subtract(df, zero)),
      A.integer_add(zero, A.integer_subtract(zero, cf))),
    Byte.to_quaternion(Q.quaternion(N.polarity(b), a, d, N.polarity(c))), reduce,
    Equality.Laws.map4(Q.quaternion,
    A.integer_subtract(A.integer_subtract(zero, bf), zero),
      A.integer_add(A.integer_add(af, zero), zero),
      A.integer_add(zero, A.integer_subtract(df, zero)),
      A.integer_add(zero, A.integer_subtract(zero, cf)),
    Binary.bipolar(N.polarity(b)), Binary.bipolar(a), Binary.bipolar(d), Binary.bipolar(N.polarity(c)),
    Byte.Laws.pair_cases(p => A.integer_subtract(A.integer_subtract(zero, A.integer_multiply(Binary.bipolar(p), factor)), zero),
      p => Binary.bipolar(N.polarity(p)), b, vb, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => A.integer_add(A.integer_add(A.integer_multiply(Binary.bipolar(p), factor), zero), zero),
      p => Binary.bipolar(p), a, va, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => A.integer_add(zero, A.integer_subtract(A.integer_multiply(Binary.bipolar(p), factor), zero)),
      p => Binary.bipolar(p), d, vd, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => A.integer_add(zero, A.integer_subtract(zero, A.integer_multiply(Binary.bipolar(p), factor))),
      p => Binary.bipolar(N.polarity(p)), c, vc, {==}, {==}, {==}, {==})))

law Laws.rotate_negative:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +va: {Byte.is_pair(a) == N.Construct{} : N.Category}
  for +vb: {Byte.is_pair(b) == N.Construct{} : N.Category}
  for +vc: {Byte.is_pair(c) == N.Construct{} : N.Category}
  for +vd: {Byte.is_pair(d) == N.Construct{} : N.Category}
  {Q.multiply(Byte.to_quaternion(Q.quaternion(a, b, c, d)), key(N.Refute{})) ==
    Byte.to_quaternion(Q.quaternion(b, N.polarity(a), N.polarity(d), c)) : N.Category}

def Laws.rotate_negative(a, b, c, d, va, vb, vc, vd):
  +zero = Z.difference(N.Construct{}, N.Construct{})
  +factor = A.negate(Z.difference(N.Tick{N.Construct{}}, N.Construct{}))
  +af = A.integer_multiply(Binary.bipolar(a), factor)
  +bf = A.integer_multiply(Binary.bipolar(b), factor)
  +cf = A.integer_multiply(Binary.bipolar(c), factor)
  +df = A.integer_multiply(Binary.bipolar(d), factor)
  reduce = Equality.Laws.map4(+w => +x => +y => +z => Q.quaternion(
      A.integer_subtract(A.integer_subtract(w, bf), A.integer_add(y, z)),
      A.integer_add(A.integer_add(af, x), A.integer_subtract(y, z)),
      A.integer_add(A.integer_add(w, y), A.integer_subtract(df, x)),
      A.integer_add(A.integer_add(w, z), A.integer_subtract(x, cf))),
    A.integer_multiply(Binary.bipolar(a), zero),
      A.integer_multiply(Binary.bipolar(b), zero),
      A.integer_multiply(Binary.bipolar(c), zero),
      A.integer_multiply(Binary.bipolar(d), zero),
    zero, zero, zero, zero,
    Laws.annihilate(a, va),
    Laws.annihilate(b, vb),
    Laws.annihilate(c, vc),
    Laws.annihilate(d, vd))
  Equality.Laws.transitive(Q.multiply(Byte.to_quaternion(Q.quaternion(a, b, c, d)), key(N.Refute{})),
    Q.quaternion(A.integer_subtract(A.integer_subtract(zero, bf), zero),
      A.integer_add(A.integer_add(af, zero), zero),
      A.integer_add(zero, A.integer_subtract(df, zero)),
      A.integer_add(zero, A.integer_subtract(zero, cf))),
    Byte.to_quaternion(Q.quaternion(b, N.polarity(a), N.polarity(d), c)), reduce,
    Equality.Laws.map4(Q.quaternion,
    A.integer_subtract(A.integer_subtract(zero, bf), zero),
      A.integer_add(A.integer_add(af, zero), zero),
      A.integer_add(zero, A.integer_subtract(df, zero)),
      A.integer_add(zero, A.integer_subtract(zero, cf)),
    Binary.bipolar(b), Binary.bipolar(N.polarity(a)), Binary.bipolar(N.polarity(d)), Binary.bipolar(c),
    Byte.Laws.pair_cases(p => A.integer_subtract(A.integer_subtract(zero, A.integer_multiply(Binary.bipolar(p), factor)), zero),
      p => Binary.bipolar(p), b, vb, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => A.integer_add(A.integer_add(A.integer_multiply(Binary.bipolar(p), factor), zero), zero),
      p => Binary.bipolar(N.polarity(p)), a, va, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => A.integer_add(zero, A.integer_subtract(A.integer_multiply(Binary.bipolar(p), factor), zero)),
      p => Binary.bipolar(N.polarity(p)), d, vd, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => A.integer_add(zero, A.integer_subtract(zero, A.integer_multiply(Binary.bipolar(p), factor))),
      p => Binary.bipolar(p), c, vc, {==}, {==}, {==}, {==})))

law Laws.subtract_zero:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +va: {Byte.is_pair(a) == N.Construct{} : N.Category}
  for +vb: {Byte.is_pair(b) == N.Construct{} : N.Category}
  for +vc: {Byte.is_pair(c) == N.Construct{} : N.Category}
  for +vd: {Byte.is_pair(d) == N.Construct{} : N.Category}
  {Q.subtract(Byte.to_quaternion(Q.quaternion(a, b, c, d)), Q.quaternion(
      Z.difference(N.Construct{}, N.Construct{}), Z.difference(N.Construct{}, N.Construct{}),
      Z.difference(N.Construct{}, N.Construct{}), Z.difference(N.Construct{}, N.Construct{}))) ==
    Byte.to_quaternion(Q.quaternion(a, b, c, d)) : N.Category}

def Laws.subtract_zero(a, b, c, d, va, vb, vc, vd):
  +zero = Z.difference(N.Construct{}, N.Construct{})
  Equality.Laws.map4(Q.quaternion,
    A.integer_subtract(Binary.bipolar(a), zero),
      A.integer_subtract(Binary.bipolar(b), zero),
      A.integer_subtract(Binary.bipolar(c), zero),
      A.integer_subtract(Binary.bipolar(d), zero),
    Binary.bipolar(a), Binary.bipolar(b), Binary.bipolar(c), Binary.bipolar(d),
    Byte.Laws.pair_cases(p => A.integer_subtract(Binary.bipolar(p), zero),
      p => Binary.bipolar(p), a, va, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => A.integer_subtract(Binary.bipolar(p), zero),
      p => Binary.bipolar(p), b, vb, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => A.integer_subtract(Binary.bipolar(p), zero),
      p => Binary.bipolar(p), c, vc, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => A.integer_subtract(Binary.bipolar(p), zero),
      p => Binary.bipolar(p), d, vd, {==}, {==}, {==}, {==}))

law Laws.add_zero:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +va: {Byte.is_pair(a) == N.Construct{} : N.Category}
  for +vb: {Byte.is_pair(b) == N.Construct{} : N.Category}
  for +vc: {Byte.is_pair(c) == N.Construct{} : N.Category}
  for +vd: {Byte.is_pair(d) == N.Construct{} : N.Category}
  {Q.add(Q.quaternion(
      Z.difference(N.Construct{}, N.Construct{}), Z.difference(N.Construct{}, N.Construct{}),
      Z.difference(N.Construct{}, N.Construct{}), Z.difference(N.Construct{}, N.Construct{})), Byte.to_quaternion(Q.quaternion(a, b, c, d))) ==
    Byte.to_quaternion(Q.quaternion(a, b, c, d)) : N.Category}

def Laws.add_zero(a, b, c, d, va, vb, vc, vd):
  +zero = Z.difference(N.Construct{}, N.Construct{})
  Equality.Laws.map4(Q.quaternion,
    A.integer_add(zero, Binary.bipolar(a)),
      A.integer_add(zero, Binary.bipolar(b)),
      A.integer_add(zero, Binary.bipolar(c)),
      A.integer_add(zero, Binary.bipolar(d)),
    Binary.bipolar(a), Binary.bipolar(b), Binary.bipolar(c), Binary.bipolar(d),
    Byte.Laws.pair_cases(p => A.integer_add(zero, Binary.bipolar(p)),
      p => Binary.bipolar(p), a, va, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => A.integer_add(zero, Binary.bipolar(p)),
      p => Binary.bipolar(p), b, vb, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => A.integer_add(zero, Binary.bipolar(p)),
      p => Binary.bipolar(p), c, vc, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => A.integer_add(zero, Binary.bipolar(p)),
      p => Binary.bipolar(p), d, vd, {==}, {==}, {==}, {==}))

law Laws.decode:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +va: {Byte.is_pair(a) == N.Construct{} : N.Category}
  for +vb: {Byte.is_pair(b) == N.Construct{} : N.Category}
  for +vc: {Byte.is_pair(c) == N.Construct{} : N.Category}
  for +vd: {Byte.is_pair(d) == N.Construct{} : N.Category}
  {Byte.from_quaternion(Byte.to_quaternion(Q.quaternion(a, b, c, d))) == Q.quaternion(a, b, c, d) : N.Category}

def Laws.decode(a, b, c, d, va, vb, vc, vd):
  Equality.Laws.map4(Q.quaternion,
    Binary.from_bipolar(Binary.bipolar(a)),
      Binary.from_bipolar(Binary.bipolar(b)),
      Binary.from_bipolar(Binary.bipolar(c)),
      Binary.from_bipolar(Binary.bipolar(d)),
    a, b, c, d,
    Byte.Laws.pair_cases(p => Binary.from_bipolar(Binary.bipolar(p)), p => p, a, va, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => Binary.from_bipolar(Binary.bipolar(p)), p => p, b, vb, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => Binary.from_bipolar(Binary.bipolar(p)), p => p, c, vc, {==}, {==}, {==}, {==}),
    Byte.Laws.pair_cases(p => Binary.from_bipolar(Binary.bipolar(p)), p => p, d, vd, {==}, {==}, {==}, {==}))

law Laws.initialize_positive:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +va: {Byte.is_pair(a) == N.Construct{} : N.Category}
  for +vb: {Byte.is_pair(b) == N.Construct{} : N.Category}
  for +vc: {Byte.is_pair(c) == N.Construct{} : N.Category}
  for +vd: {Byte.is_pair(d) == N.Construct{} : N.Category}
  {write(N.Refute{}, N.Construct{}, Q.quaternion(a, b, c, d)) ==
    Byte.to_quaternion(Q.quaternion(b, N.polarity(a), N.polarity(d), c)) : N.Category}

def Laws.initialize_positive(a, b, c, d, va, vb, vc, vd):
  +zero = Z.difference(N.Construct{}, N.Construct{})
  +empty = Q.quaternion(zero, zero, zero, zero)
  +value = Byte.to_quaternion(Q.quaternion(a, b, c, d))
  nonzero = Byte.Laws.pair_cases(p => Equality.equal(zero, Binary.bipolar(p)), p => N.Refute{}, a, va, {==}, {==}, {==}, {==})
  +na = Byte.Laws.invert_pair(a, va)
  +nd = Byte.Laws.invert_pair(d, vd)
  %Laws.add_zero(b, N.polarity(a), N.polarity(d), c, vb, na, nd, vc) :
    {write(N.Refute{}, N.Construct{}, Q.quaternion(a, b, c, d)) == _ : N.Category}
  %Laws.rotate_negative(a, b, c, d, va, vb, vc, vd) :
    {write(N.Refute{}, N.Construct{}, Q.quaternion(a, b, c, d)) == Q.add(empty, _) : N.Category}
  %Laws.subtract_zero(a, b, c, d, va, vb, vc, vd) :
    {write(N.Refute{}, N.Construct{}, Q.quaternion(a, b, c, d)) ==
      Q.add(empty, Q.multiply(_, Q.conjugate(key(N.Construct{})))) : N.Category}
  %nonzero :
    {write(N.Refute{}, N.Construct{}, Q.quaternion(a, b, c, d)) ==
     Boolean.choose(Boolean.both(Boolean.both(_, Equality.equal(zero, Binary.bipolar(b))),
       Boolean.both(Equality.equal(zero, Binary.bipolar(c)), Equality.equal(zero, Binary.bipolar(d)))),
       empty, Q.add(empty, Q.multiply(Q.subtract(value, empty), Q.conjugate(key(N.Construct{}))))) : N.Category}
  {==}

law Laws.initialize_negative:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +va: {Byte.is_pair(a) == N.Construct{} : N.Category}
  for +vb: {Byte.is_pair(b) == N.Construct{} : N.Category}
  for +vc: {Byte.is_pair(c) == N.Construct{} : N.Category}
  for +vd: {Byte.is_pair(d) == N.Construct{} : N.Category}
  {write(N.Refute{}, N.Refute{}, Q.quaternion(a, b, c, d)) ==
    Byte.to_quaternion(Q.quaternion(N.polarity(b), a, d, N.polarity(c))) : N.Category}

def Laws.initialize_negative(a, b, c, d, va, vb, vc, vd):
  +zero = Z.difference(N.Construct{}, N.Construct{})
  +empty = Q.quaternion(zero, zero, zero, zero)
  +value = Byte.to_quaternion(Q.quaternion(a, b, c, d))
  nonzero = Byte.Laws.pair_cases(p => Equality.equal(zero, Binary.bipolar(p)), p => N.Refute{}, a, va, {==}, {==}, {==}, {==})
  +nb = Byte.Laws.invert_pair(b, vb)
  +nc = Byte.Laws.invert_pair(c, vc)
  %Laws.add_zero(N.polarity(b), a, d, N.polarity(c), nb, va, vd, nc) :
    {write(N.Refute{}, N.Refute{}, Q.quaternion(a, b, c, d)) == _ : N.Category}
  %Laws.rotate_positive(a, b, c, d, va, vb, vc, vd) :
    {write(N.Refute{}, N.Refute{}, Q.quaternion(a, b, c, d)) == Q.add(empty, _) : N.Category}
  %Laws.subtract_zero(a, b, c, d, va, vb, vc, vd) :
    {write(N.Refute{}, N.Refute{}, Q.quaternion(a, b, c, d)) ==
      Q.add(empty, Q.multiply(_, Q.conjugate(key(N.Refute{})))) : N.Category}
  %nonzero :
    {write(N.Refute{}, N.Refute{}, Q.quaternion(a, b, c, d)) ==
     Boolean.choose(Boolean.both(Boolean.both(_, Equality.equal(zero, Binary.bipolar(b))),
       Boolean.both(Equality.equal(zero, Binary.bipolar(c)), Equality.equal(zero, Binary.bipolar(d)))),
       empty, Q.add(empty, Q.multiply(Q.subtract(value, empty), Q.conjugate(key(N.Refute{}))))) : N.Category}
  {==}

law Laws.write_pairs:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +va: {Byte.is_pair(a) == N.Construct{} : N.Category}
  for +vb: {Byte.is_pair(b) == N.Construct{} : N.Category}
  for +vc: {Byte.is_pair(c) == N.Construct{} : N.Category}
  for +vd: {Byte.is_pair(d) == N.Construct{} : N.Category}
  for +w: N.Category
  for +r: N.Category
  for +vw: {Alphabet.bit(w) == N.Construct{} : N.Category}
  for +vr: {Alphabet.bit(r) == N.Construct{} : N.Category}
  {read(write(N.Refute{}, w, Q.quaternion(a, b, c, d)), r) ==
    Boolean.choose(Equality.equal(w, r), Q.quaternion(a, b, c, d), N.polarity(Q.quaternion(a, b, c, d))) : N.Category}

def Laws.write_pairs(a, b, c, d, va, vb, vc, vd, w, r, vw, vr):
  +byte = Q.quaternion(a, b, c, d)
  Byte.Laws.pair_cases(
    +p => read(write(N.Refute{}, Pair.first(p), byte), Pair.second(p)),
    +p => Boolean.choose(Equality.equal(Pair.first(p), Pair.second(p)), byte, N.polarity(byte)),
    N.Parallel{w, r},
    %vw : {Byte.is_pair(N.Parallel{w, r}) == Boolean.both(_, N.Construct{}) : N.Category};
    %vr : {Byte.is_pair(N.Parallel{w, r}) == Boolean.both(Alphabet.bit(w), _) : N.Category};
    {==},
    (+actual = read(write(N.Refute{}, N.Refute{}, byte), N.Refute{});
      +nb = Byte.Laws.invert_pair(b, vb)
      +nc = Byte.Laws.invert_pair(c, vc)
      %N.Laws.polarity(b) :
        {actual == Q.quaternion(a, _, c, d) : N.Category}
      +nnb = Byte.Laws.invert_pair(N.polarity(b), nb)
      %N.Laws.polarity(c) :
        {actual == Q.quaternion(a, N.polarity(N.polarity(b)), _, d) : N.Category}
      +nnc = Byte.Laws.invert_pair(N.polarity(c), nc)
      %Laws.decode(a, N.polarity(N.polarity(b)), N.polarity(N.polarity(c)), d, va, nnb, nnc, vd) :
        {actual == _ : N.Category}
      %Laws.rotate_negative(N.polarity(b), a, d, N.polarity(c), nb, va, vd, nc) :
        {actual == Byte.from_quaternion(_) : N.Category}
      %Laws.initialize_negative(a, b, c, d, va, vb, vc, vd) :
        {actual == read(_, N.Refute{}) : N.Category}
      {==}),
    (+actual = read(write(N.Refute{}, N.Construct{}, byte), N.Refute{});
      +na = Byte.Laws.invert_pair(a, va)
      +nb = Byte.Laws.invert_pair(b, vb)
      +nc = Byte.Laws.invert_pair(c, vc)
      +nd = Byte.Laws.invert_pair(d, vd)
      %Laws.decode(N.polarity(a), N.polarity(b), N.polarity(c), N.polarity(d), na, nb, nc, nd) :
        {actual == _ : N.Category}
      %Laws.rotate_negative(b, N.polarity(a), N.polarity(d), c, vb, na, nd, vc) :
        {actual == Byte.from_quaternion(_) : N.Category}
      %Laws.initialize_positive(a, b, c, d, va, vb, vc, vd) :
        {actual == read(_, N.Refute{}) : N.Category}
      {==}),
    (+actual = read(write(N.Refute{}, N.Refute{}, byte), N.Construct{});
      +na = Byte.Laws.invert_pair(a, va)
      +nb = Byte.Laws.invert_pair(b, vb)
      +nc = Byte.Laws.invert_pair(c, vc)
      +nd = Byte.Laws.invert_pair(d, vd)
      %Laws.decode(N.polarity(a), N.polarity(b), N.polarity(c), N.polarity(d), na, nb, nc, nd) :
        {actual == _ : N.Category}
      %Laws.rotate_positive(N.polarity(b), a, d, N.polarity(c), nb, va, vd, nc) :
        {actual == Byte.from_quaternion(_) : N.Category}
      %Laws.initialize_negative(a, b, c, d, va, vb, vc, vd) :
        {actual == read(_, N.Construct{}) : N.Category}
      {==}),
    (+actual = read(write(N.Refute{}, N.Construct{}, byte), N.Construct{});
      +na = Byte.Laws.invert_pair(a, va)
      +nd = Byte.Laws.invert_pair(d, vd)
      %N.Laws.polarity(a) :
        {actual == Q.quaternion(_, b, c, d) : N.Category}
      +nna = Byte.Laws.invert_pair(N.polarity(a), na)
      %N.Laws.polarity(d) :
        {actual == Q.quaternion(N.polarity(N.polarity(a)), b, c, _) : N.Category}
      +nnd = Byte.Laws.invert_pair(N.polarity(d), nd)
      %Laws.decode(N.polarity(N.polarity(a)), b, c, N.polarity(N.polarity(d)), nna, vb, vc, nnd) :
        {actual == _ : N.Category}
      %Laws.rotate_positive(b, N.polarity(a), N.polarity(d), c, vb, na, nd, vc) :
        {actual == Byte.from_quaternion(_) : N.Category}
      %Laws.initialize_positive(a, b, c, d, va, vb, vc, vd) :
        {actual == read(_, N.Construct{}) : N.Category}
      {==}))

law Laws.write:
  for +w: N.Category
  for +r: N.Category
  for +vw: {Alphabet.bit(w) == N.Construct{} : N.Category}
  for +vr: {Alphabet.bit(r) == N.Construct{} : N.Category}
  for +byte: N.Category
  for +valid: {Byte.is_byte(byte) == N.Construct{} : N.Category}
  {read(write(N.Refute{}, w, byte), r) ==
    Boolean.choose(Equality.equal(w, r), byte, N.polarity(byte)) : N.Category}

def Laws.write(w, r, vw, vr, byte, valid):
  Byte.Laws.byte_cases(x => read(write(N.Refute{}, w, x), r),
    x => Boolean.choose(Equality.equal(w, r), x, N.polarity(x)), byte, valid,
    a => b => c => d => va => vb => vc => vd =>
      Laws.write_pairs(a, b, c, d, va, vb, vc, vd, w, r, vw, vr))
