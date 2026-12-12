import ../N.bend as N
import ../computation/Capacity.bend as Capacity
import ../computation/Resources.bend as Resources
import ../algebra/Monoid.bend as Monoid
import ../collections/Map.bend as Map
import ../encoding/String.bend as String
import ../logic/Substitution.bend as Substitution
import ../algebra/Quaternion.bend as Q
import ../logic/Boolean.bend as Boolean
import ../logic/Equality.bend as Equality
import ../algebra/Arithmetic.bend as A
import ../encoding/Byte.bend as Byte
import ../encoding/Binary.bend as Binary
import ../encoding/Alphabet.bend as Alphabet
import ../collections/Pair.bend as Pair
import ../numbers/Integer.bend as Z

def correct(+state: N.Category, +key: N.Category, +value: N.Category) -> N.Category:
  +predicted = Q.multiply(state, key)
  error = Q.subtract(value, predicted)
  corrected = Q.add(state, Q.multiply(error, Q.conjugate(key)))
  Boolean.choose(Equality.equal(predicted, value), state, corrected)

law Laws.correct:
  for +state: N.Category
  for +key: N.Category
  {correct(state, key, Q.multiply(state, key)) == state : N.Category}

def Laws.correct(state, key):
  %Equality.Laws.equal(Q.multiply(state, key)) :
    {correct(state, key, Q.multiply(state, key)) ==
     Boolean.choose(_, state, Q.add(state, Q.multiply(Q.subtract(Q.multiply(state, key), Q.multiply(state, key)),
                                                    Q.conjugate(key)))) : N.Category}
  {==}

def observe(+state: N.Category, +key: N.Category, value: N.Category) -> N.Category:
  Boolean.choose(Q.unit(key), correct(state, key, value), state)

law Laws.observe:
  for +state: N.Category
  for +key: N.Category
  {observe(state, key, Q.multiply(state, key)) == state : N.Category}

def Laws.observe(state, key):
  %Boolean.Laws.idempotent(Q.unit(key), state) :
    {observe(state, key, Q.multiply(state, key)) == _ : N.Category}
  %Laws.correct(state, key) :
    {observe(state, key, Q.multiply(state, key)) == Boolean.choose(Q.unit(key), _, state) : N.Category}
  {==}

law Laws.nonunit:
  for +state: N.Category
  for +key: N.Category
  for +value: N.Category
  for invalid: {Q.unit(key) == N.Refute{} : N.Category}
  {observe(state, key, value) == state : N.Category}

def Laws.nonunit(state, key, value, invalid):
  %invalid : {observe(state, key, value) == Boolean.choose(_, correct(state, key, value), state) : N.Category}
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

law Laws.observe_key:
  for +state: N.Category
  for +sign: N.Category
  for +value: N.Category
  {observe(state, key(sign), value) == correct(state, key(sign), value) : N.Category}

def Laws.observe_key(state, sign, value):
  %Laws.key_unit(sign) :
    {observe(state, key(sign), value) == Boolean.choose(_, correct(state, key(sign), value), state) : N.Category}
  {==}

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
      correct(Q.quaternion(zero, zero, zero, zero), key(sign), Byte.to_quaternion(byte))
    case _: correct(previous, key(sign), Byte.to_quaternion(byte))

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

law Laws.select:
  for flag: N.Category
  for yes: N.Category
  for no: N.Category
  for accepted: {flag == N.Construct{} : N.Category} -> {yes == no : N.Category}
  {Boolean.choose(flag, yes, no) == no : N.Category}

def Laws.select(flag, yes, no, accepted):
  match flag:
    case N.Construct{}: accepted({==})
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.pairs:
  for -f: N.Category -> N.Category -> N.Category
  for -g: N.Category -> N.Category -> N.Category
  for +x: N.Category
  for +y: N.Category
  for vx: {Byte.is_pair(x) == N.Construct{} : N.Category}
  for +vy: {Byte.is_pair(y) == N.Construct{} : N.Category}
  for p00: {f(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Refute{}, N.Refute{}}) == g(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Refute{}, N.Refute{}}) : N.Category}
  for p01: {f(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Refute{}}) == g(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Refute{}}) : N.Category}
  for p02: {f(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Refute{}, N.Construct{}}) == g(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Refute{}, N.Construct{}}) : N.Category}
  for p03: {f(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Construct{}}) == g(N.Parallel{N.Refute{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Construct{}}) : N.Category}
  for p10: {f(N.Parallel{N.Construct{}, N.Refute{}}, N.Parallel{N.Refute{}, N.Refute{}}) == g(N.Parallel{N.Construct{}, N.Refute{}}, N.Parallel{N.Refute{}, N.Refute{}}) : N.Category}
  for p11: {f(N.Parallel{N.Construct{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Refute{}}) == g(N.Parallel{N.Construct{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Refute{}}) : N.Category}
  for p12: {f(N.Parallel{N.Construct{}, N.Refute{}}, N.Parallel{N.Refute{}, N.Construct{}}) == g(N.Parallel{N.Construct{}, N.Refute{}}, N.Parallel{N.Refute{}, N.Construct{}}) : N.Category}
  for p13: {f(N.Parallel{N.Construct{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Construct{}}) == g(N.Parallel{N.Construct{}, N.Refute{}}, N.Parallel{N.Construct{}, N.Construct{}}) : N.Category}
  for p20: {f(N.Parallel{N.Refute{}, N.Construct{}}, N.Parallel{N.Refute{}, N.Refute{}}) == g(N.Parallel{N.Refute{}, N.Construct{}}, N.Parallel{N.Refute{}, N.Refute{}}) : N.Category}
  for p21: {f(N.Parallel{N.Refute{}, N.Construct{}}, N.Parallel{N.Construct{}, N.Refute{}}) == g(N.Parallel{N.Refute{}, N.Construct{}}, N.Parallel{N.Construct{}, N.Refute{}}) : N.Category}
  for p22: {f(N.Parallel{N.Refute{}, N.Construct{}}, N.Parallel{N.Refute{}, N.Construct{}}) == g(N.Parallel{N.Refute{}, N.Construct{}}, N.Parallel{N.Refute{}, N.Construct{}}) : N.Category}
  for p23: {f(N.Parallel{N.Refute{}, N.Construct{}}, N.Parallel{N.Construct{}, N.Construct{}}) == g(N.Parallel{N.Refute{}, N.Construct{}}, N.Parallel{N.Construct{}, N.Construct{}}) : N.Category}
  for p30: {f(N.Parallel{N.Construct{}, N.Construct{}}, N.Parallel{N.Refute{}, N.Refute{}}) == g(N.Parallel{N.Construct{}, N.Construct{}}, N.Parallel{N.Refute{}, N.Refute{}}) : N.Category}
  for p31: {f(N.Parallel{N.Construct{}, N.Construct{}}, N.Parallel{N.Construct{}, N.Refute{}}) == g(N.Parallel{N.Construct{}, N.Construct{}}, N.Parallel{N.Construct{}, N.Refute{}}) : N.Category}
  for p32: {f(N.Parallel{N.Construct{}, N.Construct{}}, N.Parallel{N.Refute{}, N.Construct{}}) == g(N.Parallel{N.Construct{}, N.Construct{}}, N.Parallel{N.Refute{}, N.Construct{}}) : N.Category}
  for p33: {f(N.Parallel{N.Construct{}, N.Construct{}}, N.Parallel{N.Construct{}, N.Construct{}}) == g(N.Parallel{N.Construct{}, N.Construct{}}, N.Parallel{N.Construct{}, N.Construct{}}) : N.Category}
  {f(x, y) == g(x, y) : N.Category}

def Laws.pairs(f, g, x, y, vx, vy, p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22, p23, p30, p31, p32, p33):
  Byte.Laws.pair_cases(a => f(a, y), a => g(a, y), x, vx,
    Byte.Laws.pair_cases(f(N.Parallel{N.Refute{}, N.Refute{}}), g(N.Parallel{N.Refute{}, N.Refute{}}), y, vy, p00, p01, p02, p03),
    Byte.Laws.pair_cases(f(N.Parallel{N.Construct{}, N.Refute{}}), g(N.Parallel{N.Construct{}, N.Refute{}}), y, vy, p10, p11, p12, p13),
    Byte.Laws.pair_cases(f(N.Parallel{N.Refute{}, N.Construct{}}), g(N.Parallel{N.Refute{}, N.Construct{}}), y, vy, p20, p21, p22, p23),
    Byte.Laws.pair_cases(f(N.Parallel{N.Construct{}, N.Construct{}}), g(N.Parallel{N.Construct{}, N.Construct{}}), y, vy, p30, p31, p32, p33))

law Laws.difference_zero:
  for +x: N.Category
  for +y: N.Category
  for +vx: {Byte.is_pair(x) == N.Construct{} : N.Category}
  for +vy: {Byte.is_pair(y) == N.Construct{} : N.Category}
  {A.integer_multiply(A.integer_subtract(Binary.bipolar(x), Binary.bipolar(y)), Z.difference(N.Construct{}, N.Construct{})) ==
    Z.difference(N.Construct{}, N.Construct{}) : N.Category}

def Laws.difference_zero(x, y, vx, vy):
  +zero = Z.difference(N.Construct{}, N.Construct{})
  Laws.pairs(a => b => A.integer_multiply(A.integer_subtract(Binary.bipolar(a), Binary.bipolar(b)), zero),
    a => b => zero, x, y, vx, vy,
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

law Laws.correct_positive:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +e: N.Category
  for +f: N.Category
  for +g: N.Category
  for +h: N.Category
  for +va: {Byte.is_pair(a) == N.Construct{} : N.Category}
  for +vb: {Byte.is_pair(b) == N.Construct{} : N.Category}
  for +vc: {Byte.is_pair(c) == N.Construct{} : N.Category}
  for +vd: {Byte.is_pair(d) == N.Construct{} : N.Category}
  for +ve: {Byte.is_pair(e) == N.Construct{} : N.Category}
  for +vf: {Byte.is_pair(f) == N.Construct{} : N.Category}
  for +vg: {Byte.is_pair(g) == N.Construct{} : N.Category}
  for +vh: {Byte.is_pair(h) == N.Construct{} : N.Category}
  {Q.add(Byte.to_quaternion(Q.quaternion(a, b, c, d)),
    Q.multiply(Q.subtract(Byte.to_quaternion(Q.quaternion(e, f, g, h)),
      Byte.to_quaternion(Q.quaternion(N.polarity(b), a, d, N.polarity(c)))), Q.conjugate(key(N.Construct{})))) ==
    Byte.to_quaternion(Q.quaternion(f, N.polarity(e), N.polarity(h), g)) : N.Category}

def Laws.correct_positive(a, b, c, d, e, f, g, h, va, vb, vc, vd, ve, vf, vg, vh):
  +zero = Z.difference(N.Construct{}, N.Construct{})
  +factor = A.negate(Z.difference(N.Tick{N.Construct{}}, N.Construct{}))
  +nb = Byte.Laws.invert_pair(b, vb)
  +nc = Byte.Laws.invert_pair(c, vc)
  +delta_e = A.integer_subtract(Binary.bipolar(e), Binary.bipolar(N.polarity(b)))
  +delta_f = A.integer_subtract(Binary.bipolar(f), Binary.bipolar(a))
  +delta_g = A.integer_subtract(Binary.bipolar(g), Binary.bipolar(d))
  +delta_h = A.integer_subtract(Binary.bipolar(h), Binary.bipolar(N.polarity(c)))
  +ef = A.integer_multiply(delta_e, factor)
  +ff = A.integer_multiply(delta_f, factor)
  +gf = A.integer_multiply(delta_g, factor)
  +hf = A.integer_multiply(delta_h, factor)
  reduce = Equality.Laws.map4(+w => +x => +y => +z => Q.add(Byte.to_quaternion(Q.quaternion(a, b, c, d)),
    Q.quaternion(
      A.integer_subtract(A.integer_subtract(w, ff), A.integer_add(y, z)),
      A.integer_add(A.integer_add(ef, x), A.integer_subtract(y, z)),
      A.integer_add(A.integer_add(w, y), A.integer_subtract(hf, x)),
      A.integer_add(A.integer_add(w, z), A.integer_subtract(x, gf)))),
    A.integer_multiply(delta_e, zero),
    A.integer_multiply(delta_f, zero),
    A.integer_multiply(delta_g, zero),
    A.integer_multiply(delta_h, zero),
    zero, zero, zero, zero,
    Laws.difference_zero(e, N.polarity(b), ve, nb),
    Laws.difference_zero(f, a, vf, va),
    Laws.difference_zero(g, d, vg, vd),
    Laws.difference_zero(h, N.polarity(c), vh, nc))
  Equality.Laws.transitive(Q.add(Byte.to_quaternion(Q.quaternion(a, b, c, d)),
    Q.multiply(Q.subtract(Byte.to_quaternion(Q.quaternion(e, f, g, h)),
      Byte.to_quaternion(Q.quaternion(N.polarity(b), a, d, N.polarity(c)))), Q.conjugate(key(N.Construct{})))),
    Q.add(Byte.to_quaternion(Q.quaternion(a, b, c, d)),
      Q.quaternion(A.integer_subtract(A.integer_subtract(zero, ff), A.integer_add(zero, zero)), A.integer_add(A.integer_add(ef, zero), A.integer_subtract(zero, zero)), A.integer_add(A.integer_add(zero, zero), A.integer_subtract(hf, zero)), A.integer_add(A.integer_add(zero, zero), A.integer_subtract(zero, gf)))),
    Byte.to_quaternion(Q.quaternion(f, N.polarity(e), N.polarity(h), g)), reduce,
    Equality.Laws.map4(Q.quaternion,
      A.integer_add(Binary.bipolar(a), A.integer_subtract(A.integer_subtract(zero, ff), A.integer_add(zero, zero))),
      A.integer_add(Binary.bipolar(b), A.integer_add(A.integer_add(ef, zero), A.integer_subtract(zero, zero))),
      A.integer_add(Binary.bipolar(c), A.integer_add(A.integer_add(zero, zero), A.integer_subtract(hf, zero))),
      A.integer_add(Binary.bipolar(d), A.integer_add(A.integer_add(zero, zero), A.integer_subtract(zero, gf))),
      Binary.bipolar(f), Binary.bipolar(N.polarity(e)), Binary.bipolar(N.polarity(h)), Binary.bipolar(g),
      Laws.pairs(+p => q => A.integer_add(Binary.bipolar(p), A.integer_subtract(A.integer_subtract(zero, A.integer_multiply(A.integer_subtract(Binary.bipolar(q), Binary.bipolar(p)), factor)), A.integer_add(zero, zero))),
        p => q => Binary.bipolar(q), a, f, va, vf,
        {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
      Laws.pairs(+p => q => A.integer_add(Binary.bipolar(p), A.integer_add(A.integer_add(A.integer_multiply(A.integer_subtract(Binary.bipolar(q), Binary.bipolar(N.polarity(p))), factor), zero), A.integer_subtract(zero, zero))),
        p => q => Binary.bipolar(N.polarity(q)), b, e, vb, ve,
        {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
      Laws.pairs(+p => q => A.integer_add(Binary.bipolar(p), A.integer_add(A.integer_add(zero, zero), A.integer_subtract(A.integer_multiply(A.integer_subtract(Binary.bipolar(q), Binary.bipolar(N.polarity(p))), factor), zero))),
        p => q => Binary.bipolar(N.polarity(q)), c, h, vc, vh,
        {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
      Laws.pairs(+p => q => A.integer_add(Binary.bipolar(p), A.integer_add(A.integer_add(zero, zero), A.integer_subtract(zero, A.integer_multiply(A.integer_subtract(Binary.bipolar(q), Binary.bipolar(p)), factor)))),
        p => q => Binary.bipolar(q), d, g, vd, vg,
        {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})))

law Laws.replace_positive:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +e: N.Category
  for +f: N.Category
  for +g: N.Category
  for +h: N.Category
  for +va: {Byte.is_pair(a) == N.Construct{} : N.Category}
  for +vb: {Byte.is_pair(b) == N.Construct{} : N.Category}
  for +vc: {Byte.is_pair(c) == N.Construct{} : N.Category}
  for +vd: {Byte.is_pair(d) == N.Construct{} : N.Category}
  for +ve: {Byte.is_pair(e) == N.Construct{} : N.Category}
  for +vf: {Byte.is_pair(f) == N.Construct{} : N.Category}
  for +vg: {Byte.is_pair(g) == N.Construct{} : N.Category}
  for +vh: {Byte.is_pair(h) == N.Construct{} : N.Category}
  {write(Byte.to_quaternion(Q.quaternion(a, b, c, d)), N.Construct{}, Q.quaternion(e, f, g, h)) ==
    write(N.Refute{}, N.Construct{}, Q.quaternion(e, f, g, h)) : N.Category}

def Laws.replace_positive(a, b, c, d, e, f, g, h, va, vb, vc, vd, ve, vf, vg, vh):
  +state = Byte.to_quaternion(Q.quaternion(a, b, c, d))
  +value = Byte.to_quaternion(Q.quaternion(e, f, g, h))
  +prediction = Byte.to_quaternion(Q.quaternion(N.polarity(b), a, d, N.polarity(c)))
  +result = Byte.to_quaternion(Q.quaternion(f, N.polarity(e), N.polarity(h), g))
  +sign: N.Category = N.Construct{}
  +back = Q.conjugate(key(sign))
  +nb = Byte.Laws.invert_pair(b, vb)
  +nc = Byte.Laws.invert_pair(c, vc)
  inverse = Equality.Laws.transitive(Q.multiply(prediction, back), Byte.to_quaternion(Q.quaternion(a, N.polarity(N.polarity(b)), N.polarity(N.polarity(c)), d)), state,
    Laws.rotate_negative(N.polarity(b), a, d, N.polarity(c), nb, va, vd, nc),
    Equality.Laws.map4(a => b => c => d => Byte.to_quaternion(Q.quaternion(a, b, c, d)),
      a, N.polarity(N.polarity(b)), N.polarity(N.polarity(c)), d, a, b, c, d,
      {==}, N.Laws.polarity(b), N.Laws.polarity(c), {==}))
  selected = Laws.select(Equality.equal(prediction, value), state, result, same =>
    Equality.Laws.transitive(state, Q.multiply(prediction, back), result,
      Equality.Laws.symmetry(Q.multiply(prediction, back), state, inverse),
      (%Laws.rotate_negative(e, f, g, h, ve, vf, vg, vh) :
        {Q.multiply(prediction, back) == _ : N.Category}
       %Equality.Laws.reflect(prediction, value, same) :
        {Q.multiply(prediction, back) == Q.multiply(_, back) : N.Category}
       {==})))
  %Equality.Laws.symmetry(write(N.Refute{}, sign, Q.quaternion(e, f, g, h)), result, Laws.initialize_positive(e, f, g, h, ve, vf, vg, vh)) :
    {write(state, sign, Q.quaternion(e, f, g, h)) == _ : N.Category}
  %selected :
    {write(state, sign, Q.quaternion(e, f, g, h)) == _ : N.Category}
  %Laws.correct_positive(a, b, c, d, e, f, g, h, va, vb, vc, vd, ve, vf, vg, vh) :
    {write(state, sign, Q.quaternion(e, f, g, h)) ==
      Boolean.choose(Equality.equal(prediction, value), state, _) : N.Category}
  %Laws.rotate_positive(a, b, c, d, va, vb, vc, vd) :
    {write(state, sign, Q.quaternion(e, f, g, h)) ==
      Boolean.choose(Equality.equal(_, value), state,
        Q.add(state, Q.multiply(Q.subtract(value, _), back))) : N.Category}
  {==}

law Laws.correct_negative:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +e: N.Category
  for +f: N.Category
  for +g: N.Category
  for +h: N.Category
  for +va: {Byte.is_pair(a) == N.Construct{} : N.Category}
  for +vb: {Byte.is_pair(b) == N.Construct{} : N.Category}
  for +vc: {Byte.is_pair(c) == N.Construct{} : N.Category}
  for +vd: {Byte.is_pair(d) == N.Construct{} : N.Category}
  for +ve: {Byte.is_pair(e) == N.Construct{} : N.Category}
  for +vf: {Byte.is_pair(f) == N.Construct{} : N.Category}
  for +vg: {Byte.is_pair(g) == N.Construct{} : N.Category}
  for +vh: {Byte.is_pair(h) == N.Construct{} : N.Category}
  {Q.add(Byte.to_quaternion(Q.quaternion(a, b, c, d)),
    Q.multiply(Q.subtract(Byte.to_quaternion(Q.quaternion(e, f, g, h)),
      Byte.to_quaternion(Q.quaternion(b, N.polarity(a), N.polarity(d), c))), Q.conjugate(key(N.Refute{})))) ==
    Byte.to_quaternion(Q.quaternion(N.polarity(f), e, h, N.polarity(g))) : N.Category}

def Laws.correct_negative(a, b, c, d, e, f, g, h, va, vb, vc, vd, ve, vf, vg, vh):
  +zero = Z.difference(N.Construct{}, N.Construct{})
  +factor = Z.difference(N.Tick{N.Construct{}}, N.Construct{})
  +na = Byte.Laws.invert_pair(a, va)
  +nd = Byte.Laws.invert_pair(d, vd)
  +delta_e = A.integer_subtract(Binary.bipolar(e), Binary.bipolar(b))
  +delta_f = A.integer_subtract(Binary.bipolar(f), Binary.bipolar(N.polarity(a)))
  +delta_g = A.integer_subtract(Binary.bipolar(g), Binary.bipolar(N.polarity(d)))
  +delta_h = A.integer_subtract(Binary.bipolar(h), Binary.bipolar(c))
  +ef = A.integer_multiply(delta_e, factor)
  +ff = A.integer_multiply(delta_f, factor)
  +gf = A.integer_multiply(delta_g, factor)
  +hf = A.integer_multiply(delta_h, factor)
  reduce = Equality.Laws.map4(+w => +x => +y => +z => Q.add(Byte.to_quaternion(Q.quaternion(a, b, c, d)),
    Q.quaternion(
      A.integer_subtract(A.integer_subtract(w, ff), A.integer_add(y, z)),
      A.integer_add(A.integer_add(ef, x), A.integer_subtract(y, z)),
      A.integer_add(A.integer_add(w, y), A.integer_subtract(hf, x)),
      A.integer_add(A.integer_add(w, z), A.integer_subtract(x, gf)))),
    A.integer_multiply(delta_e, zero),
    A.integer_multiply(delta_f, zero),
    A.integer_multiply(delta_g, zero),
    A.integer_multiply(delta_h, zero),
    zero, zero, zero, zero,
    Laws.difference_zero(e, b, ve, vb),
    Laws.difference_zero(f, N.polarity(a), vf, na),
    Laws.difference_zero(g, N.polarity(d), vg, nd),
    Laws.difference_zero(h, c, vh, vc))
  Equality.Laws.transitive(Q.add(Byte.to_quaternion(Q.quaternion(a, b, c, d)),
    Q.multiply(Q.subtract(Byte.to_quaternion(Q.quaternion(e, f, g, h)),
      Byte.to_quaternion(Q.quaternion(b, N.polarity(a), N.polarity(d), c))), Q.conjugate(key(N.Refute{})))),
    Q.add(Byte.to_quaternion(Q.quaternion(a, b, c, d)),
      Q.quaternion(A.integer_subtract(A.integer_subtract(zero, ff), A.integer_add(zero, zero)), A.integer_add(A.integer_add(ef, zero), A.integer_subtract(zero, zero)), A.integer_add(A.integer_add(zero, zero), A.integer_subtract(hf, zero)), A.integer_add(A.integer_add(zero, zero), A.integer_subtract(zero, gf)))),
    Byte.to_quaternion(Q.quaternion(N.polarity(f), e, h, N.polarity(g))), reduce,
    Equality.Laws.map4(Q.quaternion,
      A.integer_add(Binary.bipolar(a), A.integer_subtract(A.integer_subtract(zero, ff), A.integer_add(zero, zero))),
      A.integer_add(Binary.bipolar(b), A.integer_add(A.integer_add(ef, zero), A.integer_subtract(zero, zero))),
      A.integer_add(Binary.bipolar(c), A.integer_add(A.integer_add(zero, zero), A.integer_subtract(hf, zero))),
      A.integer_add(Binary.bipolar(d), A.integer_add(A.integer_add(zero, zero), A.integer_subtract(zero, gf))),
      Binary.bipolar(N.polarity(f)), Binary.bipolar(e), Binary.bipolar(h), Binary.bipolar(N.polarity(g)),
      Laws.pairs(+p => q => A.integer_add(Binary.bipolar(p), A.integer_subtract(A.integer_subtract(zero, A.integer_multiply(A.integer_subtract(Binary.bipolar(q), Binary.bipolar(N.polarity(p))), factor)), A.integer_add(zero, zero))),
        p => q => Binary.bipolar(N.polarity(q)), a, f, va, vf,
        {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
      Laws.pairs(+p => q => A.integer_add(Binary.bipolar(p), A.integer_add(A.integer_add(A.integer_multiply(A.integer_subtract(Binary.bipolar(q), Binary.bipolar(p)), factor), zero), A.integer_subtract(zero, zero))),
        p => q => Binary.bipolar(q), b, e, vb, ve,
        {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
      Laws.pairs(+p => q => A.integer_add(Binary.bipolar(p), A.integer_add(A.integer_add(zero, zero), A.integer_subtract(A.integer_multiply(A.integer_subtract(Binary.bipolar(q), Binary.bipolar(p)), factor), zero))),
        p => q => Binary.bipolar(q), c, h, vc, vh,
        {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
      Laws.pairs(+p => q => A.integer_add(Binary.bipolar(p), A.integer_add(A.integer_add(zero, zero), A.integer_subtract(zero, A.integer_multiply(A.integer_subtract(Binary.bipolar(q), Binary.bipolar(N.polarity(p))), factor)))),
        p => q => Binary.bipolar(N.polarity(q)), d, g, vd, vg,
        {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})))

law Laws.replace_negative:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +e: N.Category
  for +f: N.Category
  for +g: N.Category
  for +h: N.Category
  for +va: {Byte.is_pair(a) == N.Construct{} : N.Category}
  for +vb: {Byte.is_pair(b) == N.Construct{} : N.Category}
  for +vc: {Byte.is_pair(c) == N.Construct{} : N.Category}
  for +vd: {Byte.is_pair(d) == N.Construct{} : N.Category}
  for +ve: {Byte.is_pair(e) == N.Construct{} : N.Category}
  for +vf: {Byte.is_pair(f) == N.Construct{} : N.Category}
  for +vg: {Byte.is_pair(g) == N.Construct{} : N.Category}
  for +vh: {Byte.is_pair(h) == N.Construct{} : N.Category}
  {write(Byte.to_quaternion(Q.quaternion(a, b, c, d)), N.Refute{}, Q.quaternion(e, f, g, h)) ==
    write(N.Refute{}, N.Refute{}, Q.quaternion(e, f, g, h)) : N.Category}

def Laws.replace_negative(a, b, c, d, e, f, g, h, va, vb, vc, vd, ve, vf, vg, vh):
  +state = Byte.to_quaternion(Q.quaternion(a, b, c, d))
  +value = Byte.to_quaternion(Q.quaternion(e, f, g, h))
  +prediction = Byte.to_quaternion(Q.quaternion(b, N.polarity(a), N.polarity(d), c))
  +result = Byte.to_quaternion(Q.quaternion(N.polarity(f), e, h, N.polarity(g)))
  +sign: N.Category = N.Refute{}
  +back = Q.conjugate(key(sign))
  +na = Byte.Laws.invert_pair(a, va)
  +nd = Byte.Laws.invert_pair(d, vd)
  inverse = Equality.Laws.transitive(Q.multiply(prediction, back), Byte.to_quaternion(Q.quaternion(N.polarity(N.polarity(a)), b, c, N.polarity(N.polarity(d)))), state,
    Laws.rotate_positive(b, N.polarity(a), N.polarity(d), c, vb, na, nd, vc),
    Equality.Laws.map4(a => b => c => d => Byte.to_quaternion(Q.quaternion(a, b, c, d)),
      N.polarity(N.polarity(a)), b, c, N.polarity(N.polarity(d)), a, b, c, d,
      N.Laws.polarity(a), {==}, {==}, N.Laws.polarity(d)))
  selected = Laws.select(Equality.equal(prediction, value), state, result, same =>
    Equality.Laws.transitive(state, Q.multiply(prediction, back), result,
      Equality.Laws.symmetry(Q.multiply(prediction, back), state, inverse),
      (%Laws.rotate_positive(e, f, g, h, ve, vf, vg, vh) :
        {Q.multiply(prediction, back) == _ : N.Category}
       %Equality.Laws.reflect(prediction, value, same) :
        {Q.multiply(prediction, back) == Q.multiply(_, back) : N.Category}
       {==})))
  %Equality.Laws.symmetry(write(N.Refute{}, sign, Q.quaternion(e, f, g, h)), result, Laws.initialize_negative(e, f, g, h, ve, vf, vg, vh)) :
    {write(state, sign, Q.quaternion(e, f, g, h)) == _ : N.Category}
  %selected :
    {write(state, sign, Q.quaternion(e, f, g, h)) == _ : N.Category}
  %Laws.correct_negative(a, b, c, d, e, f, g, h, va, vb, vc, vd, ve, vf, vg, vh) :
    {write(state, sign, Q.quaternion(e, f, g, h)) ==
      Boolean.choose(Equality.equal(prediction, value), state, _) : N.Category}
  %Laws.rotate_negative(a, b, c, d, va, vb, vc, vd) :
    {write(state, sign, Q.quaternion(e, f, g, h)) ==
      Boolean.choose(Equality.equal(_, value), state,
        Q.add(state, Q.multiply(Q.subtract(value, _), back))) : N.Category}
  {==}

law Laws.overwrite_pairs:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +e: N.Category
  for +f: N.Category
  for +g: N.Category
  for +h: N.Category
  for +va: {Byte.is_pair(a) == N.Construct{} : N.Category}
  for +vb: {Byte.is_pair(b) == N.Construct{} : N.Category}
  for +vc: {Byte.is_pair(c) == N.Construct{} : N.Category}
  for +vd: {Byte.is_pair(d) == N.Construct{} : N.Category}
  for +ve: {Byte.is_pair(e) == N.Construct{} : N.Category}
  for +vf: {Byte.is_pair(f) == N.Construct{} : N.Category}
  for +vg: {Byte.is_pair(g) == N.Construct{} : N.Category}
  for +vh: {Byte.is_pair(h) == N.Construct{} : N.Category}
  for +u: N.Category
  for +w: N.Category
  for vu: {Alphabet.bit(u) == N.Construct{} : N.Category}
  for vw: {Alphabet.bit(w) == N.Construct{} : N.Category}
  {write(write(N.Refute{}, u, Q.quaternion(a, b, c, d)), w, Q.quaternion(e, f, g, h)) ==
    write(N.Refute{}, w, Q.quaternion(e, f, g, h)) : N.Category}

def Laws.overwrite_pairs(a, b, c, d, e, f, g, h, va, vb, vc, vd, ve, vf, vg, vh, u, w, vu, vw):
  +old = Q.quaternion(a, b, c, d)
  +byte = Q.quaternion(e, f, g, h)
  Byte.Laws.pair_cases(
    +p => write(write(N.Refute{}, Pair.first(p), old), Pair.second(p), byte),
    p => write(N.Refute{}, Pair.second(p), byte), N.Parallel{u, w},
    %vu : {Byte.is_pair(N.Parallel{u, w}) == Boolean.both(_, N.Construct{}) : N.Category};
    %vw : {Byte.is_pair(N.Parallel{u, w}) == Boolean.both(Alphabet.bit(u), _) : N.Category};
    {==},
    (%Equality.Laws.symmetry(write(N.Refute{}, N.Refute{}, old),
      Byte.to_quaternion(Q.quaternion(N.polarity(b), a, d, N.polarity(c))), Laws.initialize_negative(a, b, c, d, va, vb, vc, vd)) :
      {write(_, N.Refute{}, byte) == write(N.Refute{}, N.Refute{}, byte) : N.Category}
     Laws.replace_negative(N.polarity(b), a, d, N.polarity(c), e, f, g, h,
       Byte.Laws.invert_pair(b, vb), va, vd, Byte.Laws.invert_pair(c, vc),
       ve, vf, vg, vh)),
    (%Equality.Laws.symmetry(write(N.Refute{}, N.Construct{}, old),
      Byte.to_quaternion(Q.quaternion(b, N.polarity(a), N.polarity(d), c)), Laws.initialize_positive(a, b, c, d, va, vb, vc, vd)) :
      {write(_, N.Refute{}, byte) == write(N.Refute{}, N.Refute{}, byte) : N.Category}
     Laws.replace_negative(b, N.polarity(a), N.polarity(d), c, e, f, g, h,
       vb, Byte.Laws.invert_pair(a, va), Byte.Laws.invert_pair(d, vd), vc,
       ve, vf, vg, vh)),
    (%Equality.Laws.symmetry(write(N.Refute{}, N.Refute{}, old),
      Byte.to_quaternion(Q.quaternion(N.polarity(b), a, d, N.polarity(c))), Laws.initialize_negative(a, b, c, d, va, vb, vc, vd)) :
      {write(_, N.Construct{}, byte) == write(N.Refute{}, N.Construct{}, byte) : N.Category}
     Laws.replace_positive(N.polarity(b), a, d, N.polarity(c), e, f, g, h,
       Byte.Laws.invert_pair(b, vb), va, vd, Byte.Laws.invert_pair(c, vc),
       ve, vf, vg, vh)),
    (%Equality.Laws.symmetry(write(N.Refute{}, N.Construct{}, old),
      Byte.to_quaternion(Q.quaternion(b, N.polarity(a), N.polarity(d), c)), Laws.initialize_positive(a, b, c, d, va, vb, vc, vd)) :
      {write(_, N.Construct{}, byte) == write(N.Refute{}, N.Construct{}, byte) : N.Category}
     Laws.replace_positive(b, N.polarity(a), N.polarity(d), c, e, f, g, h,
       vb, Byte.Laws.invert_pair(a, va), Byte.Laws.invert_pair(d, vd), vc,
       ve, vf, vg, vh)))

law Laws.overwrite:
  for +u: N.Category
  for +w: N.Category
  for vu: {Alphabet.bit(u) == N.Construct{} : N.Category}
  for vw: {Alphabet.bit(w) == N.Construct{} : N.Category}
  for +old: N.Category
  for +byte: N.Category
  for previous: {Byte.is_byte(old) == N.Construct{} : N.Category}
  for valid: {Byte.is_byte(byte) == N.Construct{} : N.Category}
  {write(write(N.Refute{}, u, old), w, byte) == write(N.Refute{}, w, byte) : N.Category}

def Laws.overwrite(u, w, vu, vw, old, byte, previous, valid):
  Byte.Laws.byte_cases(x => write(write(N.Refute{}, u, x), w, byte),
    x => write(N.Refute{}, w, byte), old, previous,
    a => b => c => d => va => vb => vc => vd =>
      Byte.Laws.byte_cases(x => write(write(N.Refute{}, u, Q.quaternion(a, b, c, d)), w, x),
        x => write(N.Refute{}, w, x), byte, valid,
        e => f => g => h => ve => vf => vg => vh =>
          Laws.overwrite_pairs(a, b, c, d, e, f, g, h, va, vb, vc, vd, ve, vf, vg, vh, u, w, vu, vw)))

law Laws.read_overwrite:
  for +u: N.Category
  for +w: N.Category
  for +r: N.Category
  for vu: {Alphabet.bit(u) == N.Construct{} : N.Category}
  for +vw: {Alphabet.bit(w) == N.Construct{} : N.Category}
  for vr: {Alphabet.bit(r) == N.Construct{} : N.Category}
  for +old: N.Category
  for +byte: N.Category
  for previous: {Byte.is_byte(old) == N.Construct{} : N.Category}
  for +valid: {Byte.is_byte(byte) == N.Construct{} : N.Category}
  {read(write(write(N.Refute{}, u, old), w, byte), r) ==
    Boolean.choose(Equality.equal(w, r), byte, N.polarity(byte)) : N.Category}

def Laws.read_overwrite(u, w, r, vu, vw, vr, old, byte, previous, valid):
  %Laws.write(w, r, vw, vr, byte, valid) :
    {read(write(write(N.Refute{}, u, old), w, byte), r) == _ : N.Category}
  %Laws.overwrite(u, w, vu, vw, old, byte, previous, valid) :
    {read(write(write(N.Refute{}, u, old), w, byte), r) == read(_, r) : N.Category}
  {==}

def store(value: N.Category, states: N.Category) -> N.Category:
  match value:
    case N.Parallel{_, _}: write(N.Refute{}, N.Construct{}, value)
    case N.Sequence{byte, rest}:
      store(rest, N.Sequence{write(N.Refute{}, N.Construct{}, byte), states})
    case _: states

law Laws.store:
  for +hi: N.Category
  for +lo: N.Category
  for valid: {Byte.is_byte(N.Parallel{hi, lo}) == N.Construct{} : N.Category}
  {read(store(N.Parallel{hi, lo}, N.Construct{}), N.Construct{}) == N.Parallel{hi, lo} : N.Category}

def Laws.store(hi, lo, valid):
  Laws.write(N.Construct{}, N.Construct{}, {==}, {==}, N.Parallel{hi, lo}, valid)

law Laws.store_span:
  for +bytes: N.Category
  for +states: N.Category
  for +tail: N.Category
  for +valid: {String.string(bytes) == N.Construct{} : N.Category}
  {Substitution.reveal(~read, store(bytes, states), N.Construct{}, tail) ==
   Substitution.reveal(~read, states, N.Construct{}, Monoid.combine(bytes, tail)) : N.Category}

def Laws.store_span(bytes, states, tail, valid):
  match bytes:
    case N.Construct{}: {==}
    case N.Sequence{+x, +xs}:
      head = Boolean.Laws.left(Byte.is_byte(x), String.string(xs), valid)
      rest = Boolean.Laws.right(Byte.is_byte(x), String.string(xs), valid)
      +next: N.Category = N.Sequence{write(N.Refute{}, N.Construct{}, x), states}
      %Laws.write(N.Construct{}, N.Construct{}, {==}, {==}, x, head) :
        {Substitution.reveal(~read, store(xs, next), N.Construct{}, tail) ==
         Substitution.reveal(~read, states, N.Construct{}, N.Sequence{_, Monoid.combine(xs, tail)}) : N.Category}
      Laws.store_span(xs, next, tail, rest)
    case N.Refute{}: Equality.Laws.contradiction(Substitution.reveal(~read, store(bytes, states), N.Construct{}, tail),
      Substitution.reveal(~read, states, N.Construct{}, Monoid.combine(bytes, tail)), valid)
    case N.Pile{_}: Equality.Laws.contradiction(Substitution.reveal(~read, store(bytes, states), N.Construct{}, tail),
      Substitution.reveal(~read, states, N.Construct{}, Monoid.combine(bytes, tail)), valid)
    case N.Tick{_}: Equality.Laws.contradiction(Substitution.reveal(~read, store(bytes, states), N.Construct{}, tail),
      Substitution.reveal(~read, states, N.Construct{}, Monoid.combine(bytes, tail)), valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(Substitution.reveal(~read, store(bytes, states), N.Construct{}, tail),
      Substitution.reveal(~read, states, N.Construct{}, Monoid.combine(bytes, tail)), valid)

def bindings(columns: N.Category, +index: N.Category) -> N.Category:
  match columns:
    case N.Sequence{N.Parallel{_, value}, rest}:
      N.Sequence{N.Parallel{index, store(value, N.Construct{})}, bindings(rest, N.Tick{index})}
    case _: N.Construct{}

law Laws.bindings:
  for previous: N.Category
  for value: N.Category
  for rest: N.Category
  for +index: N.Category
  {Map.lookup(bindings(N.Sequence{N.Parallel{previous, value}, rest}, index), index) ==
   N.Pile{store(value, N.Construct{})} : N.Category}

def Laws.bindings(previous, value, rest, index):
  Map.Laws.lookup(index, store(value, N.Construct{}), bindings(rest, N.Tick{index}))

def allocate(+columns: N.Category, +available: N.Category) -> N.Category:
  +slots = bindings(columns, N.Construct{})
  +demand: N.Category = N.Parallel{N.Construct{}, Capacity.slots(slots, N.Construct{})}
  Boolean.choose(Resources.fits(demand, available), N.Parallel{slots, Resources.spend(demand, available)},
                 N.Parallel{N.Construct{}, available})

law Laws.allocate:
  for +columns: N.Category
  for +available: N.Category
  for +space: N.Category
  for measured: {space == Capacity.slots(bindings(columns, N.Construct{}), N.Construct{}) : N.Category}
  for fits: {N.Construct{} == Resources.fits(N.Parallel{N.Construct{}, space}, available) : N.Category}
  {allocate(columns, available) ==
   N.Parallel{bindings(columns, N.Construct{}), Resources.spend(N.Parallel{N.Construct{}, space}, available)} : N.Category}

def Laws.allocate(columns, available, space, measured, fits):
  +slots = bindings(columns, N.Construct{})
  +receipt: N.Category = N.Parallel{slots, Resources.spend(N.Parallel{N.Construct{}, space}, available)}
  %measured :
    {Boolean.choose(Resources.fits(N.Parallel{N.Construct{}, _}, available),
       N.Parallel{slots, Resources.spend(N.Parallel{N.Construct{}, _}, available)},
       N.Parallel{N.Construct{}, available}) == receipt : N.Category}
  %fits : {Boolean.choose(_, receipt, N.Parallel{N.Construct{}, available}) == receipt : N.Category}
  {==}

law Laws.full:
  for columns: N.Category
  for available: N.Category
  for denied: {N.Refute{} == Resources.fits(N.Parallel{N.Construct{},
     Capacity.slots(bindings(columns, N.Construct{}), N.Construct{})}, available) : N.Category}
  {allocate(columns, available) == N.Parallel{N.Construct{}, available} : N.Category}

def Laws.full(columns, available, denied):
  +slots = bindings(columns, N.Construct{})
  %denied :
    {Boolean.choose(_, N.Parallel{slots, Resources.spend(N.Parallel{N.Construct{}, Capacity.slots(slots, N.Construct{})}, available)},
       N.Parallel{N.Construct{}, available}) == N.Parallel{N.Construct{}, available} : N.Category}
  {==}

def holds(columns: N.Category, +required: N.Category, +available: N.Category) -> N.Category:
  size = Capacity.slots(bindings(columns, N.Construct{}), N.Construct{})
  Boolean.both(Resources.fits(required, available),
               Resources.fits(N.Parallel{N.Construct{}, size}, Resources.spend(required, available)))

law Laws.holds:
  for columns: N.Category
  for +required: N.Category
  for +available: N.Category
  for ok: {holds(columns, required, available) == N.Construct{} : N.Category}
  {Resources.fits(required, available) == N.Construct{} : N.Category}

def Laws.holds(columns, required, available, ok):
  size = Capacity.slots(bindings(columns, N.Construct{}), N.Construct{})
  Boolean.Laws.left(Resources.fits(required, available),
    Resources.fits(N.Parallel{N.Construct{}, size}, Resources.spend(required, available)), ok)

law Laws.reserved:
  for +columns: N.Category
  for +required: N.Category
  for +available: N.Category
  for ok: {holds(columns, required, available) == N.Construct{} : N.Category}
  {allocate(columns, Resources.spend(required, available)) ==
   N.Parallel{bindings(columns, N.Construct{}), Resources.spend(N.Parallel{N.Construct{},
     Capacity.slots(bindings(columns, N.Construct{}), N.Construct{})}, Resources.spend(required, available))} : N.Category}

def Laws.reserved(columns, required, available, ok):
  +remaining = Resources.spend(required, available)
  +size = Capacity.slots(bindings(columns, N.Construct{}), N.Construct{})
  +fits = Resources.fits(N.Parallel{N.Construct{}, size}, remaining)
  Laws.allocate(columns, remaining, size, {==}, Equality.Laws.symmetry(fits, N.Construct{},
    Boolean.Laws.right(Resources.fits(required, available), fits, ok)))
