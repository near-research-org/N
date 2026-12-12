import ../N.bend as N
import ../algebra/Quaternion.bend as Q
import ../logic/Boolean.bend as Boolean
import ../logic/Equality.bend as Equality
import ../algebra/Arithmetic.bend as A
import ../encoding/Byte.bend as Byte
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

def key(sign: N.Category) -> N.Category:
  +zero = Z.difference(N.Construct{}, N.Construct{})
  +one = Z.difference(N.Tick{N.Construct{}}, N.Construct{})
  Q.quaternion(zero, Boolean.choose(sign, one, A.negate(one)), zero, zero)

law Laws.key:
  {Q.conjugate(key(N.Construct{})) == key(N.Refute{}) : N.Category}

def Laws.key():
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
      observe(Q.quaternion(zero, zero, zero, zero), key(sign), Byte.to_quaternion(byte))
    case _: observe(previous, key(sign), Byte.to_quaternion(byte))

law Laws.write:
  {read(write(N.Refute{}, N.Construct{}, Byte.alphabet()), N.Refute{}) ==
   N.polarity(Byte.alphabet()) : N.Category}

def Laws.write():
  {==}
