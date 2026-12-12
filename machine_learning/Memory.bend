import ../stdlib/N.bend as N
import ../stdlib/algebra/Quaternion.bend as Q
import ../stdlib/logic/Boolean.bend as Boolean
import ../stdlib/logic/Equality.bend as Equality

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
