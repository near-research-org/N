import ../N.bend as N
import ../algebra/Monoid.bend as Monoid
import ./Equality.bend as Equality
import ../collections/Map.bend as Map
import ../collections/Option.bend as Option

def bind(~write: N.Category -> N.Category -> N.Category -> N.Category,
         +slots: N.Category, +i: N.Category, sign: N.Category, value: N.Category) -> N.Category:
  previous = Option.value(Map.lookup(slots, i), N.Refute{})
  Map.put(slots, i, write(previous, sign, value))

law Laws.bind:
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for +slots: N.Category
  for +i: N.Category
  for sign: N.Category
  for value: N.Category
  {Map.lookup(bind(~write, slots, i, sign, value), i) ==
   N.Pile{write(Option.value(Map.lookup(slots, i), N.Refute{}), sign, value)} : N.Category}

def Laws.bind(write, slots, i, sign, value):
  Map.Laws.put(slots, i, write(Option.value(Map.lookup(slots, i), N.Refute{}), sign, value))

def recall(~read: N.Category -> N.Category -> N.Category,
           slot: N.Category, sign: N.Category) -> N.Category:
  match slot:
    case N.Pile{state}: N.Pile{read(state, sign)}
    case _: N.Refute{}

law Laws.recall:
  for ~read: N.Category -> N.Category -> N.Category
  for sign: N.Category
  {recall(~read, N.Refute{}, sign) == N.Refute{} : N.Category}

def Laws.recall(read, sign):
  {==}

def reveal(~read: N.Category -> N.Category -> N.Category,
           states: N.Category, +sign: N.Category, tail: N.Category) -> N.Category:
  match states:
    case N.Construct{}: tail
    case N.Sequence{state, rest}:
      reveal(~read, rest, sign, N.Sequence{read(state, sign), tail})
    case _: N.Refute{}

law Laws.reveal:
  for ~read: N.Category -> N.Category -> N.Category
  for state: N.Category
  for sign: N.Category
  for tail: N.Category
  {reveal(~read, N.Sequence{state, N.Construct{}}, sign, tail) ==
   N.Sequence{read(state, sign), tail} : N.Category}

def Laws.reveal(read, state, sign, tail):
  {==}

def substitute(~read: N.Category -> N.Category -> N.Category,
               slot: N.Category, sign: N.Category, rest: N.Category, fallback: N.Category) -> N.Category:
  match slot:
    case N.Pile{states}: reveal(~read, states, sign, rest)
    case _: fallback

law Laws.substitute:
  for ~read: N.Category -> N.Category -> N.Category
  for sign: N.Category
  for rest: N.Category
  for fallback: N.Category
  {substitute(~read, N.Pile{N.Construct{}}, sign, rest, fallback) == rest : N.Category}

def Laws.substitute(read, sign, rest, fallback):
  {==}

law Laws.bind_other:
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for +slots: N.Category
  for +i: N.Category
  for sign: N.Category
  for value: N.Category
  for +query: N.Category
  for +distinct: {Equality.equal(query, i) == N.Refute{} : N.Category}
  {Map.lookup(bind(~write, slots, i, sign, value), query) ==
   Map.lookup(slots, query) : N.Category}

def Laws.bind_other(write, slots, i, sign, value, query, distinct):
  Map.Laws.put_other(slots, i, write(Option.value(Map.lookup(slots, i), N.Refute{}), sign, value), query, distinct)

law Laws.recall_bound:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for +slots: N.Category
  for +i: N.Category
  for sign: N.Category
  for value: N.Category
  for direction: N.Category
  {recall(~read, Map.lookup(bind(~write, slots, i, sign, value), i), direction) ==
   N.Pile{read(write(Option.value(Map.lookup(slots, i), N.Refute{}), sign, value), direction)} : N.Category}

def Laws.recall_bound(read, write, slots, i, sign, value, direction):
  %Laws.bind(~write, slots, i, sign, value) :
    {recall(~read, Map.lookup(bind(~write, slots, i, sign, value), i), direction) == recall(~read, _, direction) : N.Category}
  {==}

law Laws.reveal_step:
  for ~read: N.Category -> N.Category -> N.Category
  for state: N.Category
  for states: N.Category
  for sign: N.Category
  for tail: N.Category
  {reveal(~read, N.Sequence{state, states}, sign, tail) ==
   reveal(~read, states, sign, N.Sequence{read(state, sign), tail}) : N.Category}

def Laws.reveal_step(read, state, states, sign, tail):
  {==}

law Laws.substitute_bound:
  for ~read: N.Category -> N.Category -> N.Category
  for states: N.Category
  for sign: N.Category
  for rest: N.Category
  for fallback: N.Category
  {substitute(~read, N.Pile{states}, sign, rest, fallback) ==
   reveal(~read, states, sign, rest) : N.Category}

def Laws.substitute_bound(read, states, sign, rest, fallback):
  {==}

law Laws.substitute_missing:
  for ~read: N.Category -> N.Category -> N.Category
  for sign: N.Category
  for rest: N.Category
  for fallback: N.Category
  {substitute(~read, N.Refute{}, sign, rest, fallback) ==
   fallback : N.Category}

def Laws.substitute_missing(read, sign, rest, fallback):
  {==}

law Laws.reveal_append:
  for ~read: N.Category -> N.Category -> N.Category
  for states: N.Category
  for rest: N.Category
  for +sign: N.Category
  for tail: N.Category
  for valid: {Monoid.monoid(states) == N.Construct{} : N.Category}
  {reveal(~read, Monoid.combine(states, rest), sign, tail) ==
   reveal(~read, rest, sign, reveal(~read, states, sign, tail)) : N.Category}

def Laws.reveal_append(read, states, rest, sign, tail, valid):
  match states:
    case N.Construct{}: {==}
    case N.Sequence{state, more}:
      Laws.reveal_append(~read, more, rest, sign, N.Sequence{read(state, sign), tail}, valid)
    case N.Refute{}: Equality.Laws.contradiction(N.Refute{}, reveal(~read, rest, sign, N.Refute{}), valid)
    case N.Pile{_}: Equality.Laws.contradiction(N.Refute{}, reveal(~read, rest, sign, N.Refute{}), valid)
    case N.Tick{_}: Equality.Laws.contradiction(N.Refute{}, reveal(~read, rest, sign, N.Refute{}), valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Refute{}, reveal(~read, rest, sign, N.Refute{}), valid)
