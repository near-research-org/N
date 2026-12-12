import ../N.bend as N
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
