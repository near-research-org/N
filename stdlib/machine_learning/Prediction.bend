import ../N.bend as N
import ../collections/Map.bend as Map
import ../logic/Substitution.bend as Substitution

def predict(~read: N.Category -> N.Category -> N.Category,
            cursor: N.Category) -> N.Category:
  match cursor:
    case N.Parallel{N.Sequence{N.Parallel{hi, lo}, _}, _}: N.Pile{N.Parallel{hi, lo}}
    case N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, _}, slots}:
      Substitution.recall(~read, Map.lookup(slots, i), sign)
    case _: N.Refute{}

law Laws.predict:
  for ~read: N.Category -> N.Category -> N.Category
  for i: N.Category
  for sign: N.Category
  for rest: N.Category
  for slots: N.Category
  for state: N.Category
  {predict(~read, N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, Map.put(slots, i, state)}) ==
   Substitution.recall(~read, N.Pile{state}, sign) : N.Category}

def Laws.predict(read, i, sign, rest, slots, state):
  %Map.Laws.put(slots, i, state) :
    {predict(~read, N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, Map.put(slots, i, state)}) ==
     Substitution.recall(~read, _, sign) : N.Category}
  {==}

def emit(prediction: N.Category, tail: N.Category) -> N.Category:
  match prediction:
    case N.Pile{x}: N.Sequence{x, tail}
    case _: N.Construct{}

law Laws.emit:
  for x: N.Category
  for tail: N.Category
  {emit(N.Pile{x}, tail) == N.Sequence{x, tail} : N.Category}

def Laws.emit(x, tail):
  {==}

def complete(~read: N.Category -> N.Category -> N.Category,
             remaining: N.Category, +slots: N.Category) -> N.Category:
  match remaining:
    case N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}:
      Substitution.substitute(~read, Map.lookup(slots, i), sign, complete(~read, rest, slots), N.Construct{})
    case N.Sequence{atom, rest}:
      next = predict(~read, N.Parallel{N.Sequence{atom, N.Construct{}}, slots})
      emit(next, complete(~read, rest, slots))
    case _: N.Construct{}

law Laws.complete:
  for ~read: N.Category -> N.Category -> N.Category
  for a: N.Category
  for b: N.Category
  for rest: N.Category
  for slots: N.Category
  {complete(~read, N.Sequence{N.Parallel{a, b}, rest}, slots) ==
   N.Sequence{N.Parallel{a, b}, complete(~read, rest, slots)} : N.Category}

def Laws.complete(read, a, b, rest, slots):
  {==}

law Laws.stop:
  for ~read: N.Category -> N.Category -> N.Category
  for slots: N.Category
  for tail: N.Category
  {N.Parallel{predict(~read, N.Parallel{N.Construct{}, slots}), emit(N.Refute{}, tail)} ==
   N.Parallel{N.Refute{}, complete(~read, N.Construct{}, slots)} : N.Category}

def Laws.stop(read, slots, tail):
  {==}

law Laws.recall:
  for ~read: N.Category -> N.Category -> N.Category
  for i: N.Category
  for sign: N.Category
  for rest: N.Category
  for slots: N.Category
  for state: N.Category
  {complete(~read, N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, Map.put(slots, i, state)) ==
   N.Sequence{read(state, sign), complete(~read, rest, Map.put(slots, i, state))} : N.Category}

def Laws.recall(read, i, sign, rest, slots, state):
  %Map.Laws.put(slots, i, state) :
    {complete(~read, N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, Map.put(slots, i, state)) ==
     emit(Substitution.recall(~read, _, sign), complete(~read, rest, Map.put(slots, i, state))) : N.Category}
  {==}

law Laws.expand:
  for ~read: N.Category -> N.Category -> N.Category
  for i: N.Category
  for sign: N.Category
  for rest: N.Category
  for slots: N.Category
  for states: N.Category
  {complete(~read, N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, Map.put(slots, i, states)) ==
   Substitution.reveal(~read, states, sign, complete(~read, rest, Map.put(slots, i, states))) : N.Category}

def Laws.expand(read, i, sign, rest, slots, states):
  %Map.Laws.put(slots, i, states) :
    {complete(~read, N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, Map.put(slots, i, states)) ==
     Substitution.substitute(~read, _, sign, complete(~read, rest, Map.put(slots, i, states)), N.Construct{}) : N.Category}
  {==}
