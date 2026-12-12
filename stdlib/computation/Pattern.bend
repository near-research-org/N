import ../N.bend as N
import ../algebra/Monoid.bend as Monoid
import ../collections/Map.bend as Map
import ../collections/Option.bend as Option
import ../collections/Pair.bend as Pair
import ../logic/Boolean.bend as Boolean
import ../logic/Chu.bend as Chu
import ../logic/Equality.bend as Equality
import ../logic/Substitution.bend as Substitution
import ../machine_learning/Prediction.bend as Prediction

def expand(~read: N.Category -> N.Category -> N.Category,
          +remaining: N.Category, +slots: N.Category) -> N.Category:
  match remaining:
    case N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}:
      next = Substitution.substitute(~read, Map.lookup(slots, i), sign, rest, remaining)
      N.Parallel{next, slots}
    case _: N.Parallel{remaining, slots}

law Laws.expand:
  for ~read: N.Category -> N.Category -> N.Category
  for i: N.Category
  for sign: N.Category
  for rest: N.Category
  for slots: N.Category
  for values: N.Category
  {expand(~read, N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, Map.put(slots, i, values)) ==
   N.Parallel{Substitution.reveal(~read, values, sign, rest), Map.put(slots, i, values)} : N.Category}

def Laws.expand(read, i, sign, rest, slots, values):
  %Map.Laws.put(slots, i, values) :
    {expand(~read, N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, Map.put(slots, i, values)) ==
     N.Parallel{Substitution.substitute(~read, _, sign, rest, N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}),
                Map.put(slots, i, values)} : N.Category}
  {==}

def enter(~read: N.Category -> N.Category -> N.Category,
          +remaining: N.Category, +slots: N.Category) -> N.Category:
  match remaining:
    case N.Sequence{N.Tick{N.Pile{N.Parallel{i, _}}}, rest}:
      Boolean.choose(Equality.equal(Map.lookup(slots, i), N.Pile{N.Construct{}}), enter(~read, rest, slots), expand(~read, remaining, slots))
    case _: N.Parallel{remaining, slots}

law Laws.enter:
  for ~read: N.Category -> N.Category -> N.Category
  for +i: N.Category
  for sign: N.Category
  for rest: N.Category
  for +slots: N.Category
  {enter(~read, N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, Map.put(slots, i, N.Construct{})) ==
   enter(~read, rest, Map.put(slots, i, N.Construct{})) : N.Category}

def Laws.enter(read, i, sign, rest, slots):
  %Map.Laws.put(slots, i, N.Construct{}) :
    {enter(~read, N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, Map.put(slots, i, N.Construct{})) ==
     Boolean.choose(Equality.equal(_, N.Pile{N.Construct{}}), enter(~read, rest, Map.put(slots, i, N.Construct{})),
      expand(~read, N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, Map.put(slots, i, N.Construct{}))) : N.Category}
  {==}

def capture(~read: N.Category -> N.Category -> N.Category,
            ~write: N.Category -> N.Category -> N.Category -> N.Category,
            stop: N.Category, +i: N.Category, sign: N.Category, observed: N.Category,
            +slots: N.Category, remaining: N.Category, tail: N.Category) -> N.Category:
  match stop:
    case N.Construct{}:
      held = Option.value(Map.lookup(slots, i), N.Construct{})
      enter(~read, tail, Map.put(slots, i, held))
    case _:
      held = Option.value(Map.lookup(slots, i), N.Construct{})
      state = write(N.Refute{}, sign, observed)
      N.Parallel{remaining, Map.put(slots, i, N.Sequence{state, held})}

law Laws.capture:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for i: N.Category
  for sign: N.Category
  for x: N.Category
  for remaining: N.Category
  for tail: N.Category
  {capture(~read, ~write, N.Construct{}, i, sign, x, N.Construct{}, remaining, tail) ==
   enter(~read, tail, Map.put(N.Construct{}, i, N.Construct{})) : N.Category}

def Laws.capture(read, write, i, sign, x, remaining, tail):
  {==}

def advance(~read: N.Category -> N.Category -> N.Category,
            ~write: N.Category -> N.Category -> N.Category -> N.Category,
            +cursor: N.Category, +observed: N.Category) -> N.Category:
  match cursor:
    case N.Parallel{N.Sequence{N.Parallel{hi, lo}, rest}, slots}:
      Boolean.choose(Chu.feedback(N.Parallel{hi, lo}, observed), enter(~read, rest, slots), N.Refute{})
    case N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, slots}:
      enter(~read, rest, Substitution.bind(~write, slots, i, sign, observed))
    case N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Sequence{stop, rest}}, slots}:
      capture(~read, ~write, Chu.feedback(stop, observed), i, sign, observed, slots, Pair.first(cursor), rest)
    case _: N.Refute{}

law Laws.advance:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for hi: N.Category
  for lo: N.Category
  for rest: N.Category
  for slots: N.Category
  {advance(~read, ~write, N.Parallel{N.Sequence{N.Parallel{hi, lo}, rest}, slots}, N.Parallel{hi, lo}) ==
   enter(~read, rest, slots) : N.Category}

def Laws.advance(read, write, hi, lo, rest, slots):
  %Chu.Laws.feedback(N.Parallel{hi, lo}) :
    {advance(~read, ~write, N.Parallel{N.Sequence{N.Parallel{hi, lo}, rest}, slots}, N.Parallel{hi, lo}) ==
     Boolean.choose(_, enter(~read, rest, slots), N.Refute{}) : N.Category}
  {==}

def prime(~read: N.Category -> N.Category -> N.Category,
          ~write: N.Category -> N.Category -> N.Category -> N.Category,
          input: N.Category, cursor: N.Category) -> N.Category:
  match input cursor:
    case _ N.Refute{}: N.Refute{}
    case N.Construct{} _: cursor
    case N.Sequence{x, xs} _:
      prime(~read, ~write, xs, advance(~read, ~write, cursor, x))
    case _ _: N.Refute{}

law Laws.prime:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for input: N.Category
  {prime(~read, ~write, input, N.Refute{}) == N.Refute{} : N.Category}

def Laws.prime(read, write, input):
  match input:
    case N.Construct{}: {==}
    case N.Sequence{_, _}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

def resume(~read: N.Category -> N.Category -> N.Category,
           ~write: N.Category -> N.Category -> N.Category -> N.Category,
           cursor: N.Category, +saved: N.Category) -> N.Category:
  match cursor:
    case N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{+i, +sign}}}, rest}, +slots}:
      typed = Option.value(Map.lookup(slots, i), N.Construct{})
      expected = Substitution.substitute(~read, Map.lookup(saved, i), sign, rest, N.Refute{})
      prior = Monoid.combine(Map.remove(slots, i), saved)
      prefix = Substitution.reveal(~read, typed, sign, N.Construct{})
      prime(~read, ~write, prefix, N.Parallel{expected, prior})
    case N.Parallel{remaining, slots}: N.Parallel{remaining, Monoid.combine(slots, saved)}
    case _: N.Refute{}

law Laws.resume:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for i: N.Category
  for sign: N.Category
  for rest: N.Category
  for saved: N.Category
  {Prediction.predict(~read,
     resume(~read, ~write, N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, N.Construct{}}, saved)) ==
   Substitution.recall(~read, Map.lookup(saved, i), sign) : N.Category}

def Laws.resume(read, write, i, sign, rest, saved):
  {==}
