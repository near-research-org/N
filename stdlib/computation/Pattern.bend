import ../N.bend as N
import ./Capacity.bend as Capacity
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
      Boolean.choose(Equality.equal(Map.lookup(slots, i), N.Pile{N.Construct{}}), enter(~read, rest, slots), expand(state => sign => N.Tick{read(state, sign)}, remaining, slots))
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
      expand(state => direction => N.Tick{read(state, direction)}, N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, Map.put(slots, i, N.Construct{}))) : N.Category}
  {==}

def capture(~read: N.Category -> N.Category -> N.Category,
            ~write: N.Category -> N.Category -> N.Category -> N.Category,
            allowed: N.Category, stop: N.Category, i: N.Category, sign: N.Category, observed: N.Category,
            held: N.Category, others: N.Category, remaining: N.Category, tail: N.Category) -> N.Category:
  match allowed stop:
    case N.Construct{} N.Construct{}:
      enter(~read, tail, N.Sequence{N.Parallel{i, held}, others})
    case N.Construct{} N.Refute{}:
      state = write(N.Refute{}, sign, observed)
      N.Parallel{remaining, N.Sequence{N.Parallel{i, N.Sequence{state, held}}, others}}
    case _ _: N.Refute{}

law Laws.capture:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for stop: N.Category
  for i: N.Category
  for sign: N.Category
  for x: N.Category
  for held: N.Category
  for others: N.Category
  for remaining: N.Category
  for tail: N.Category
  {capture(~read, ~write, N.Refute{}, stop, i, sign, x, held, others, remaining, tail) == N.Refute{} : N.Category}

def Laws.capture(read, write, stop, i, sign, x, held, others, remaining, tail):
  {==}

def bind(~read: N.Category -> N.Category -> N.Category,
         ~write: N.Category -> N.Category -> N.Category -> N.Category,
         allowed: N.Category, slots: N.Category, i: N.Category, sign: N.Category, observed: N.Category,
         rest: N.Category) -> N.Category:
  match allowed:
    case N.Construct{}: enter(~read, rest, Substitution.bind(~write, slots, i, sign, observed))
    case _: N.Refute{}

law Laws.bind:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for slots: N.Category
  for i: N.Category
  for sign: N.Category
  for x: N.Category
  for rest: N.Category
  {bind(~read, ~write, N.Refute{}, slots, i, sign, x, rest) == N.Refute{} : N.Category}

def Laws.bind(read, write, slots, i, sign, x, rest):
  {==}

def advance(~read: N.Category -> N.Category -> N.Category,
            ~write: N.Category -> N.Category -> N.Category -> N.Category,
            +cursor: N.Category, +observed: N.Category, +space: N.Category) -> N.Category:
  match cursor:
    case N.Parallel{N.Sequence{N.Tick{N.Parallel{hi, lo}}, rest}, slots}:
      Boolean.choose(Chu.feedback(N.Parallel{hi, lo}, observed), enter(~read, rest, slots), N.Refute{})
    case N.Parallel{N.Sequence{N.Parallel{hi, lo}, rest}, slots}:
      Boolean.choose(Chu.feedback(N.Parallel{hi, lo}, observed), enter(~read, rest, slots), N.Refute{})
    case N.Parallel{N.Sequence{N.Pile{N.Parallel{+i, sign}}, rest}, +slots}:
      bind(~read, ~write, Capacity.room(N.Construct{}, Map.remove(slots, i), space), slots, i, sign, observed, rest)
    case N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{+i, sign}}}, N.Sequence{stop, rest}}, +slots}:
      +held = Option.value(Map.lookup(slots, i), N.Construct{})
      +others = Map.remove(slots, i)
      +done = Chu.feedback(stop, observed)
      allowed = Boolean.choose(done, Capacity.fits(N.Sequence{N.Parallel{i, held}, others}, N.Construct{}, space), Capacity.room(held, others, space))
      capture(~read, ~write, allowed, done, i, sign, observed, held, others, Pair.first(cursor), rest)
    case N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{+i, sign}}}, N.Construct{}}, +slots}:
      +held = Option.value(Map.lookup(slots, i), N.Construct{})
      +others = Map.remove(slots, i)
      capture(~read, ~write, Capacity.room(held, others, space), N.Refute{},
              i, sign, observed, held, others, Pair.first(cursor), N.Construct{})
    case _: N.Refute{}

law Laws.advance:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for hi: N.Category
  for lo: N.Category
  for rest: N.Category
  for slots: N.Category
  for space: N.Category
  {advance(~read, ~write, N.Parallel{N.Sequence{N.Parallel{hi, lo}, rest}, slots}, N.Parallel{hi, lo}, space) ==
   enter(~read, rest, slots) : N.Category}

def Laws.advance(read, write, hi, lo, rest, slots, space):
  %Chu.Laws.feedback(N.Parallel{hi, lo}) :
    {advance(~read, ~write, N.Parallel{N.Sequence{N.Parallel{hi, lo}, rest}, slots}, N.Parallel{hi, lo}, space) ==
     Boolean.choose(_, enter(~read, rest, slots), N.Refute{}) : N.Category}
  {==}

def prefix(~read: N.Category -> N.Category -> N.Category,
          ~write: N.Category -> N.Category -> N.Category -> N.Category,
          input: N.Category, cursor: N.Category, +space: N.Category) -> N.Category:
  match input cursor:
    case _ N.Refute{}: N.Refute{}
    case N.Construct{} _: cursor
    case N.Sequence{x, xs} _:
      prefix(~read, ~write, xs, advance(~read, ~write, cursor, x, space), space)
    case _ _: N.Refute{}

law Laws.prefix:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for i: N.Category
  for sign: N.Category
  for x: N.Category
  for xs: N.Category
  for slots: N.Category
  for space: N.Category
  for enough: {Capacity.room(Option.value(Map.lookup(slots, i), N.Construct{}), Map.remove(slots, i), space) == N.Construct{} : N.Category}
  {prefix(~read, ~write, N.Sequence{x, xs},
     N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Construct{}}, slots}, space) ==
   prefix(~read, ~write, xs,
     N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Construct{}},
       Map.put(slots, i, N.Sequence{write(N.Refute{}, sign, x), Option.value(Map.lookup(slots, i), N.Construct{})})}, space) : N.Category}

def Laws.prefix(read, write, i, sign, x, xs, slots, space, enough):
  %enough :
    {prefix(~read, ~write, N.Sequence{x, xs},
       N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Construct{}}, slots}, space) ==
     prefix(~read, ~write, xs, capture(~read, ~write, _, N.Refute{}, i, sign, x,
       Option.value(Map.lookup(slots, i), N.Construct{}), Map.remove(slots, i),
       N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Construct{}}, N.Construct{}), space) : N.Category}
  {==}

def finish(+cursor: N.Category, space: N.Category) -> N.Category:
  match cursor:
    case N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{+i, _}}}, N.Construct{}}, +slots}:
      held = Option.value(Map.lookup(slots, i), N.Construct{})
      +closed = Map.put(slots, i, held)
      Boolean.choose(Capacity.fits(closed, N.Construct{}, space), N.Parallel{N.Construct{}, closed}, N.Refute{})
    case _: cursor

law Laws.finish:
  for i: N.Category
  for sign: N.Category
  for slots: N.Category
  for space: N.Category
  for enough: {Capacity.fits(Map.put(slots, i, Option.value(Map.lookup(slots, i), N.Construct{})), N.Construct{}, space) == N.Construct{} : N.Category}
  {finish(N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Construct{}}, slots}, space) ==
   N.Parallel{N.Construct{}, Map.put(slots, i, Option.value(Map.lookup(slots, i), N.Construct{}))} : N.Category}

def Laws.finish(i, sign, slots, space, enough):
  %enough :
    {finish(N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Construct{}}, slots}, space) ==
     Boolean.choose(_, N.Parallel{N.Construct{}, Map.put(slots, i, Option.value(Map.lookup(slots, i), N.Construct{}))}, N.Refute{}) : N.Category}
  {==}

def prime(~read: N.Category -> N.Category -> N.Category,
          ~write: N.Category -> N.Category -> N.Category -> N.Category,
          input: N.Category, cursor: N.Category, +space: N.Category) -> N.Category:
  finish(prefix(~read, ~write, input, cursor, space), space)

law Laws.prime:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for input: N.Category
  for space: N.Category
  for i: N.Category
  for sign: N.Category
  {N.Parallel{prime(~read, ~write, input, N.Refute{}, space),
              prime(~read, ~write, N.Construct{},
                N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Construct{}}, N.Construct{}}, space)} ==
   N.Parallel{N.Refute{}, Boolean.choose(Capacity.room(N.Construct{}, N.Construct{}, space),
     N.Parallel{N.Construct{}, Map.put(N.Construct{}, i, N.Construct{})}, N.Refute{})} : N.Category}

def Laws.prime(read, write, input, space, i, sign):
  match input:
    case N.Construct{}: {==}
    case N.Sequence{_, _}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

def restore(~read: N.Category -> N.Category -> N.Category,
           ~write: N.Category -> N.Category -> N.Category -> N.Category,
           allowed: N.Category, cursor: N.Category, +saved: N.Category, space: N.Category) -> N.Category:
  match allowed cursor:
    case N.Construct{} N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{+i, +sign}}}, +rest}, +slots}:
      typed = Option.value(Map.lookup(slots, i), N.Construct{})
      +column = Map.lookup(saved, i)
      tail = Prediction.delimit(Prediction.mark(rest, Map.put(slots, i, N.Construct{})))
      expected = Substitution.substitute(state => direction => N.Tick{read(state, direction)}, column, sign, tail, N.Refute{})
      +prior = Monoid.combine(Map.remove(slots, i), saved)
      observed = Substitution.reveal(~read, typed, sign, N.Construct{})
      Boolean.choose(Option.present(column), prefix(~read, ~write, observed, N.Parallel{expected, prior}, space),
                     N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, prior})
    case N.Construct{} N.Parallel{remaining, +slots}: N.Parallel{Prediction.mark(remaining, slots), Monoid.combine(slots, saved)}
    case _ _: N.Refute{}

law Laws.restore:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for cursor: N.Category
  for saved: N.Category
  for space: N.Category
  {restore(~read, ~write, N.Refute{}, cursor, saved, space) == N.Refute{} : N.Category}

def Laws.restore(read, write, cursor, saved, space):
  {==}

law Laws.waiting:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for +i: N.Category
  for +sign: N.Category
  for +rest: N.Category
  for +slots: N.Category
  for +saved: N.Category
  for space: N.Category
  for missing: {N.Refute{} == Map.lookup(saved, i) : N.Category}
  {restore(~read, ~write, N.Construct{}, N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, slots}, saved, space) ==
   N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, Monoid.combine(Map.remove(slots, i), saved)} : N.Category}

def Laws.waiting(read, write, i, sign, rest, slots, saved, space, missing):
  +prior = Monoid.combine(Map.remove(slots, i), saved)
  +pending: N.Category = N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, prior}
  +observed = Substitution.reveal(~read, Option.value(Map.lookup(slots, i), N.Construct{}), sign, N.Construct{})
  tail = Prediction.delimit(Prediction.mark(rest, Map.put(slots, i, N.Construct{})))
  %missing :
    {Boolean.choose(Option.present(_), prefix(~read, ~write, observed,
       N.Parallel{Substitution.substitute(state => direction => N.Tick{read(state, direction)}, _, sign, tail, N.Refute{}), prior}, space),
       pending) == pending : N.Category}
  {==}

law Laws.restored:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for +i: N.Category
  for +sign: N.Category
  for +rest: N.Category
  for +slots: N.Category
  for +saved: N.Category
  for space: N.Category
  for states: N.Category
  for found: {N.Pile{states} == Map.lookup(saved, i) : N.Category}
  {restore(~read, ~write, N.Construct{}, N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, slots}, saved, space) ==
   prefix(~read, ~write, Substitution.reveal(~read, Option.value(Map.lookup(slots, i), N.Construct{}), sign, N.Construct{}),
     N.Parallel{Substitution.reveal(state => direction => N.Tick{read(state, direction)}, states, sign,
       Prediction.delimit(Prediction.mark(rest, Map.put(slots, i, N.Construct{})))), Monoid.combine(Map.remove(slots, i), saved)}, space) : N.Category}

def Laws.restored(read, write, i, sign, rest, slots, saved, space, states, found):
  +prior = Monoid.combine(Map.remove(slots, i), saved)
  +observed = Substitution.reveal(~read, Option.value(Map.lookup(slots, i), N.Construct{}), sign, N.Construct{})
  +tail = Prediction.delimit(Prediction.mark(rest, Map.put(slots, i, N.Construct{})))
  %found :
    {Boolean.choose(Option.present(_), prefix(~read, ~write, observed,
       N.Parallel{Substitution.substitute(state => direction => N.Tick{read(state, direction)}, _, sign, tail, N.Refute{}), prior}, space),
       N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, prior}) ==
     prefix(~read, ~write, observed, N.Parallel{Substitution.reveal(state => direction => N.Tick{read(state, direction)}, states, sign, tail), prior}, space) : N.Category}
  {==}

def resume(~read: N.Category -> N.Category -> N.Category,
           ~write: N.Category -> N.Category -> N.Category -> N.Category,
           +cursor: N.Category, +saved: N.Category, +space: N.Category) -> N.Category:
  restore(~read, ~write, Capacity.fits(Pair.second(cursor), saved, space), cursor, saved, space)

law Laws.resume:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for i: N.Category
  for sign: N.Category
  for rest: N.Category
  for saved: N.Category
  for space: N.Category
  for enough: {N.Construct{} == Capacity.fits(N.Construct{}, saved, space) : N.Category}
  {Prediction.predict(~read,
     resume(~read, ~write, N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, N.Construct{}}, saved, space)) ==
   Substitution.recall(~read, Map.lookup(saved, i), sign) : N.Category}

def Laws.resume(read, write, i, sign, rest, saved, space, enough):
  %enough :
    {Prediction.predict(~read, restore(~read, ~write, _, N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, N.Construct{}}, saved, space)) ==
     Substitution.recall(~read, Map.lookup(saved, i), sign) : N.Category}
  {==}

law Laws.replay:
  for ~read: N.Category -> N.Category -> N.Category
  for +i: N.Category
  for sign: N.Category
  for rest: N.Category
  for +slots: N.Category
  for +state: N.Category
  for +states: N.Category
  {enter(~read, N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, Map.put(slots, i, N.Sequence{state, states})) ==
   N.Parallel{Substitution.reveal(value => direction => N.Tick{read(value, direction)}, states, sign,
                                 N.Sequence{N.Tick{read(state, sign)}, rest}),
              Map.put(slots, i, N.Sequence{state, states})} : N.Category}

def Laws.replay(read, i, sign, rest, slots, state, states):
  %Map.Laws.put(slots, i, N.Sequence{state, states}) :
    {enter(~read, N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, Map.put(slots, i, N.Sequence{state, states})) ==
     Boolean.choose(Equality.equal(_, N.Pile{N.Construct{}}), enter(~read, rest, Map.put(slots, i, N.Sequence{state, states})),
       N.Parallel{Substitution.substitute(value => direction => N.Tick{read(value, direction)}, _, sign, rest,
                    N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}), Map.put(slots, i, N.Sequence{state, states})}) : N.Category}
  {==}

law Laws.consume:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for hi: N.Category
  for lo: N.Category
  for rest: N.Category
  for slots: N.Category
  for observed: N.Category
  for space: N.Category
  {advance(~read, ~write, N.Parallel{N.Sequence{N.Tick{N.Parallel{hi, lo}}, rest}, slots}, observed, space) ==
   advance(~read, ~write, N.Parallel{N.Sequence{N.Parallel{hi, lo}, rest}, slots}, observed, space) : N.Category}

def Laws.consume(read, write, hi, lo, rest, slots, observed, space):
  {==}

law Laws.reject:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for hi: N.Category
  for lo: N.Category
  for rest: N.Category
  for slots: N.Category
  for observed: N.Category
  for space: N.Category
  for mismatch: {Chu.feedback(N.Parallel{hi, lo}, observed) == N.Refute{} : N.Category}
  {advance(~read, ~write, N.Parallel{N.Sequence{N.Parallel{hi, lo}, rest}, slots}, observed, space) == N.Refute{} : N.Category}

def Laws.reject(read, write, hi, lo, rest, slots, observed, space, mismatch):
  %mismatch :
    {advance(~read, ~write, N.Parallel{N.Sequence{N.Parallel{hi, lo}, rest}, slots}, observed, space) ==
     Boolean.choose(_, enter(~read, rest, slots), N.Refute{}) : N.Category}
  {==}

law Laws.record:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for slots: N.Category
  for i: N.Category
  for sign: N.Category
  for observed: N.Category
  for rest: N.Category
  for space: N.Category
  for enough: {Capacity.room(N.Construct{}, Map.remove(slots, i), space) == N.Construct{} : N.Category}
  {advance(~read, ~write, N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, slots}, observed, space) ==
   enter(~read, rest, Substitution.bind(~write, slots, i, sign, observed)) : N.Category}

def Laws.record(read, write, slots, i, sign, observed, rest, space, enough):
  %enough :
    {advance(~read, ~write, N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, slots}, observed, space) ==
     bind(~read, ~write, _, slots, i, sign, observed, rest) : N.Category}
  {==}

law Laws.full:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for slots: N.Category
  for i: N.Category
  for sign: N.Category
  for observed: N.Category
  for rest: N.Category
  for space: N.Category
  for denied: {Capacity.room(N.Construct{}, Map.remove(slots, i), space) == N.Refute{} : N.Category}
  {advance(~read, ~write, N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, slots}, observed, space) == N.Refute{} : N.Category}

def Laws.full(read, write, slots, i, sign, observed, rest, space, denied):
  %denied :
    {advance(~read, ~write, N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, slots}, observed, space) ==
     bind(~read, ~write, _, slots, i, sign, observed, rest) : N.Category}
  {==}

law Laws.delimiter:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for +slots: N.Category
  for +i: N.Category
  for sign: N.Category
  for +stop: N.Category
  for rest: N.Category
  for space: N.Category
  for enough: {Capacity.fits(Map.put(slots, i, Option.value(Map.lookup(slots, i), N.Construct{})), N.Construct{}, space) == N.Construct{} : N.Category}
  {advance(~read, ~write, N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Sequence{stop, rest}}, slots}, stop, space) ==
   enter(~read, rest, Map.put(slots, i, Option.value(Map.lookup(slots, i), N.Construct{}))) : N.Category}

def Laws.delimiter(read, write, slots, i, sign, stop, rest, space, enough):
  +held = Option.value(Map.lookup(slots, i), N.Construct{})
  +others = Map.remove(slots, i)
  +remaining: N.Category = N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Sequence{stop, rest}}
  %Equality.Laws.symmetry(Chu.feedback(stop, stop), N.Construct{}, Chu.Laws.feedback(stop)) :
    {capture(~read, ~write, Boolean.choose(_, Capacity.fits(Map.put(slots, i, held), N.Construct{}, space),
       Capacity.room(held, others, space)), _, i, sign, stop, held, others, remaining, rest) ==
     enter(~read, rest, Map.put(slots, i, held)) : N.Category}
  %enough :
    {capture(~read, ~write, Capacity.fits(Map.put(slots, i, held), N.Construct{}, space), N.Construct{}, i, sign, stop, held, others, remaining, rest) ==
     capture(~read, ~write, _, N.Construct{}, i, sign, stop, held, others, remaining, rest) : N.Category}
  {==}

law Laws.extend:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for +slots: N.Category
  for +i: N.Category
  for sign: N.Category
  for +stop: N.Category
  for rest: N.Category
  for observed: N.Category
  for space: N.Category
  for different: {N.Refute{} == Chu.feedback(stop, observed) : N.Category}
  for enough: {N.Construct{} == Capacity.room(Option.value(Map.lookup(slots, i), N.Construct{}), Map.remove(slots, i), space) : N.Category}
  {advance(~read, ~write, N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Sequence{stop, rest}}, slots}, observed, space) ==
   N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Sequence{stop, rest}},
              Map.put(slots, i, N.Sequence{write(N.Refute{}, sign, observed), Option.value(Map.lookup(slots, i), N.Construct{})})} : N.Category}

def Laws.extend(read, write, slots, i, sign, stop, rest, observed, space, different, enough):
  +held = Option.value(Map.lookup(slots, i), N.Construct{})
  +others = Map.remove(slots, i)
  +remaining: N.Category = N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Sequence{stop, rest}}
  %different :
    {capture(~read, ~write, Boolean.choose(_, Capacity.fits(Map.put(slots, i, held), N.Construct{}, space),
       Capacity.room(held, others, space)), _, i, sign, observed, held, others, remaining, rest) ==
     N.Parallel{remaining, Map.put(slots, i, N.Sequence{write(N.Refute{}, sign, observed), held})} : N.Category}
  %enough :
    {capture(~read, ~write, _, N.Refute{}, i, sign, observed, held, others, remaining, rest) ==
     N.Parallel{remaining, Map.put(slots, i, N.Sequence{write(N.Refute{}, sign, observed), held})} : N.Category}
  {==}

law Laws.overflow:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for cursor: N.Category
  for saved: N.Category
  for space: N.Category
  for denied: {Capacity.fits(Pair.second(cursor), saved, space) == N.Refute{} : N.Category}
  {resume(~read, ~write, cursor, saved, space) == N.Refute{} : N.Category}

def Laws.overflow(read, write, cursor, saved, space, denied):
  %denied :
    {resume(~read, ~write, cursor, saved, space) == restore(~read, ~write, _, cursor, saved, space) : N.Category}
  {==}

law Laws.refuse_close:
  for i: N.Category
  for sign: N.Category
  for slots: N.Category
  for space: N.Category
  for denied: {Capacity.fits(Map.put(slots, i, Option.value(Map.lookup(slots, i), N.Construct{})), N.Construct{}, space) == N.Refute{} : N.Category}
  {finish(N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Construct{}}, slots}, space) == N.Refute{} : N.Category}

def Laws.refuse_close(i, sign, slots, space, denied):
  %denied :
    {finish(N.Parallel{N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Construct{}}, slots}, space) ==
     Boolean.choose(_, N.Parallel{N.Construct{}, Map.put(slots, i, Option.value(Map.lookup(slots, i), N.Construct{}))}, N.Refute{}) : N.Category}
  {==}

law Laws.preserve:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for i: N.Category
  for sign: N.Category
  for rest: N.Category
  for slots: N.Category
  for saved: N.Category
  for space: N.Category
  for enough: {N.Construct{} == Capacity.fits(slots, saved, space) : N.Category}
  {resume(~read, ~write, N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, slots}, saved, space) ==
   N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, Prediction.mark(rest, slots)}, Monoid.combine(slots, saved)} : N.Category}

def Laws.preserve(read, write, i, sign, rest, slots, saved, space, enough):
  %enough :
    {restore(~read, ~write, _, N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, slots}, saved, space) ==
     N.Parallel{N.Sequence{N.Pile{N.Parallel{i, sign}}, Prediction.mark(rest, slots)}, Monoid.combine(slots, saved)} : N.Category}
  {==}
