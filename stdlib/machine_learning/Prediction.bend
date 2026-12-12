import ../N.bend as N
import ../logic/Boolean.bend as Boolean
import ../collections/Option.bend as Option
import ../logic/Equality.bend as Equality
import ../collections/Map.bend as Map
import ../logic/Substitution.bend as Substitution

def forecast(~read: N.Category -> N.Category -> N.Category,
             atom: N.Category, slots: N.Category) -> N.Category:
  match atom:
    case N.Tick{N.Parallel{hi, lo}}: N.Pile{N.Parallel{hi, lo}}
    case N.Parallel{hi, lo}: N.Pile{N.Parallel{hi, lo}}
    case N.Pile{N.Parallel{i, sign}}: Substitution.recall(~read, Map.lookup(slots, i), sign)
    case _: N.Refute{}

def predict(~read: N.Category -> N.Category -> N.Category,
            cursor: N.Category) -> N.Category:
  match cursor:
    case N.Parallel{N.Sequence{atom, _}, slots}: forecast(~read, atom, slots)
    case _: N.Refute{}

law Laws.forecast:
  for ~read: N.Category -> N.Category -> N.Category
  for atom: N.Category
  for rest: N.Category
  for slots: N.Category
  {predict(~read, N.Parallel{N.Sequence{atom, rest}, slots}) == forecast(~read, atom, slots) : N.Category}

def Laws.forecast(read, atom, rest, slots):
  {==}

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

law Laws.replay:
  for ~read: N.Category -> N.Category -> N.Category
  for hi: N.Category
  for lo: N.Category
  for rest: N.Category
  for slots: N.Category
  {complete(~read, N.Sequence{N.Tick{N.Parallel{hi, lo}}, rest}, slots) ==
   N.Sequence{N.Parallel{hi, lo}, complete(~read, rest, slots)} : N.Category}

def Laws.replay(read, hi, lo, rest, slots):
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

def unfold(~read: N.Category -> N.Category -> N.Category,
           remaining: N.Category, +slots: N.Category) -> N.Category:
  match remaining:
    case N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}:
      Substitution.substitute(state => direction => N.Tick{read(state, direction)},
        Map.lookup(slots, i), sign, unfold(~read, rest, slots), N.Construct{})
    case N.Sequence{atom, rest}: N.Sequence{atom, unfold(~read, rest, slots)}
    case _: N.Construct{}

law Laws.unfold:
  for ~read: N.Category -> N.Category -> N.Category
  for i: N.Category
  for sign: N.Category
  for rest: N.Category
  for slots: N.Category
  for states: N.Category
  {unfold(~read, N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, Map.put(slots, i, states)) ==
   Substitution.reveal(state => direction => N.Tick{read(state, direction)}, states, sign,
     unfold(~read, rest, Map.put(slots, i, states))) : N.Category}

def Laws.unfold(read, i, sign, rest, slots, states):
  %Map.Laws.put(slots, i, states) :
    {unfold(~read, N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, Map.put(slots, i, states)) ==
     Substitution.substitute(state => direction => N.Tick{read(state, direction)}, _, sign,
       unfold(~read, rest, Map.put(slots, i, states)), N.Construct{}) : N.Category}
  {==}

def clip(items: N.Category, time: N.Category) -> N.Category:
  match items:
    case N.Sequence{N.Tick{N.Parallel{a, b}}, rest}:
      match time:
        case N.Tick{left}: N.Sequence{N.Tick{N.Parallel{a, b}}, clip(rest, left)}
        case _: N.Construct{}
    case N.Sequence{N.Tick{_}, _}: N.Construct{}
    case N.Sequence{atom, rest}: N.Sequence{atom, clip(rest, time)}
    case _: N.Construct{}

def limit(~read: N.Category -> N.Category -> N.Category,
          +cursor: N.Category, time: N.Category) -> N.Category:
  match cursor:
    case N.Parallel{N.Sequence{atom, rest}, +slots}:
      N.Parallel{N.Sequence{atom, clip(unfold(~read, rest, slots), time)}, slots}
    case _: cursor

law Laws.limit:
  for ~read: N.Category -> N.Category -> N.Category
  for cursor: N.Category
  for time: N.Category
  {predict(~read, limit(~read, cursor, time)) == predict(~read, cursor) : N.Category}

def Laws.limit(read, cursor, time):
  match cursor:
    case N.Parallel{N.Sequence{atom, rest}, slots}: {==}
    case N.Parallel{N.Construct{}, _}: {==}
    case N.Parallel{N.Refute{}, _}: {==}
    case N.Parallel{N.Pile{_}, _}: {==}
    case N.Parallel{N.Tick{_}, _}: {==}
    case N.Parallel{N.Parallel{_, _}, _}: {==}
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Sequence{_, _}: {==}

def within(items: N.Category, time: N.Category) -> N.Category:
  match items:
    case N.Construct{}: N.Construct{}
    case N.Sequence{N.Tick{N.Parallel{_, _}}, rest}:
      match time:
        case N.Tick{left}: within(rest, left)
        case _: N.Refute{}
    case N.Sequence{N.Tick{_}, _}: N.Refute{}
    case N.Sequence{_, rest}: within(rest, time)
    case _: N.Refute{}

law Laws.clip:
  for items: N.Category
  for time: N.Category
  {within(clip(items, time), time) == N.Construct{} : N.Category}

def Laws.clip(items, time):
  match items:
    case N.Sequence{N.Tick{N.Parallel{_, _}}, rest}:
      match time:
        case N.Tick{left}: Laws.clip(rest, left)
        case N.Construct{}: {==}
        case N.Refute{}: {==}
        case N.Pile{_}: {==}
        case N.Parallel{_, _}: {==}
        case N.Sequence{_, _}: {==}
    case N.Sequence{N.Tick{N.Construct{}}, _}: {==}
    case N.Sequence{N.Tick{N.Refute{}}, _}: {==}
    case N.Sequence{N.Tick{N.Tick{_}}, _}: {==}
    case N.Sequence{N.Tick{N.Pile{_}}, _}: {==}
    case N.Sequence{N.Tick{N.Sequence{_, _}}, _}: {==}
    case N.Sequence{N.Construct{}, rest}: Laws.clip(rest, time)
    case N.Sequence{N.Refute{}, rest}: Laws.clip(rest, time)
    case N.Sequence{N.Pile{_}, rest}: Laws.clip(rest, time)
    case N.Sequence{N.Parallel{_, _}, rest}: Laws.clip(rest, time)
    case N.Sequence{N.Sequence{_, _}, rest}: Laws.clip(rest, time)
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.within:
  for items: N.Category
  for time: N.Category
  for fits: {within(items, time) == N.Construct{} : N.Category}
  {clip(items, time) == items : N.Category}

def Laws.within(items, time, fits):
  match items:
    case N.Sequence{N.Tick{N.Parallel{a, b}}, rest}:
      match time:
        case N.Tick{left}:
          %Laws.within(rest, left, fits) : {clip(items, time) == N.Sequence{N.Tick{N.Parallel{a, b}}, _} : N.Category}
          {==}
        case N.Construct{}: Equality.Laws.contradiction(N.Construct{}, items, fits)
        case N.Refute{}: Equality.Laws.contradiction(N.Construct{}, items, fits)
        case N.Pile{_}: Equality.Laws.contradiction(N.Construct{}, items, fits)
        case N.Parallel{_, _}: Equality.Laws.contradiction(N.Construct{}, items, fits)
        case N.Sequence{_, _}: Equality.Laws.contradiction(N.Construct{}, items, fits)
    case N.Sequence{N.Tick{N.Construct{}}, _}: Equality.Laws.contradiction(N.Construct{}, items, fits)
    case N.Sequence{N.Tick{N.Refute{}}, _}: Equality.Laws.contradiction(N.Construct{}, items, fits)
    case N.Sequence{N.Tick{N.Tick{_}}, _}: Equality.Laws.contradiction(N.Construct{}, items, fits)
    case N.Sequence{N.Tick{N.Pile{_}}, _}: Equality.Laws.contradiction(N.Construct{}, items, fits)
    case N.Sequence{N.Tick{N.Sequence{_, _}}, _}: Equality.Laws.contradiction(N.Construct{}, items, fits)
    case N.Sequence{N.Construct{}, rest}:
      %Laws.within(rest, time, fits) : {clip(items, time) == N.Sequence{N.Construct{}, _} : N.Category}
      {==}
    case N.Sequence{N.Refute{}, rest}:
      %Laws.within(rest, time, fits) : {clip(items, time) == N.Sequence{N.Refute{}, _} : N.Category}
      {==}
    case N.Sequence{N.Pile{x}, rest}:
      %Laws.within(rest, time, fits) : {clip(items, time) == N.Sequence{N.Pile{x}, _} : N.Category}
      {==}
    case N.Sequence{N.Parallel{a, b}, rest}:
      %Laws.within(rest, time, fits) : {clip(items, time) == N.Sequence{N.Parallel{a, b}, _} : N.Category}
      {==}
    case N.Sequence{N.Sequence{a, b}, rest}:
      %Laws.within(rest, time, fits) : {clip(items, time) == N.Sequence{N.Sequence{a, b}, _} : N.Category}
      {==}
    case N.Construct{}: {==}
    case N.Refute{}: Equality.Laws.contradiction(N.Construct{}, items, fits)
    case N.Pile{_}: Equality.Laws.contradiction(N.Construct{}, items, fits)
    case N.Tick{_}: Equality.Laws.contradiction(N.Construct{}, items, fits)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Construct{}, items, fits)

def delimit(+rest: N.Category) -> N.Category:
  match rest:
    case N.Sequence{N.Parallel{a, b}, tail}: N.Sequence{N.Tick{N.Parallel{a, b}}, tail}
    case _: rest

law Laws.delimit:
  for a: N.Category
  for b: N.Category
  for tail: N.Category
  for time: N.Category
  {N.Parallel{clip(delimit(N.Sequence{N.Parallel{a, b}, tail}), N.Construct{}),
              clip(delimit(N.Sequence{N.Parallel{a, b}, tail}), N.Tick{time})} ==
   N.Parallel{N.Construct{}, N.Sequence{N.Tick{N.Parallel{a, b}}, clip(tail, time)}} : N.Category}

def Laws.delimit(a, b, tail, time):
  {==}

def mark(remaining: N.Category, +bound: N.Category) -> N.Category:
  match remaining:
    case N.Sequence{N.Tick{N.Pile{N.Parallel{+i, sign}}}, rest}:
      +tail = mark(rest, Map.put(bound, i, N.Construct{}))
      N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}},
                 Boolean.choose(Option.present(Map.lookup(bound, i)), tail, delimit(tail))}
    case N.Sequence{atom, rest}: N.Sequence{atom, mark(rest, bound)}
    case _: N.Construct{}

law Laws.mark:
  for +i: N.Category
  for sign: N.Category
  for a: N.Category
  for b: N.Category
  for rest: N.Category
  for +bound: N.Category
  for fresh: {Map.lookup(bound, i) == N.Refute{} : N.Category}
  {mark(N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Sequence{N.Parallel{a, b}, rest}}, bound) ==
   N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Sequence{N.Tick{N.Parallel{a, b}}, mark(rest, Map.put(bound, i, N.Construct{}))}} : N.Category}

def Laws.mark(i, sign, a, b, rest, bound, fresh):
  +tail: N.Category = N.Sequence{N.Parallel{a, b}, mark(rest, Map.put(bound, i, N.Construct{}))}
  %fresh :
    {mark(N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, N.Sequence{N.Parallel{a, b}, rest}}, bound) ==
     N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, Boolean.choose(Option.present(_), tail, delimit(tail))} : N.Category}
  {==}

law Laws.mark_bound:
  for +i: N.Category
  for sign: N.Category
  for rest: N.Category
  for +bound: N.Category
  for states: N.Category
  for known: {Map.lookup(bound, i) == N.Pile{states} : N.Category}
  {mark(N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, bound) ==
   N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, mark(rest, Map.put(bound, i, N.Construct{}))} : N.Category}

def Laws.mark_bound(i, sign, rest, bound, states, known):
  +tail = mark(rest, Map.put(bound, i, N.Construct{}))
  %known :
    {mark(N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, rest}, bound) ==
     N.Sequence{N.Tick{N.Pile{N.Parallel{i, sign}}}, Boolean.choose(Option.present(_), tail, delimit(tail))} : N.Category}
  {==}

law Laws.forecast_literal:
  for ~read: N.Category -> N.Category -> N.Category
  for a: N.Category
  for b: N.Category
  for slots: N.Category
  {forecast(~read, N.Parallel{a, b}, slots) == N.Pile{N.Parallel{a, b}} : N.Category}

def Laws.forecast_literal(read, a, b, slots):
  {==}

law Laws.forecast_replay:
  for ~read: N.Category -> N.Category -> N.Category
  for a: N.Category
  for b: N.Category
  for slots: N.Category
  {forecast(~read, N.Tick{N.Parallel{a, b}}, slots) == N.Pile{N.Parallel{a, b}} : N.Category}

def Laws.forecast_replay(read, a, b, slots):
  {==}

law Laws.limit_tail:
  for ~read: N.Category -> N.Category -> N.Category
  for atom: N.Category
  for rest: N.Category
  for slots: N.Category
  for time: N.Category
  {limit(~read, N.Parallel{N.Sequence{atom, rest}, slots}, time) ==
   N.Parallel{N.Sequence{atom, clip(unfold(~read, rest, slots), time)}, slots} : N.Category}

def Laws.limit_tail(read, atom, rest, slots, time):
  {==}

law Laws.limit_within:
  for ~read: N.Category -> N.Category -> N.Category
  for +atom: N.Category
  for +rest: N.Category
  for +slots: N.Category
  for +time: N.Category
  for +tail: N.Category
  for result: {N.Parallel{N.Sequence{atom, tail}, slots} ==
               limit(~read, N.Parallel{N.Sequence{atom, rest}, slots}, time) : N.Category}
  {within(tail, time) == N.Construct{} : N.Category}

def Laws.limit_within(read, atom, rest, slots, time, tail, result):
  +suffix = clip(unfold(~read, rest, slots), time)
  +cursor: N.Category = N.Parallel{N.Sequence{atom, tail}, slots}
  +same: {Equality.equal(cursor, N.Parallel{N.Sequence{atom, suffix}, slots}) == N.Construct{} : N.Category} =
    %result : {Equality.equal(cursor, _) == N.Construct{} : N.Category}
    Equality.Laws.equal(cursor)
  +items = Boolean.Laws.left(Equality.equal(N.Sequence{atom, tail}, N.Sequence{atom, suffix}), Equality.equal(slots, slots), same)
  +equal = Boolean.Laws.right(Equality.equal(atom, atom), Equality.equal(tail, suffix), items)
  %Equality.Laws.symmetry(tail, suffix, Equality.Laws.reflect(tail, suffix, equal)) : {within(_, time) == N.Construct{} : N.Category}
  Laws.clip(unfold(~read, rest, slots), time)
