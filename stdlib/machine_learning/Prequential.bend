import ../N.bend as N
import ../collections/List.bend as Items
import ../collections/Map.bend as Map
import ../collections/Option.bend as Option
import ../collections/Pair.bend as Pair
import ../computation/Session.bend as Session
import ../logic/Boolean.bend as Boolean
import ../logic/Chu.bend as Chu
import ../algebra/Arithmetic.bend as Arithmetic
import ../algebra/Monoid.bend as Monoid
import ../encoding/Byte.bend as Byte
import ../information/Factorization.bend as Factorization
import ../information/PrefixCode.bend as PrefixCode
import ../statistics/Variance.bend as Variance
import ./Compression.bend as Compression
import ./Prediction.bend as Prediction
import ./Prior.bend as Prior

def code(feedback: N.Category, width: N.Category) -> N.Category:
  match feedback:
    case N.Construct{}: N.Tick{N.Construct{}}
    case N.Refute{}: N.Tick{width}
    case _: width

law Laws.code:
  for width: N.Category
  {code(N.Refute{}, width) == Arithmetic.add(code(N.Construct{}, width), width) : N.Category}

def Laws.code(width):
  {==}

def certified(length: N.Category, +width: N.Category) -> N.Category:
  Variance.within(code(N.Construct{}, width), code(N.Refute{}, width), length)

law Laws.certified:
  for feedback: N.Category
  {certified(code(feedback, Byte.width()), Byte.width()) == N.Construct{} : N.Category}

def Laws.certified(feedback):
  match feedback:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

def loss(prediction: N.Category, observed: N.Category, width: N.Category) -> N.Category:
  match prediction:
    case N.Pile{value}: code(Chu.feedback(value, observed), width)
    case _: width

law Laws.loss:
  for x: N.Category
  for width: N.Category
  {loss(N.Pile{x}, x, width) == N.Tick{N.Construct{}} : N.Category}

def Laws.loss(x, width):
  %Chu.Laws.feedback(x) : {loss(N.Pile{x}, x, width) == code(_, width) : N.Category}
  {==}

def score(description: N.Category, bits: N.Category, work: N.Category) -> N.Category:
  Arithmetic.add(description, Arithmetic.add(bits, work))

law Laws.score:
  for p: N.Category
  for bits: N.Category
  for work: N.Category
  for width: N.Category
  {score(p, Arithmetic.add(bits, width), work) == score(p, bits, Arithmetic.add(width, work)) : N.Category}

def Laws.score(p, bits, work, width):
  %Arithmetic.Laws.add(bits, width, work) :
    {score(p, Arithmetic.add(bits, width), work) ==
     Arithmetic.add(p, _) : N.Category}
  {==}

def measure(source: N.Category, bits: N.Category, width: N.Category) -> N.Category:
  +body = source
  score(PrefixCode.length(body, width), bits, Factorization.work(body))

law Laws.measure:
  for source: N.Category
  for width: N.Category
  {measure(source, N.Construct{}, width) == Compression.cost(source, width) : N.Category}

def Laws.measure(source, width):
  {==}

def resolve(~read: N.Category -> N.Category -> N.Category,
            ~write: N.Category -> N.Category -> N.Category -> N.Category,
            prediction: N.Category, cursor: N.Category, prefix: N.Category, available: N.Category) -> N.Category:
  match prediction:
    case N.Pile{_}: N.Parallel{cursor, available}
    case _:
      +result = Prior.search(~read, ~write, prefix, available)
      +choice = Pair.first(result)
      prior: N.Category = N.Parallel{Prediction.emit(choice, N.Construct{}), N.Construct{}}
      N.Parallel{Boolean.choose(Option.present(choice), prior, cursor), Pair.second(result)}

law Laws.resolve:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for x: N.Category
  for cursor: N.Category
  for prefix: N.Category
  for available: N.Category
  {resolve(~read, ~write, N.Pile{x}, cursor, prefix, available) == N.Parallel{cursor, available} : N.Category}

def Laws.resolve(read, write, x, cursor, prefix, available):
  {==}

def estimate(source: N.Category, expense: N.Category, width: N.Category) -> N.Category:
  match expense:
    case N.Construct{}: measure(source, N.Construct{}, width)
    case _: expense

law Laws.estimate:
  for source: N.Category
  for width: N.Category
  for cost: N.Category
  {N.Parallel{estimate(source, N.Construct{}, width), estimate(source, N.Tick{cost}, width)} ==
   N.Parallel{Compression.cost(source, width), N.Tick{cost}} : N.Category}

def Laws.estimate(source, width, cost):
  {==}

def opening(previous: N.Category, jobs: N.Category, active: N.Category, run: N.Category) -> N.Category:
  match previous:
    case N.Parallel{_, N.Parallel{N.Sequence{_, _}, _}}: run
    case _:
      match active:
        case N.Parallel{index, _}: Map.lookup(jobs, index)
        case _: N.Refute{}

law Laws.opening:
  for index: N.Category
  for x: N.Category
  for xs: N.Category
  for slots: N.Category
  for jobs: N.Category
  for active: N.Category
  for run: N.Category
  {opening(N.Parallel{index, N.Parallel{N.Sequence{x, xs}, slots}}, jobs, active, run) == run : N.Category}

def Laws.opening(index, x, xs, slots, jobs, active, run):
  {==}

def feedback(~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
            +base: N.Category, index: N.Category, +income: N.Category, +cost: N.Category,
            +width: N.Category, +bits: N.Category, increment: N.Category) -> N.Category:
  next = Boolean.choose(certified(bits, width), post(base, index, income, cost), N.Refute{})
  run: N.Category = N.Parallel{base, N.Parallel{income, cost}}
  N.Parallel{next, N.Parallel{run, increment}}

law Laws.feedback:
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for base: N.Category
  for index: N.Category
  for income: N.Category
  for cost: N.Category
  for x: N.Category
  for y: N.Category
  for increment: N.Category
  {feedback(~post, base, index, income, cost, Byte.width(), loss(N.Pile{x}, y, Byte.width()), increment) ==
   N.Parallel{post(base, index, income, cost), N.Parallel{N.Parallel{base, N.Parallel{income, cost}}, increment}} : N.Category}

def Laws.feedback(post, base, index, income, cost, x, y, increment):
  %Laws.certified(Chu.feedback(x, y)) :
    {feedback(~post, base, index, income, cost, Byte.width(), loss(N.Pile{x}, y, Byte.width()), increment) ==
     N.Parallel{Boolean.choose(_, post(base, index, income, cost), N.Refute{}),
                N.Parallel{N.Parallel{base, N.Parallel{income, cost}}, increment}} : N.Category}
  {==}

def charge(~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
           prediction: N.Category, state: N.Category, index: N.Category,
           run: N.Category, +width: N.Category, +bits: N.Category) -> N.Category:
  match prediction:
    case N.Pile{_}:
      match run:
        case N.Pile{source}:
          +cost = measure(source, bits, width)
          feedback(~post, state, index, width, cost, width, bits, cost)
        case N.Parallel{base, N.Parallel{income, expense}}:
          feedback(~post, base, index, Arithmetic.add(width, income), Arithmetic.add(bits, expense), width, bits, bits)
        case _: N.Refute{}
    case _: N.Parallel{state, N.Parallel{run, bits}}

law Laws.charge:
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for state: N.Category
  for index: N.Category
  for source: N.Category
  for +x: N.Category
  for +y: N.Category
  {charge(~post, N.Pile{x}, state, index, N.Pile{source}, Byte.width(), loss(N.Pile{x}, y, Byte.width())) ==
   N.Parallel{post(state, index, Byte.width(), measure(source, loss(N.Pile{x}, y, Byte.width()), Byte.width())),
              N.Parallel{N.Parallel{state, N.Parallel{Byte.width(), measure(source, loss(N.Pile{x}, y, Byte.width()), Byte.width())}},
                         measure(source, loss(N.Pile{x}, y, Byte.width()), Byte.width())}} : N.Category}

def Laws.charge(post, state, index, source, x, y):
  +cost = measure(source, loss(N.Pile{x}, y, Byte.width()), Byte.width())
  Laws.feedback(~post, state, index, Byte.width(), cost, x, y, cost)

law Laws.continue_run:
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for base: N.Category
  for state: N.Category
  for index: N.Category
  for income: N.Category
  for expense: N.Category
  for +x: N.Category
  for +y: N.Category
  {charge(~post, N.Pile{x}, state, index, N.Parallel{base, N.Parallel{income, expense}},
          Byte.width(), loss(N.Pile{x}, y, Byte.width())) ==
   N.Parallel{post(base, index, Arithmetic.add(Byte.width(), income),
                   Arithmetic.add(loss(N.Pile{x}, y, Byte.width()), expense)),
              N.Parallel{N.Parallel{base, N.Parallel{Arithmetic.add(Byte.width(), income),
                                                     Arithmetic.add(loss(N.Pile{x}, y, Byte.width()), expense)}},
                         loss(N.Pile{x}, y, Byte.width())}} : N.Category}

def Laws.continue_run(post, base, state, index, income, expense, x, y):
  +bits = loss(N.Pile{x}, y, Byte.width())
  Laws.feedback(~post, base, index, Arithmetic.add(Byte.width(), income), Arithmetic.add(bits, expense), x, y, bits)

def accumulate(~read: N.Category -> N.Category -> N.Category,
               ~write: N.Category -> N.Category -> N.Category -> N.Category,
               ~load: N.Category -> N.Category -> N.Category,
               ~save: N.Category -> N.Category -> N.Category -> N.Category,
               ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
               observations: N.Category, +past: N.Category, +state: N.Category,
               +session: N.Category, bits: N.Category, +width: N.Category, run: N.Category) -> N.Category:
  match observations:
    case N.Construct{}:
      next = Session.retain(~save, Pair.first(session), state)
      N.Parallel{next, N.Parallel{bits, Pair.second(Pair.second(session))}}
    case N.Sequence{+x, xs}:
      +retained = Session.retain(~save, Pair.first(session), state)
      +turn = Session.resume(~read, ~write, session, past)
      +active = Pair.first(turn)
      +cursor = Session.context(~read, ~write, ~load, active, retained, Pair.second(Pair.second(Pair.second(turn))))
      +specialist = Prediction.predict(~read, cursor)
      +decision = resolve(~read, ~write, specialist, cursor, Items.reverse(past), Pair.second(Pair.second(turn)))
      +length = loss(Prediction.predict(~read, Pair.first(decision)), x, width)
      current = opening(Pair.first(session), Pair.first(Pair.second(session)), active, run)
      +bill = charge(~post, specialist, retained, Pair.first(active), current, width, length)
      queue: N.Category = N.Parallel{Pair.first(Pair.second(turn)), Pair.second(decision)}
      next = Session.advance(~read, ~write, N.Parallel{active, queue}, x)
      accumulate(~read, ~write, ~load, ~save, ~post, xs, N.Sequence{x, past}, Pair.first(bill), next,
                 Arithmetic.add(Pair.second(Pair.second(bill)), bits), width, Pair.first(Pair.second(bill)))
    case _: N.Refute{}

law Laws.accumulate:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for past: N.Category
  for state: N.Category
  for session: N.Category
  for bits: N.Category
  for width: N.Category
  for run: N.Category
  for index: N.Category
  for slots: N.Category
  for available: N.Category
  for x: N.Category
  for xs: N.Category
  {N.Parallel{accumulate(~read, ~write, ~load, ~save, ~post, N.Construct{}, past, state, session, bits, width, run),
     accumulate(~read, ~write, ~load, ~save, ~post, N.Sequence{x, xs}, past, state,
       N.Parallel{N.Parallel{index, N.Parallel{N.Construct{}, slots}}, N.Parallel{N.Construct{}, available}},
       bits, width, run)} ==
   N.Parallel{N.Parallel{Session.retain(~save, Pair.first(session), state),
                         N.Parallel{bits, Pair.second(Pair.second(session))}},
     accumulate(~read, ~write, ~load, ~save, ~post, N.Sequence{x, xs}, past, save(state, index, slots),
       Session.begin(N.Parallel{N.Construct{}, available}), bits, width, N.Refute{})} : N.Category}

def Laws.accumulate(read, write, load, save, post, past, state, session, bits, width, run, index, slots, available, x, xs):
  {==}

def evaluate(~read: N.Category -> N.Category -> N.Category,
             ~write: N.Category -> N.Category -> N.Category -> N.Category,
             ~load: N.Category -> N.Category -> N.Category,
             ~save: N.Category -> N.Category -> N.Category -> N.Category,
             ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
             observations: N.Category, +past: N.Category, +state: N.Category,
             +session: N.Category, bits: N.Category, +width: N.Category) -> N.Category:
  accumulate(~read, ~write, ~load, ~save, ~post, observations, past, state, session, bits, width, N.Refute{})

law Laws.evaluate:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for x: N.Category
  for xs: N.Category
  for past: N.Category
  for state: N.Category
  for space: N.Category
  for bits: N.Category
  for width: N.Category
  {evaluate(~read, ~write, ~load, ~save, ~post, N.Sequence{x, xs}, past, state,
            Session.begin(N.Parallel{N.Construct{}, N.Parallel{N.Construct{}, space}}), bits, width) ==
   evaluate(~read, ~write, ~load, ~save, ~post, xs, N.Sequence{x, past}, state,
            Session.begin(N.Parallel{N.Construct{}, N.Parallel{N.Construct{}, space}}), Arithmetic.add(width, bits), width) : N.Category}

def Laws.evaluate(read, write, load, save, post, x, xs, past, state, space, bits, width):
  {==}

law Laws.idle:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for observations: N.Category
  for +past: N.Category
  for state: N.Category
  for available: N.Category
  for bits: N.Category
  for +width: N.Category
  {Pair.first(evaluate(~read, ~write, ~load, ~save, ~post, observations, past, state,
                       Session.begin(N.Parallel{N.Construct{}, available}), bits, width)) ==
   Boolean.choose(Monoid.monoid(observations), state, N.Refute{}) : N.Category}

def Laws.idle(read, write, load, save, post, observations, past, state, available, bits, width):
  match observations:
    case N.Construct{}: {==}
    case N.Sequence{+x, xs}:
      +decision = resolve(~read, ~write, N.Refute{}, N.Refute{}, Items.reverse(past), available)
      length = loss(Prediction.predict(~read, Pair.first(decision)), x, width)
      Laws.idle(~read, ~write, ~load, ~save, ~post, xs, N.Sequence{x, past}, state, Pair.second(decision),
                Arithmetic.add(length, bits), width)
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.retain:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for observations: N.Category
  for past: N.Category
  for state: N.Category
  for index: N.Category
  for slots: N.Category
  for available: N.Category
  for bits: N.Category
  for width: N.Category
  {Pair.first(evaluate(~read, ~write, ~load, ~save, ~post, observations, past, state,
      N.Parallel{N.Parallel{index, N.Parallel{N.Construct{}, slots}}, N.Parallel{N.Construct{}, available}},
      bits, width)) ==
   Boolean.choose(Monoid.monoid(observations), save(state, index, slots), N.Refute{}) : N.Category}

def Laws.retain(read, write, load, save, post, observations, past, state, index, slots, available, bits, width):
  match observations:
    case N.Sequence{x, xs}:
      Laws.idle(~read, ~write, ~load, ~save, ~post, N.Sequence{x, xs}, past, save(state, index, slots), available, bits, width)
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
