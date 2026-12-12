import ../N.bend as N
import ../collections/List.bend as Items
import ../collections/Option.bend as Option
import ../collections/Pair.bend as Pair
import ../computation/Session.bend as Session
import ../logic/Boolean.bend as Boolean
import ../logic/Chu.bend as Chu
import ../algebra/Arithmetic.bend as Arithmetic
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

def feedback(~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
             prediction: N.Category, state: N.Category, index: N.Category,
             +width: N.Category, +bits: N.Category) -> N.Category:
  match prediction:
    case N.Pile{_}: Boolean.choose(certified(bits, width), post(state, index, width, bits), N.Refute{})
    case _: state

law Laws.feedback:
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for state: N.Category
  for index: N.Category
  for x: N.Category
  for observed: N.Category
  {feedback(~post, N.Pile{x}, state, index, Byte.width(), loss(N.Pile{x}, observed, Byte.width())) ==
   post(state, index, Byte.width(), loss(N.Pile{x}, observed, Byte.width())) : N.Category}

def Laws.feedback(post, state, index, x, observed):
  %Laws.certified(Chu.feedback(x, observed)) :
    {feedback(~post, N.Pile{x}, state, index, Byte.width(), loss(N.Pile{x}, observed, Byte.width())) ==
     Boolean.choose(_, post(state, index, Byte.width(), loss(N.Pile{x}, observed, Byte.width())), N.Refute{}) : N.Category}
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

def evaluate(~read: N.Category -> N.Category -> N.Category,
             ~write: N.Category -> N.Category -> N.Category -> N.Category,
             ~load: N.Category -> N.Category -> N.Category,
             ~save: N.Category -> N.Category -> N.Category -> N.Category,
             ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
             observations: N.Category, +past: N.Category, +state: N.Category,
             +session: N.Category, bits: N.Category, +width: N.Category) -> N.Category:
  match observations:
    case N.Construct{}:
      next = Session.retain(~save, Pair.first(session), state)
      N.Parallel{next, N.Parallel{bits, Pair.second(Pair.second(session))}}
    case N.Sequence{+x, xs}:
      +turn = Session.resume(~read, ~write, session, past)
      +active = Pair.first(turn)
      +cursor = Session.context(~read, ~write, ~load, active, state)
      +specialist = Prediction.predict(~read, cursor)
      +decision = resolve(~read, ~write, specialist, cursor, Items.reverse(past), Pair.second(Pair.second(turn)))
      +length = loss(Prediction.predict(~read, Pair.first(decision)), x, width)
      updated = feedback(~post, specialist, state, Pair.first(active), width, length)
      queue: N.Category = N.Parallel{Pair.first(Pair.second(turn)), Pair.second(decision)}
      next = Session.advance(~read, ~write, N.Parallel{active, queue}, x)
      evaluate(~read, ~write, ~load, ~save, ~post, xs, N.Sequence{x, past}, updated, next,
               Arithmetic.add(length, bits), width)
    case _: N.Refute{}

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
