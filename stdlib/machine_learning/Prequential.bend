import ../N.bend as N
import ../collections/List.bend as Items
import ../collections/Map.bend as Map
import ../collections/Option.bend as Option
import ../collections/Pair.bend as Pair
import ../computation/Capacity.bend as Capacity
import ../computation/Session.bend as Session
import ../computation/Resources.bend as Resources
import ../logic/Equality.bend as Equality
import ../logic/Boolean.bend as Boolean
import ../logic/Chu.bend as Chu
import ../algebra/Arithmetic.bend as Arithmetic
import ../algebra/Monoid.bend as Monoid
import ../encoding/Byte.bend as Byte
import ../information/Factorization.bend as Factorization
import ../information/PrefixCode.bend as PrefixCode
import ../statistics/Variance.bend as Variance
import ../collections/Array.bend as Array
import ../economics/Account.bend as Account
import ../economics/Capital.bend as Capital
import ../economics/Ledger.bend as Ledger
import ../numbers/Natural.bend as Natural
import ../numbers/Order.bend as Order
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

def fallback(~read: N.Category -> N.Category -> N.Category,
             ~write: N.Category -> N.Category -> N.Category -> N.Category,
             cursor: N.Category, prefix: N.Category, +available: N.Category) -> N.Category:
  match cursor:
    case N.Parallel{N.Sequence{N.Tick{_}, N.Sequence{_, _}}, _}:
      +time = Pair.first(available)
      +space = Pair.second(available)
      +shares = Resources.split(time, time)
      +result = Prior.search(~read, ~write, prefix, N.Parallel{Pair.second(shares), space})
      remaining = Arithmetic.add(Pair.first(shares), Pair.first(Pair.second(result)))
      N.Parallel{Pair.first(result), N.Parallel{remaining, space}}
    case _: Prior.search(~read, ~write, prefix, available)

law Laws.idle_prior:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for prefix: N.Category
  for available: N.Category
  {fallback(~read, ~write, N.Refute{}, prefix, available) == Prior.search(~read, ~write, prefix, available) : N.Category}

def Laws.idle_prior(read, write, prefix, available):
  {==}

law Laws.shared_prior:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for atom: N.Category
  for next: N.Category
  for rest: N.Category
  for slots: N.Category
  for prefix: N.Category
  for +time: N.Category
  for +space: N.Category
  for choice: N.Category
  for change: N.Category
  for result: {N.Parallel{choice, N.Parallel{change, space}} ==
    Prior.search(~read, ~write, prefix, N.Parallel{Pair.second(Resources.split(time, time)), space}) : N.Category}
  {fallback(~read, ~write, N.Parallel{N.Sequence{N.Tick{atom}, N.Sequence{next, rest}}, slots}, prefix, N.Parallel{time, space}) ==
   N.Parallel{choice, N.Parallel{Arithmetic.add(Pair.first(Resources.split(time, time)), change), space}} : N.Category}

def Laws.shared_prior(read, write, atom, next, rest, slots, prefix, time, space, choice, change, result):
  %result :
    {N.Parallel{Pair.first(_), N.Parallel{Arithmetic.add(Pair.first(Resources.split(time, time)), Pair.first(Pair.second(_))), space}} ==
     N.Parallel{choice, N.Parallel{Arithmetic.add(Pair.first(Resources.split(time, time)), change), space}} : N.Category}
  {==}

def resolve(~read: N.Category -> N.Category -> N.Category,
            ~write: N.Category -> N.Category -> N.Category -> N.Category,
            prediction: N.Category, +cursor: N.Category, prefix: N.Category, +available: N.Category) -> N.Category:
  match prediction:
    case N.Pile{_}: N.Parallel{Prediction.limit(~read, cursor, Pair.first(available)), available}
    case _:
      +result = fallback(~read, ~write, cursor, prefix, available)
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
  {resolve(~read, ~write, N.Pile{x}, cursor, prefix, available) == N.Parallel{Prediction.limit(~read, cursor, Pair.first(available)), available} : N.Category}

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
    case N.Parallel{old, N.Parallel{N.Sequence{_, _}, _}}:
      match active:
        case N.Parallel{+index, _}: Boolean.choose(Equality.equal(old, index), run, Map.lookup(jobs, index))
        case _: N.Refute{}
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
  {opening(N.Parallel{index, N.Parallel{N.Sequence{x, xs}, slots}}, jobs, N.Parallel{index, active}, run) == run : N.Category}

def Laws.opening(index, x, xs, slots, jobs, active, run):
  %Equality.Laws.symmetry(Equality.equal(index, index), N.Construct{}, Equality.Laws.equal(index)) :
    {Boolean.choose(_, run, Map.lookup(jobs, index)) == run : N.Category}
  {==}

law Laws.switch:
  for old: N.Category
  for index: N.Category
  for x: N.Category
  for xs: N.Category
  for slots: N.Category
  for jobs: N.Category
  for cursor: N.Category
  for run: N.Category
  for different: {N.Refute{} == Equality.equal(old, index) : N.Category}
  {opening(N.Parallel{old, N.Parallel{N.Sequence{x, xs}, slots}}, jobs, N.Parallel{index, cursor}, run) ==
   Map.lookup(jobs, index) : N.Category}

def Laws.switch(old, index, x, xs, slots, jobs, cursor, run, different):
  %different :
    {Boolean.choose(_, run, Map.lookup(jobs, index)) == Map.lookup(jobs, index) : N.Category}
  {==}

def authorize(bits: N.Category, width: N.Category, transfer: N.Category) -> N.Category:
  Boolean.choose(certified(bits, width), transfer, N.Refute{})

def payment(~settle: N.Category -> N.Category -> N.Category -> N.Category,
            ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
            +base: N.Category, index: N.Category, +income: N.Category, +cost: N.Category,
            width: N.Category, bits: N.Category, increment: N.Category,
            -bound: @t: N.Category -> {authorize(bits, width, t) == settle(bits, width, t) : N.Category}) -> N.Category:
  next = settle(bits, width, post(base, index, income, cost))
  run: N.Category = N.Parallel{base, N.Parallel{income, cost}}
  N.Parallel{next, N.Parallel{run, increment}}

def feedback(~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
             base: N.Category, index: N.Category, income: N.Category, cost: N.Category,
             width: N.Category, bits: N.Category, increment: N.Category) -> N.Category:
  payment(~authorize, ~post, base, index, income, cost, width, bits, increment, t => {==})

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

def covered(current: N.Category, previous: N.Category, income: N.Category, +expense: N.Category) -> N.Category:
  match current:
    case N.Tick{_}: expense
    case _:
      +funds = Arithmetic.add(income, previous)
      Boolean.choose(Order.less_or_equal(expense, funds), expense, funds)

law Laws.covered:
  for stake: N.Category
  for previous: N.Category
  for income: N.Category
  for expense: N.Category
  {covered(N.Tick{stake}, previous, income, expense) == expense : N.Category}

def Laws.covered(stake, previous, income, expense):
  {==}

def credit(state: N.Category, base: N.Category, +index: N.Category, income: N.Category, expense: N.Category) -> N.Category:
  covered(Account.stake(Array.get(Ledger.accounts(state), index)),
          Account.stake(Array.get(Ledger.accounts(base), index)), income, expense)

law Laws.credit:
  for state: N.Category
  for base: N.Category
  for index: N.Category
  for income: N.Category
  for expense: N.Category
  for stake: N.Category
  for positive: {Account.stake(Array.get(Ledger.accounts(state), index)) == N.Tick{stake} : N.Category}
  {credit(state, base, index, income, expense) == expense : N.Category}

def Laws.credit(state, base, index, income, expense, stake, positive):
  %positive :
    {credit(state, base, index, income, expense) ==
     covered(_, Account.stake(Array.get(Ledger.accounts(base), index)), income, expense) : N.Category}
  {==}

def abstain(~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
            +state: N.Category, index: N.Category, pending: N.Category,
            +paid: N.Category, +cost: N.Category, increment: N.Category) -> N.Category:
  match pending:
    case N.Pile{source}:
      N.Parallel{post(state, index, paid, cost), N.Parallel{N.Sequence{source, N.Parallel{state, N.Parallel{paid, cost}}}, increment}}
    case _: N.Parallel{post(state, index, paid, cost), N.Parallel{N.Parallel{state, N.Parallel{paid, cost}}, increment}}

law Laws.abstain:
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for state: N.Category
  for index: N.Category
  for paid: N.Category
  for cost: N.Category
  for increment: N.Category
  {abstain(~post, state, index, N.Refute{}, paid, cost, increment) ==
   N.Parallel{post(state, index, paid, cost), N.Parallel{N.Parallel{state, N.Parallel{paid, cost}}, increment}} : N.Category}

def Laws.abstain(post, state, index, paid, cost, increment):
  {==}

def marginal(source: N.Category, bits: N.Category, width: N.Category) -> N.Category:
  Arithmetic.add(bits, Factorization.work(source))

law Laws.marginal:
  for source: N.Category
  for bits: N.Category
  for width: N.Category
  {Arithmetic.add(PrefixCode.length(source, width), marginal(source, bits, width)) ==
   measure(source, bits, width) : N.Category}

def Laws.marginal(source, bits, width):
  {==}

def assess(~price: N.Category -> N.Category -> N.Category -> N.Category,
           ~settle: N.Category -> N.Category -> N.Category -> N.Category,
           ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
           prediction: N.Category, +state: N.Category, +index: N.Category,
           run: N.Category, +width: N.Category, +bits: N.Category, +work: N.Category,
           -bound: @t: N.Category -> {authorize(bits, width, t) == settle(bits, width, t) : N.Category}) -> N.Category:
  match prediction:
    case N.Pile{_}:
      match run:
        case N.Pile{source}:
          +cost = price(source, Arithmetic.add(work, bits), width)
          payment(~settle, ~post, state, index, width, cost, width, bits, cost, bound)
        case N.Parallel{base, N.Parallel{income, +expense}}:
          paid = credit(state, base, index, income, expense)
          +increment = Arithmetic.add(work, bits)
          payment(~settle, ~post, state, index, Arithmetic.add(width, paid), Arithmetic.add(increment, expense),
                  width, bits, increment, bound)
        case N.Sequence{source, N.Parallel{base, N.Parallel{income, +expense}}}:
          paid = credit(state, base, index, income, expense)
          +increment = price(source, Arithmetic.add(work, bits), width)
          payment(~settle, ~post, state, index, Arithmetic.add(width, paid), Arithmetic.add(increment, expense),
                  width, bits, increment, bound)
        case _: N.Refute{}
    case _:
      match run work:
        case N.Pile{source} _:
          +cost = price(source, work, width)
          abstain(~post, state, index, N.Refute{}, N.Construct{}, cost, Arithmetic.add(cost, bits))
        case N.Sequence{source, N.Parallel{base, N.Parallel{income, +expense}}} N.Tick{_}:
          paid = credit(state, base, index, income, expense)
          abstain(~post, state, index, N.Pile{source}, paid, Arithmetic.add(work, expense), Arithmetic.add(work, bits))
        case N.Parallel{base, N.Parallel{income, +expense}} N.Tick{_}:
          paid = credit(state, base, index, income, expense)
          abstain(~post, state, index, N.Refute{}, paid, Arithmetic.add(work, expense), Arithmetic.add(work, bits))
        case _ N.Tick{_}: abstain(~post, state, index, N.Refute{}, N.Construct{}, work, Arithmetic.add(work, bits))
        case _ _: N.Parallel{state, N.Parallel{run, bits}}

def invoice(~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
           prediction: N.Category, +state: N.Category, +index: N.Category,
           run: N.Category, +width: N.Category, +bits: N.Category, +work: N.Category) -> N.Category:
  assess(~measure, ~authorize, ~post, prediction, state, index, run, width, bits, work, t => {==})

law Laws.invoice:
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for +state: N.Category
  for +index: N.Category
  for base: N.Category
  for income: N.Category
  for +expense: N.Category
  for width: N.Category
  for bits: N.Category
  for +work: N.Category
  {invoice(~post, N.Refute{}, state, index, N.Parallel{base, N.Parallel{income, expense}}, width, bits, N.Tick{work}) ==
   N.Parallel{post(state, index, credit(state, base, index, income, expense), N.Tick{Arithmetic.add(work, expense)}),
     N.Parallel{N.Parallel{state, N.Parallel{credit(state, base, index, income, expense), N.Tick{Arithmetic.add(work, expense)}}},
                N.Tick{Arithmetic.add(work, bits)}}} : N.Category}

def Laws.invoice(post, state, index, base, income, expense, width, bits, work):
  {==}

law Laws.opening_cost:
  for ~price: N.Category -> N.Category -> N.Category -> N.Category
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for state: N.Category
  for index: N.Category
  for source: N.Category
  for width: N.Category
  for bits: N.Category
  for work: N.Category
  {assess(~price, ~authorize, ~post, N.Refute{}, state, index, N.Pile{source}, width, bits, work, t => {==}) ==
   N.Parallel{post(state, index, N.Construct{}, price(source, work, width)),
     N.Parallel{N.Parallel{state, N.Parallel{N.Construct{}, price(source, work, width)}},
                Arithmetic.add(price(source, work, width), bits)}} : N.Category}

def Laws.opening_cost(price, post, state, index, source, width, bits, work):
  match work:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.defer:
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for +state: N.Category
  for +index: N.Category
  for source: N.Category
  for base: N.Category
  for income: N.Category
  for +expense: N.Category
  for width: N.Category
  for bits: N.Category
  {invoice(~post, N.Refute{}, state, index, N.Sequence{source, N.Parallel{base, N.Parallel{income, expense}}},
           width, bits, N.Tick{N.Construct{}}) ==
   N.Parallel{post(state, index, credit(state, base, index, income, expense), N.Tick{expense}),
     N.Parallel{N.Sequence{source, N.Parallel{state, N.Parallel{credit(state, base, index, income, expense), N.Tick{expense}}}},
                N.Tick{bits}}} : N.Category}

def Laws.defer(post, state, index, source, base, income, expense, width, bits):
  {==}

law Laws.first_prediction:
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for +state: N.Category
  for +index: N.Category
  for +source: N.Category
  for base: N.Category
  for income: N.Category
  for +expense: N.Category
  for +width: N.Category
  for +bits: N.Category
  for +work: N.Category
  for x: N.Category
  {invoice(~post, N.Pile{x}, state, index, N.Sequence{source, N.Parallel{base, N.Parallel{income, expense}}}, width, bits, work) ==
   feedback(~post, state, index, Arithmetic.add(width, credit(state, base, index, income, expense)),
            Arithmetic.add(measure(source, Arithmetic.add(work, bits), width), expense),
            width, bits, measure(source, Arithmetic.add(work, bits), width)) : N.Category}

def Laws.first_prediction(post, state, index, source, base, income, expense, width, bits, work, x):
  {==}

law Laws.dynamic:
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for +state: N.Category
  for +index: N.Category
  for +base: N.Category
  for +income: N.Category
  for +expense: N.Category
  for x: N.Category
  for stake: N.Category
  for positive: {Account.stake(Array.get(Ledger.accounts(state), index)) == N.Tick{stake} : N.Category}
  {N.Parallel{
     Pair.first(invoice(~post, N.Refute{}, state, index, N.Parallel{base, N.Parallel{income, expense}},
                        Byte.width(), Byte.width(), N.Tick{N.Construct{}})),
     N.Parallel{
       Pair.first(invoice(~post, N.Pile{x}, state, index, N.Parallel{base, N.Parallel{income, expense}},
                          Byte.width(), code(N.Construct{}, Byte.width()), N.Tick{N.Construct{}})),
       Pair.first(invoice(~post, N.Pile{x}, state, index, N.Parallel{base, N.Parallel{income, expense}},
                          Byte.width(), code(N.Refute{}, Byte.width()), N.Tick{N.Construct{}}))}} ==
   N.Parallel{post(state, index, expense, N.Tick{expense}),
     N.Parallel{post(state, index, Arithmetic.add(Byte.width(), expense), N.Tick{N.Tick{expense}}),
                post(state, index, Arithmetic.add(Byte.width(), expense), N.Tick{N.Tick{Arithmetic.add(Byte.width(), expense)}})}} : N.Category}

def Laws.dynamic(post, state, index, base, income, expense, x, stake, positive):
  +paid = credit(state, base, index, income, expense)
  +amount = Arithmetic.add(Byte.width(), expense)
  %Laws.credit(state, base, index, income, expense, stake, positive) :
    {N.Parallel{post(state, index, paid, N.Tick{expense}),
       N.Parallel{post(state, index, Arithmetic.add(Byte.width(), paid), N.Tick{N.Tick{expense}}),
                  post(state, index, Arithmetic.add(Byte.width(), paid), N.Tick{N.Tick{amount}})}} ==
     N.Parallel{post(state, index, _, N.Tick{expense}),
       N.Parallel{post(state, index, Arithmetic.add(Byte.width(), _), N.Tick{N.Tick{expense}}),
                  post(state, index, Arithmetic.add(Byte.width(), _), N.Tick{N.Tick{amount}})}} : N.Category}
  {==}

law Laws.replay:
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for base: N.Category
  for +state: N.Category
  for +index: N.Category
  for income: N.Category
  for +expense: N.Category
  for +x: N.Category
  for +y: N.Category
  {invoice(~post, N.Pile{x}, state, index, N.Parallel{base, N.Parallel{income, expense}},
           Byte.width(), loss(N.Pile{x}, y, Byte.width()), N.Tick{N.Construct{}}) ==
   feedback(~post, state, index, Arithmetic.add(Byte.width(), credit(state, base, index, income, expense)),
     N.Tick{Arithmetic.add(loss(N.Pile{x}, y, Byte.width()), expense)}, Byte.width(), loss(N.Pile{x}, y, Byte.width()),
     N.Tick{loss(N.Pile{x}, y, Byte.width())}) : N.Category}

def Laws.replay(post, base, state, index, income, expense, x, y):
  {==}

def charge(~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
           prediction: N.Category, +state: N.Category, +index: N.Category,
           run: N.Category, +width: N.Category, +bits: N.Category) -> N.Category:
  invoice(~post, prediction, state, index, run, width, bits, N.Construct{})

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
  for +state: N.Category
  for +index: N.Category
  for income: N.Category
  for +expense: N.Category
  for +x: N.Category
  for +y: N.Category
  {charge(~post, N.Pile{x}, state, index, N.Parallel{base, N.Parallel{income, expense}},
          Byte.width(), loss(N.Pile{x}, y, Byte.width())) ==
   N.Parallel{post(state, index, Arithmetic.add(Byte.width(), credit(state, base, index, income, expense)),
                   Arithmetic.add(loss(N.Pile{x}, y, Byte.width()), expense)),
              N.Parallel{N.Parallel{state, N.Parallel{Arithmetic.add(Byte.width(), credit(state, base, index, income, expense)),
                                                     Arithmetic.add(loss(N.Pile{x}, y, Byte.width()), expense)}},
                         loss(N.Pile{x}, y, Byte.width())}} : N.Category}

def Laws.continue_run(post, base, state, index, income, expense, x, y):
  +bits = loss(N.Pile{x}, y, Byte.width())
  Laws.feedback(~post, state, index, Arithmetic.add(Byte.width(), credit(state, base, index, income, expense)), Arithmetic.add(bits, expense), x, y, bits)

def schedule(~read: N.Category -> N.Category -> N.Category,
             ~write: N.Category -> N.Category -> N.Category -> N.Category,
             last: N.Category, prediction: N.Category, cursor: N.Category,
             prefix: N.Category, available: N.Category) -> N.Category:
  match last:
    case N.Refute{}:
      match prediction available:
        case N.Refute{} N.Parallel{N.Tick{+t}, space}:
          +shares = Resources.split(N.Tick{t}, N.Tick{t})
          +result = resolve(~read, ~write, N.Refute{}, cursor, prefix, N.Parallel{Pair.second(shares), space})
          +left = Pair.second(result)
          N.Parallel{Pair.first(result), N.Parallel{Arithmetic.add(Pair.first(shares), Pair.first(left)), Pair.second(left)}}
        case _ _: resolve(~read, ~write, prediction, cursor, prefix, available)
    case _: resolve(~read, ~write, prediction, cursor, prefix, available)

law Laws.schedule:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for cursor: N.Category
  for prefix: N.Category
  for +time: N.Category
  for space: N.Category
  for answer: N.Category
  for unused: N.Category
  for result: {N.Parallel{answer, N.Parallel{unused, space}} ==
    resolve(~read, ~write, N.Refute{}, cursor, prefix,
            N.Parallel{Pair.second(Resources.split(N.Tick{time}, N.Tick{time})), space}) : N.Category}
  {schedule(~read, ~write, N.Refute{}, N.Refute{}, cursor, prefix, N.Parallel{N.Tick{time}, space}) ==
   N.Parallel{answer, N.Parallel{Arithmetic.add(Pair.first(Resources.split(N.Tick{time}, N.Tick{time})), unused), space}} : N.Category}

def Laws.schedule(read, write, cursor, prefix, time, space, answer, unused, result):
  +held = Pair.first(Resources.split(N.Tick{time}, N.Tick{time}))
  %result :
    {N.Parallel{Pair.first(_), N.Parallel{Arithmetic.add(held, Pair.first(Pair.second(_))), Pair.second(Pair.second(_))}} ==
     N.Parallel{answer, N.Parallel{Arithmetic.add(held, unused), space}} : N.Category}
  {==}

def decision(~read: N.Category -> N.Category -> N.Category,
             ~write: N.Category -> N.Category -> N.Category -> N.Category,
             ~load: N.Category -> N.Category -> N.Category,
             +turn: N.Category, state: N.Category, prefix: N.Category, last: N.Category) -> N.Category:
  +available = Pair.second(Pair.second(turn))
  +cursor = Session.context(~read, ~write, ~load, Pair.first(turn), state, Pair.second(available))
  +specialist = Prediction.predict(~read, cursor)
  N.Parallel{specialist, schedule(~read, ~write, last, specialist, cursor, prefix, available)}

law Laws.decision:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for +turn: N.Category
  for +state: N.Category
  for +prefix: N.Category
  for +value: N.Category
  for ready: {N.Pile{value} == Prediction.predict(~read, Session.context(~read, ~write, ~load,
    Pair.first(turn), state, Pair.second(Pair.second(Pair.second(turn))))) : N.Category}
  {Pair.second(Pair.second(decision(~read, ~write, ~load, turn, state, prefix, N.Construct{}))) ==
   Pair.second(Pair.second(turn)) : N.Category}

def Laws.decision(read, write, load, turn, state, prefix, value, ready):
  +available = Pair.second(Pair.second(turn))
  cursor = Session.context(~read, ~write, ~load, Pair.first(turn), state, Pair.second(available))
  %ready : {Pair.second(resolve(~read, ~write, _, cursor, prefix, available)) == available : N.Category}
  {==}

def continuation(~read: N.Category -> N.Category -> N.Category,
                 ~write: N.Category -> N.Category -> N.Category -> N.Category,
                 ~load: N.Category -> N.Category -> N.Category,
                 plan: N.Category, state: N.Category, +prefix: N.Category) -> N.Category:
  turn = Session.resume(~read, ~write, Session.begin(plan), Items.reverse(prefix))
  Pair.first(Pair.second(decision(~read, ~write, ~load, turn, state, prefix, N.Construct{})))

law Laws.continuation:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for state: N.Category
  for prefix: N.Category
  for available: N.Category
  {continuation(~read, ~write, ~load, N.Parallel{N.Construct{}, available}, state, prefix) ==
   Pair.first(resolve(~read, ~write, N.Refute{}, N.Refute{}, prefix, available)) : N.Category}

def Laws.continuation(read, write, load, state, prefix, available):
  {==}

def advance(~price: N.Category -> N.Category -> N.Category -> N.Category,
            ~settle: N.Category -> N.Category -> N.Category -> N.Category,
            ~read: N.Category -> N.Category -> N.Category,
            ~write: N.Category -> N.Category -> N.Category -> N.Category,
            ~load: N.Category -> N.Category -> N.Category,
            ~save: N.Category -> N.Category -> N.Category -> N.Category,
            ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
            +x: N.Category, +past: N.Category, +state: N.Category,
            +session: N.Category, +width: N.Category, run: N.Category, +turn: N.Category, last: N.Category,
            -bound: @p: N.Category -> @x: N.Category -> @t: N.Category ->
              {authorize(loss(p, x, width), width, t) == settle(loss(p, x, width), width, t) : N.Category}) -> N.Category:
  +retained = Session.retain(~load, ~save, Pair.first(session), state, Pair.second(Pair.second(Pair.second(session))))
  +active = Pair.first(turn)
  +choice = decision(~read, ~write, ~load, turn, retained, Items.reverse(past), last)
  specialist = Pair.first(choice)
  work = Session.work(active)
  +resolved = Pair.second(choice)
  +forecast = Prediction.predict(~read, Pair.first(resolved))
  +length = loss(forecast, x, width)
  current = opening(Pair.first(session), Pair.first(Pair.second(session)), active, run)
  +bill = assess(~price, ~settle, ~post, specialist, retained, Pair.first(active), current, width, length, work,
                 bound(forecast, x))
  queue: N.Category = N.Parallel{Pair.first(Pair.second(turn)), Pair.second(resolved)}
  next = Session.advance(~read, ~write, ~load, retained, N.Parallel{active, queue}, x)
  N.Parallel{bill, next}

def transition(~read: N.Category -> N.Category -> N.Category,
               ~write: N.Category -> N.Category -> N.Category -> N.Category,
               ~load: N.Category -> N.Category -> N.Category,
               ~save: N.Category -> N.Category -> N.Category -> N.Category,
               ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
               +x: N.Category, +past: N.Category, +state: N.Category,
               +session: N.Category, +width: N.Category, run: N.Category, +turn: N.Category) -> N.Category:
  advance(~measure, ~authorize, ~read, ~write, ~load, ~save, ~post, x, past, state, session, width, run, turn, N.Construct{}, p => y => t => {==})

law Laws.transition:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for +x: N.Category
  for +past: N.Category
  for +state: N.Category
  for +session: N.Category
  for +width: N.Category
  for run: N.Category
  for +index: N.Category
  for +cursor: N.Category
  for +jobs: N.Category
  for +available: N.Category
  for +forecast: N.Category
  for +predicts: {N.Pile{forecast} ==
    Prediction.predict(~read, Session.context(~read, ~write, ~load, N.Parallel{index, cursor},
      Session.retain(~load, ~save, Pair.first(session), state, Pair.second(Pair.second(Pair.second(session)))), Pair.second(available))) : N.Category}
  {transition(~read, ~write, ~load, ~save, ~post, x, past, state, session, width, run,
              N.Parallel{N.Parallel{index, cursor}, N.Parallel{jobs, available}}) ==
   N.Parallel{invoice(~post, N.Pile{forecast}, Session.retain(~load, ~save, Pair.first(session), state, Pair.second(Pair.second(Pair.second(session)))), index,
       opening(Pair.first(session), Pair.first(Pair.second(session)), N.Parallel{index, cursor}, run),
       width, loss(N.Pile{forecast}, x, width), Session.work(N.Parallel{index, cursor})),
     Session.advance(~read, ~write, ~load,
       Session.retain(~load, ~save, Pair.first(session), state, Pair.second(Pair.second(Pair.second(session)))), N.Parallel{N.Parallel{index, cursor}, N.Parallel{jobs, available}}, x)} : N.Category}

def Laws.transition(read, write, load, save, post, x, past, state, session, width, run,
                    index, cursor, jobs, available, forecast, predicts):
  +active: N.Category = N.Parallel{index, cursor}
  +retained = Session.retain(~load, ~save, Pair.first(session), state, Pair.second(Pair.second(Pair.second(session))))
  +work = Session.work(active)
  +next = Session.advance(~read, ~write, ~load, retained, N.Parallel{active, N.Parallel{jobs, available}}, x)
  +current = opening(Pair.first(session), Pair.first(Pair.second(session)), active, run)
  +bill = invoice(~post, N.Pile{forecast}, retained, index, current, width, loss(N.Pile{forecast}, x, width), work)
  +context = Session.context(~read, ~write, ~load, active, retained, Pair.second(available))
  %predicts :
    {N.Parallel{invoice(~post, _, retained, index, current, width,
        loss(Prediction.predict(~read, Pair.first(resolve(~read, ~write, _, context, Items.reverse(past), available))), x, width), work),
        Session.advance(~read, ~write, ~load, retained, N.Parallel{active, N.Parallel{jobs,
          Pair.second(resolve(~read, ~write, _, context, Items.reverse(past), available))}}, x)} ==
     N.Parallel{bill, next} : N.Category}
  %Equality.Laws.symmetry(Prediction.predict(~read, Prediction.limit(~read, context, Pair.first(available))),
      Prediction.predict(~read, context), Prediction.Laws.limit(~read, context, Pair.first(available))) :
    {N.Parallel{invoice(~post, N.Pile{forecast}, retained, index, current, width, loss(_, x, width), work), next} ==
     N.Parallel{bill, next} : N.Category}
  %predicts :
    {N.Parallel{invoice(~post, N.Pile{forecast}, retained, index, current, width, loss(_, x, width), work), next} ==
     N.Parallel{bill, next} : N.Category}
  {==}

law Laws.abstention:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for +x: N.Category
  for +past: N.Category
  for +state: N.Category
  for +session: N.Category
  for +width: N.Category
  for run: N.Category
  for +active: N.Category
  for +jobs: N.Category
  for +available: N.Category
  for +cursor: N.Category
  for +decision: N.Category
  for loaded: {cursor == Session.context(~read, ~write, ~load, active,
    Session.retain(~load, ~save, Pair.first(session), state, Pair.second(Pair.second(Pair.second(session)))), Pair.second(available)) : N.Category}
  for silent: {N.Refute{} == Prediction.predict(~read, cursor) : N.Category}
  for fallback: {decision == resolve(~read, ~write, N.Refute{}, cursor, Items.reverse(past), available) : N.Category}
  {transition(~read, ~write, ~load, ~save, ~post, x, past, state, session, width, run, N.Parallel{active, N.Parallel{jobs, available}}) ==
   N.Parallel{invoice(~post, N.Refute{}, Session.retain(~load, ~save, Pair.first(session), state, Pair.second(Pair.second(Pair.second(session)))), Pair.first(active),
     opening(Pair.first(session), Pair.first(Pair.second(session)), active, run), width,
     loss(Prediction.predict(~read, Pair.first(decision)), x, width), Session.work(active)),
     Session.advance(~read, ~write, ~load,
       Session.retain(~load, ~save, Pair.first(session), state, Pair.second(Pair.second(Pair.second(session)))), N.Parallel{active, N.Parallel{jobs, Pair.second(decision)}}, x)} : N.Category}

def Laws.abstention(read, write, load, save, post, x, past, state, session, width, run, active, jobs, available,
                    cursor, decision, loaded, silent, fallback):
  +retained = Session.retain(~load, ~save, Pair.first(session), state, Pair.second(Pair.second(Pair.second(session))))
  +current = opening(Pair.first(session), Pair.first(Pair.second(session)), active, run)
  +work = Session.work(active)
  +expected: N.Category = N.Parallel{invoice(~post, N.Refute{}, retained, Pair.first(active), current, width,
    loss(Prediction.predict(~read, Pair.first(decision)), x, width), work),
    Session.advance(~read, ~write, ~load, retained, N.Parallel{active, N.Parallel{jobs, Pair.second(decision)}}, x)}
  %loaded :
    {N.Parallel{invoice(~post, Prediction.predict(~read, _), retained, Pair.first(active), current, width,
       loss(Prediction.predict(~read, Pair.first(resolve(~read, ~write, Prediction.predict(~read, _), _, Items.reverse(past), available))), x, width), work),
       Session.advance(~read, ~write, ~load, retained, N.Parallel{active, N.Parallel{jobs,
         Pair.second(resolve(~read, ~write, Prediction.predict(~read, _), _, Items.reverse(past), available))}}, x)} == expected : N.Category}
  %silent :
    {N.Parallel{invoice(~post, _, retained, Pair.first(active), current, width,
       loss(Prediction.predict(~read, Pair.first(resolve(~read, ~write, _, cursor, Items.reverse(past), available))), x, width), work),
       Session.advance(~read, ~write, ~load, retained, N.Parallel{active, N.Parallel{jobs,
         Pair.second(resolve(~read, ~write, _, cursor, Items.reverse(past), available))}}, x)} == expected : N.Category}
  %fallback :
    {N.Parallel{invoice(~post, N.Refute{}, retained, Pair.first(active), current, width,
       loss(Prediction.predict(~read, Pair.first(_)), x, width), work),
       Session.advance(~read, ~write, ~load, retained, N.Parallel{active, N.Parallel{jobs, Pair.second(_)}}, x)} == expected : N.Category}
  {==}

def remember(x: N.Category, past: N.Category, available: N.Category) -> N.Category:
  +next: N.Category = N.Sequence{x, past}
  demand: N.Category = N.Parallel{Items.length(next), Capacity.symbols(next, N.Construct{})}
  Boolean.choose(Resources.fits(demand, available), next, N.Refute{})

law Laws.remember:
  for x: N.Category
  for past: N.Category
  for available: N.Category
  for decision: N.Category
  for fits: {decision == Resources.fits(N.Parallel{Items.length(N.Sequence{x, past}),
                    Capacity.symbols(N.Sequence{x, past}, N.Construct{})}, available) : N.Category}
  {remember(x, past, available) == Boolean.choose(decision, N.Sequence{x, past}, N.Refute{}) : N.Category}

def Laws.remember(x, past, available, decision, fits):
  %fits : {Boolean.choose(_, N.Sequence{x, past}, N.Refute{}) ==
           Boolean.choose(decision, N.Sequence{x, past}, N.Refute{}) : N.Category}
  {==}

law Laws.overflow:
  for x: N.Category
  for time: N.Category
  for space: N.Category
  {remember(x, N.Refute{}, N.Parallel{time, space}) == N.Refute{} : N.Category}

def Laws.overflow(x, time, space):
  match time:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

def series(~price: N.Category -> N.Category -> N.Category -> N.Category,
           ~settle: N.Category -> N.Category -> N.Category -> N.Category,
           ~read: N.Category -> N.Category -> N.Category,
           ~write: N.Category -> N.Category -> N.Category -> N.Category,
           ~load: N.Category -> N.Category -> N.Category,
           ~save: N.Category -> N.Category -> N.Category -> N.Category,
           ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
           observations: N.Category, +past: N.Category, +state: N.Category,
           +session: N.Category, bits: N.Category, +width: N.Category, run: N.Category,
           -bound: @p: N.Category -> @x: N.Category -> @t: N.Category ->
             {authorize(loss(p, x, width), width, t) == settle(loss(p, x, width), width, t) : N.Category}) -> N.Category:
  match observations:
    case N.Construct{}:
      next = Session.finish(~load, ~save, session, state)
      N.Parallel{next, N.Parallel{bits, Pair.second(Pair.second(session))}}
    case N.Sequence{+x, +xs}:
      turn = Session.resume(~read, ~write, session, past)
      +event = advance(~price, ~settle, ~read, ~write, ~load, ~save, ~post, x, past, state, session, width, run, turn,
                       Equality.equal(xs, N.Construct{}), bound)
      +bill = Pair.first(event)
      next = Pair.second(event)
      series(~price, ~settle, ~read, ~write, ~load, ~save, ~post, xs, remember(x, past, Pair.second(Pair.second(session))),
             Pair.first(bill), next,
             Arithmetic.add(Pair.second(Pair.second(bill)), bits), width, Pair.first(Pair.second(bill)), bound)
    case _: N.Refute{}

def accumulate(~read: N.Category -> N.Category -> N.Category,
               ~write: N.Category -> N.Category -> N.Category -> N.Category,
               ~load: N.Category -> N.Category -> N.Category,
               ~save: N.Category -> N.Category -> N.Category -> N.Category,
               ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
               observations: N.Category, +past: N.Category, +state: N.Category,
               +session: N.Category, bits: N.Category, +width: N.Category, run: N.Category) -> N.Category:
  series(~measure, ~authorize, ~read, ~write, ~load, ~save, ~post, observations, past, state, session, bits, width, run,
         p => x => t => {==})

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
   N.Parallel{N.Parallel{Session.finish(~load, ~save, session, state),
                         N.Parallel{bits, Pair.second(Pair.second(session))}},
     accumulate(~read, ~write, ~load, ~save, ~post, N.Sequence{x, xs}, past,
       Session.retain(~load, ~save, N.Parallel{index, N.Parallel{N.Construct{}, slots}}, state, Pair.second(available)),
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

law Laws.byte_loss:
  for prediction: N.Category
  for observed: N.Category
  {certified(loss(prediction, observed, Byte.width()), Byte.width()) == N.Construct{} : N.Category}

def Laws.byte_loss(prediction, observed):
  match prediction:
    case N.Pile{value}: Laws.certified(Chu.feedback(value, observed))
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Sequence{_, _}: {==}
    case N.Parallel{_, _}: {==}

law Laws.authorize:
  for prediction: N.Category
  for observed: N.Category
  for transfer: N.Category
  {authorize(loss(prediction, observed, Byte.width()), Byte.width(), transfer) == transfer : N.Category}

def Laws.authorize(prediction, observed, transfer):
  %Laws.byte_loss(prediction, observed) :
    {authorize(loss(prediction, observed, Byte.width()), Byte.width(), transfer) ==
     Boolean.choose(_, transfer, N.Refute{}) : N.Category}
  {==}

def evaluate_bytes(~read: N.Category -> N.Category -> N.Category,
                   ~write: N.Category -> N.Category -> N.Category -> N.Category,
                   ~load: N.Category -> N.Category -> N.Category,
                   ~save: N.Category -> N.Category -> N.Category -> N.Category,
                   ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category,
                   observations: N.Category, +past: N.Category, +state: N.Category,
                   +session: N.Category, bits: N.Category) -> N.Category:
  series(~marginal, ~(bits => width => transfer => transfer), ~read, ~write, ~load, ~save, ~post,
         observations, past, state, session, bits, Byte.width(), N.Refute{}, Laws.authorize)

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
   evaluate(~read, ~write, ~load, ~save, ~post, xs, remember(x, past, N.Parallel{N.Construct{}, space}), state,
            Session.begin(N.Parallel{N.Construct{}, N.Parallel{N.Construct{}, space}}), Arithmetic.add(width, bits), width) : N.Category}

def Laws.evaluate(read, write, load, save, post, x, xs, past, state, space, bits, width):
  match xs:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Sequence{_, _}: {==}
    case N.Parallel{_, _}: {==}

law Laws.idle:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for observations: N.Category
  for +past: N.Category
  for state: N.Category
  for +available: N.Category
  for bits: N.Category
  for +width: N.Category
  {Pair.first(evaluate(~read, ~write, ~load, ~save, ~post, observations, past, state,
                       Session.begin(N.Parallel{N.Construct{}, available}), bits, width)) ==
   Boolean.choose(Monoid.monoid(observations), state, N.Refute{}) : N.Category}

def Laws.idle(read, write, load, save, post, observations, past, state, available, bits, width):
  match observations:
    case N.Construct{}: {==}
    case N.Sequence{+x, +xs}:
      +decision = schedule(~read, ~write, Equality.equal(xs, N.Construct{}), N.Refute{}, N.Refute{}, Items.reverse(past), available)
      length = loss(Prediction.predict(~read, Pair.first(decision)), x, width)
      Laws.idle(~read, ~write, ~load, ~save, ~post, xs, remember(x, past, available), state, Pair.second(decision),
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
  for +available: N.Category
  for bits: N.Category
  for width: N.Category
  {Pair.first(evaluate(~read, ~write, ~load, ~save, ~post, observations, past, state,
      N.Parallel{N.Parallel{index, N.Parallel{N.Construct{}, slots}}, N.Parallel{N.Construct{}, available}},
      bits, width)) ==
   Boolean.choose(Monoid.monoid(observations),
      Boolean.choose(Capacity.fits(slots, load(state, index), Pair.second(available)), save(state, index, slots), state),
      N.Refute{}) : N.Category}

def Laws.retain(read, write, load, save, post, observations, past, state, index, slots, available, bits, width):
  match observations:
    case N.Sequence{x, xs}:
      Laws.idle(~read, ~write, ~load, ~save, ~post, N.Sequence{x, xs}, past,
       Session.retain(~load, ~save, N.Parallel{index, N.Parallel{N.Construct{}, slots}}, state, Pair.second(available)), available, bits, width)
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.penalty:
  for +accounts: N.Category
  for +reserve: N.Category
  for +index: N.Category
  for +income: N.Category
  for stake: N.Category
  for found: {Array.has(accounts, index) == N.Construct{} : N.Category}
  for positive: {Account.stake(Array.get(accounts, index)) == N.Tick{stake} : N.Category}
  for valid: {Natural.natural(income) == N.Construct{} : N.Category}
  {N.Parallel{Ledger.reserve(Ledger.settle(N.Parallel{accounts, reserve}, index, income, N.Tick{income})),
              Account.stake(Array.get(Ledger.accounts(Ledger.settle(N.Parallel{accounts, reserve}, index, income, N.Tick{income})), index))} ==
   N.Parallel{N.Tick{reserve}, stake} : N.Category}

def Laws.penalty(accounts, reserve, index, income, stake, found, positive, valid):
  +result = Ledger.settle(N.Parallel{accounts, reserve}, index, income, N.Tick{income})
  %Equality.Laws.symmetry(N.Parallel{Ledger.reserve(result), Array.get(Ledger.accounts(result), index)},
    Account.settle(income, N.Tick{income}, reserve, Array.get(accounts, index)),
    Ledger.Laws.settle_found(accounts, reserve, index, income, N.Tick{income}, found)) :
    {N.Parallel{Pair.first(_), Account.stake(Pair.second(_))} == N.Parallel{N.Tick{reserve}, stake} : N.Category}
  %Equality.Laws.symmetry(Account.stake(Array.get(accounts, index)), N.Tick{stake}, positive) :
    {N.Parallel{Pair.first(Capital.settle(income, N.Tick{income}, reserve, _)),
                Pair.second(Capital.settle(income, N.Tick{income}, reserve, _))} == N.Parallel{N.Tick{reserve}, stake} : N.Category}
  %Capital.Laws.penalty(income, reserve, stake, valid) :
    {N.Parallel{Pair.first(Capital.settle(income, N.Tick{income}, reserve, N.Tick{stake})),
                Pair.second(Capital.settle(income, N.Tick{income}, reserve, N.Tick{stake}))} ==
     N.Parallel{Pair.first(_), Pair.second(_)} : N.Category}
  {==}

law Laws.refutation:
  for +accounts: N.Category
  for +reserve: N.Category
  for +index: N.Category
  for +base: N.Category
  for +income: N.Category
  for +expense: N.Category
  for x: N.Category
  for stake: N.Category
  for positive: {Account.stake(Array.get(accounts, index)) == N.Tick{stake} : N.Category}
  {Pair.first(charge(~Ledger.settle, N.Pile{x}, N.Parallel{accounts, reserve}, index,
                     N.Parallel{base, N.Parallel{income, expense}}, Byte.width(), code(N.Refute{}, Byte.width()))) ==
   Ledger.settle(N.Parallel{accounts, reserve}, index, Arithmetic.add(Byte.width(), expense),
                 N.Tick{Arithmetic.add(Byte.width(), expense)}) : N.Category}

def Laws.refutation(accounts, reserve, index, base, income, expense, x, stake, positive):
  %Laws.credit(N.Parallel{accounts, reserve}, base, index, income, expense, stake, positive) :
    {Pair.first(charge(~Ledger.settle, N.Pile{x}, N.Parallel{accounts, reserve}, index,
                     N.Parallel{base, N.Parallel{income, expense}}, Byte.width(), code(N.Refute{}, Byte.width()))) ==
     Ledger.settle(N.Parallel{accounts, reserve}, index, Arithmetic.add(Byte.width(), _),
                   N.Tick{Arithmetic.add(Byte.width(), expense)}) : N.Category}
  {==}

law Laws.immediate:
  for +accounts: N.Category
  for +reserve: N.Category
  for +index: N.Category
  for base: N.Category
  for income: N.Category
  for +expense: N.Category
  for +x: N.Category
  for y: N.Category
  for negative: {Chu.feedback(x, y) == N.Refute{} : N.Category}
  for +stake: N.Category
  for found: {Array.has(accounts, index) == N.Construct{} : N.Category}
  for +positive: {Account.stake(Array.get(accounts, index)) == N.Tick{stake} : N.Category}
  for +valid: {Natural.natural(expense) == N.Construct{} : N.Category}
  for +capital: {Natural.natural(reserve) == N.Construct{} : N.Category}
  for +funds: {Natural.natural(Ledger.stakes(accounts)) == N.Construct{} : N.Category}
  for remaining: {Natural.natural(stake) == N.Construct{} : N.Category}
  {N.Parallel{
     N.Parallel{Ledger.reserve(Pair.first(charge(~Ledger.settle, N.Pile{x}, N.Parallel{accounts, reserve}, index,
       N.Parallel{base, N.Parallel{income, expense}}, Byte.width(), loss(N.Pile{x}, y, Byte.width())))),
       Account.stake(Array.get(Ledger.accounts(Pair.first(charge(~Ledger.settle, N.Pile{x}, N.Parallel{accounts, reserve}, index,
       N.Parallel{base, N.Parallel{income, expense}}, Byte.width(), loss(N.Pile{x}, y, Byte.width())))), index))},
     Ledger.total(Pair.first(charge(~Ledger.settle, N.Pile{x}, N.Parallel{accounts, reserve}, index,
       N.Parallel{base, N.Parallel{income, expense}}, Byte.width(), loss(N.Pile{x}, y, Byte.width()))))} ==
   N.Parallel{N.Parallel{N.Tick{reserve}, stake}, Ledger.total(N.Parallel{accounts, reserve})} : N.Category}

def Laws.immediate(accounts, reserve, index, base, income, expense, x, y, negative, stake, found, positive, valid, capital, funds, remaining):
  +amount = Arithmetic.add(Byte.width(), expense)
  +result = Ledger.settle(N.Parallel{accounts, reserve}, index, amount, N.Tick{amount})
  %Equality.Laws.symmetry(Chu.feedback(x, y), N.Refute{}, negative) :
    {N.Parallel{
       N.Parallel{Ledger.reserve(Pair.first(charge(~Ledger.settle, N.Pile{x}, N.Parallel{accounts, reserve}, index,
         N.Parallel{base, N.Parallel{income, expense}}, Byte.width(), code(_, Byte.width())))),
         Account.stake(Array.get(Ledger.accounts(Pair.first(charge(~Ledger.settle, N.Pile{x}, N.Parallel{accounts, reserve}, index,
         N.Parallel{base, N.Parallel{income, expense}}, Byte.width(), code(_, Byte.width())))), index))},
       Ledger.total(Pair.first(charge(~Ledger.settle, N.Pile{x}, N.Parallel{accounts, reserve}, index,
         N.Parallel{base, N.Parallel{income, expense}}, Byte.width(), code(_, Byte.width()))))} ==
     N.Parallel{N.Parallel{N.Tick{reserve}, stake}, Ledger.total(N.Parallel{accounts, reserve})} : N.Category}
  %Equality.Laws.symmetry(Pair.first(charge(~Ledger.settle, N.Pile{x}, N.Parallel{accounts, reserve}, index,
       N.Parallel{base, N.Parallel{income, expense}}, Byte.width(), code(N.Refute{}, Byte.width()))), result,
       Laws.refutation(accounts, reserve, index, base, income, expense, x, stake, positive)) :
    {N.Parallel{N.Parallel{Ledger.reserve(_), Account.stake(Array.get(Ledger.accounts(_), index))}, Ledger.total(_)} ==
     N.Parallel{N.Parallel{N.Tick{reserve}, stake}, Ledger.total(N.Parallel{accounts, reserve})} : N.Category}
  %Laws.penalty(accounts, reserve, index, amount, stake, found, positive, valid) :
    {N.Parallel{N.Parallel{Ledger.reserve(result), Account.stake(Array.get(Ledger.accounts(result), index))}, Ledger.total(result)} ==
     N.Parallel{_, Ledger.total(N.Parallel{accounts, reserve})} : N.Category}
  %Ledger.Laws.settle_total(accounts, index, reserve, amount, N.Tick{amount}, valid, valid, capital, funds,
      (%Equality.Laws.symmetry(Account.stake(Array.get(accounts, index)), N.Tick{stake}, positive) :
        {Natural.natural(_) == N.Construct{} : N.Category}
       remaining)) :
    {N.Parallel{N.Parallel{Ledger.reserve(result), Account.stake(Array.get(Ledger.accounts(result), index))}, Ledger.total(result)} ==
     N.Parallel{N.Parallel{Ledger.reserve(result), Account.stake(Array.get(Ledger.accounts(result), index))}, _} : N.Category}
  {==}

law Laws.fold:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for x: N.Category
  for xs: N.Category
  for past: N.Category
  for state: N.Category
  for session: N.Category
  for bits: N.Category
  for width: N.Category
  for run: N.Category
  for next_state: N.Category
  for next_run: N.Category
  for charge_bits: N.Category
  for next_session: N.Category
  for event: {N.Parallel{N.Parallel{next_state, N.Parallel{next_run, charge_bits}}, next_session} ==
    advance(~measure, ~authorize, ~read, ~write, ~load, ~save, ~post, x, past, state, session, width, run,
            Session.resume(~read, ~write, session, past), Equality.equal(xs, N.Construct{}), p => y => t => {==}) : N.Category}
  {accumulate(~read, ~write, ~load, ~save, ~post, N.Sequence{x, xs}, past, state, session, bits, width, run) ==
   accumulate(~read, ~write, ~load, ~save, ~post, xs, remember(x, past, Pair.second(Pair.second(session))), next_state, next_session,
              Arithmetic.add(charge_bits, bits), width, next_run) : N.Category}

def Laws.fold(read, write, load, save, post, x, xs, past, state, session, bits, width, run,
              next_state, next_run, charge_bits, next_session, event):
  %event :
    {accumulate(~read, ~write, ~load, ~save, ~post, xs, remember(x, past, Pair.second(Pair.second(session))), Pair.first(Pair.first(_)), Pair.second(_),
                Arithmetic.add(Pair.second(Pair.second(Pair.first(_))), bits), width, Pair.first(Pair.second(Pair.first(_)))) ==
     accumulate(~read, ~write, ~load, ~save, ~post, xs, remember(x, past, Pair.second(Pair.second(session))), next_state, next_session,
                Arithmetic.add(charge_bits, bits), width, next_run) : N.Category}
  {==}

law Laws.total_cost:
  for description: N.Category
  for bits: N.Category
  for work: N.Category
  {Arithmetic.add(Arithmetic.add(description, bits), work) == score(description, bits, work) : N.Category}

def Laws.total_cost(description, bits, work):
  Arithmetic.Laws.add(description, bits, work)

law Laws.measured:
  for +source: N.Category
  for bits: N.Category
  for width: N.Category
  {measure(source, bits, width) ==
   score(PrefixCode.length(source, width), bits, Factorization.work(source)) : N.Category}

def Laws.measured(source, bits, width):
  {==}

law Laws.uncertified:
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for base: N.Category
  for index: N.Category
  for income: N.Category
  for cost: N.Category
  for bits: N.Category
  for width: N.Category
  for increment: N.Category
  for outside: {certified(bits, width) == N.Refute{} : N.Category}
  {Pair.first(feedback(~post, base, index, income, cost, width, bits, increment)) == N.Refute{} : N.Category}

def Laws.uncertified(post, base, index, income, cost, bits, width, increment, outside):
  %outside :
    {Pair.first(feedback(~post, base, index, income, cost, width, bits, increment)) ==
     Boolean.choose(_, post(base, index, income, cost), N.Refute{}) : N.Category}
  {==}

law Laws.certificate:
  for bits: N.Category
  for width: N.Category
  {certified(bits, width) ==
   Order.less_or_equal(Arithmetic.square(Arithmetic.distance(Arithmetic.add(bits, bits),
      Arithmetic.add(N.Tick{N.Construct{}}, N.Tick{width}))),
     Pair.first(Variance.bound(N.Tick{N.Construct{}}, N.Tick{width}))) : N.Category}

def Laws.certificate(bits, width):
  {==}

law Laws.source:
  for index: N.Category
  for source: N.Category
  for jobs: N.Category
  for cursor: N.Category
  for run: N.Category
  {opening(N.Refute{}, Map.put(jobs, index, source), N.Parallel{index, cursor}, run) == N.Pile{source} : N.Category}

def Laws.source(index, source, jobs, cursor, run):
  Map.Laws.put(jobs, index, source)

law Laws.exhausted:
  for previous: N.Category
  for income: N.Category
  for expense: N.Category
  {covered(N.Construct{}, previous, income, expense) ==
   Boolean.choose(Order.less_or_equal(expense, Arithmetic.add(income, previous)), expense,
                  Arithmetic.add(income, previous)) : N.Category}

def Laws.exhausted(previous, income, expense):
  {==}

law Laws.no_forecast:
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for state: N.Category
  for index: N.Category
  for run: N.Category
  for width: N.Category
  for bits: N.Category
  for idle: {N.Refute{} == Option.present(run) : N.Category}
  {invoice(~post, N.Refute{}, state, index, run, width, bits, N.Construct{}) ==
   N.Parallel{state, N.Parallel{run, bits}} : N.Category}

def Laws.no_forecast(post, state, index, run, width, bits, idle):
  match run:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}:
      Equality.Laws.contradiction(invoice(~post, N.Refute{}, state, index, run, width, bits, N.Construct{}),
                                  N.Parallel{state, N.Parallel{run, bits}}, idle)
    case N.Parallel{_, N.Construct{}}: {==}
    case N.Parallel{_, N.Refute{}}: {==}
    case N.Parallel{_, N.Tick{_}}: {==}
    case N.Parallel{_, N.Pile{_}}: {==}
    case N.Parallel{_, N.Sequence{_, _}}: {==}
    case N.Parallel{_, N.Parallel{_, N.Construct{}}}: {==}
    case N.Parallel{_, N.Parallel{_, N.Refute{}}}: {==}
    case N.Parallel{_, N.Parallel{_, N.Tick{_}}}: {==}
    case N.Parallel{_, N.Parallel{_, N.Pile{_}}}: {==}
    case N.Parallel{_, N.Parallel{_, N.Parallel{_, _}}}: {==}
    case N.Parallel{_, N.Parallel{_, N.Sequence{_, _}}}: {==}
    case N.Sequence{_, N.Construct{}}: {==}
    case N.Sequence{_, N.Refute{}}: {==}
    case N.Sequence{_, N.Tick{_}}: {==}
    case N.Sequence{_, N.Pile{_}}: {==}
    case N.Sequence{_, N.Sequence{_, _}}: {==}
    case N.Sequence{_, N.Parallel{_, N.Construct{}}}: {==}
    case N.Sequence{_, N.Parallel{_, N.Refute{}}}: {==}
    case N.Sequence{_, N.Parallel{_, N.Tick{_}}}: {==}
    case N.Sequence{_, N.Parallel{_, N.Pile{_}}}: {==}
    case N.Sequence{_, N.Parallel{_, N.Parallel{_, _}}}: {==}
    case N.Sequence{_, N.Parallel{_, N.Sequence{_, _}}}: {==}

law Laws.fallback:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for cursor: N.Category
  for prefix: N.Category
  for available: N.Category
  for choice: N.Category
  for remaining: N.Category
  for result: {N.Parallel{choice, remaining} == fallback(~read, ~write, cursor, prefix, available) : N.Category}
  {resolve(~read, ~write, N.Refute{}, cursor, prefix, available) ==
   N.Parallel{Boolean.choose(Option.present(choice),
       N.Parallel{Prediction.emit(choice, N.Construct{}), N.Construct{}}, cursor), remaining} : N.Category}

def Laws.fallback(read, write, cursor, prefix, available, choice, remaining, result):
  %result :
    {N.Parallel{Boolean.choose(Option.present(Pair.first(_)),
       N.Parallel{Prediction.emit(Pair.first(_), N.Construct{}), N.Construct{}}, cursor), Pair.second(_)} ==
     N.Parallel{Boolean.choose(Option.present(choice),
       N.Parallel{Prediction.emit(choice, N.Construct{}), N.Construct{}}, cursor), remaining} : N.Category}
  {==}

law Laws.start:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for observations: N.Category
  for past: N.Category
  for state: N.Category
  for session: N.Category
  for bits: N.Category
  for width: N.Category
  {evaluate(~read, ~write, ~load, ~save, ~post, observations, past, state, session, bits, width) ==
   accumulate(~read, ~write, ~load, ~save, ~post, observations, past, state, session, bits, width, N.Refute{}) : N.Category}

def Laws.start(read, write, load, save, post, observations, past, state, session, bits, width):
  {==}

def specialist_length(hit: N.Category) -> N.Category:
  code(Boolean.choose(hit, N.Construct{}, N.Refute{}), Byte.width())

law Laws.specialist_length:
  for hit: N.Category
  {Arithmetic.square(Arithmetic.distance(Arithmetic.add(specialist_length(hit), specialist_length(hit)),
     Arithmetic.add(code(N.Construct{}, Byte.width()), code(N.Refute{}, Byte.width())))) ==
   Pair.first(Variance.bound(code(N.Construct{}, Byte.width()), code(N.Refute{}, Byte.width()))) : N.Category}

def Laws.specialist_length(hit):
  match hit:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.certified_series:
  for series: N.Category
  {Variance.deviations(~specialist_length, code(N.Construct{}, Byte.width()), code(N.Refute{}, Byte.width()), series) ==
   Arithmetic.multiply(Items.length(series),
     Pair.first(Variance.bound(code(N.Construct{}, Byte.width()), code(N.Refute{}, Byte.width())))) : N.Category}

def Laws.certified_series(series):
  match series:
    case N.Construct{}: {==}
    case N.Sequence{+x, +xs}:
      +lower = code(N.Construct{}, Byte.width())
      +upper = code(N.Refute{}, Byte.width())
      +range = Pair.first(Variance.bound(lower, upper))
      %Laws.specialist_length(x) :
        {Variance.deviations(~specialist_length, lower, upper, series) ==
         Arithmetic.add(_, Arithmetic.multiply(Items.length(xs), range)) : N.Category}
      %Laws.certified_series(xs) :
        {Variance.deviations(~specialist_length, lower, upper, series) ==
         Arithmetic.add(Arithmetic.square(Arithmetic.distance(Arithmetic.add(specialist_length(x), specialist_length(x)),
                         Arithmetic.add(lower, upper))), _) : N.Category}
      {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.terminal_prior:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for atom: N.Category
  for slots: N.Category
  for prefix: N.Category
  for available: N.Category
  {fallback(~read, ~write, N.Parallel{N.Sequence{N.Tick{atom}, N.Construct{}}, slots}, prefix, available) ==
   Prior.search(~read, ~write, prefix, available) : N.Category}

def Laws.terminal_prior(read, write, atom, slots, prefix, available):
  {==}

law Laws.initial_invoice:
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for state: N.Category
  for index: N.Category
  for +source: N.Category
  for +forecast: N.Category
  for +observed: N.Category
  for +work: N.Category
  {invoice(~post, N.Pile{forecast}, state, index, N.Pile{source}, Byte.width(),
           loss(N.Pile{forecast}, observed, Byte.width()), work) ==
   N.Parallel{post(state, index, Byte.width(),
     measure(source, Arithmetic.add(work, loss(N.Pile{forecast}, observed, Byte.width())), Byte.width())),
     N.Parallel{N.Parallel{state, N.Parallel{Byte.width(),
       measure(source, Arithmetic.add(work, loss(N.Pile{forecast}, observed, Byte.width())), Byte.width())}},
       measure(source, Arithmetic.add(work, loss(N.Pile{forecast}, observed, Byte.width())), Byte.width())}} : N.Category}

def Laws.initial_invoice(post, state, index, source, forecast, observed, work):
  +cost = measure(source, Arithmetic.add(work, loss(N.Pile{forecast}, observed, Byte.width())), Byte.width())
  Laws.feedback(~post, state, index, Byte.width(), cost, forecast, observed, cost)

law Laws.paid_prior:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for +x: N.Category
  for +past: N.Category
  for +state: N.Category
  for +plan: N.Category
  for +width: N.Category
  for +index: N.Category
  for +atom: N.Category
  for +tail: N.Category
  for +slots: N.Category
  for +jobs: N.Category
  for +available: N.Category
  for +cursor: N.Category
  for +source: N.Category
  for +hi: N.Category
  for +lo: N.Category
  for +remaining: N.Category
  for found: {N.Pile{source} == Map.lookup(Pair.first(plan), index) : N.Category}
  for loaded: {cursor == Session.context(~read, ~write, ~load,
    N.Parallel{index, N.Parallel{N.Sequence{N.Tick{atom}, tail}, slots}}, state, Pair.second(available)) : N.Category}
  for silent: {N.Refute{} == Prediction.predict(~read, cursor) : N.Category}
  for result: {N.Parallel{N.Pile{N.Parallel{hi, lo}}, remaining} ==
    fallback(~read, ~write, cursor, Items.reverse(past), available) : N.Category}
  {transition(~read, ~write, ~load, ~save, ~post, x, past, state, Session.begin(plan), width, N.Refute{},
    N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{N.Tick{atom}, tail}, slots}}, N.Parallel{jobs, available}}) ==
   N.Parallel{N.Parallel{post(state, index, N.Construct{}, measure(source, N.Tick{N.Construct{}}, width)),
     N.Parallel{N.Parallel{state, N.Parallel{N.Construct{}, measure(source, N.Tick{N.Construct{}}, width)}},
       Arithmetic.add(measure(source, N.Tick{N.Construct{}}, width), loss(N.Pile{N.Parallel{hi, lo}}, x, width))}},
     Session.advance(~read, ~write, ~load, state,
       N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{N.Tick{atom}, tail}, slots}}, N.Parallel{jobs, remaining}}, x)} : N.Category}

def Laws.paid_prior(read, write, load, save, post, x, past, state, plan, width, index, atom, tail, slots,
                    jobs, available, cursor, source, hi, lo, remaining, found, loaded, silent, result):
  +active: N.Category = N.Parallel{index, N.Parallel{N.Sequence{N.Tick{atom}, tail}, slots}}
  +forecast: N.Category = N.Pile{N.Parallel{hi, lo}}
  +decision: N.Category = N.Parallel{N.Parallel{N.Sequence{N.Parallel{hi, lo}, N.Construct{}}, N.Construct{}}, remaining}
  +next = Session.advance(~read, ~write, ~load, state, N.Parallel{active, N.Parallel{jobs, remaining}}, x)
  +bits = loss(forecast, x, width)
  +event = transition(~read, ~write, ~load, ~save, ~post, x, past, state, Session.begin(plan), width, N.Refute{},
    N.Parallel{active, N.Parallel{jobs, available}})
  %Equality.Laws.symmetry(N.Pile{source}, Map.lookup(Pair.first(plan), index), found) :
    {event == N.Parallel{invoice(~post, N.Refute{}, state, index, _, width, bits, N.Tick{N.Construct{}}), next} : N.Category}
  Laws.abstention(~read, ~write, ~load, ~save, ~post, x, past, state, Session.begin(plan), width, N.Refute{},
    active, jobs, available, cursor, decision, loaded, silent,
    Equality.Laws.symmetry(resolve(~read, ~write, N.Refute{}, cursor, Items.reverse(past), available), decision,
      Laws.fallback(~read, ~write, cursor, Items.reverse(past), available, forecast, remaining, result)))

law Laws.advance_queue:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for state: N.Category
  for active: N.Category
  for queue: N.Category
  for x: N.Category
  {Pair.second(Session.advance(~read, ~write, ~load, state, N.Parallel{active, queue}, x)) == queue : N.Category}

def Laws.advance_queue(read, write, load, state, active, queue, x):
  match active:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Sequence{_, _}: {==}
    case N.Parallel{_, _}: {==}

law Laws.initial_receipt:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for ~post: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for +x: N.Category
  for +past: N.Category
  for +state: N.Category
  for +plan: N.Category
  for +bits: N.Category
  for +width: N.Category
  for +active: N.Category
  for +jobs: N.Category
  for +available: N.Category
  for +cursor: N.Category
  for +decision: N.Category
  for selected: {N.Parallel{active, N.Parallel{jobs, available}} ==
    Session.resume(~read, ~write, Session.begin(plan), past) : N.Category}
  for loaded: {cursor == Session.context(~read, ~write, ~load, active, state, Pair.second(available)) : N.Category}
  for resolved: {decision == resolve(~read, ~write, Prediction.predict(~read, cursor), cursor, Items.reverse(past), available) : N.Category}
  {Pair.second(evaluate(~read, ~write, ~load, ~save, ~post, N.Sequence{x, N.Construct{}}, past, state,
                        Session.begin(plan), bits, width)) ==
   N.Parallel{Arithmetic.add(Pair.second(Pair.second(invoice(~post, Prediction.predict(~read, cursor), state,
     Pair.first(active), opening(N.Refute{}, Pair.first(plan), active, N.Refute{}), width,
     loss(Prediction.predict(~read, Pair.first(decision)), x, width), Session.work(active)))), bits),
     Pair.second(decision)} : N.Category}

def Laws.initial_receipt(read, write, load, save, post, x, past, state, plan, bits, width,
                         active, jobs, available, cursor, decision, selected, loaded, resolved):
  +current = opening(N.Refute{}, Pair.first(plan), active, N.Refute{})
  +work = Session.work(active)
  +forecast = Prediction.predict(~read, cursor)
  +bill = invoice(~post, forecast, state, Pair.first(active), current, width,
    loss(Prediction.predict(~read, Pair.first(decision)), x, width), work)
  +receipt: N.Category = N.Parallel{Arithmetic.add(Pair.second(Pair.second(bill)), bits), Pair.second(decision)}
  %selected :
    {N.Parallel{Arithmetic.add(Pair.second(Pair.second(Pair.first(transition(~read, ~write, ~load, ~save, ~post,
       x, past, state, Session.begin(plan), width, N.Refute{}, _)))), bits),
       Pair.second(Pair.second(Pair.second(transition(~read, ~write, ~load, ~save, ~post,
       x, past, state, Session.begin(plan), width, N.Refute{}, _))))} == receipt : N.Category}
  +context = Session.context(~read, ~write, ~load, active, state, Pair.second(available))
  +actual = resolve(~read, ~write, Prediction.predict(~read, context), context, Items.reverse(past), available)
  %Equality.Laws.symmetry(Pair.second(Session.advance(~read, ~write, ~load, state, N.Parallel{active, N.Parallel{jobs, Pair.second(actual)}}, x)),
     N.Parallel{jobs, Pair.second(actual)}, Laws.advance_queue(~read, ~write, ~load, state, active, N.Parallel{jobs, Pair.second(actual)}, x)) :
    {N.Parallel{Arithmetic.add(Pair.second(Pair.second(invoice(~post, Prediction.predict(~read, context), state,
       Pair.first(active), current, width, loss(Prediction.predict(~read, Pair.first(actual)), x, width), work))), bits),
       Pair.second(_)} == receipt : N.Category}
  %loaded :
    {N.Parallel{Arithmetic.add(Pair.second(Pair.second(invoice(~post, Prediction.predict(~read, _), state,
       Pair.first(active), current, width, loss(Prediction.predict(~read, Pair.first(resolve(~read, ~write,
         Prediction.predict(~read, _), _, Items.reverse(past), available))), x, width), work))), bits),
       Pair.second(resolve(~read, ~write, Prediction.predict(~read, _), _, Items.reverse(past), available))} == receipt : N.Category}
  %resolved :
    {N.Parallel{Arithmetic.add(Pair.second(Pair.second(invoice(~post, forecast, state, Pair.first(active),
       current, width, loss(Prediction.predict(~read, Pair.first(_)), x, width), work))), bits), Pair.second(_)} == receipt : N.Category}
  {==}
