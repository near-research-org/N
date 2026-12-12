import ../N.bend as N
import ../algebra/Arithmetic.bend as Arithmetic
import ../collections/List.bend as Items
import ../collections/Map.bend as Map
import ../collections/Option.bend as Option
import ../collections/Pair.bend as Pair
import ../computation/Enumeration.bend as Enumeration
import ../computation/Pattern.bend as Pattern
import ../computation/Resources.bend as Resources
import ../encoding/Byte.bend as Byte
import ../information/PrefixCode.bend as PrefixCode
import ../logic/Boolean.bend as Boolean
import ../logic/Chu.bend as Chu
import ../numbers/Order.bend as Order
import ./Prediction.bend as Prediction

def weight(length: N.Category) -> N.Category:
  N.Parallel{N.Tick{N.Construct{}}, length}

law Laws.weight:
  for length: N.Category
  {N.Parallel{weight(N.Construct{}), weight(N.Tick{length})} ==
   N.Parallel{N.Parallel{N.Tick{N.Construct{}}, N.Construct{}},
              N.Parallel{N.Tick{N.Construct{}}, N.Tick{length}}} : N.Category}

def Laws.weight(length):
  {==}

def insert(+powers: N.Category, +exponent: N.Category) -> N.Category:
  match powers exponent:
    case N.Construct{} _: N.Sequence{exponent, N.Construct{}}
    case N.Sequence{+e, +rest} N.Tick{p}:
      +carry = Order.equal(e, exponent)
      +tail = insert(rest, Boolean.choose(carry, p, exponent))
      Boolean.choose(carry, tail, Boolean.choose(Order.less_than(e, exponent),
        N.Sequence{exponent, powers}, N.Sequence{e, tail}))
    case N.Sequence{e, rest} N.Construct{}: N.Sequence{e, insert(rest, N.Construct{})}
    case _ _: N.Refute{}

law Laws.insert:
  for +e: N.Category
  for valid: {Order.equal(e, e) == N.Construct{} : N.Category}
  {insert(N.Sequence{N.Tick{e}, N.Construct{}}, N.Tick{e}) ==
   N.Sequence{e, N.Construct{}} : N.Category}

def Laws.insert(e, valid):
  %valid : {insert(N.Sequence{N.Tick{e}, N.Construct{}}, N.Tick{e}) ==
    Boolean.choose(_, N.Sequence{Boolean.choose(_, e, N.Tick{e}), N.Construct{}},
      Boolean.choose(Order.less_than(e, e),
        N.Sequence{N.Tick{e}, N.Sequence{N.Tick{e}, N.Construct{}}},
        N.Sequence{N.Tick{e}, N.Sequence{Boolean.choose(_, e, N.Tick{e}), N.Construct{}}})) : N.Category}
  {==}

def greater(left: N.Category, right: N.Category) -> N.Category:
  match left right:
    case N.Sequence{+x, xs} N.Sequence{+y, ys}:
      Boolean.choose(Order.equal(x, y), greater(xs, ys), Order.less_than(x, y))
    case N.Sequence{_, _} N.Construct{}: N.Construct{}
    case _ _: N.Refute{}

law Laws.greater:
  for x: N.Category
  for xs: N.Category
  {greater(N.Sequence{x, xs}, N.Construct{}) == N.Construct{} : N.Category}

def Laws.greater(x, xs):
  {==}

def vote(forecast: N.Category, length: N.Category, +totals: N.Category) -> N.Category:
  match forecast:
    case N.Pile{+x}:
      powers = Option.value(Map.lookup(totals, x), N.Construct{})
      Map.put(totals, x, insert(powers, Pair.second(weight(length))))
    case _: totals

law Laws.vote:
  for +x: N.Category
  for length: N.Category
  {Map.lookup(vote(N.Pile{x}, length, N.Construct{}), x) ==
   N.Pile{N.Sequence{length, N.Construct{}}} : N.Category}

def Laws.vote(x, length):
  Map.Laws.put(N.Construct{}, x, N.Sequence{length, N.Construct{}})

def mode(totals: N.Category, best: N.Category, +mass: N.Category) -> N.Category:
  match totals:
    case N.Sequence{N.Parallel{x, powers}, rest}:
      +candidate = Items.reverse(powers)
      +wins = greater(candidate, mass)
      mode(rest, Boolean.choose(wins, N.Pile{x}, best), Boolean.choose(wins, candidate, mass))
    case _: best

law Laws.mode:
  for x: N.Category
  for length: N.Category
  {mode(vote(N.Pile{x}, length, N.Construct{}), N.Refute{}, N.Construct{}) == N.Pile{x} : N.Category}

def Laws.mode(x, length):
  {==}

def symbol(program: N.Category, carrier: N.Category) -> N.Category:
  match program carrier:
    case N.Construct{} _: N.superposition(N.Construct{}, carrier)
    case N.Refute{} _: N.superposition(N.Refute{}, carrier)
    case N.Parallel{p, q} N.Parallel{x, y}: N.Parallel{symbol(p, x), symbol(q, y)}
    case _ _: program

law Laws.symbol:
  for carrier: N.Category
  {N.Parallel{symbol(Enumeration.category(N.Construct{}), carrier),
              symbol(Enumeration.category(N.Tick{N.Construct{}}), carrier)} ==
   N.Parallel{carrier, N.polarity(carrier)} : N.Category}

def Laws.symbol(carrier):
  {==}

def source(program: N.Category) -> N.Category:
  match program:
    case N.Sequence{head, tail}: N.Sequence{symbol(head, Byte.alphabet()), source(tail)}
    case _: N.Sequence{symbol(program, Byte.alphabet()), N.Construct{}}

law Laws.source:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for head: N.Category
  for tail: N.Category
  for hi: N.Category
  for lo: N.Category
  for observed: N.Category
  for prefix: N.Category
  for space: N.Category
  for literal: {N.Parallel{hi, lo} == symbol(head, Byte.alphabet()) : N.Category}
  {Pattern.prime(~read, ~write, N.Sequence{observed, prefix}, N.Parallel{source(N.Sequence{head, tail}), N.Construct{}}, space) ==
   Pattern.prime(~read, ~write, prefix,
     Boolean.choose(Chu.feedback(N.Parallel{hi, lo}, observed), Pattern.enter(~read, source(tail), N.Construct{}), N.Refute{}), space) : N.Category}

def Laws.source(read, write, head, tail, hi, lo, observed, prefix, space, literal):
  %literal :
    {Pattern.prime(~read, ~write, N.Sequence{observed, prefix}, N.Parallel{N.Sequence{_, source(tail)}, N.Construct{}}, space) ==
     Pattern.prime(~read, ~write, prefix,
       Boolean.choose(Chu.feedback(N.Parallel{hi, lo}, observed), Pattern.enter(~read, source(tail), N.Construct{}), N.Refute{}), space) : N.Category}
  {==}

def forecast(~read: N.Category -> N.Category -> N.Category,
             ~write: N.Category -> N.Category -> N.Category -> N.Category,
             program: N.Category, +prefix: N.Category) -> N.Category:
  space = Arithmetic.multiply(Items.length(prefix), Byte.width())
  cursor = Pattern.prime(~read, ~write, prefix, N.Parallel{source(program), N.Construct{}}, space)
  +result = Prediction.predict(~read, cursor)
  Boolean.choose(Byte.is_byte(Option.value(result, N.Refute{})), result, N.Refute{})

law Laws.forecast:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for program: N.Category
  for prefix: N.Category
  for hi: N.Category
  for lo: N.Category
  for rest: N.Category
  for slots: N.Category
  for matched: {N.Parallel{N.Sequence{N.Parallel{hi, lo}, rest}, slots} ==
    Pattern.prime(~read, ~write, prefix, N.Parallel{source(program), N.Construct{}},
                  Arithmetic.multiply(Items.length(prefix), Byte.width())) : N.Category}
  for valid: {N.Construct{} == Byte.is_byte(N.Parallel{hi, lo}) : N.Category}
  {N.Pile{N.Parallel{hi, lo}} == forecast(~read, ~write, program, prefix) : N.Category}

def Laws.forecast(read, write, program, prefix, hi, lo, rest, slots, matched, valid):
  %matched :
    {N.Pile{N.Parallel{hi, lo}} ==
     Boolean.choose(Byte.is_byte(Option.value(Prediction.predict(~read, _), N.Refute{})),
                    Prediction.predict(~read, _), N.Refute{}) : N.Category}
  %valid :
    {N.Pile{N.Parallel{hi, lo}} == Boolean.choose(_, N.Pile{N.Parallel{hi, lo}}, N.Refute{}) : N.Category}
  {==}

def tally(~read: N.Category -> N.Category -> N.Category,
          ~write: N.Category -> N.Category -> N.Category -> N.Category,
          orders: N.Category, +prefix: N.Category, totals: N.Category) -> N.Category:
  match orders:
    case N.Sequence{N.Parallel{_, N.Parallel{_, +program}}, rest}:
      prediction = forecast(~read, ~write, program, prefix)
      next = vote(prediction, PrefixCode.category(program, N.Construct{}), totals)
      tally(~read, ~write, rest, prefix, next)
    case _: totals

law Laws.tally:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for program: N.Category
  for prefix: N.Category
  for x: N.Category
  for predicted: {N.Pile{x} == forecast(~read, ~write, program, prefix) : N.Category}
  {Map.lookup(tally(~read, ~write, N.Sequence{N.Parallel{index, N.Parallel{Items.length(prefix), program}}, N.Construct{}}, prefix, N.Construct{}), x) ==
   N.Pile{N.Sequence{PrefixCode.category(program, N.Construct{}), N.Construct{}}} : N.Category}

def Laws.tally(read, write, index, program, prefix, x, predicted):
  %predicted :
    {Map.lookup(vote(_, PrefixCode.category(program, N.Construct{}), N.Construct{}), x) ==
     N.Pile{N.Sequence{PrefixCode.category(program, N.Construct{}), N.Construct{}}} : N.Category}
  Laws.vote(x, PrefixCode.category(program, N.Construct{}))

def demand(request: N.Category) -> N.Category:
  match request:
    case N.Parallel{+length, +program}:
      payload = Arithmetic.multiply(length, Byte.width())
      N.Parallel{PrefixCode.category(program, length), Arithmetic.add(payload, PrefixCode.category(program, Byte.width()))}
    case _: N.Refute{}

law Laws.demand:
  for program: N.Category
  for length: N.Category
  {demand(N.Parallel{N.Tick{length}, program}) ==
   N.Parallel{N.Tick{Pair.first(demand(N.Parallel{length, program}))},
              Arithmetic.add(Byte.width(), Pair.second(demand(N.Parallel{length, program})))} : N.Category}

def Laws.demand(program, length):
  %PrefixCode.Laws.category(program, length) :
    {demand(N.Parallel{N.Tick{length}, program}) == N.Parallel{_,
              Arithmetic.add(Byte.width(), Pair.second(demand(N.Parallel{length, program})))} : N.Category}
  {==}

def search(~read: N.Category -> N.Category -> N.Category,
           ~write: N.Category -> N.Category -> N.Category -> N.Category,
           +prefix: N.Category, +available: N.Category) -> N.Category:
  length = Items.length(prefix)
  +plan = Enumeration.fund(~demand, Pair.first(available), N.Construct{}, length, available)
  totals = tally(~read, ~write, Pair.first(plan), prefix, N.Construct{})
  N.Parallel{mode(totals, N.Refute{}, N.Construct{}), Resources.release(Pair.second(plan), available)}

law Laws.search:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for prefix: N.Category
  for space: N.Category
  {search(~read, ~write, prefix, N.Parallel{N.Construct{}, space}) ==
   N.Parallel{N.Refute{}, N.Parallel{N.Construct{}, space}} : N.Category}

def Laws.search(read, write, prefix, space):
  {==}

law Laws.aggregate:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for prefix: N.Category
  for available: N.Category
  for orders: N.Category
  for funded: {orders == Pair.first(Enumeration.fund(~demand, Pair.first(available), N.Construct{},
                                                   Items.length(prefix), available)) : N.Category}
  {mode(tally(~read, ~write, orders, prefix, N.Construct{}), N.Refute{}, N.Construct{}) ==
   Pair.first(search(~read, ~write, prefix, available)) : N.Category}

def Laws.aggregate(read, write, prefix, available, orders, funded):
  %funded :
    {mode(tally(~read, ~write, orders, prefix, N.Construct{}), N.Refute{}, N.Construct{}) ==
     mode(tally(~read, ~write, _, prefix, N.Construct{}), N.Refute{}, N.Construct{}) : N.Category}
  {==}

law Laws.single:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for prefix: N.Category
  for index: N.Category
  for program: N.Category
  for hi: N.Category
  for lo: N.Category
  for rest: N.Category
  for slots: N.Category
  for matched: {N.Parallel{N.Sequence{N.Parallel{hi, lo}, rest}, slots} ==
    Pattern.prime(~read, ~write, prefix, N.Parallel{source(program), N.Construct{}},
                  Arithmetic.multiply(Items.length(prefix), Byte.width())) : N.Category}
  for valid: {N.Construct{} == Byte.is_byte(N.Parallel{hi, lo}) : N.Category}
  {N.Pile{N.Parallel{hi, lo}} ==
   mode(tally(~read, ~write, N.Sequence{N.Parallel{index, N.Parallel{Items.length(prefix), program}}, N.Construct{}},
              prefix, N.Construct{}), N.Refute{}, N.Construct{}) : N.Category}

def Laws.single(read, write, prefix, index, program, hi, lo, rest, slots, matched, valid):
  %Laws.forecast(~read, ~write, program, prefix, hi, lo, rest, slots, matched, valid) :
    {N.Pile{N.Parallel{hi, lo}} ==
     mode(vote(_, PrefixCode.category(program, N.Construct{}), N.Construct{}), N.Refute{}, N.Construct{}) : N.Category}
  {==}

law Laws.unit:
  for e: N.Category
  for rest: N.Category
  {insert(N.Sequence{e, rest}, N.Construct{}) == N.Sequence{e, insert(rest, N.Construct{})} : N.Category}

def Laws.unit(e, rest):
  {==}

law Laws.common:
  for e: N.Category
  for xs: N.Category
  for ys: N.Category
  for valid: {N.Construct{} == Order.equal(e, e) : N.Category}
  {greater(N.Sequence{e, xs}, N.Sequence{e, ys}) == greater(xs, ys) : N.Category}

def Laws.common(e, xs, ys, valid):
  %valid : {Boolean.choose(_, greater(xs, ys), Order.less_than(e, e)) == greater(xs, ys) : N.Category}
  {==}

law Laws.accumulate:
  for +x: N.Category
  for length: N.Category
  for +totals: N.Category
  {Map.lookup(vote(N.Pile{x}, length, totals), x) ==
   N.Pile{insert(Option.value(Map.lookup(totals, x), N.Construct{}), length)} : N.Category}

def Laws.accumulate(x, length, totals):
  Map.Laws.put(totals, x, insert(Option.value(Map.lookup(totals, x), N.Construct{}), length))

law Laws.abstain:
  for length: N.Category
  for totals: N.Category
  {vote(N.Refute{}, length, totals) == totals : N.Category}

def Laws.abstain(length, totals):
  {==}

law Laws.retain:
  for x: N.Category
  for powers: N.Category
  for rest: N.Category
  for best: N.Category
  for mass: N.Category
  for weaker: {N.Refute{} == greater(Items.reverse(powers), mass) : N.Category}
  {mode(N.Sequence{N.Parallel{x, powers}, rest}, best, mass) == mode(rest, best, mass) : N.Category}

def Laws.retain(x, powers, rest, best, mass, weaker):
  %weaker :
    {mode(rest, Boolean.choose(_, N.Pile{x}, best), Boolean.choose(_, Items.reverse(powers), mass)) ==
     mode(rest, best, mass) : N.Category}
  {==}

law Laws.parallel:
  for p: N.Category
  for q: N.Category
  for x: N.Category
  for y: N.Category
  {symbol(N.Parallel{p, q}, N.Parallel{x, y}) == N.Parallel{symbol(p, x), symbol(q, y)} : N.Category}

def Laws.parallel(p, q, x, y):
  {==}

law Laws.terminal:
  for i: N.Category
  for sign: N.Category
  {source(N.Pile{N.Parallel{i, sign}}) == N.Sequence{N.Pile{N.Parallel{i, sign}}, N.Construct{}} : N.Category}

def Laws.terminal(i, sign):
  {==}

law Laws.continue:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for program: N.Category
  for rest: N.Category
  for prefix: N.Category
  for totals: N.Category
  for missed: {N.Refute{} == forecast(~read, ~write, program, prefix) : N.Category}
  {tally(~read, ~write, N.Sequence{N.Parallel{index, N.Parallel{Items.length(prefix), program}}, rest}, prefix, totals) ==
   tally(~read, ~write, rest, prefix, totals) : N.Category}

def Laws.continue(read, write, index, program, rest, prefix, totals, missed):
  %missed :
    {tally(~read, ~write, rest, prefix, vote(_, PrefixCode.category(program, N.Construct{}), totals)) ==
     tally(~read, ~write, rest, prefix, totals) : N.Category}
  {==}

law Laws.overhead:
  for program: N.Category
  {demand(N.Parallel{N.Construct{}, program}) ==
   N.Parallel{PrefixCode.category(program, N.Construct{}), PrefixCode.category(program, Byte.width())} : N.Category}

def Laws.overhead(program):
  {==}

law Laws.release:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for prefix: N.Category
  for time: N.Category
  for space: N.Category
  for remaining: N.Category
  for free: N.Category
  for funded: {N.Parallel{remaining, free} == Pair.second(Enumeration.fund(~demand, time, N.Construct{},
                                        Items.length(prefix), N.Parallel{time, space})) : N.Category}
  {Pair.second(search(~read, ~write, prefix, N.Parallel{time, space})) == N.Parallel{remaining, space} : N.Category}

def Laws.release(read, write, prefix, time, space, remaining, free, funded):
  %funded : {Resources.release(_, N.Parallel{time, space}) == N.Parallel{remaining, space} : N.Category}
  {==}
