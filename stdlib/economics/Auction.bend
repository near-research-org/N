import ../algebra/Monoid.bend as Monoid
import ../collections/List.bend as Items
import ../collections/Array.bend as Arr
import ../numbers/Natural.bend as Natural
import ../logic/Equality.bend as Equality
import ../algebra/Arithmetic.bend as A
import ../computation/Resources.bend as Resources
import ../N.bend as N
import ../computation/Schedule.bend as Schedule
import ../numbers/Order.bend as Order
import ../logic/Boolean.bend as Boolean
import ../collections/Pair.bend as Pair
import ./Account.bend as Account

def bid(cost: N.Category, credit: N.Category, bidder: N.Category) -> N.Category:
  N.Parallel{N.Parallel{cost, credit}, bidder}

law Laws.bid:
  for cost: N.Category
  for credit: N.Category
  for bidder: N.Category
  {Pair.second(bid(cost, credit, bidder)) == bidder : N.Category}

def Laws.bid(cost, credit, bidder):
  {==}

def quote(~value: N.Category -> N.Category -> N.Category -> N.Category,
          unit: N.Category, order: N.Category, asset: N.Category) -> N.Category:
  match order:
    case N.Parallel{index, +entry}:
      +item = asset
      cost = value(item, Account.expense(entry), unit)
      bid(cost, Account.stake(entry), N.Parallel{index, item})
    case _: N.Refute{}

law Laws.quote:
  for ~value: N.Category -> N.Category -> N.Category -> N.Category
  for unit: N.Category
  for index: N.Category
  for cost: N.Category
  for credit: N.Category
  for demand: N.Category
  for state: N.Category
  for asset: N.Category
  {quote(~value, unit, N.Parallel{index, Account.account(cost, credit, demand, state)}, asset) ==
   bid(value(asset, cost, unit), credit, N.Parallel{index, asset}) : N.Category}

def Laws.quote(value, unit, index, cost, credit, demand, state, asset):
  {==}

def best(+challenger: N.Category, +incumbent: N.Category) -> N.Category:
  match challenger incumbent:
    case N.Parallel{+x, p} N.Parallel{+y, q}:
      Boolean.choose(Order.integer_less_than(x, y), N.Parallel{x, p}, N.Parallel{y, q})
    case N.Parallel{x, p} N.Refute{}: N.Parallel{x, p}
    case _ _: incumbent

law Laws.best:
  for a: N.Category
  for b: N.Category
  for p: N.Category
  for q: N.Category
  {best(N.Parallel{N.Parallel{a, b}, p}, N.Parallel{N.Parallel{a, b}, q}) ==
   N.Parallel{N.Parallel{a, b}, q} : N.Category}

def Laws.best(a, b, p, q):
  %Order.Laws.integer_less_than(a, b) :
    {best(N.Parallel{N.Parallel{a, b}, p}, N.Parallel{N.Parallel{a, b}, q}) ==
     Boolean.choose(_, N.Parallel{N.Parallel{a, b}, p}, N.Parallel{N.Parallel{a, b}, q}) : N.Category}
  {==}

def winner(bids: N.Category) -> N.Category:
  match bids:
    case N.Sequence{bidder, rest}: best(winner(rest), bidder)
    case _: N.Refute{}

law Laws.winner:
  for cost: N.Category
  for credit: N.Category
  for first: N.Category
  for second: N.Category
  {winner(N.Sequence{bid(cost, credit, first), N.Sequence{bid(cost, credit, second), N.Construct{}}}) ==
   bid(cost, credit, first) : N.Category}

def Laws.winner(cost, credit, first, second):
  Laws.best(cost, credit, second, first)

def place(+ordered: N.Category, +offer: N.Category) -> N.Category:
  match ordered offer:
    case N.Construct{} N.Parallel{_, _}: N.Sequence{offer, N.Construct{}}
    case N.Sequence{N.Parallel{+y, q}, rest} N.Parallel{x, _}:
      Boolean.choose(Order.integer_less_than(y, x),
                     N.Sequence{N.Parallel{y, q}, place(rest, offer)}, N.Sequence{offer, ordered})
    case _ _: ordered

law Laws.place:
  for a: N.Category
  for b: N.Category
  for x: N.Category
  for y: N.Category
  for rest: N.Category
  {place(N.Sequence{bid(a, b, y), rest}, bid(a, b, x)) ==
   N.Sequence{bid(a, b, x), N.Sequence{bid(a, b, y), rest}} : N.Category}

def Laws.place(a, b, x, y, rest):
  %Order.Laws.integer_less_than(a, b) :
    {place(N.Sequence{bid(a, b, y), rest}, bid(a, b, x)) ==
     Boolean.choose(_, N.Sequence{bid(a, b, y), place(rest, bid(a, b, x))},
                    N.Sequence{bid(a, b, x), N.Sequence{bid(a, b, y), rest}}) : N.Category}
  {==}

def rank(bids: N.Category) -> N.Category:
  match bids:
    case N.Sequence{offer, rest}: place(rank(rest), offer)
    case _: N.Construct{}

law Laws.rank:
  for a: N.Category
  for b: N.Category
  for x: N.Category
  for y: N.Category
  {rank(N.Sequence{bid(a, b, x), N.Sequence{bid(a, b, y), N.Construct{}}}) ==
   N.Sequence{bid(a, b, x), N.Sequence{bid(a, b, y), N.Construct{}}} : N.Category}

def Laws.rank(a, b, x, y):
  Laws.place(a, b, x, y, N.Construct{})

def bidders(ordered: N.Category) -> N.Category:
  match ordered:
    case N.Construct{}: N.Construct{}
    case N.Sequence{offer, rest}: N.Sequence{Pair.second(offer), bidders(rest)}
    case _: N.Refute{}

law Laws.bidders:
  for a: N.Category
  for b: N.Category
  for x: N.Category
  for y: N.Category
  {bidders(rank(N.Sequence{bid(a, b, x), N.Sequence{bid(a, b, y), N.Construct{}}})) ==
   N.Sequence{x, N.Sequence{y, N.Construct{}}} : N.Category}

def Laws.bidders(a, b, x, y):
  %Laws.rank(a, b, x, y) :
    {bidders(rank(N.Sequence{bid(a, b, x), N.Sequence{bid(a, b, y), N.Construct{}}})) ==
     bidders(_) : N.Category}
  {==}

law Laws.half:
  for +work: N.Category
  for extra: N.Category
  for +valid: {Natural.natural(work) == N.Construct{} : N.Category}
  {Pair.first(Resources.split(A.add(work, work), A.add(work, extra))) == work : N.Category}

def Laws.half(work, extra, valid):
  match work:
    case N.Construct{}: {==}
    case N.Tick{+n}:
      %A.Laws.shift(n, n, valid) :
        {Pair.first(Resources.split(N.Tick{_}, A.add(work, extra))) == work : N.Category}
      %Equality.Laws.symmetry(Pair.first(Resources.split(A.add(n, n), A.add(n, extra))), n, Laws.half(n, extra, valid)) :
        {N.Tick{_} == work : N.Category}
      {==}
    case N.Refute{}: Equality.Laws.contradiction(N.Construct{}, work, valid)
    case N.Pile{_}: Equality.Laws.contradiction(N.Construct{}, work, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Construct{}, work, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(N.Construct{}, work, valid)

def expected(expense: N.Category, resources: N.Category) -> N.Category:
  match expense:
    case N.Construct{}:
      +time = Pair.first(resources)
      Pair.first(Resources.split(time, time))
    case _: expense

law Laws.expected:
  for +work: N.Category
  for size: N.Category
  for previous: N.Category
  for valid: {Natural.natural(work) == N.Construct{} : N.Category}
  {N.Parallel{expected(N.Construct{}, N.Parallel{A.add(work, work), size}),
              expected(N.Tick{previous}, N.Parallel{A.add(work, work), size})} ==
   N.Parallel{work, N.Tick{previous}} : N.Category}

def Laws.expected(work, size, previous, valid):
  %Laws.half(work, work, valid) :
    {N.Parallel{expected(N.Construct{}, N.Parallel{A.add(work, work), size}),
                expected(N.Tick{previous}, N.Parallel{A.add(work, work), size})} ==
     N.Parallel{_, N.Tick{previous}} : N.Category}
  {==}

def offers(~value: N.Category -> N.Category -> N.Category, accounts: N.Category, +index: N.Category,
           time: N.Category) -> N.Category:
  match accounts time:
    case N.Sequence{+entry, rest} N.Tick{remaining}:
      order: N.Category = N.Parallel{index, entry}
      cost = value(Account.expense(entry), Account.demand(entry))
      +later = offers(~value, rest, N.Tick{index}, remaining)
      Boolean.choose(Account.funded(Account.stake(entry)),
                     N.Sequence{bid(cost, Account.stake(entry), order), later}, later)
    case _ _: N.Construct{}

law Laws.offers:
  for ~value: N.Category -> N.Category -> N.Category
  for entry: N.Category
  for rest: N.Category
  for index: N.Category
  for time: N.Category
  for eligible: {Account.funded(Account.stake(entry)) == N.Construct{} : N.Category}
  {offers(~value, N.Sequence{entry, rest}, index, N.Tick{time}) ==
   N.Sequence{bid(value(Account.expense(entry), Account.demand(entry)), Account.stake(entry), N.Parallel{index, entry}),
              offers(~value, rest, N.Tick{index}, time)} : N.Category}

def Laws.offers(value, entry, rest, index, time, eligible):
  %eligible :
    {offers(~value, N.Sequence{entry, rest}, index, N.Tick{time}) ==
     Boolean.choose(_, N.Sequence{bid(value(Account.expense(entry), Account.demand(entry)), Account.stake(entry),
                                       N.Parallel{index, entry}), offers(~value, rest, N.Tick{index}, time)},
                    offers(~value, rest, N.Tick{index}, time)) : N.Category}
  {==}

law Laws.unfunded:
  for ~value: N.Category -> N.Category -> N.Category
  for entry: N.Category
  for rest: N.Category
  for index: N.Category
  for time: N.Category
  for eligible: {Account.funded(Account.stake(entry)) == N.Refute{} : N.Category}
  {offers(~value, N.Sequence{entry, rest}, index, N.Tick{time}) ==
   offers(~value, rest, N.Tick{index}, time) : N.Category}

def Laws.unfunded(value, entry, rest, index, time, eligible):
  %eligible :
    {offers(~value, N.Sequence{entry, rest}, index, N.Tick{time}) ==
     Boolean.choose(_, N.Sequence{bid(value(Account.expense(entry), Account.demand(entry)), Account.stake(entry),
                                       N.Parallel{index, entry}), offers(~value, rest, N.Tick{index}, time)},
                    offers(~value, rest, N.Tick{index}, time)) : N.Category}
  {==}

law Laws.exhausted:
  for ~value: N.Category -> N.Category -> N.Category
  for accounts: N.Category
  for index: N.Category
  {offers(~value, accounts, index, N.Construct{}) ==
   N.Construct{} : N.Category}

def Laws.exhausted(value, accounts, index):
  match accounts:
    case N.Construct{}: {==}
    case N.Sequence{_, _}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.empty:
  for ~value: N.Category -> N.Category -> N.Category
  for index: N.Category
  for time: N.Category
  {offers(~value, N.Construct{}, index, time) ==
   N.Construct{} : N.Category}

def Laws.empty(value, index, time):
  {==}

def asset(~pull: N.Category -> N.Category, index: N.Category, supply: N.Category) -> N.Category:
  match index:
    case N.Construct{}: Pair.first(pull(supply))
    case N.Tick{n}: asset(~pull, n, Pair.second(pull(supply)))
    case _: N.Refute{}

law Laws.asset:
  for ~pull: N.Category -> N.Category
  for supply: N.Category
  for index: N.Category
  {asset(~pull, N.Tick{index}, supply) == asset(~pull, index, Pair.second(pull(supply))) : N.Category}

def Laws.asset(pull, supply, index):
  {==}

def jobs(~pull: N.Category -> N.Category, +supply: N.Category, orders: N.Category) -> N.Category:
  match orders:
    case N.Sequence{N.Parallel{+index, _}, rest}:
      N.Sequence{N.Parallel{index, asset(~pull, index, supply)}, jobs(~pull, supply, rest)}
    case _: N.Construct{}

law Laws.jobs:
  for ~pull: N.Category -> N.Category
  for supply: N.Category
  for index: N.Category
  for entry: N.Category
  for rest: N.Category
  {jobs(~pull, supply, N.Sequence{N.Parallel{index, entry}, rest}) ==
   N.Sequence{N.Parallel{index, asset(~pull, index, supply)}, jobs(~pull, supply, rest)} : N.Category}

def Laws.jobs(pull, supply, index, entry, rest):
  {==}

def allocate(~pull: N.Category -> N.Category, ~value: N.Category -> N.Category -> N.Category,
             supply: N.Category, accounts: N.Category, +available: N.Category) -> N.Category:
  ordered = bidders(rank(offers(~value, accounts, N.Construct{}, Pair.first(available))))
  +plan = Schedule.select(~Account.demand, ordered, available)
  N.Parallel{jobs(~pull, supply, Pair.first(plan)), Pair.second(plan)}

law Laws.allocate:
  for ~pull: N.Category -> N.Category
  for ~value: N.Category -> N.Category -> N.Category
  for supply: N.Category
  for +accounts: N.Category
  for +available: N.Category
  {N.Parallel{Schedule.audit(~Account.demand, Pair.first(Schedule.select(~Account.demand,
      bidders(rank(offers(~value, accounts, N.Construct{}, Pair.first(available)))), available)), available),
      Pair.first(allocate(~pull, ~value, supply, accounts, available))} ==
   N.Parallel{N.Pile{Pair.second(allocate(~pull, ~value, supply, accounts, available))},
     jobs(~pull, supply, Pair.first(Schedule.select(~Account.demand,
       bidders(rank(offers(~value, accounts, N.Construct{}, Pair.first(available)))), available)))} : N.Category}

def Laws.allocate(pull, value, supply, accounts, available):
  orders = bidders(rank(offers(~value, accounts, N.Construct{}, Pair.first(available))))
  %Schedule.Laws.select(~Account.demand, orders, available) :
    {N.Parallel{Schedule.audit(~Account.demand, Pair.first(Schedule.select(~Account.demand, orders, available)), available),
                Pair.first(allocate(~pull, ~value, supply, accounts, available))} ==
     N.Parallel{_, Pair.first(allocate(~pull, ~value, supply, accounts, available))} : N.Category}
  {==}

law Laws.priority:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  for x: N.Category
  for y: N.Category
  for better: {Order.integer_less_than(N.Parallel{c, d}, N.Parallel{a, b}) == N.Construct{} : N.Category}
  {bidders(rank(N.Sequence{bid(a, b, x), N.Sequence{bid(c, d, y), N.Construct{}}})) ==
   N.Sequence{y, N.Sequence{x, N.Construct{}}} : N.Category}

def Laws.priority(a, b, c, d, x, y, better):
  %Equality.Laws.symmetry(Order.integer_less_than(N.Parallel{c, d}, N.Parallel{a, b}), N.Construct{}, better) :
    {bidders(Boolean.choose(_, N.Sequence{bid(c, d, y), N.Sequence{bid(a, b, x), N.Construct{}}},
                               N.Sequence{bid(a, b, x), N.Sequence{bid(c, d, y), N.Construct{}}})) ==
     N.Sequence{y, N.Sequence{x, N.Construct{}}} : N.Category}
  {==}

law Laws.first_asset:
  for ~pull: N.Category -> N.Category
  for supply: N.Category
  {asset(~pull, N.Construct{}, supply) ==
   Pair.first(pull(supply)) : N.Category}

def Laws.first_asset(pull, supply):
  {==}

law Laws.no_jobs:
  for ~pull: N.Category -> N.Category
  for supply: N.Category
  {jobs(~pull, supply, N.Construct{}) ==
   N.Construct{} : N.Category}

def Laws.no_jobs(pull, supply):
  {==}

law Laws.unopposed:
  for cost: N.Category
  for credit: N.Category
  for bidder: N.Category
  {best(bid(cost, credit, bidder), N.Refute{}) ==
   bid(cost, credit, bidder) : N.Category}

def Laws.unopposed(cost, credit, bidder):
  {==}

law Laws.no_winner:
  {winner(N.Construct{}) ==
   N.Refute{} : N.Category}

def Laws.no_winner():
  {==}

law Laws.order:
  for cost: N.Category
  for credit: N.Category
  for bidder: N.Category
  for rest: N.Category
  {bidders(N.Sequence{bid(cost, credit, bidder), rest}) ==
   N.Sequence{bidder, bidders(rest)} : N.Category}

def Laws.order(cost, credit, bidder, rest):
  {==}

law Laws.idle:
  for ~pull: N.Category -> N.Category
  for ~value: N.Category -> N.Category -> N.Category
  for supply: N.Category
  for cost: N.Category
  for demand: N.Category
  for state: N.Category
  for time: N.Category
  for space: N.Category
  {allocate(~pull, ~value, supply, N.Sequence{Account.account(cost, N.Construct{}, demand, state), N.Construct{}},
            N.Parallel{N.Tick{time}, space}) ==
   N.Parallel{N.Construct{}, N.Parallel{N.Tick{time}, space}} : N.Category}

def Laws.idle(pull, value, supply, cost, demand, state, time, space):
  {==}

law Laws.active:
  for ~pull: N.Category -> N.Category
  for ~value: N.Category -> N.Category -> N.Category
  for +supply: N.Category
  for +entry: N.Category
  for +time: N.Category
  for +space: N.Category
  for +work: N.Category
  for +size: N.Category
  for eligible: {Account.funded(Account.stake(entry)) == N.Construct{} : N.Category}
  for fits: {Resources.spend(Schedule.price(~Account.demand, N.Parallel{N.Construct{}, entry}),
                            N.Parallel{N.Tick{time}, space}) == N.Parallel{work, size} : N.Category}
  {allocate(~pull, ~value, supply, N.Sequence{entry, N.Construct{}}, N.Parallel{N.Tick{time}, space}) ==
   N.Parallel{N.Sequence{N.Parallel{N.Construct{}, Pair.first(pull(supply))}, N.Construct{}}, N.Parallel{work, size}} : N.Category}

def Laws.active(pull, value, supply, entry, time, space, work, size, eligible, fits):
  +available: N.Category = N.Parallel{N.Tick{time}, space}
  +order: N.Category = N.Parallel{N.Construct{}, entry}
  +result: N.Category = N.Parallel{N.Sequence{N.Parallel{N.Construct{}, Pair.first(pull(supply))}, N.Construct{}}, N.Parallel{work, size}}
  %Equality.Laws.symmetry(offers(~value, N.Sequence{entry, N.Construct{}}, N.Construct{}, N.Tick{time}),
      N.Sequence{bid(value(Account.expense(entry), Account.demand(entry)), Account.stake(entry), order), N.Construct{}},
      Laws.offers(~value, entry, N.Construct{}, N.Construct{}, time, eligible)) :
    {N.Parallel{jobs(~pull, supply, Pair.first(Schedule.select(~Account.demand, bidders(rank(_)), available))),
                Pair.second(Schedule.select(~Account.demand, bidders(rank(_)), available))} == result : N.Category}
  %Equality.Laws.symmetry(Resources.spend(Schedule.price(~Account.demand, order), available), N.Parallel{work, size}, fits) :
    {N.Parallel{jobs(~pull, supply, Pair.first(Schedule.include(_, order, N.Parallel{N.Construct{}, Schedule.balance(_, available)}))),
                Pair.second(Schedule.include(_, order, N.Parallel{N.Construct{}, Schedule.balance(_, available)}))} ==
     result : N.Category}
  {==}

law Laws.better:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  for x: N.Category
  for y: N.Category
  for rest: N.Category
  for comparison: {Order.integer_less_than(N.Parallel{c, d}, N.Parallel{a, b}) == N.Construct{} : N.Category}
  {N.Parallel{best(bid(c, d, y), bid(a, b, x)),
              place(N.Sequence{bid(c, d, y), rest}, bid(a, b, x))} ==
   N.Parallel{bid(c, d, y), N.Sequence{bid(c, d, y), place(rest, bid(a, b, x))}} : N.Category}

def Laws.better(a, b, c, d, x, y, rest, comparison):
  %comparison :
    {N.Parallel{best(bid(c, d, y), bid(a, b, x)),
              place(N.Sequence{bid(c, d, y), rest}, bid(a, b, x))} ==
     N.Parallel{Boolean.choose(_, bid(c, d, y), bid(a, b, x)),
                Boolean.choose(_, N.Sequence{bid(c, d, y), place(rest, bid(a, b, x))},
                               N.Sequence{bid(a, b, x), N.Sequence{bid(c, d, y), rest}})} : N.Category}
  {==}

law Laws.later:
  for a: N.Category
  for b: N.Category
  for c: N.Category
  for d: N.Category
  for x: N.Category
  for y: N.Category
  for rest: N.Category
  for comparison: {Order.integer_less_than(N.Parallel{c, d}, N.Parallel{a, b}) == N.Refute{} : N.Category}
  {N.Parallel{best(bid(c, d, y), bid(a, b, x)),
              place(N.Sequence{bid(c, d, y), rest}, bid(a, b, x))} ==
   N.Parallel{bid(a, b, x), N.Sequence{bid(a, b, x), N.Sequence{bid(c, d, y), rest}}} : N.Category}

def Laws.later(a, b, c, d, x, y, rest, comparison):
  %comparison :
    {N.Parallel{best(bid(c, d, y), bid(a, b, x)),
              place(N.Sequence{bid(c, d, y), rest}, bid(a, b, x))} ==
     N.Parallel{Boolean.choose(_, bid(c, d, y), bid(a, b, x)),
                Boolean.choose(_, N.Sequence{bid(c, d, y), place(rest, bid(a, b, x))},
                               N.Sequence{bid(a, b, x), N.Sequence{bid(c, d, y), rest}})} : N.Category}
  {==}

law Laws.front:
  for test: N.Category
  for x: N.Category
  for y: N.Category
  for xs: N.Category
  for ys: N.Category
  {Arr.get(Boolean.choose(test, N.Sequence{x, xs}, N.Sequence{y, ys}), N.Construct{}) ==
   Boolean.choose(test, x, y) : N.Category}

def Laws.front(test, x, y, xs, ys):
  match test:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Sequence{_, _}: {==}
    case N.Parallel{_, _}: {==}

law Laws.leaders:
  for +a: N.Category
  for +b: N.Category
  for +x: N.Category
  for rest: N.Category
  for +score: N.Category
  for +y: N.Category
  for +tail: N.Category
  for leading: {winner(rest) == N.Parallel{score, y} : N.Category}
  for ordered: {rank(rest) == N.Sequence{N.Parallel{score, y}, tail} : N.Category}
  {Arr.get(rank(N.Sequence{bid(a, b, x), rest}), N.Construct{}) ==
   winner(N.Sequence{bid(a, b, x), rest}) : N.Category}

def Laws.leaders(a, b, x, rest, score, y, tail, leading, ordered):
  %Equality.Laws.symmetry(winner(rest), N.Parallel{score, y}, leading) :
    {Arr.get(rank(N.Sequence{bid(a, b, x), rest}), N.Construct{}) == best(_, bid(a, b, x)) : N.Category}
  %Equality.Laws.symmetry(rank(rest), N.Sequence{N.Parallel{score, y}, tail}, ordered) :
    {Arr.get(place(_, bid(a, b, x)), N.Construct{}) == best(N.Parallel{score, y}, bid(a, b, x)) : N.Category}
  Laws.front(Order.integer_less_than(score, N.Parallel{a, b}), N.Parallel{score, y}, bid(a, b, x),
             place(tail, bid(a, b, x)), N.Sequence{N.Parallel{score, y}, tail})

def inactive(entries: N.Category) -> N.Category:
  match entries:
    case N.Construct{}: N.Construct{}
    case N.Sequence{entry, rest}:
      Boolean.both(Equality.equal(Account.funded(Account.stake(entry)), N.Refute{}), inactive(rest))
    case _: N.Refute{}

law Laws.inactive:
  for entries: N.Category
  for valid: {inactive(entries) == N.Construct{} : N.Category}
  {Natural.natural(Items.length(entries)) == N.Construct{} : N.Category}

def Laws.inactive(entries, valid):
  match entries:
    case N.Sequence{+entry, +rest}:
      Laws.inactive(rest, Boolean.Laws.right(Equality.equal(Account.funded(Account.stake(entry)), N.Refute{}), inactive(rest), valid))
    case N.Construct{}: {==}
    case N.Tick{_}: valid
    case N.Refute{}: valid
    case N.Pile{_}: valid
    case N.Parallel{_, _}: valid

law Laws.skip_inactive:
  for ~value: N.Category -> N.Category -> N.Category
  for +prefix: N.Category
  for +rest: N.Category
  for +index: N.Category
  for +time: N.Category
  for clock: {Natural.natural(time) == N.Construct{} : N.Category}
  for +valid: {inactive(prefix) == N.Construct{} : N.Category}
  {offers(~value, Monoid.combine(prefix, rest), index, time) ==
   offers(~value, rest, A.add(Items.length(prefix), index), A.subtract(time, Items.length(prefix))) : N.Category}

def Laws.skip_inactive(value, prefix, rest, index, time, clock, valid):
  match prefix:
    case N.Construct{}:
      %A.Laws.subtract_zero(time, clock) :
        {offers(~value, rest, index, _) == offers(~value, rest, index, A.subtract(time, N.Construct{})) : N.Category}
      {==}
    case N.Sequence{+entry, +tail}:
      match time:
        case N.Tick{+t}:
          +funded = Account.funded(Account.stake(entry))
          +later = Boolean.Laws.right(Equality.equal(funded, N.Refute{}), inactive(tail), valid)
          %Equality.Laws.symmetry(N.Tick{A.add(Items.length(tail), index)}, A.add(Items.length(tail), N.Tick{index}),
                                  A.Laws.shift(Items.length(tail), index, Laws.inactive(tail, later))) :
            {offers(~value, Monoid.combine(prefix, rest), index, time) ==
             offers(~value, rest, _, A.subtract(t, Items.length(tail))) : N.Category}
          Equality.Laws.transitive(
            offers(~value, Monoid.combine(prefix, rest), index, time),
            offers(~value, Monoid.combine(tail, rest), N.Tick{index}, t),
            offers(~value, rest, A.add(Items.length(tail), N.Tick{index}), A.subtract(t, Items.length(tail))),
            Laws.unfunded(~value, entry, Monoid.combine(tail, rest), index, t,
              Equality.Laws.reflect(funded, N.Refute{}, Boolean.Laws.left(Equality.equal(funded, N.Refute{}), inactive(tail), valid))),
            Laws.skip_inactive(~value, tail, rest, N.Tick{index}, t, clock, later))
        case N.Construct{}: Equality.Laws.symmetry(offers(~value, rest, A.add(Items.length(prefix), index), N.Construct{}), N.Construct{}, Laws.exhausted(~value, rest, A.add(Items.length(prefix), index)))
        case N.Refute{}: Equality.Laws.contradiction(offers(~value, Monoid.combine(prefix, rest), index, time),
          offers(~value, rest, A.add(Items.length(prefix), index), A.subtract(time, Items.length(prefix))), clock)
        case N.Parallel{_, _}: Equality.Laws.contradiction(offers(~value, Monoid.combine(prefix, rest), index, time),
          offers(~value, rest, A.add(Items.length(prefix), index), A.subtract(time, Items.length(prefix))), clock)
        case N.Pile{_}: Equality.Laws.contradiction(offers(~value, Monoid.combine(prefix, rest), index, time),
          offers(~value, rest, A.add(Items.length(prefix), index), A.subtract(time, Items.length(prefix))), clock)
        case N.Sequence{_, _}: Equality.Laws.contradiction(offers(~value, Monoid.combine(prefix, rest), index, time),
          offers(~value, rest, A.add(Items.length(prefix), index), A.subtract(time, Items.length(prefix))), clock)
    case N.Tick{_}: Equality.Laws.contradiction(N.Construct{}, offers(~value, rest, N.Refute{}, A.subtract(time, N.Refute{})), valid)
    case N.Refute{}: Equality.Laws.contradiction(N.Construct{}, offers(~value, rest, N.Refute{}, A.subtract(time, N.Refute{})), valid)
    case N.Pile{_}: Equality.Laws.contradiction(N.Construct{}, offers(~value, rest, N.Refute{}, A.subtract(time, N.Refute{})), valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Construct{}, offers(~value, rest, N.Refute{}, A.subtract(time, N.Refute{})), valid)

law Laws.inactive_prefix:
  for ~pull: N.Category -> N.Category
  for ~value: N.Category -> N.Category -> N.Category
  for +supply: N.Category
  for +prefix: N.Category
  for +rest: N.Category
  for +time: N.Category
  for +space: N.Category
  for +plan: N.Category
  for clock: {Natural.natural(time) == N.Construct{} : N.Category}
  for +valid: {inactive(prefix) == N.Construct{} : N.Category}
  for selected: {Schedule.select(~Account.demand,
    bidders(rank(offers(~value, rest, Items.length(prefix), A.subtract(time, Items.length(prefix))))),
    N.Parallel{time, space}) == plan : N.Category}
  {allocate(~pull, ~value, supply, Monoid.combine(prefix, rest), N.Parallel{time, space}) ==
   N.Parallel{jobs(~pull, supply, Pair.first(plan)), Pair.second(plan)} : N.Category}

def Laws.inactive_prefix(pull, value, supply, prefix, rest, time, space, plan, clock, valid, selected):
  +available: N.Category = N.Parallel{time, space}
  +scan = A.subtract(time, Items.length(prefix))
  +start = Items.length(prefix)
  %selected :
    {allocate(~pull, ~value, supply, Monoid.combine(prefix, rest), available) ==
     N.Parallel{jobs(~pull, supply, Pair.first(_)), Pair.second(_)} : N.Category}
  %A.Laws.right_zero(start, Laws.inactive(prefix, valid)) :
    {allocate(~pull, ~value, supply, Monoid.combine(prefix, rest), available) ==
     N.Parallel{jobs(~pull, supply, Pair.first(Schedule.select(~Account.demand, bidders(rank(offers(~value, rest, _, scan))), available))),
                Pair.second(Schedule.select(~Account.demand, bidders(rank(offers(~value, rest, _, scan))), available))} : N.Category}
  %Laws.skip_inactive(~value, prefix, rest, N.Construct{}, time, clock, valid) :
    {allocate(~pull, ~value, supply, Monoid.combine(prefix, rest), available) ==
     N.Parallel{jobs(~pull, supply, Pair.first(Schedule.select(~Account.demand, bidders(rank(_)), available))),
                Pair.second(Schedule.select(~Account.demand, bidders(rank(_)), available))} : N.Category}
  {==}

law Laws.no_funded_accounts:
  for ~pull: N.Category -> N.Category
  for ~value: N.Category -> N.Category -> N.Category
  for +supply: N.Category
  for +entries: N.Category
  for +time: N.Category
  for +space: N.Category
  for clock: {Natural.natural(time) == N.Construct{} : N.Category}
  for +valid: {inactive(entries) == N.Construct{} : N.Category}
  {allocate(~pull, ~value, supply, entries, N.Parallel{time, space}) ==
   N.Parallel{N.Construct{}, N.Parallel{time, space}} : N.Category}

def Laws.no_funded_accounts(pull, value, supply, entries, time, space, clock, valid):
  list = Equality.Laws.transitive(Monoid.monoid(entries), Natural.natural(Items.length(entries)), N.Construct{},
    Equality.Laws.symmetry(Natural.natural(Items.length(entries)), Monoid.monoid(entries), Items.Laws.length(entries)),
    Laws.inactive(entries, valid))
  %Monoid.Laws.right_identity(entries, list) :
    {allocate(~pull, ~value, supply, _, N.Parallel{time, space}) ==
     N.Parallel{N.Construct{}, N.Parallel{time, space}} : N.Category}
  Laws.inactive_prefix(~pull, ~value, supply, entries, N.Construct{}, time, space,
    N.Parallel{N.Construct{}, N.Parallel{time, space}}, clock, valid, {==})

def outbids(price: N.Category, incumbent: N.Category) -> N.Category:
  match incumbent:
    case N.Refute{}: N.Construct{}
    case N.Parallel{quote, _}: Order.integer_less_than(price, quote)
    case _: N.Refute{}

law Laws.outbids:
  for +a: N.Category
  for +b: N.Category
  for +c: N.Category
  for +d: N.Category
  for +bidder: N.Category
  for +incumbent: N.Category
  for better: {outbids(N.Parallel{a,b}, best(bid(c,d,bidder), incumbent)) == N.Construct{} : N.Category}
  {outbids(N.Parallel{a,b}, incumbent) == N.Construct{} : N.Category}

def Laws.outbids(a, b, c, d, bidder, incumbent, better):
  match incumbent:
    case N.Refute{}: {==}
    case N.Parallel{N.Parallel{+e, +f}, other}:
      +price: N.Category = N.Parallel{a,b}
      Boolean.Laws.eliminate(x => outbids(price, x), outbids(price, incumbent),
        Order.integer_less_than(N.Parallel{c,d}, N.Parallel{e,f}), bid(c,d,bidder), incumbent,
        won => lower => Order.Laws.integer_transitive(a,b,c,d,e,f,lower,won), old => old, better)
    case N.Parallel{N.Construct{}, _}: better
    case N.Parallel{N.Refute{}, _}: better
    case N.Parallel{N.Pile{_}, _}: better
    case N.Parallel{N.Tick{_}, _}: better
    case N.Parallel{N.Sequence{_, _}, _}: better
    case N.Construct{}: better
    case N.Tick{_}: better
    case N.Pile{_}: better
    case N.Sequence{_, _}: better

law Laws.unbeaten:
  for +a: N.Category
  for +b: N.Category
  for +bidder: N.Category
  for +incumbent: N.Category
  for +better: {outbids(N.Parallel{a,b}, best(bid(a,b,bidder), incumbent)) == N.Construct{} : N.Category}
  {N.Refute{} == N.Construct{} : N.Category}

def Laws.unbeaten(a, b, bidder, incumbent, better):
  match incumbent:
    case N.Refute{}:
      %Order.Laws.integer_less_than(a,b) : {_ == N.Construct{} : N.Category}
      better
    case N.Parallel{+cost, other}:
      +price: N.Category = N.Parallel{a,b}
      +offer = bid(a,b,bidder)
      +won = Laws.outbids(a,b,a,b,bidder,incumbent,better)
      %Order.Laws.integer_less_than(a,b) : {_ == N.Construct{} : N.Category}
      %won : {outbids(price, Boolean.choose(_, offer, incumbent)) == N.Construct{} : N.Category}
      better
    case N.Construct{}: better
    case N.Tick{_}: better
    case N.Pile{_}: better
    case N.Sequence{_, _}: better
