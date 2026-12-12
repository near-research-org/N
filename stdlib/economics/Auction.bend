import ../numbers/Natural.bend as Natural
import ./Capital.bend as Capital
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
      %Capital.Laws.total(n, n, valid) :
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
      +demand = resources
      +time = Pair.first(demand)
      A.add(Pair.second(demand), Pair.first(Resources.split(time, time)))
    case _: expense

law Laws.expected:
  for +work: N.Category
  for size: N.Category
  for previous: N.Category
  for valid: {Natural.natural(work) == N.Construct{} : N.Category}
  {N.Parallel{expected(N.Construct{}, N.Parallel{A.add(work, work), size}),
              expected(N.Tick{previous}, N.Parallel{A.add(work, work), size})} ==
   N.Parallel{A.add(size, work), N.Tick{previous}} : N.Category}

def Laws.expected(work, size, previous, valid):
  %Laws.half(work, work, valid) :
    {N.Parallel{expected(N.Construct{}, N.Parallel{A.add(work, work), size}),
                expected(N.Tick{previous}, N.Parallel{A.add(work, work), size})} ==
     N.Parallel{A.add(size, _), N.Tick{previous}} : N.Category}
  {==}

def offers(~value: N.Category -> N.Category -> N.Category, accounts: N.Category, +index: N.Category,
           time: N.Category) -> N.Category:
  match accounts time:
    case N.Sequence{+entry, rest} N.Tick{remaining}:
      order: N.Category = N.Parallel{index, entry}
      cost = value(Account.expense(entry), Account.demand(entry))
      N.Sequence{bid(cost, Account.stake(entry), order), offers(~value, rest, N.Tick{index}, remaining)}
    case _ _: N.Construct{}

law Laws.offers:
  for ~value: N.Category -> N.Category -> N.Category
  for entry: N.Category
  for rest: N.Category
  for index: N.Category
  for time: N.Category
  {offers(~value, N.Sequence{entry, rest}, index, N.Tick{time}) ==
   N.Sequence{bid(value(Account.expense(entry), Account.demand(entry)), Account.stake(entry), N.Parallel{index, entry}),
              offers(~value, rest, N.Tick{index}, time)} : N.Category}

def Laws.offers(value, entry, rest, index, time):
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
