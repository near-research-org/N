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

def allocate(~pull: N.Category -> N.Category, ~offer: N.Category -> N.Category -> N.Category,
             supply: N.Category, accounts: N.Category, available: N.Category) -> N.Category:
  +plan = Schedule.schedule(~Account.demand, accounts, available)
  offers = Schedule.collect(~pull, ~offer, Pair.first(plan), supply)
  N.Parallel{bidders(rank(offers)), Pair.second(plan)}

law Laws.allocate:
  for ~pull: N.Category -> N.Category
  for ~offer: N.Category -> N.Category -> N.Category
  for supply: N.Category
  for +accounts: N.Category
  for +available: N.Category
  {N.Parallel{Schedule.audit(~Account.demand, Pair.first(Schedule.schedule(~Account.demand, accounts, available)), available),
              Pair.first(allocate(~pull, ~offer, supply, accounts, available))} ==
   N.Parallel{N.Pile{Pair.second(allocate(~pull, ~offer, supply, accounts, available))},
              bidders(rank(Schedule.collect(~pull, ~offer,
                Pair.first(Schedule.schedule(~Account.demand, accounts, available)), supply)))} : N.Category}

def Laws.allocate(pull, offer, supply, accounts, available):
  orders = Pair.first(Schedule.schedule(~Account.demand, accounts, available))
  %Schedule.Laws.fund(~Account.demand, accounts, N.Construct{}, available) :
    {N.Parallel{Schedule.audit(~Account.demand, orders, available),
                Pair.first(allocate(~pull, ~offer, supply, accounts, available))} ==
     N.Parallel{_, Pair.first(allocate(~pull, ~offer, supply, accounts, available))} : N.Category}
  {==}
