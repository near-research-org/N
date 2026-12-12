import ../N.bend as N
import ../collections/List.bend as Items
import ../algebra/Arithmetic.bend as A
import ../collections/Pair.bend as Pair
import ./Resources.bend as Resources

def price(~demand: N.Category -> N.Category, order: N.Category) -> N.Category:
  match order:
    case N.Parallel{index, item}:
      +cost = demand(item)
      N.Parallel{N.Tick{A.add(index, Pair.first(cost))}, N.Tick{Pair.second(cost)}}
    case _: N.Refute{}

law Laws.price:
  for ~demand: N.Category -> N.Category
  for index: N.Category
  for item: N.Category
  {price(~demand, N.Parallel{N.Tick{index}, item}) ==
   N.Parallel{N.Tick{Pair.first(price(~demand, N.Parallel{index, item}))},
              Pair.second(price(~demand, N.Parallel{index, item}))} : N.Category}

def Laws.price(demand, index, item):
  {==}

def funded(remaining: N.Category, receipt: N.Category) -> N.Category:
  match remaining:
    case N.Parallel{_, _}: receipt
    case _: N.Refute{}

law Laws.funded:
  for receipt: N.Category
  {funded(N.Refute{}, receipt) == N.Refute{} : N.Category}

def Laws.funded(receipt):
  {==}

def audit(~demand: N.Category -> N.Category, orders: N.Category, available: N.Category) -> N.Category:
  match orders:
    case N.Construct{}: N.Pile{available}
    case N.Sequence{order, rest}:
      +left = Resources.spend(price(~demand, order), available)
      funded(left, audit(~demand, rest, left))
    case _: N.Refute{}

law Laws.audit:
  for ~demand: N.Category -> N.Category
  for order: N.Category
  for rest: N.Category
  for available: N.Category
  for rejected: {Resources.spend(price(~demand, order), available) == N.Refute{} : N.Category}
  {audit(~demand, N.Sequence{order, rest}, available) == N.Refute{} : N.Category}

def Laws.audit(demand, order, rest, available, rejected):
  %rejected :
    {audit(~demand, N.Sequence{order, rest}, available) == funded(_, audit(~demand, rest, _)) : N.Category}
  {==}

def authorize(left: N.Category, order: N.Category, +tail: N.Category, available: N.Category) -> N.Category:
  match left:
    case N.Parallel{_, _}: N.Parallel{N.Sequence{order, Pair.first(tail)}, Pair.second(tail)}
    case _: N.Parallel{N.Construct{}, available}

law Laws.authorize:
  for ~demand: N.Category -> N.Category
  for left: N.Category
  for order: N.Category
  for +tail: N.Category
  for available: N.Category
  for debit: {Resources.spend(price(~demand, order), available) == left : N.Category}
  for valid: {audit(~demand, Pair.first(tail), left) == N.Pile{Pair.second(tail)} : N.Category}
  {audit(~demand, Pair.first(authorize(left, order, tail, available)), available) ==
   N.Pile{Pair.second(authorize(left, order, tail, available))} : N.Category}

def Laws.authorize(demand, left, order, tail, available, debit, valid):
  match left:
    case N.Parallel{_, _}:
      %valid :
        {audit(~demand, N.Sequence{order, Pair.first(tail)}, available) == _ : N.Category}
      %debit :
        {audit(~demand, N.Sequence{order, Pair.first(tail)}, available) ==
         funded(_, audit(~demand, Pair.first(tail), _)) : N.Category}
      {==}
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Sequence{_, _}: {==}

def fund(~demand: N.Category -> N.Category, items: N.Category, +index: N.Category, +available: N.Category) -> N.Category:
  match items available:
    case N.Sequence{item, rest} N.Parallel{N.Tick{_}, N.Tick{_}}:
      +order: N.Category = N.Parallel{index, item}
      +left = Resources.spend(price(~demand, order), available)
      tail = fund(~demand, rest, N.Tick{index}, left)
      authorize(left, order, tail, available)
    case _ _: N.Parallel{N.Construct{}, available}

law Laws.fund:
  for ~demand: N.Category -> N.Category
  for items: N.Category
  for +index: N.Category
  for +available: N.Category
  {audit(~demand, Pair.first(fund(~demand, items, index, available)), available) ==
   N.Pile{Pair.second(fund(~demand, items, index, available))} : N.Category}

def Laws.fund(demand, items, index, available):
  match items available:
    case N.Sequence{item, +rest} N.Parallel{N.Tick{_}, N.Tick{_}}:
      +order: N.Category = N.Parallel{index, item}
      +left = Resources.spend(price(~demand, order), available)
      tail = fund(~demand, rest, N.Tick{index}, left)
      Laws.authorize(~demand, left, order, tail, available, {==}, Laws.fund(~demand, rest, N.Tick{index}, left))
    case N.Construct{} _: {==}
    case N.Refute{} _: {==}
    case N.Pile{_} _: {==}
    case N.Tick{_} _: {==}
    case N.Parallel{_, _} _: {==}
    case N.Sequence{_, _} N.Construct{}: {==}
    case N.Sequence{_, _} N.Refute{}: {==}
    case N.Sequence{_, _} N.Pile{_}: {==}
    case N.Sequence{_, _} N.Tick{_}: {==}
    case N.Sequence{_, _} N.Sequence{_, _}: {==}
    case N.Sequence{_, _} N.Parallel{N.Construct{}, _}: {==}
    case N.Sequence{_, _} N.Parallel{N.Refute{}, _}: {==}
    case N.Sequence{_, _} N.Parallel{N.Pile{_}, _}: {==}
    case N.Sequence{_, _} N.Parallel{N.Parallel{_, _}, _}: {==}
    case N.Sequence{_, _} N.Parallel{N.Sequence{_, _}, _}: {==}
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Construct{}}: {==}
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Refute{}}: {==}
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Pile{_}}: {==}
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Parallel{_, _}}: {==}
    case N.Sequence{_, _} N.Parallel{N.Tick{_}, N.Sequence{_, _}}: {==}

def schedule(~demand: N.Category -> N.Category, items: N.Category, available: N.Category) -> N.Category:
  fund(~demand, items, N.Construct{}, available)

law Laws.schedule:
  for ~demand: N.Category -> N.Category
  for items: N.Category
  for time: N.Category
  for space: N.Category
  {N.Parallel{schedule(~demand, items, N.Parallel{N.Construct{}, space}),
              schedule(~demand, items, N.Parallel{time, N.Construct{}})} ==
   N.Parallel{N.Parallel{N.Construct{}, N.Parallel{N.Construct{}, space}},
              N.Parallel{N.Construct{}, N.Parallel{time, N.Construct{}}}} : N.Category}

def Laws.schedule(demand, items, time, space):
  match items time:
    case N.Construct{} _: {==}
    case N.Refute{} _: {==}
    case N.Tick{_} _: {==}
    case N.Pile{_} _: {==}
    case N.Parallel{_, _} _: {==}
    case N.Sequence{_, _} N.Construct{}: {==}
    case N.Sequence{_, _} N.Refute{}: {==}
    case N.Sequence{_, _} N.Tick{_}: {==}
    case N.Sequence{_, _} N.Pile{_}: {==}
    case N.Sequence{_, _} N.Parallel{_, _}: {==}
    case N.Sequence{_, _} N.Sequence{_, _}: {==}

def collect(~pull: N.Category -> N.Category, ~combine: N.Category -> N.Category -> N.Category,
            items: N.Category, supply: N.Category) -> N.Category:
  match items:
    case N.Construct{}: N.Construct{}
    case N.Sequence{item, rest}:
      +entry = pull(supply)
      N.Sequence{combine(item, Pair.first(entry)), collect(~pull, ~combine, rest, Pair.second(entry))}
    case _: N.Refute{}

law Laws.collect:
  for ~pull: N.Category -> N.Category
  for ~combine: N.Category -> N.Category -> N.Category
  for items: N.Category
  for supply: N.Category
  {Items.length(collect(~pull, ~combine, items, supply)) == Items.length(items) : N.Category}

def Laws.collect(pull, combine, items, supply):
  match items:
    case N.Sequence{_, rest}:
      %Laws.collect(~pull, ~combine, rest, Pair.second(pull(supply))) :
        {Items.length(collect(~pull, ~combine, items, supply)) == N.Tick{_} : N.Category}
      {==}
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}

def balance(left: N.Category, available: N.Category) -> N.Category:
  match left:
    case N.Parallel{time, space}: N.Parallel{time, space}
    case _: available

law Laws.balance:
  for available: N.Category
  {balance(N.Refute{}, available) == available : N.Category}

def Laws.balance(available):
  {==}

def include(left: N.Category, order: N.Category, +tail: N.Category) -> N.Category:
  match left:
    case N.Parallel{_, _}: N.Parallel{N.Sequence{order, Pair.first(tail)}, Pair.second(tail)}
    case _: tail

law Laws.include:
  for ~demand: N.Category -> N.Category
  for left: N.Category
  for order: N.Category
  for +tail: N.Category
  for available: N.Category
  for debit: {Resources.spend(price(~demand, order), available) == left : N.Category}
  for valid: {audit(~demand, Pair.first(tail), balance(left, available)) == N.Pile{Pair.second(tail)} : N.Category}
  {audit(~demand, Pair.first(include(left, order, tail)), available) ==
   N.Pile{Pair.second(include(left, order, tail))} : N.Category}

def Laws.include(demand, left, order, tail, available, debit, valid):
  match left:
    case N.Parallel{_, _}: Laws.authorize(~demand, left, order, tail, available, debit, valid)
    case N.Construct{}: valid
    case N.Refute{}: valid
    case N.Tick{_}: valid
    case N.Pile{_}: valid
    case N.Sequence{_, _}: valid

def select(~demand: N.Category -> N.Category, orders: N.Category, +available: N.Category) -> N.Category:
  match orders:
    case N.Sequence{+order, rest}:
      +left = Resources.spend(price(~demand, order), available)
      include(left, order, select(~demand, rest, balance(left, available)))
    case _: N.Parallel{N.Construct{}, available}

law Laws.select:
  for ~demand: N.Category -> N.Category
  for orders: N.Category
  for +available: N.Category
  {audit(~demand, Pair.first(select(~demand, orders, available)), available) ==
   N.Pile{Pair.second(select(~demand, orders, available))} : N.Category}

def Laws.select(demand, orders, available):
  match orders:
    case N.Sequence{+order, +rest}:
      +left = Resources.spend(price(~demand, order), available)
      +next = balance(left, available)
      Laws.include(~demand, left, order, select(~demand, rest, next), available, {==}, Laws.select(~demand, rest, next))
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.skip:
  for ~demand: N.Category -> N.Category
  for order: N.Category
  for rest: N.Category
  for available: N.Category
  for rejected: {Resources.spend(price(~demand, order), available) == N.Refute{} : N.Category}
  {select(~demand, N.Sequence{order, rest}, available) == select(~demand, rest, available) : N.Category}

def Laws.skip(demand, order, rest, available, rejected):
  %rejected :
    {select(~demand, N.Sequence{order, rest}, available) ==
     include(_, order, select(~demand, rest, balance(_, available))) : N.Category}
  {==}

law Laws.cost:
  for ~demand: N.Category -> N.Category
  for index: N.Category
  for item: N.Category
  {price(~demand, N.Parallel{index, item}) ==
   N.Parallel{A.add(N.Tick{index}, Pair.first(demand(item))), N.Tick{Pair.second(demand(item))}} : N.Category}

def Laws.cost(demand, index, item):
  {==}

law Laws.advance:
  for ~demand: N.Category -> N.Category
  for item: N.Category
  for rest: N.Category
  for index: N.Category
  for time: N.Category
  for space: N.Category
  for left: N.Category
  for free: N.Category
  for paid: {Resources.spend(price(~demand, N.Parallel{index, item}), N.Parallel{N.Tick{time}, N.Tick{space}}) ==
             N.Parallel{left, free} : N.Category}
  {fund(~demand, N.Sequence{item, rest}, index, N.Parallel{N.Tick{time}, N.Tick{space}}) ==
   N.Parallel{N.Sequence{N.Parallel{index, item}, Pair.first(fund(~demand, rest, N.Tick{index}, N.Parallel{left, free}))},
              Pair.second(fund(~demand, rest, N.Tick{index}, N.Parallel{left, free}))} : N.Category}

def Laws.advance(demand, item, rest, index, time, space, left, free, paid):
  %paid :
    {fund(~demand, N.Sequence{item, rest}, index, N.Parallel{N.Tick{time}, N.Tick{space}}) ==
     authorize(_, N.Parallel{index, item}, fund(~demand, rest, N.Tick{index}, _), N.Parallel{N.Tick{time}, N.Tick{space}}) : N.Category}
  {==}

law Laws.stop:
  for ~demand: N.Category -> N.Category
  for item: N.Category
  for rest: N.Category
  for index: N.Category
  for time: N.Category
  for space: N.Category
  for denied: {Resources.spend(price(~demand, N.Parallel{index, item}), N.Parallel{N.Tick{time}, N.Tick{space}}) ==
               N.Refute{} : N.Category}
  {fund(~demand, N.Sequence{item, rest}, index, N.Parallel{N.Tick{time}, N.Tick{space}}) ==
   N.Parallel{N.Construct{}, N.Parallel{N.Tick{time}, N.Tick{space}}} : N.Category}

def Laws.stop(demand, item, rest, index, time, space, denied):
  %denied :
    {fund(~demand, N.Sequence{item, rest}, index, N.Parallel{N.Tick{time}, N.Tick{space}}) ==
     authorize(_, N.Parallel{index, item}, fund(~demand, rest, N.Tick{index}, _), N.Parallel{N.Tick{time}, N.Tick{space}}) : N.Category}
  {==}

law Laws.start:
  for ~demand: N.Category -> N.Category
  for items: N.Category
  for available: N.Category
  {schedule(~demand, items, available) == fund(~demand, items, N.Construct{}, available) : N.Category}

def Laws.start(demand, items, available):
  {==}

law Laws.consume:
  for ~pull: N.Category -> N.Category
  for ~combine: N.Category -> N.Category -> N.Category
  for item: N.Category
  for rest: N.Category
  for supply: N.Category
  for value: N.Category
  for next: N.Category
  for pulled: {pull(supply) == N.Parallel{value, next} : N.Category}
  {collect(~pull, ~combine, N.Sequence{item, rest}, supply) ==
   N.Sequence{combine(item, value), collect(~pull, ~combine, rest, next)} : N.Category}

def Laws.consume(pull, combine, item, rest, supply, value, next, pulled):
  %pulled :
    {collect(~pull, ~combine, N.Sequence{item, rest}, supply) ==
     N.Sequence{combine(item, Pair.first(_)), collect(~pull, ~combine, rest, Pair.second(_))} : N.Category}
  {==}

law Laws.accept:
  for ~demand: N.Category -> N.Category
  for order: N.Category
  for rest: N.Category
  for available: N.Category
  for time: N.Category
  for space: N.Category
  for paid: {Resources.spend(price(~demand, order), available) == N.Parallel{time, space} : N.Category}
  {select(~demand, N.Sequence{order, rest}, available) ==
   N.Parallel{N.Sequence{order, Pair.first(select(~demand, rest, N.Parallel{time, space}))},
              Pair.second(select(~demand, rest, N.Parallel{time, space}))} : N.Category}

def Laws.accept(demand, order, rest, available, time, space, paid):
  %paid :
    {select(~demand, N.Sequence{order, rest}, available) ==
     include(_, order, select(~demand, rest, balance(_, available))) : N.Category}
  {==}
