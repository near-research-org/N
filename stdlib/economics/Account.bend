import ../N.bend as N
import ../collections/Pair.bend as Pair
import ../numbers/Natural.bend as Natural
import ./Capital.bend as Capital

def account(expense: N.Category, stake: N.Category, demand: N.Category, state: N.Category) -> N.Category:
  N.Parallel{N.Parallel{N.Parallel{expense, stake}, demand}, state}

law Laws.account:
  for expense: N.Category
  for stake: N.Category
  for demand: N.Category
  for state: N.Category
  {Pair.first(account(expense, stake, demand, state)) ==
   N.Parallel{N.Parallel{expense, stake}, demand} : N.Category}

def Laws.account(expense, stake, demand, state):
  {==}

def expense(entry: N.Category) -> N.Category:
  Pair.first(Pair.first(Pair.first(entry)))

law Laws.expense:
  for cost: N.Category
  for credit: N.Category
  for demand: N.Category
  for state: N.Category
  {expense(account(cost, credit, demand, state)) == cost : N.Category}

def Laws.expense(cost, credit, demand, state):
  {==}

def stake(entry: N.Category) -> N.Category:
  Pair.second(Pair.first(Pair.first(entry)))

law Laws.stake:
  for cost: N.Category
  for credit: N.Category
  for demand: N.Category
  for state: N.Category
  {stake(account(cost, credit, demand, state)) == credit : N.Category}

def Laws.stake(cost, credit, demand, state):
  {==}

def demand(entry: N.Category) -> N.Category:
  Pair.second(Pair.first(entry))

law Laws.demand:
  for cost: N.Category
  for credit: N.Category
  for resources: N.Category
  for state: N.Category
  {demand(account(cost, credit, resources, state)) == resources : N.Category}

def Laws.demand(cost, credit, resources, state):
  {==}

def state(entry: N.Category) -> N.Category:
  Pair.second(entry)

law Laws.state:
  for cost: N.Category
  for credit: N.Category
  for resources: N.Category
  for value: N.Category
  {state(account(cost, credit, resources, value)) == value : N.Category}

def Laws.state(cost, credit, resources, value):
  {==}

def update(entry: N.Category, value: N.Category) -> N.Category:
  N.Parallel{Pair.first(entry), value}

law Laws.update:
  for cost: N.Category
  for credit: N.Category
  for resources: N.Category
  for previous: N.Category
  for value: N.Category
  {update(account(cost, credit, resources, previous), value) ==
   account(cost, credit, resources, value) : N.Category}

def Laws.update(cost, credit, resources, previous, value):
  {==}

def settle(income: N.Category, +cost: N.Category, reserve: N.Category, +entry: N.Category) -> N.Category:
  +balances = Capital.settle(income, cost, reserve, stake(entry))
  revised = account(cost, Pair.second(balances), demand(entry), state(entry))
  N.Parallel{Pair.first(balances), revised}

law Laws.settle:
  for income: N.Category
  for cost: N.Category
  for reserve: N.Category
  for entry: N.Category
  {settle(income, cost, reserve, entry) ==
   N.Parallel{Pair.first(Capital.settle(income, cost, reserve, stake(entry))),
              account(cost, Pair.second(Capital.settle(income, cost, reserve, stake(entry))),
                      demand(entry), state(entry))} : N.Category}

def Laws.settle(income, cost, reserve, entry):
  {==}

law Laws.conservation:
  for income: N.Category
  for cost: N.Category
  for reserve: N.Category
  for entry: N.Category
  for earned: {Natural.natural(income) == N.Construct{} : N.Category}
  for spent: {Natural.natural(cost) == N.Construct{} : N.Category}
  for +valid: {Natural.natural(reserve) == N.Construct{} : N.Category}
  {Capital.total(N.Parallel{Pair.first(settle(income, cost, reserve, entry)),
                            stake(Pair.second(settle(income, cost, reserve, entry)))}) ==
   Capital.total(N.Parallel{reserve, stake(entry)}) : N.Category}

def Laws.conservation(income, cost, reserve, entry, earned, spent, valid):
  Capital.Laws.conservation(income, cost, reserve, stake(entry), earned, spent, valid)

def funded(credit: N.Category) -> N.Category:
  match credit:
    case N.Tick{balance}: Natural.natural(balance)
    case _: N.Refute{}

law Laws.funded:
  for credit: N.Category
  {N.Parallel{funded(N.Construct{}), funded(N.Tick{credit})} ==
   N.Parallel{N.Refute{}, Natural.natural(credit)} : N.Category}

def Laws.funded(credit):
  {==}

law Laws.settled:
  for income: N.Category
  for cost: N.Category
  for reserve: N.Category
  for entry: N.Category
  for capital: N.Category
  for credit: N.Category
  for paid: {Capital.settle(income, cost, reserve, stake(entry)) == N.Parallel{capital, credit} : N.Category}
  {settle(income, cost, reserve, entry) ==
   N.Parallel{capital, account(cost, credit, demand(entry), state(entry))} : N.Category}

def Laws.settled(income, cost, reserve, entry, capital, credit, paid):
  %paid :
    {settle(income, cost, reserve, entry) ==
     N.Parallel{Pair.first(_), account(cost, Pair.second(_), demand(entry), state(entry))} : N.Category}
  {==}
