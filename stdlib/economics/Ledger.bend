import ../N.bend as N
import ../collections/Array.bend as Arr
import ../collections/Pair.bend as Pair
import ../numbers/Natural.bend as Natural
import ./Account.bend as Account
import ./Capital.bend as Capital

def initial(reserve: N.Category) -> N.Category:
  N.Parallel{N.Construct{}, reserve}

law Laws.initial:
  for reserve: N.Category
  {Pair.first(initial(reserve)) == N.Construct{} : N.Category}

def Laws.initial(reserve):
  {==}

def accounts(book: N.Category) -> N.Category:
  Pair.first(book)

law Laws.accounts:
  for entries: N.Category
  for reserve: N.Category
  {accounts(N.Parallel{entries, reserve}) == entries : N.Category}

def Laws.accounts(entries, reserve):
  {==}

def reserve(book: N.Category) -> N.Category:
  Pair.second(book)

law Laws.reserve:
  for capital: N.Category
  {reserve(initial(capital)) == capital : N.Category}

def Laws.reserve(capital):
  {==}

def open(request: N.Category, book: N.Category, deposit: N.Category, state: N.Category) -> N.Category:
  match request book:
    case N.Pile{demand} N.Parallel{accounts, reserve}:
      +funding = Capital.transfer(deposit, reserve, N.Construct{})
      entry = Account.account(N.Construct{}, Pair.second(funding), demand, state)
      N.Parallel{N.Sequence{entry, accounts}, Pair.first(funding)}
    case _ _: book

law Laws.open:
  for accounts: N.Category
  for reserve: N.Category
  for deposit: N.Category
  for demand: N.Category
  for state: N.Category
  for +valid: {Natural.natural(reserve) == N.Construct{} : N.Category}
  {Capital.total(N.Parallel{Pair.second(open(N.Pile{demand}, N.Parallel{accounts, reserve}, deposit, state)),
    Account.stake(Arr.get(Pair.first(open(N.Pile{demand}, N.Parallel{accounts, reserve}, deposit, state)), N.Construct{}))}) ==
   Capital.total(N.Parallel{reserve, N.Construct{}}) : N.Category}

def Laws.open(accounts, reserve, deposit, demand, state, valid):
  Capital.Laws.transfer(deposit, reserve, N.Construct{}, valid)

def state(book: N.Category, index: N.Category) -> N.Category:
  Account.state(Arr.get(Pair.first(book), index))

law Laws.state:
  for entry: N.Category
  for accounts: N.Category
  for reserve: N.Category
  for index: N.Category
  {state(N.Parallel{N.Sequence{entry, accounts}, reserve}, N.Tick{index}) ==
   state(N.Parallel{accounts, reserve}, index) : N.Category}

def Laws.state(entry, accounts, reserve, index):
  {==}

def update(book: N.Category, index: N.Category, value: N.Category) -> N.Category:
  match book:
    case N.Parallel{+accounts, reserve}:
      +i = index
      revised = Account.update(Arr.get(accounts, i), value)
      N.Parallel{Arr.set(accounts, i, revised), reserve}
    case _: N.Refute{}

law Laws.update:
  for accounts: N.Category
  for reserve: N.Category
  for entry: N.Category
  for value: N.Category
  {update(N.Parallel{N.Sequence{entry, accounts}, reserve}, N.Construct{}, value) ==
   N.Parallel{N.Sequence{Account.update(entry, value), accounts}, reserve} : N.Category}

def Laws.update(accounts, reserve, entry, value):
  {==}

def settle(book: N.Category, index: N.Category, income: N.Category, cost: N.Category) -> N.Category:
  match book:
    case N.Parallel{+accounts, reserve}:
      +i = index
      +payment = Account.settle(income, cost, reserve, Arr.get(accounts, i))
      N.Parallel{Arr.set(accounts, i, Pair.second(payment)), Pair.first(payment)}
    case _: N.Refute{}

law Laws.settle:
  for accounts: N.Category
  for entry: N.Category
  for reserve: N.Category
  for income: N.Category
  for cost: N.Category
  {settle(N.Parallel{N.Sequence{entry, accounts}, reserve}, N.Construct{}, income, cost) ==
   N.Parallel{N.Sequence{Pair.second(Account.settle(income, cost, reserve, entry)), accounts},
              Pair.first(Account.settle(income, cost, reserve, entry))} : N.Category}

def Laws.settle(accounts, entry, reserve, income, cost):
  {==}
