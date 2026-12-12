import ../N.bend as N
import ../algebra/Arithmetic.bend as A
import ../logic/Boolean.bend as Boolean
import ../logic/Equality.bend as Equality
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

law Laws.update_missing:
  for +accounts: N.Category
  for reserve: N.Category
  for +index: N.Category
  for value: N.Category
  for missing: {Arr.has(accounts, index) == N.Refute{} : N.Category}
  {update(N.Parallel{accounts, reserve}, index, value) == N.Parallel{accounts, reserve} : N.Category}

def Laws.update_missing(accounts, reserve, index, value, missing):
  %Arr.Laws.set_missing(accounts, index, Account.update(Arr.get(accounts, index), value), missing) :
    {update(N.Parallel{accounts, reserve}, index, value) == N.Parallel{_, reserve} : N.Category}
  {==}

law Laws.update_found:
  for +accounts: N.Category
  for reserve: N.Category
  for +index: N.Category
  for value: N.Category
  for found: {Arr.has(accounts, index) == N.Construct{} : N.Category}
  {Arr.get(Pair.first(update(N.Parallel{accounts, reserve}, index, value)), index) ==
   Account.update(Arr.get(accounts, index), value) : N.Category}

def Laws.update_found(accounts, reserve, index, value, found):
  Arr.Laws.set_found(accounts, index, Account.update(Arr.get(accounts, index), value), found)

def settle(book: N.Category, index: N.Category, income: N.Category, cost: N.Category) -> N.Category:
  match book:
    case N.Parallel{+accounts, +reserve}:
      +i = index
      +payment = Account.settle(income, cost, reserve, Arr.get(accounts, i))
      N.Parallel{Arr.set(accounts, i, Pair.second(payment)), Boolean.choose(Arr.has(accounts, i), Pair.first(payment), reserve)}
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

law Laws.settle_missing:
  for +accounts: N.Category
  for reserve: N.Category
  for +index: N.Category
  for income: N.Category
  for cost: N.Category
  for +missing: {Arr.has(accounts, index) == N.Refute{} : N.Category}
  {settle(N.Parallel{accounts, reserve}, index, income, cost) == N.Parallel{accounts, reserve} : N.Category}

def Laws.settle_missing(accounts, reserve, index, income, cost, missing):
  %Arr.Laws.set_missing(accounts, index,
    Pair.second(Account.settle(income, cost, reserve, Arr.get(accounts, index))), missing) :
    {settle(N.Parallel{accounts, reserve}, index, income, cost) == N.Parallel{_, reserve} : N.Category}
  %missing :
    {settle(N.Parallel{accounts, reserve}, index, income, cost) ==
     N.Parallel{Arr.set(accounts, index, Pair.second(Account.settle(income, cost, reserve, Arr.get(accounts, index)))),
                Boolean.choose(_, Pair.first(Account.settle(income, cost, reserve, Arr.get(accounts, index))), reserve)} : N.Category}
  {==}

law Laws.settle_found:
  for +accounts: N.Category
  for reserve: N.Category
  for +index: N.Category
  for income: N.Category
  for cost: N.Category
  for +found: {Arr.has(accounts, index) == N.Construct{} : N.Category}
  {N.Parallel{Pair.second(settle(N.Parallel{accounts, reserve}, index, income, cost)),
              Arr.get(Pair.first(settle(N.Parallel{accounts, reserve}, index, income, cost)), index)} ==
   Account.settle(income, cost, reserve, Arr.get(accounts, index)) : N.Category}

def Laws.settle_found(accounts, reserve, index, income, cost, found):
  %found :
    {N.Parallel{Pair.second(settle(N.Parallel{accounts, reserve}, index, income, cost)),
                Arr.get(Pair.first(settle(N.Parallel{accounts, reserve}, index, income, cost)), index)} ==
     N.Parallel{Boolean.choose(_, Pair.first(Account.settle(income, cost, reserve, Arr.get(accounts, index))), reserve),
                Pair.second(Account.settle(income, cost, reserve, Arr.get(accounts, index)))} : N.Category}
  %Arr.Laws.set_found(accounts, index, Pair.second(Account.settle(income, cost, reserve, Arr.get(accounts, index))), found) :
    {N.Parallel{Pair.second(settle(N.Parallel{accounts, reserve}, index, income, cost)),
                Arr.get(Pair.first(settle(N.Parallel{accounts, reserve}, index, income, cost)), index)} ==
     N.Parallel{Pair.second(settle(N.Parallel{accounts, reserve}, index, income, cost)), _} : N.Category}
  {==}

def stakes(entries: N.Category) -> N.Category:
  match entries:
    case N.Construct{}: N.Construct{}
    case N.Sequence{entry, rest}: A.add(Account.stake(entry), stakes(rest))
    case _: N.Refute{}

def total(+book: N.Category) -> N.Category:
  A.add(reserve(book), stakes(accounts(book)))

law Laws.conservation:
  for +entries: N.Category
  for +entry: N.Category
  for +capital: N.Category
  for +income: N.Category
  for +cost: N.Category
  for earned: {Natural.natural(income) == N.Construct{} : N.Category}
  for spent: {Natural.natural(cost) == N.Construct{} : N.Category}
  for +valid: {Natural.natural(capital) == N.Construct{} : N.Category}
  {total(settle(N.Parallel{N.Sequence{entry, entries}, capital}, N.Construct{}, income, cost)) ==
   total(N.Parallel{N.Sequence{entry, entries}, capital}) : N.Category}

def Laws.conservation(entries, entry, capital, income, cost, earned, spent, valid):
  %A.Laws.add(capital, Account.stake(entry), stakes(entries)) :
    {total(settle(N.Parallel{N.Sequence{entry, entries}, capital}, N.Construct{}, income, cost)) == _ : N.Category}
  %Account.Laws.conservation(income, cost, capital, entry, earned, spent, valid) :
    {total(settle(N.Parallel{N.Sequence{entry, entries}, capital}, N.Construct{}, income, cost)) == A.add(_, stakes(entries)) : N.Category}
  Equality.Laws.symmetry(A.add(A.add(Pair.first(Account.settle(income, cost, capital, entry)),
                Account.stake(Pair.second(Account.settle(income, cost, capital, entry)))), stakes(entries)),
    total(settle(N.Parallel{N.Sequence{entry, entries}, capital}, N.Construct{}, income, cost)),
    A.Laws.add(Pair.first(Account.settle(income, cost, capital, entry)),
               Account.stake(Pair.second(Account.settle(income, cost, capital, entry))), stakes(entries)))

law Laws.lift:
  for +before: N.Category
  for +after: N.Category
  for +x: N.Category
  for +valid: {Natural.natural(total(before)) == N.Construct{} : N.Category}
  for +head: {Natural.natural(x) == N.Construct{} : N.Category}
  for +same: {total(after) == total(before) : N.Category}
  {A.add(reserve(after), A.add(x, stakes(accounts(after)))) ==
   A.add(reserve(before), A.add(x, stakes(accounts(before)))) : N.Category}

def Laws.lift(before, after, x, valid, head, same):
  %A.Laws.exchange(x, reserve(before), stakes(accounts(before)), head,
                  A.Laws.left_summand(reserve(before), stakes(accounts(before)), valid)) :
    {A.add(reserve(after), A.add(x, stakes(accounts(after)))) == _ : N.Category}
  %same :
    {A.add(reserve(after), A.add(x, stakes(accounts(after)))) == A.add(x, _) : N.Category}
  A.Laws.exchange(reserve(after), x, stakes(accounts(after)),
    A.Laws.left_summand(reserve(after), stakes(accounts(after)),
      (%Equality.Laws.symmetry(total(after), total(before), same) : {Natural.natural(_) == N.Construct{} : N.Category}
       valid)), head)

law Laws.settle_total:
  for +entries: N.Category
  for +index: N.Category
  for +capital: N.Category
  for +income: N.Category
  for +cost: N.Category
  for earned: {Natural.natural(income) == N.Construct{} : N.Category}
  for spent: {Natural.natural(cost) == N.Construct{} : N.Category}
  for +valid: {Natural.natural(capital) == N.Construct{} : N.Category}
  for +funds: {Natural.natural(stakes(entries)) == N.Construct{} : N.Category}
  for found: {Natural.natural(Account.stake(Arr.get(entries, index))) == N.Construct{} : N.Category}
  {total(settle(N.Parallel{entries, capital}, index, income, cost)) ==
   total(N.Parallel{entries, capital}) : N.Category}

def Laws.settle_total(entries, index, capital, income, cost, earned, spent, valid, funds, found):
  match entries index:
    case N.Sequence{entry, rest} N.Construct{}:
      Laws.conservation(rest, entry, capital, income, cost, earned, spent, valid)
    case N.Sequence{+entry, +rest} N.Tick{+i}:
      Laws.lift(N.Parallel{rest, capital}, settle(N.Parallel{rest, capital}, i, income, cost),
        Account.stake(entry),
        A.Laws.sum(capital, stakes(rest), valid, A.Laws.right_summand(Account.stake(entry), stakes(rest), funds)),
        A.Laws.left_summand(Account.stake(entry), stakes(rest), funds),
        Laws.settle_total(rest, i, capital, income, cost, earned, spent, valid,
          A.Laws.right_summand(Account.stake(entry), stakes(rest), funds), found))
    case N.Sequence{_, _} N.Refute{}:
      Equality.Laws.contradiction(total(settle(N.Parallel{entries, capital}, index, income, cost)),
                                  total(N.Parallel{entries, capital}), found)
    case N.Sequence{_, _} N.Pile{_}:
      Equality.Laws.contradiction(total(settle(N.Parallel{entries, capital}, index, income, cost)),
                                  total(N.Parallel{entries, capital}), found)
    case N.Sequence{_, _} N.Parallel{_, _}:
      Equality.Laws.contradiction(total(settle(N.Parallel{entries, capital}, index, income, cost)),
                                  total(N.Parallel{entries, capital}), found)
    case N.Sequence{_, _} N.Sequence{_, _}:
      Equality.Laws.contradiction(total(settle(N.Parallel{entries, capital}, index, income, cost)),
                                  total(N.Parallel{entries, capital}), found)
    case N.Refute{} _:
      Equality.Laws.contradiction(total(settle(N.Parallel{entries, capital}, index, income, cost)),
                                  total(N.Parallel{entries, capital}), found)
    case N.Pile{_} _:
      Equality.Laws.contradiction(total(settle(N.Parallel{entries, capital}, index, income, cost)),
                                  total(N.Parallel{entries, capital}), found)
    case N.Parallel{_, _} _:
      Equality.Laws.contradiction(total(settle(N.Parallel{entries, capital}, index, income, cost)),
                                  total(N.Parallel{entries, capital}), found)
    case N.Construct{} _:
      Equality.Laws.contradiction(total(settle(N.Parallel{entries, capital}, index, income, cost)),
                                  total(N.Parallel{entries, capital}), found)
    case N.Tick{_} _:
      Equality.Laws.contradiction(total(settle(N.Parallel{entries, capital}, index, income, cost)),
                                  total(N.Parallel{entries, capital}), found)

law Laws.open_total:
  for +entries: N.Category
  for +capital: N.Category
  for +deposit: N.Category
  for demand: N.Category
  for state: N.Category
  for +valid: {Natural.natural(capital) == N.Construct{} : N.Category}
  {total(open(N.Pile{demand}, N.Parallel{entries, capital}, deposit, state)) ==
   total(N.Parallel{entries, capital}) : N.Category}

def Laws.open_total(entries, capital, deposit, demand, state, valid):
  %A.Laws.add(capital, N.Construct{}, stakes(entries)) :
    {total(open(N.Pile{demand}, N.Parallel{entries, capital}, deposit, state)) == _ : N.Category}
  %Capital.Laws.transfer(deposit, capital, N.Construct{}, valid) :
    {total(open(N.Pile{demand}, N.Parallel{entries, capital}, deposit, state)) == A.add(_, stakes(entries)) : N.Category}
  Equality.Laws.symmetry(A.add(Capital.total(Capital.transfer(deposit, capital, N.Construct{})), stakes(entries)),
    total(open(N.Pile{demand}, N.Parallel{entries, capital}, deposit, state)),
    A.Laws.add(Pair.first(Capital.transfer(deposit, capital, N.Construct{})),
               Pair.second(Capital.transfer(deposit, capital, N.Construct{})), stakes(entries)))

law Laws.opened:
  for entries: N.Category
  for capital: N.Category
  for deposit: N.Category
  for demand: N.Category
  for value: N.Category
  for remaining: N.Category
  for credit: N.Category
  for paid: {Capital.transfer(deposit, capital, N.Construct{}) == N.Parallel{remaining, credit} : N.Category}
  {open(N.Pile{demand}, N.Parallel{entries, capital}, deposit, value) ==
   N.Parallel{N.Sequence{Account.account(N.Construct{}, credit, demand, value), entries}, remaining} : N.Category}

def Laws.opened(entries, capital, deposit, demand, value, remaining, credit, paid):
  %paid :
    {open(N.Pile{demand}, N.Parallel{entries, capital}, deposit, value) ==
     N.Parallel{N.Sequence{Account.account(N.Construct{}, Pair.second(_), demand, value), entries}, Pair.first(_)} : N.Category}
  {==}

law Laws.declined:
  for book: N.Category
  for deposit: N.Category
  for value: N.Category
  {open(N.Refute{}, book, deposit, value) ==
   book : N.Category}

def Laws.declined(book, deposit, value):
  {==}

law Laws.read:
  for entries: N.Category
  for capital: N.Category
  for index: N.Category
  {state(N.Parallel{entries, capital}, index) ==
   Account.state(Arr.get(entries, index)) : N.Category}

def Laws.read(entries, capital, index):
  {==}

law Laws.write_read:
  for +entries: N.Category
  for capital: N.Category
  for +index: N.Category
  for value: N.Category
  for found: {Arr.has(entries, index) == N.Construct{} : N.Category}
  {state(update(N.Parallel{entries, capital}, index, value), index) ==
   value : N.Category}

def Laws.write_read(entries, capital, index, value, found):
  %Laws.update_found(entries, capital, index, value, found) :
    {state(update(N.Parallel{entries, capital}, index, value), index) == Account.state(_) : N.Category}
  {==}

law Laws.carry:
  for entries: N.Category
  for capital: N.Category
  for index: N.Category
  for entry: N.Category
  for income: N.Category
  for cost: N.Category
  {settle(N.Parallel{N.Sequence{entry, entries}, capital}, N.Tick{index}, income, cost) ==
   N.Parallel{N.Sequence{entry, Pair.first(settle(N.Parallel{entries, capital}, index, income, cost))},
              Pair.second(settle(N.Parallel{entries, capital}, index, income, cost))} : N.Category}

def Laws.carry(entries, capital, index, entry, income, cost):
  {==}

law Laws.open_empty_reserve:
  for entries: N.Category
  for deposit: N.Category
  for demand: N.Category
  for value: N.Category
  {open(N.Pile{demand}, N.Parallel{entries, N.Construct{}}, deposit, value) ==
   N.Parallel{N.Sequence{Account.account(N.Construct{}, N.Construct{}, demand, value), entries}, N.Construct{}} : N.Category}

def Laws.open_empty_reserve(entries, deposit, demand, value):
  match deposit:
    case N.Construct{}: {==}
    case N.Tick{_}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.issue:
  for request: N.Category
  for entries: N.Category
  for capital: N.Category
  for deposit: N.Category
  for state: N.Category
  for valid: {Natural.natural(capital) == N.Construct{} : N.Category}
  {total(open(request, N.Parallel{entries, capital}, deposit, state)) ==
   total(N.Parallel{entries, capital}) : N.Category}

def Laws.issue(request, entries, capital, deposit, state, valid):
  match request:
    case N.Pile{demand}: Laws.open_total(entries, capital, deposit, demand, state, valid)
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Sequence{_, _}: {==}
    case N.Parallel{_, _}: {==}

def storage(~size: N.Category -> N.Category -> N.Category, entries: N.Category, tail: N.Category) -> N.Category:
  match entries:
    case N.Sequence{entry, rest}: size(Account.state(entry), storage(~size, rest, tail))
    case _: tail

law Laws.storage:
  for ~size: N.Category -> N.Category -> N.Category
  for demand: N.Category
  for entries: N.Category
  for reserve: N.Category
  for deposit: N.Category
  for state: N.Category
  for tail: N.Category
  {storage(~size, accounts(open(N.Pile{demand}, N.Parallel{entries, reserve}, deposit, state)), tail) ==
   size(state, storage(~size, entries, tail)) : N.Category}

def Laws.storage(size, demand, entries, reserve, deposit, state, tail):
  {==}
