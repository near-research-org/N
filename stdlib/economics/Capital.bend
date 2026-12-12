import ../N.bend as N
import ../collections/Pair.bend as Pair
import ../algebra/Arithmetic.bend as A
import ../numbers/Natural.bend as Natural
import ../logic/Equality.bend as Equality

def total(+balances: N.Category) -> N.Category:
  A.add(Pair.first(balances), Pair.second(balances))

law Laws.total:
  for a: N.Category
  for b: N.Category
  for valid: {Natural.natural(a) == N.Construct{} : N.Category}
  {total(N.Parallel{N.Tick{a}, b}) == total(N.Parallel{a, N.Tick{b}}) : N.Category}

def Laws.total(a, b, valid):
  A.Laws.shift(a, b, valid)

def transfer(amount: N.Category, payer: N.Category, payee: N.Category) -> N.Category:
  match amount payer:
    case N.Tick{n} N.Tick{+rest}: transfer(n, rest, N.Tick{payee})
    case _ _: N.Parallel{payer, payee}

law Laws.transfer:
  for amount: N.Category
  for payer: N.Category
  for +payee: N.Category
  for +valid: {Natural.natural(payer) == N.Construct{} : N.Category}
  {total(transfer(amount, payer, payee)) == total(N.Parallel{payer, payee}) : N.Category}

def Laws.transfer(amount, payer, payee, valid):
  match amount payer:
    case N.Tick{n} N.Tick{+rest}:
      %Equality.Laws.symmetry(total(N.Parallel{payer, payee}), total(N.Parallel{rest, N.Tick{payee}}),
                              Laws.total(rest, payee, valid)) :
        {total(transfer(amount, payer, payee)) == _ : N.Category}
      Laws.transfer(n, rest, N.Tick{payee}, valid)
    case N.Tick{_} N.Construct{}: {==}
    case N.Tick{_} N.Refute{}: {==}
    case N.Tick{_} N.Pile{_}: {==}
    case N.Tick{_} N.Parallel{_, _}: {==}
    case N.Tick{_} N.Sequence{_, _}: {==}
    case N.Construct{} _: {==}
    case N.Refute{} _: {==}
    case N.Pile{_} _: {==}
    case N.Parallel{_, _} _: {==}
    case N.Sequence{_, _} _: {==}

def settle(income: N.Category, expense: N.Category, reserve: N.Category, stake: N.Category) -> N.Category:
  match income expense:
    case N.Tick{x} N.Tick{y}: settle(x, y, reserve, stake)
    case N.Construct{} _:
      +payment = transfer(expense, stake, reserve)
      N.Parallel{Pair.second(payment), Pair.first(payment)}
    case _ N.Construct{}: transfer(income, reserve, stake)
    case _ _: N.Refute{}

law Laws.settle:
  for income: N.Category
  for expense: N.Category
  for reserve: N.Category
  for stake: N.Category
  {settle(N.Tick{income}, N.Tick{expense}, reserve, stake) ==
   settle(income, expense, reserve, stake) : N.Category}

def Laws.settle(income, expense, reserve, stake):
  {==}

law Laws.reverse_transfer:
  for amount: N.Category
  for payer: N.Category
  for +payee: N.Category
  for +valid: {Natural.natural(payee) == N.Construct{} : N.Category}
  {A.add(Pair.second(transfer(amount, payer, payee)), Pair.first(transfer(amount, payer, payee))) ==
   A.add(payee, payer) : N.Category}

def Laws.reverse_transfer(amount, payer, payee, valid):
  match amount payer:
    case N.Tick{n} N.Tick{+rest}:
      %Laws.total(payee, rest, valid) :
        {A.add(Pair.second(transfer(amount, payer, payee)), Pair.first(transfer(amount, payer, payee))) == _ : N.Category}
      Laws.reverse_transfer(n, rest, N.Tick{payee}, valid)
    case N.Tick{_} N.Construct{}: {==}
    case N.Tick{_} N.Refute{}: {==}
    case N.Tick{_} N.Pile{_}: {==}
    case N.Tick{_} N.Parallel{_, _}: {==}
    case N.Tick{_} N.Sequence{_, _}: {==}
    case N.Construct{} _: {==}
    case N.Refute{} _: {==}
    case N.Pile{_} _: {==}
    case N.Parallel{_, _} _: {==}
    case N.Sequence{_, _} _: {==}

law Laws.conservation:
  for income: N.Category
  for expense: N.Category
  for +reserve: N.Category
  for +stake: N.Category
  for earned: {Natural.natural(income) == N.Construct{} : N.Category}
  for spent: {Natural.natural(expense) == N.Construct{} : N.Category}
  for +valid: {Natural.natural(reserve) == N.Construct{} : N.Category}
  {total(settle(income, expense, reserve, stake)) == total(N.Parallel{reserve, stake}) : N.Category}

def Laws.conservation(income, expense, reserve, stake, earned, spent, valid):
  match income expense:
    case N.Tick{x} N.Tick{y}: Laws.conservation(x, y, reserve, stake, earned, spent, valid)
    case N.Construct{} N.Construct{}: Laws.reverse_transfer(expense, stake, reserve, valid)
    case N.Construct{} N.Tick{_}: Laws.reverse_transfer(expense, stake, reserve, valid)
    case N.Construct{} N.Refute{}: Laws.reverse_transfer(expense, stake, reserve, valid)
    case N.Construct{} N.Pile{_}: Laws.reverse_transfer(expense, stake, reserve, valid)
    case N.Construct{} N.Parallel{_, _}: Laws.reverse_transfer(expense, stake, reserve, valid)
    case N.Construct{} N.Sequence{_, _}: Laws.reverse_transfer(expense, stake, reserve, valid)
    case N.Tick{_} N.Construct{}: Laws.transfer(income, reserve, stake, valid)
    case N.Tick{_} N.Refute{}: Equality.Laws.contradiction(total(settle(income, expense, reserve, stake)), total(N.Parallel{reserve, stake}), spent)
    case N.Refute{} _: Equality.Laws.contradiction(total(settle(income, expense, reserve, stake)), total(N.Parallel{reserve, stake}), earned)
    case N.Tick{_} N.Pile{_}: Equality.Laws.contradiction(total(settle(income, expense, reserve, stake)), total(N.Parallel{reserve, stake}), spent)
    case N.Pile{_} _: Equality.Laws.contradiction(total(settle(income, expense, reserve, stake)), total(N.Parallel{reserve, stake}), earned)
    case N.Tick{_} N.Parallel{_, _}: Equality.Laws.contradiction(total(settle(income, expense, reserve, stake)), total(N.Parallel{reserve, stake}), spent)
    case N.Parallel{_, _} _: Equality.Laws.contradiction(total(settle(income, expense, reserve, stake)), total(N.Parallel{reserve, stake}), earned)
    case N.Tick{_} N.Sequence{_, _}: Equality.Laws.contradiction(total(settle(income, expense, reserve, stake)), total(N.Parallel{reserve, stake}), spent)
    case N.Sequence{_, _} _: Equality.Laws.contradiction(total(settle(income, expense, reserve, stake)), total(N.Parallel{reserve, stake}), earned)

law Laws.penalty:
  for income: N.Category
  for reserve: N.Category
  for stake: N.Category
  for valid: {Natural.natural(income) == N.Construct{} : N.Category}
  {settle(income, N.Tick{income}, reserve, N.Tick{stake}) == N.Parallel{N.Tick{reserve}, stake} : N.Category}

def Laws.penalty(income, reserve, stake, valid):
  match income:
    case N.Construct{}: {==}
    case N.Tick{rest}: Laws.penalty(rest, reserve, stake, valid)
    case N.Refute{}:
      Equality.Laws.contradiction(settle(income, N.Tick{income}, reserve, N.Tick{stake}), N.Parallel{N.Tick{reserve}, stake}, valid)
    case N.Pile{_}:
      Equality.Laws.contradiction(settle(income, N.Tick{income}, reserve, N.Tick{stake}), N.Parallel{N.Tick{reserve}, stake}, valid)
    case N.Parallel{_, _}:
      Equality.Laws.contradiction(settle(income, N.Tick{income}, reserve, N.Tick{stake}), N.Parallel{N.Tick{reserve}, stake}, valid)
    case N.Sequence{_, _}:
      Equality.Laws.contradiction(settle(income, N.Tick{income}, reserve, N.Tick{stake}), N.Parallel{N.Tick{reserve}, stake}, valid)

law Laws.payment:
  for +amount: N.Category
  for balance: N.Category
  for +payee: N.Category
  for +valid: {Natural.natural(amount) == N.Construct{} : N.Category}
  {transfer(amount, A.add(amount, balance), payee) ==
   N.Parallel{balance, A.add(amount, payee)} : N.Category}

def Laws.payment(amount, balance, payee, valid):
  match amount:
    case N.Construct{}: {==}
    case N.Tick{+rest}:
      %Equality.Laws.symmetry(N.Tick{A.add(rest, payee)}, A.add(rest, N.Tick{payee}), A.Laws.shift(rest, payee, valid)) :
        {transfer(amount, A.add(amount, balance), payee) == N.Parallel{balance, _} : N.Category}
      Laws.payment(rest, balance, N.Tick{payee}, valid)
    case N.Refute{}:
      Equality.Laws.contradiction(transfer(amount, A.add(amount, balance), payee),
                                  N.Parallel{balance, A.add(amount, payee)}, valid)
    case N.Pile{_}:
      Equality.Laws.contradiction(transfer(amount, A.add(amount, balance), payee),
                                  N.Parallel{balance, A.add(amount, payee)}, valid)
    case N.Sequence{_, _}:
      Equality.Laws.contradiction(transfer(amount, A.add(amount, balance), payee),
                                  N.Parallel{balance, A.add(amount, payee)}, valid)
    case N.Parallel{_, _}:
      Equality.Laws.contradiction(transfer(amount, A.add(amount, balance), payee),
                                  N.Parallel{balance, A.add(amount, payee)}, valid)

law Laws.limit:
  for +payer: N.Category
  for excess: N.Category
  for +payee: N.Category
  for +valid: {Natural.natural(payer) == N.Construct{} : N.Category}
  {transfer(A.add(payer, excess), payer, payee) ==
   N.Parallel{N.Construct{}, A.add(payer, payee)} : N.Category}

def Laws.limit(payer, excess, payee, valid):
  match payer:
    case N.Construct{}:
      match excess:
        case N.Tick{_}: {==}
        case N.Construct{}: {==}
        case N.Refute{}: {==}
        case N.Pile{_}: {==}
        case N.Sequence{_, _}: {==}
        case N.Parallel{_, _}: {==}
    case N.Tick{+rest}:
      %Equality.Laws.symmetry(N.Tick{A.add(rest, payee)}, A.add(rest, N.Tick{payee}), A.Laws.shift(rest, payee, valid)) :
        {transfer(A.add(payer, excess), payer, payee) == N.Parallel{N.Construct{}, _} : N.Category}
      Laws.limit(rest, excess, N.Tick{payee}, valid)
    case N.Refute{}:
      Equality.Laws.contradiction(transfer(A.add(payer, excess), payer, payee),
                                  N.Parallel{N.Construct{}, A.add(payer, payee)}, valid)
    case N.Pile{_}:
      Equality.Laws.contradiction(transfer(A.add(payer, excess), payer, payee),
                                  N.Parallel{N.Construct{}, A.add(payer, payee)}, valid)
    case N.Sequence{_, _}:
      Equality.Laws.contradiction(transfer(A.add(payer, excess), payer, payee),
                                  N.Parallel{N.Construct{}, A.add(payer, payee)}, valid)
    case N.Parallel{_, _}:
      Equality.Laws.contradiction(transfer(A.add(payer, excess), payer, payee),
                                  N.Parallel{N.Construct{}, A.add(payer, payee)}, valid)

law Laws.net:
  for +common: N.Category
  for income: N.Category
  for expense: N.Category
  for reserve: N.Category
  for stake: N.Category
  for +valid: {Natural.natural(common) == N.Construct{} : N.Category}
  {settle(A.add(common, income), A.add(common, expense), reserve, stake) ==
   settle(income, expense, reserve, stake) : N.Category}

def Laws.net(common, income, expense, reserve, stake, valid):
  match common:
    case N.Construct{}: {==}
    case N.Tick{+rest}: Laws.net(rest, income, expense, reserve, stake, valid)
    case N.Refute{}:
      Equality.Laws.contradiction(settle(A.add(common, income), A.add(common, expense), reserve, stake),
                                  settle(income, expense, reserve, stake), valid)
    case N.Pile{_}:
      Equality.Laws.contradiction(settle(A.add(common, income), A.add(common, expense), reserve, stake),
                                  settle(income, expense, reserve, stake), valid)
    case N.Sequence{_, _}:
      Equality.Laws.contradiction(settle(A.add(common, income), A.add(common, expense), reserve, stake),
                                  settle(income, expense, reserve, stake), valid)
    case N.Parallel{_, _}:
      Equality.Laws.contradiction(settle(A.add(common, income), A.add(common, expense), reserve, stake),
                                  settle(income, expense, reserve, stake), valid)

law Laws.income:
  for amount: N.Category
  for reserve: N.Category
  for stake: N.Category
  {settle(N.Tick{amount}, N.Construct{}, reserve, stake) ==
   transfer(N.Tick{amount}, reserve, stake) : N.Category}

def Laws.income(amount, reserve, stake):
  {==}

law Laws.expense:
  for amount: N.Category
  for reserve: N.Category
  for stake: N.Category
  {settle(N.Construct{}, amount, reserve, stake) ==
   N.Parallel{Pair.second(transfer(amount, stake, reserve)), Pair.first(transfer(amount, stake, reserve))} : N.Category}

def Laws.expense(amount, reserve, stake):
  match amount:
    case N.Tick{_}: {==}
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Sequence{_, _}: {==}
    case N.Parallel{_, _}: {==}
