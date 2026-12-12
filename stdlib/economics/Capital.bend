import ../N.bend as N
import ../collections/Pair.bend as Pair
import ../algebra/Arithmetic.bend as A
import ../numbers/Natural.bend as Natural
import ../logic/Equality.bend as Equality

def total(balances: N.Category) -> N.Category:
  match balances:
    case N.Parallel{a, b}: A.add(a, b)
    case _: N.Refute{}

law Laws.total:
  for a: N.Category
  for b: N.Category
  for valid: {Natural.natural(a) == N.Construct{} : N.Category}
  {total(N.Parallel{N.Tick{a}, b}) == total(N.Parallel{a, N.Tick{b}}) : N.Category}

def Laws.total(a, b, valid):
  match a:
    case N.Construct{}: {==}
    case N.Tick{x}:
      %Laws.total(x, b, valid) :
        {total(N.Parallel{N.Tick{a}, b}) == N.Tick{_} : N.Category}
      {==}
    case N.Refute{}: Equality.Laws.contradiction(N.Tick{N.Refute{}}, N.Refute{}, valid)
    case N.Pile{_}: Equality.Laws.contradiction(N.Tick{N.Refute{}}, N.Refute{}, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Tick{N.Refute{}}, N.Refute{}, valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(N.Tick{N.Refute{}}, N.Refute{}, valid)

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
