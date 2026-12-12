import ../N.bend as N
import ./Array.bend as Arr
import ./List.bend as Items
import ./Pair.bend as Pair

def update(ledger: N.Category, live: N.Category) -> N.Category:
  N.Parallel{Pair.first(ledger), live}

law Laws.update:
  for ledger: N.Category
  for live: N.Category
  {Pair.first(update(ledger, live)) == Pair.first(ledger) : N.Category}

def Laws.update(ledger, live):
  {==}

def seal(ledger: N.Category, next: N.Category) -> N.Category:
  match ledger:
    case N.Parallel{sealed, live}: N.Parallel{Items.push(live, sealed), next}
    case _: N.Refute{}

law Laws.seal:
  for sealed: N.Category
  for live: N.Category
  for next: N.Category
  {Pair.first(seal(N.Parallel{sealed, live}, next)) == Items.push(live, sealed) : N.Category}

def Laws.seal(sealed, live, next):
  {==}

def restore(ledger: N.Category, age: N.Category) -> N.Category:
  Arr.get(Pair.first(ledger), age)

law Laws.restore:
  for sealed: N.Category
  for live: N.Category
  for next: N.Category
  for age: N.Category
  {restore(seal(N.Parallel{sealed, live}, next), N.Tick{age}) ==
   restore(N.Parallel{sealed, live}, age) : N.Category}

def Laws.restore(sealed, live, next, age):
  {==}

def age(ledger: N.Category) -> N.Category:
  Items.length(Pair.first(ledger))

law Laws.age:
  for sealed: N.Category
  for live: N.Category
  for next: N.Category
  {age(seal(N.Parallel{sealed, live}, next)) == N.Tick{age(N.Parallel{sealed, live})} : N.Category}

def Laws.age(sealed, live, next):
  {==}
