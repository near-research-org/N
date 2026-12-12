import ../N.bend as N
import ./Array.bend as Arr
import ./List.bend as Items
import ./Pair.bend as Pair

def update(ledger: N.Category, live: N.Category) -> N.Category:
  N.Parallel{Pair.first(ledger), live}

law Laws.update:
  for ledger: N.Category
  for live: N.Category
  {update(ledger, live) == N.Parallel{Pair.first(ledger), live} : N.Category}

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
  {seal(N.Parallel{sealed, live}, next) == N.Parallel{Items.push(live, sealed), next} : N.Category}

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

law Laws.restore_latest:
  for sealed: N.Category
  for live: N.Category
  for next: N.Category
  {restore(seal(N.Parallel{sealed, live}, next), N.Construct{}) ==
   live : N.Category}

def Laws.restore_latest(sealed, live, next):
  {==}

law Laws.restore_empty:
  for live: N.Category
  for index: N.Category
  {restore(N.Parallel{N.Construct{}, live}, index) ==
   N.Refute{} : N.Category}

def Laws.restore_empty(live, index):
  {==}

law Laws.age_empty:
  for live: N.Category
  {age(N.Parallel{N.Construct{}, live}) ==
   N.Construct{} : N.Category}

def Laws.age_empty(live):
  {==}
