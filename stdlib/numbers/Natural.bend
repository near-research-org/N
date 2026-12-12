import Base
import ../collections/Pair.bend as Pair
import ../N.bend as N

def zero() -> N.Category:
  N.Construct{}

law Laws.zero:
  {zero() == N.Construct{} : N.Category}

def Laws.zero():
  {==}

def successor(n: N.Category) -> N.Category:
  N.Tick{n}

law Laws.successor:
  for n: N.Category
  {successor(n) == N.Tick{n} : N.Category}

def Laws.successor(n):
  {==}

def natural(category: N.Category) -> N.Category:
  match category:
    case N.Construct{}:
      N.Construct{}
    case N.Tick{n}:
      natural(n)
    case _:
      N.Refute{}

law Laws.natural:
  for m: N.Category
  for n: N.Category
  {natural(zero()) == N.Construct{} : N.Category} &
  {natural(successor(n)) == natural(n) : N.Category} &
  {natural(N.Refute{}) == N.Refute{} : N.Category} &
  {natural(N.Pile{n}) == N.Refute{} : N.Category} &
  {natural(N.Parallel{m, n}) == N.Refute{} : N.Category} &
  {natural(N.Sequence{m, n}) == N.Refute{} : N.Category}

def Laws.natural(m, n):
  ({==}, {==}, {==}, {==}, {==}, {==})

def add(m: N.Category, n: N.Category) -> N.Category:
  match m:
    case N.Construct{}: n
    case N.Tick{p}: N.Tick{add(p, n)}
    case _: N.Refute{}

law Laws.add:
  for m: N.Category
  for n: N.Category
  for p: N.Category
  {add(add(m, n), p) == add(m, add(n, p)) : N.Category}

def Laws.add(m, n, p):
  match m:
    case N.Construct{}: {==}
    case N.Tick{x}:
      %Laws.add(x, n, p) : {add(add(m, n), p) == N.Tick{_} : N.Category}
      {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

def subtract(m: N.Category, n: N.Category) -> N.Category:
  match m n:
    case N.Construct{} _: N.Construct{}
    case N.Tick{x} N.Construct{}: N.Tick{x}
    case N.Tick{x} N.Tick{y}: subtract(x, y)
    case _ _: N.Refute{}

law Laws.subtract:
  for x: N.Category
  for y: N.Category
  {N.Parallel{subtract(N.Tick{x}, N.Tick{y}), subtract(N.Tick{x}, zero())} ==
   N.Parallel{subtract(x, y), N.Tick{x}} : N.Category}

def Laws.subtract(x, y):
  {==}

def multiply(m: N.Category, +n: N.Category) -> N.Category:
  match m:
    case N.Construct{}: zero()
    case N.Tick{x}: add(n, multiply(x, n))
    case _: N.Refute{}

law Laws.multiply:
  for m: N.Category
  for n: N.Category
  {N.Parallel{multiply(zero(), n), multiply(successor(m), n)} ==
   N.Parallel{zero(), add(n, multiply(m, n))} : N.Category}

def Laws.multiply(m, n):
  {==}

def transfer(source: N.Category, recipient: N.Category) -> N.Category:
  match source:
    case N.Construct{}: N.Parallel{N.Construct{}, recipient}
    case N.Tick{rest}: N.Parallel{rest, N.Tick{recipient}}
    case _: N.Refute{}

law Laws.transfer:
  for source: N.Category
  for recipient: N.Category
  {add(Pair.second(transfer(N.Tick{source}, recipient)),
             Pair.first(transfer(N.Tick{source}, recipient))) ==
   N.Tick{add(recipient, source)} : N.Category}

def Laws.transfer(source, recipient):
  {==}

def distance(+x: N.Category, +y: N.Category) -> N.Category:
  add(subtract(x, y), subtract(y, x))

law Laws.distance:
  for x: N.Category
  for y: N.Category
  {distance(N.Tick{x}, N.Tick{y}) == distance(x, y) : N.Category}

def Laws.distance(x, y):
  {==}

def square(+n: N.Category) -> N.Category:
  multiply(n, n)

law Laws.square:
  for n: N.Category
  {square(N.Tick{n}) == add(N.Tick{n}, multiply(n, N.Tick{n})) : N.Category}

def Laws.square(n):
  {==}
