import Base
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
