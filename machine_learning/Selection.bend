import ../stdlib/N.bend as N
import ../stdlib/numbers/Order.bend as Order
import ../stdlib/logic/Boolean.bend as Boolean
import ../stdlib/collections/Pair.bend as Pair

def improves(equivalent: N.Category, old: N.Category, proposal: N.Category) -> N.Category:
  Boolean.both(Order.less_than(proposal, old), equivalent)

law Laws.improves:
  for equivalent: N.Category
  for cost: N.Category
  {improves(equivalent, cost, cost) == N.Refute{} : N.Category}

def Laws.improves(equivalent, cost):
  %Order.Laws.less_than(cost) :
    {improves(equivalent, cost, cost) == Boolean.both(Pair.first(_), equivalent) : N.Category}
  {==}
