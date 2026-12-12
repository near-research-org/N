import ../N.bend as N
import ../collections/Option.bend as Option
import ../numbers/Order.bend as Order
import ../logic/Boolean.bend as Boolean
import ../collections/Pair.bend as Pair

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

def commit(proposal: N.Category, decision: N.Category) -> N.Category:
  match decision:
    case N.Pile{_}: proposal
    case _: N.Refute{}

law Laws.commit:
  for proposal: N.Category
  for evidence: N.Category
  {N.Parallel{commit(proposal, N.Refute{}), commit(proposal, N.Pile{evidence})} ==
   N.Parallel{N.Refute{}, proposal} : N.Category}

def Laws.commit(proposal, evidence):
  {==}

law Laws.strict:
  for +equivalent: N.Category
  for old: N.Category
  for proposal: N.Category
  for +accepted: {improves(equivalent, old, proposal) == N.Construct{} : N.Category}
  {N.Parallel{equivalent, Order.less_than(proposal, old)} == N.Parallel{N.Construct{}, N.Construct{}} : N.Category}

def Laws.strict(equivalent, old, proposal, accepted):
  +better = Order.less_than(proposal, old)
  %Boolean.Laws.right(better, equivalent, accepted) :
    {N.Parallel{equivalent, better} == N.Parallel{_, N.Construct{}} : N.Category}
  %Boolean.Laws.left(better, equivalent, accepted) :
    {N.Parallel{equivalent, better} == N.Parallel{equivalent, _} : N.Category}
  {==}

law Laws.accept:
  for old: N.Category
  for proposal: N.Category
  for cheaper: {N.Construct{} == Order.less_than(proposal, old) : N.Category}
  {improves(N.Construct{}, old, proposal) == N.Construct{} : N.Category}

def Laws.accept(old, proposal, cheaper):
  %cheaper : {Boolean.both(_, N.Construct{}) == N.Construct{} : N.Category}
  {==}

law Laws.decision:
  for proposal: N.Category
  for decision: N.Category
  {commit(proposal, decision) == Boolean.choose(Option.present(decision), proposal, N.Refute{}) : N.Category}

def Laws.decision(proposal, decision):
  match decision:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}
