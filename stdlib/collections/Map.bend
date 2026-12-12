import ../N.bend as N
import ../logic/Boolean.bend as Boolean
import ../logic/Equality.bend as Equality

def lookup(entries: N.Category, +key: N.Category) -> N.Category:
  match entries:
    case N.Sequence{N.Parallel{k, v}, rest}:
      Boolean.choose(Equality.equal(key, k), N.Pile{v}, lookup(rest, key))
    case _: N.Refute{}

law Laws.lookup:
  for k: N.Category
  for v: N.Category
  for rest: N.Category
  {lookup(N.Sequence{N.Parallel{k, v}, rest}, k) == N.Pile{v} : N.Category}

def Laws.lookup(k, v, rest):
  %Equality.Laws.equal(k) :
    {lookup(N.Sequence{N.Parallel{k, v}, rest}, k) == Boolean.choose(_, N.Pile{v}, lookup(rest, k)) : N.Category}
  {==}

def remove(entries: N.Category, +key: N.Category) -> N.Category:
  match entries:
    case N.Construct{}: N.Construct{}
    case N.Sequence{N.Parallel{+k, v}, rest}:
      +remaining = remove(rest, key)
      Boolean.choose(Equality.equal(key, k), remaining, N.Sequence{N.Parallel{k, v}, remaining})
    case _: N.Refute{}

law Laws.remove:
  for k: N.Category
  for v: N.Category
  for rest: N.Category
  {remove(N.Sequence{N.Parallel{k, v}, rest}, k) == remove(rest, k) : N.Category}

def Laws.remove(k, v, rest):
  %Equality.Laws.equal(k) :
    {remove(N.Sequence{N.Parallel{k, v}, rest}, k) ==
     Boolean.choose(_, remove(rest, k), N.Sequence{N.Parallel{k, v}, remove(rest, k)}) : N.Category}
  {==}

def put(entries: N.Category, +key: N.Category, value: N.Category) -> N.Category:
  N.Sequence{N.Parallel{key, value}, remove(entries, key)}

law Laws.put:
  for entries: N.Category
  for +key: N.Category
  for value: N.Category
  {lookup(put(entries, key, value), key) == N.Pile{value} : N.Category}

def Laws.put(entries, key, value):
  Laws.lookup(key, value, remove(entries, key))
