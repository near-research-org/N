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

law Laws.skip:
  for flag: N.Category
  for +key: N.Category
  for +query: N.Category
  for +stored: N.Category
  for value: N.Category
  for rest: N.Category
  for distinct: {Equality.equal(query, key) == N.Refute{} : N.Category}
  for removed: {flag == N.Construct{} : N.Category} -> {key == stored : N.Category}
  {lookup(Boolean.choose(flag, rest, N.Sequence{N.Parallel{stored, value}, rest}), query) ==
   Boolean.choose(Equality.equal(query, stored), N.Pile{value}, lookup(rest, query)) : N.Category}

def Laws.skip(flag, key, query, stored, value, rest, distinct, removed):
  match flag:
    case N.Construct{}:
      %removed({==}) : {lookup(rest, query) == Boolean.choose(Equality.equal(query, _), N.Pile{value}, lookup(rest, query)) : N.Category}
      %Equality.Laws.symmetry(Equality.equal(query, key), N.Refute{}, distinct) :
        {lookup(rest, query) == Boolean.choose(_, N.Pile{value}, lookup(rest, query)) : N.Category}
      {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.remove_other:
  for +entries: N.Category
  for +key: N.Category
  for +query: N.Category
  for +distinct: {Equality.equal(query, key) == N.Refute{} : N.Category}
  {lookup(remove(entries, key), query) == lookup(entries, query) : N.Category}

def Laws.remove_other(entries, key, query, distinct):
  match entries:
    case N.Sequence{N.Parallel{+stored, value}, +rest}:
      %Laws.remove_other(rest, key, query, distinct) :
        {lookup(remove(entries, key), query) == Boolean.choose(Equality.equal(query, stored), N.Pile{value}, _) : N.Category}
      Laws.skip(Equality.equal(key, stored), key, query, stored, value, remove(rest, key),
                distinct, same => Equality.Laws.reflect(key, stored, same))
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{N.Construct{}, _}: {==}
    case N.Sequence{N.Refute{}, _}: {==}
    case N.Sequence{N.Tick{_}, _}: {==}
    case N.Sequence{N.Pile{_}, _}: {==}
    case N.Sequence{N.Sequence{_, _}, _}: {==}

law Laws.put_other:
  for entries: N.Category
  for +key: N.Category
  for value: N.Category
  for +query: N.Category
  for +distinct: {Equality.equal(query, key) == N.Refute{} : N.Category}
  {lookup(put(entries, key, value), query) == lookup(entries, query) : N.Category}

def Laws.put_other(entries, key, value, query, distinct):
  %Equality.Laws.symmetry(Equality.equal(query, key), N.Refute{}, distinct) :
    {Boolean.choose(_, N.Pile{value}, lookup(remove(entries, key), query)) == lookup(entries, query) : N.Category}
  Laws.remove_other(entries, key, query, distinct)

law Laws.empty:
  for key: N.Category
  {N.Parallel{lookup(N.Construct{}, key), remove(N.Construct{}, key)} ==
   N.Parallel{N.Refute{}, N.Construct{}} : N.Category}

def Laws.empty(key):
  {==}

law Laws.put_entries:
  for entries: N.Category
  for key: N.Category
  for value: N.Category
  {put(entries, key, value) ==
   N.Sequence{N.Parallel{key, value}, remove(entries, key)} : N.Category}

def Laws.put_entries(entries, key, value):
  {==}

law Laws.lookup_next:
  for key: N.Category
  for value: N.Category
  for rest: N.Category
  for query: N.Category
  for distinct: {Equality.equal(query, key) == N.Refute{} : N.Category}
  {lookup(N.Sequence{N.Parallel{key, value}, rest}, query) ==
   lookup(rest, query) : N.Category}

def Laws.lookup_next(key, value, rest, query, distinct):
  %distinct :
    {lookup(N.Sequence{N.Parallel{key, value}, rest}, query) ==
     Boolean.choose(_, N.Pile{value}, lookup(rest, query)) : N.Category}
  {==}

law Laws.remove_next:
  for key: N.Category
  for value: N.Category
  for rest: N.Category
  for query: N.Category
  for distinct: {Equality.equal(query, key) == N.Refute{} : N.Category}
  {remove(N.Sequence{N.Parallel{key, value}, rest}, query) ==
   N.Sequence{N.Parallel{key, value}, remove(rest, query)} : N.Category}

def Laws.remove_next(key, value, rest, query, distinct):
  %distinct :
    {remove(N.Sequence{N.Parallel{key, value}, rest}, query) ==
     Boolean.choose(_, remove(rest, query), N.Sequence{N.Parallel{key, value}, remove(rest, query)}) : N.Category}
  {==}

law Laws.filter_key:
  for flag: N.Category
  for key: N.Category
  for stored: N.Category
  for value: N.Category
  for rest: N.Category
  for test: {flag == Equality.equal(key, stored) : N.Category}
  for absent: {lookup(rest, key) == N.Refute{} : N.Category}
  {lookup(Boolean.choose(flag, rest, N.Sequence{N.Parallel{stored, value}, rest}), key) == N.Refute{} : N.Category}

def Laws.filter_key(flag, key, stored, value, rest, test, absent):
  match flag:
    case N.Construct{}: absent
    case N.Refute{}:
      %test : {Boolean.choose(_, N.Pile{value}, lookup(rest, key)) == N.Refute{} : N.Category}
      absent
    case N.Tick{_}:
      %test : {Boolean.choose(_, N.Pile{value}, lookup(rest, key)) == N.Refute{} : N.Category}
      absent
    case N.Pile{_}:
      %test : {Boolean.choose(_, N.Pile{value}, lookup(rest, key)) == N.Refute{} : N.Category}
      absent
    case N.Sequence{_, _}:
      %test : {Boolean.choose(_, N.Pile{value}, lookup(rest, key)) == N.Refute{} : N.Category}
      absent
    case N.Parallel{_, _}:
      %test : {Boolean.choose(_, N.Pile{value}, lookup(rest, key)) == N.Refute{} : N.Category}
      absent

law Laws.remove_absent:
  for entries: N.Category
  for +key: N.Category
  {lookup(remove(entries, key), key) == N.Refute{} : N.Category}

def Laws.remove_absent(entries, key):
  match entries:
    case N.Sequence{N.Parallel{+stored, value}, +rest}:
      Laws.filter_key(Equality.equal(key, stored), key, stored, value, remove(rest, key), {==}, Laws.remove_absent(rest, key))
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Pile{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{N.Construct{}, _}: {==}
    case N.Sequence{N.Refute{}, _}: {==}
    case N.Sequence{N.Tick{_}, _}: {==}
    case N.Sequence{N.Pile{_}, _}: {==}
    case N.Sequence{N.Sequence{_, _}, _}: {==}
