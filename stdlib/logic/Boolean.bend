import ../N.bend as N

def both(left: N.Category, right: N.Category) -> N.Category:
  match left right:
    case N.Construct{} N.Construct{}:
      N.Construct{}
    case _ _:
      N.Refute{}

law Laws.both:
  for left: N.Category
  for right: N.Category
  {both(left, right) == both(right, left) : N.Category}

def Laws.both(left, right):
  match left right:
    case N.Construct{} N.Construct{}: {==}
    case N.Construct{} N.Refute{}: {==}
    case N.Construct{} N.Pile{_}: {==}
    case N.Construct{} N.Tick{_}: {==}
    case N.Construct{} N.Parallel{_, _}: {==}
    case N.Construct{} N.Sequence{_, _}: {==}
    case N.Refute{} N.Construct{}: {==}
    case N.Refute{} N.Refute{}: {==}
    case N.Refute{} N.Pile{_}: {==}
    case N.Refute{} N.Tick{_}: {==}
    case N.Refute{} N.Parallel{_, _}: {==}
    case N.Refute{} N.Sequence{_, _}: {==}
    case N.Pile{_} N.Construct{}: {==}
    case N.Pile{_} N.Refute{}: {==}
    case N.Pile{_} N.Pile{_}: {==}
    case N.Pile{_} N.Tick{_}: {==}
    case N.Pile{_} N.Parallel{_, _}: {==}
    case N.Pile{_} N.Sequence{_, _}: {==}
    case N.Tick{_} N.Construct{}: {==}
    case N.Tick{_} N.Refute{}: {==}
    case N.Tick{_} N.Pile{_}: {==}
    case N.Tick{_} N.Tick{_}: {==}
    case N.Tick{_} N.Parallel{_, _}: {==}
    case N.Tick{_} N.Sequence{_, _}: {==}
    case N.Parallel{_, _} N.Construct{}: {==}
    case N.Parallel{_, _} N.Refute{}: {==}
    case N.Parallel{_, _} N.Pile{_}: {==}
    case N.Parallel{_, _} N.Tick{_}: {==}
    case N.Parallel{_, _} N.Parallel{_, _}: {==}
    case N.Parallel{_, _} N.Sequence{_, _}: {==}
    case N.Sequence{_, _} N.Construct{}: {==}
    case N.Sequence{_, _} N.Refute{}: {==}
    case N.Sequence{_, _} N.Pile{_}: {==}
    case N.Sequence{_, _} N.Tick{_}: {==}
    case N.Sequence{_, _} N.Parallel{_, _}: {==}
    case N.Sequence{_, _} N.Sequence{_, _}: {==}

def either(left: N.Category, right: N.Category) -> N.Category:
  match left right:
    case N.Construct{} _: N.Construct{}
    case _ N.Construct{}: N.Construct{}
    case _ _: N.Refute{}

law Laws.either:
  {N.Parallel{either(N.Refute{}, N.Refute{}), either(N.Refute{}, N.Construct{})} ==
   N.Parallel{N.Refute{}, N.Construct{}} : N.Category}

def Laws.either():
  {==}

def choose(test: N.Category, yes: N.Category, no: N.Category) -> N.Category:
  match test:
    case N.Construct{}: yes
    case _: no

law Laws.choose:
  for a: N.Category
  for b: N.Category
  {N.Parallel{choose(N.Construct{}, a, b), choose(N.Refute{}, a, b)} ==
   N.Parallel{a, b} : N.Category}

def Laws.choose(a, b):
  {==}

law Laws.idempotent:
  for test: N.Category
  for x: N.Category
  {choose(test, x, x) == x : N.Category}

def Laws.idempotent(test, x):
  match test:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.choice:
  for -property: N.Category -> N.Category
  for flag: N.Category
  for -yes: N.Category
  for -no: N.Category
  for accepted: {flag == N.Construct{} : N.Category} -> {property(yes) == N.Construct{} : N.Category}
  for rejected: {property(no) == N.Construct{} : N.Category}
  {property(choose(flag, yes, no)) == N.Construct{} : N.Category}

def Laws.choice(property, flag, yes, no, accepted, rejected):
  match flag:
    case N.Construct{}: accepted({==})
    case N.Refute{}: rejected
    case N.Pile{_}: rejected
    case N.Tick{_}: rejected
    case N.Parallel{_, _}: rejected
    case N.Sequence{_, _}: rejected

law Laws.left:
  for a: N.Category
  for b: N.Category
  for valid: {both(a, b) == N.Construct{} : N.Category}
  {a == N.Construct{} : N.Category}

def Laws.left(a, b, valid):
  match a:
    case N.Construct{}: {==}
    case N.Refute{}: valid
    case N.Pile{_}:
      %valid : {a == choose(_, N.Construct{}, a) : N.Category}
      {==}
    case N.Tick{_}:
      %valid : {a == choose(_, N.Construct{}, a) : N.Category}
      {==}
    case N.Parallel{_, _}:
      %valid : {a == choose(_, N.Construct{}, a) : N.Category}
      {==}
    case N.Sequence{_, _}:
      %valid : {a == choose(_, N.Construct{}, a) : N.Category}
      {==}

law Laws.right:
  for +a: N.Category
  for +b: N.Category
  for valid: {both(a, b) == N.Construct{} : N.Category}
  {b == N.Construct{} : N.Category}

def Laws.right(a, b, valid):
  Laws.left(b, a, %Laws.both(a, b) : {_ == N.Construct{} : N.Category}; valid)

law Laws.conjunction:
  for a: N.Category
  for b: N.Category
  {both(a, b) == choose(a, choose(b, N.Construct{}, N.Refute{}), N.Refute{}) : N.Category}

def Laws.conjunction(a, b):
  match a:
    case N.Construct{}:
      match b:
        case N.Construct{}: {==}
        case N.Refute{}: {==}
        case N.Pile{_}: {==}
        case N.Tick{_}: {==}
        case N.Parallel{_, _}: {==}
        case N.Sequence{_, _}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.disjunction:
  for a: N.Category
  for b: N.Category
  {either(a, b) == choose(a, N.Construct{}, choose(b, N.Construct{}, N.Refute{})) : N.Category}

def Laws.disjunction(a, b):
  match a b:
    case N.Construct{} N.Construct{}: {==}
    case N.Construct{} N.Refute{}: {==}
    case N.Construct{} N.Pile{_}: {==}
    case N.Construct{} N.Tick{_}: {==}
    case N.Construct{} N.Parallel{_, _}: {==}
    case N.Construct{} N.Sequence{_, _}: {==}
    case N.Refute{} N.Construct{}: {==}
    case N.Refute{} N.Refute{}: {==}
    case N.Refute{} N.Pile{_}: {==}
    case N.Refute{} N.Tick{_}: {==}
    case N.Refute{} N.Parallel{_, _}: {==}
    case N.Refute{} N.Sequence{_, _}: {==}
    case N.Pile{_} N.Construct{}: {==}
    case N.Pile{_} N.Refute{}: {==}
    case N.Pile{_} N.Pile{_}: {==}
    case N.Pile{_} N.Tick{_}: {==}
    case N.Pile{_} N.Parallel{_, _}: {==}
    case N.Pile{_} N.Sequence{_, _}: {==}
    case N.Tick{_} N.Construct{}: {==}
    case N.Tick{_} N.Refute{}: {==}
    case N.Tick{_} N.Pile{_}: {==}
    case N.Tick{_} N.Tick{_}: {==}
    case N.Tick{_} N.Parallel{_, _}: {==}
    case N.Tick{_} N.Sequence{_, _}: {==}
    case N.Parallel{_, _} N.Construct{}: {==}
    case N.Parallel{_, _} N.Refute{}: {==}
    case N.Parallel{_, _} N.Pile{_}: {==}
    case N.Parallel{_, _} N.Tick{_}: {==}
    case N.Parallel{_, _} N.Parallel{_, _}: {==}
    case N.Parallel{_, _} N.Sequence{_, _}: {==}
    case N.Sequence{_, _} N.Construct{}: {==}
    case N.Sequence{_, _} N.Refute{}: {==}
    case N.Sequence{_, _} N.Pile{_}: {==}
    case N.Sequence{_, _} N.Tick{_}: {==}
    case N.Sequence{_, _} N.Parallel{_, _}: {==}
    case N.Sequence{_, _} N.Sequence{_, _}: {==}

law Laws.both_boolean:
  for a: N.Category
  for b: N.Category
  {both(a, b) == choose(both(a, b), N.Construct{}, N.Refute{}) : N.Category}

def Laws.both_boolean(a, b):
  match a:
    case N.Construct{}:
      match b:
        case N.Construct{}: {==}
        case N.Refute{}: {==}
        case N.Pile{_}: {==}
        case N.Tick{_}: {==}
        case N.Parallel{_, _}: {==}
        case N.Sequence{_, _}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.rejection:
  for flag: N.Category
  for reject: {flag == N.Construct{} : N.Category} -> {N.Refute{} == N.Construct{} : N.Category}
  {choose(flag, N.Construct{}, N.Refute{}) == N.Refute{} : N.Category}

def Laws.rejection(flag, reject):
  match flag:
    case N.Construct{}:
      %reject({==}) : {_ == N.Refute{} : N.Category}
      {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.eliminate:
  for -property: N.Category -> N.Category
  for -result: N.Category
  for flag: N.Category
  for -yes: N.Category
  for -no: N.Category
  for accepted: {flag == N.Construct{} : N.Category} -> {property(yes) == N.Construct{} : N.Category} -> {result == N.Construct{} : N.Category}
  for rejected: {property(no) == N.Construct{} : N.Category} -> {result == N.Construct{} : N.Category}
  for holds: {property(choose(flag, yes, no)) == N.Construct{} : N.Category}
  {result == N.Construct{} : N.Category}

def Laws.eliminate(property, result, flag, yes, no, accepted, rejected, holds):
  match flag:
    case N.Construct{}: accepted({==}, holds)
    case N.Refute{}: rejected(holds)
    case N.Pile{_}: rejected(holds)
    case N.Tick{_}: rejected(holds)
    case N.Parallel{_, _}: rejected(holds)
    case N.Sequence{_, _}: rejected(holds)
