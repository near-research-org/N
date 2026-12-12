import ../N.bend as N
import ./Boolean.bend as Boolean

def equal(a: N.Category, b: N.Category) -> N.Category:
  match a b:
    case N.Construct{} N.Construct{}: N.Construct{}
    case N.Refute{} N.Refute{}: N.Construct{}
    case N.Tick{x} N.Tick{y}: equal(x, y)
    case N.Pile{x} N.Pile{y}: equal(x, y)
    case N.Parallel{a0, a1} N.Parallel{b0, b1}:
      Boolean.both(equal(a0, b0), equal(a1, b1))
    case N.Sequence{a0, a1} N.Sequence{b0, b1}:
      Boolean.both(equal(a0, b0), equal(a1, b1))
    case _ _: N.Refute{}

law Laws.equal:
  for x: N.Category
  {equal(x, x) == N.Construct{} : N.Category}

def Laws.equal(x):
  match x:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{y}: Laws.equal(y)
    case N.Tick{y}: Laws.equal(y)
    case N.Parallel{a, b}:
      %Laws.equal(a) : {equal(x, x) == Boolean.both(_, N.Construct{}) : N.Category}
      %Laws.equal(b) : {equal(x, x) == Boolean.both(equal(a, a), _) : N.Category}
      {==}
    case N.Sequence{a, b}:
      %Laws.equal(a) : {equal(x, x) == Boolean.both(_, N.Construct{}) : N.Category}
      %Laws.equal(b) : {equal(x, x) == Boolean.both(equal(a, a), _) : N.Category}
      {==}

law Laws.equal_symmetric:
  for a: N.Category
  for b: N.Category
  {equal(a, b) == equal(b, a) : N.Category}

def Laws.equal_symmetric(a, b):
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
    case N.Pile{x} N.Pile{y}: Laws.equal_symmetric(x, y)
    case N.Pile{_} N.Tick{_}: {==}
    case N.Pile{_} N.Parallel{_, _}: {==}
    case N.Pile{_} N.Sequence{_, _}: {==}
    case N.Tick{_} N.Construct{}: {==}
    case N.Tick{_} N.Refute{}: {==}
    case N.Tick{_} N.Pile{_}: {==}
    case N.Tick{x} N.Tick{y}: Laws.equal_symmetric(x, y)
    case N.Tick{_} N.Parallel{_, _}: {==}
    case N.Tick{_} N.Sequence{_, _}: {==}
    case N.Parallel{_, _} N.Construct{}: {==}
    case N.Parallel{_, _} N.Refute{}: {==}
    case N.Parallel{_, _} N.Pile{_}: {==}
    case N.Parallel{_, _} N.Tick{_}: {==}
    case N.Parallel{a0, a1} N.Parallel{b0, b1}:
      %Laws.equal_symmetric(a0, b0) : {equal(a, b) == Boolean.both(_, equal(b1, a1)) : N.Category}
      %Laws.equal_symmetric(a1, b1) : {equal(a, b) == Boolean.both(equal(a0, b0), _) : N.Category}
      {==}
    case N.Parallel{_, _} N.Sequence{_, _}: {==}
    case N.Sequence{_, _} N.Construct{}: {==}
    case N.Sequence{_, _} N.Refute{}: {==}
    case N.Sequence{_, _} N.Pile{_}: {==}
    case N.Sequence{_, _} N.Tick{_}: {==}
    case N.Sequence{_, _} N.Parallel{_, _}: {==}
    case N.Sequence{a0, a1} N.Sequence{b0, b1}:
      %Laws.equal_symmetric(a0, b0) : {equal(a, b) == Boolean.both(_, equal(b1, a1)) : N.Category}
      %Laws.equal_symmetric(a1, b1) : {equal(a, b) == Boolean.both(equal(a0, b0), _) : N.Category}
      {==}

law Laws.symmetry:
  for -a: N.Category
  for -b: N.Category
  for proof: {a == b : N.Category}
  {b == a : N.Category}

def Laws.symmetry(a, b, proof):
  %proof : {_ == a : N.Category}
  {==}

law Laws.contradiction:
  for -a: N.Category
  for -b: N.Category
  for impossible: {N.Refute{} == N.Construct{} : N.Category}
  {a == b : N.Category}

def Laws.contradiction(a, b, impossible):
  %impossible : {a == Boolean.choose(_, b, a) : N.Category}
  {==}

law Laws.reflect:
  for +a: N.Category
  for +b: N.Category
  for +same: {equal(a, b) == N.Construct{} : N.Category}
  {a == b : N.Category}

def Laws.reflect(a, b, same):
  match a b:
    case N.Construct{} N.Construct{}: {==}
    case N.Construct{} N.Refute{}: Laws.contradiction(a, b, same)
    case N.Construct{} N.Tick{+y}: Laws.contradiction(a, b, same)
    case N.Construct{} N.Pile{+y}: Laws.contradiction(a, b, same)
    case N.Construct{} N.Parallel{+y0, +y1}: Laws.contradiction(a, b, same)
    case N.Construct{} N.Sequence{+y0, +y1}: Laws.contradiction(a, b, same)
    case N.Refute{} N.Construct{}: Laws.contradiction(a, b, same)
    case N.Refute{} N.Refute{}: {==}
    case N.Refute{} N.Tick{+y}: Laws.contradiction(a, b, same)
    case N.Refute{} N.Pile{+y}: Laws.contradiction(a, b, same)
    case N.Refute{} N.Parallel{+y0, +y1}: Laws.contradiction(a, b, same)
    case N.Refute{} N.Sequence{+y0, +y1}: Laws.contradiction(a, b, same)
    case N.Tick{+x} N.Construct{}: Laws.contradiction(a, b, same)
    case N.Tick{+x} N.Refute{}: Laws.contradiction(a, b, same)
    case N.Tick{+x} N.Tick{+y}:
      %Laws.reflect(x, y, same) : {a == N.Tick{_} : N.Category}
      {==}
    case N.Tick{+x} N.Pile{+y}: Laws.contradiction(a, b, same)
    case N.Tick{+x} N.Parallel{+y0, +y1}: Laws.contradiction(a, b, same)
    case N.Tick{+x} N.Sequence{+y0, +y1}: Laws.contradiction(a, b, same)
    case N.Pile{+x} N.Construct{}: Laws.contradiction(a, b, same)
    case N.Pile{+x} N.Refute{}: Laws.contradiction(a, b, same)
    case N.Pile{+x} N.Tick{+y}: Laws.contradiction(a, b, same)
    case N.Pile{+x} N.Pile{+y}:
      %Laws.reflect(x, y, same) : {a == N.Pile{_} : N.Category}
      {==}
    case N.Pile{+x} N.Parallel{+y0, +y1}: Laws.contradiction(a, b, same)
    case N.Pile{+x} N.Sequence{+y0, +y1}: Laws.contradiction(a, b, same)
    case N.Parallel{+x0, +x1} N.Construct{}: Laws.contradiction(a, b, same)
    case N.Parallel{+x0, +x1} N.Refute{}: Laws.contradiction(a, b, same)
    case N.Parallel{+x0, +x1} N.Tick{+y}: Laws.contradiction(a, b, same)
    case N.Parallel{+x0, +x1} N.Pile{+y}: Laws.contradiction(a, b, same)
    case N.Parallel{+x0, +x1} N.Parallel{+y0, +y1}:
      %Laws.reflect(x0, y0, Boolean.Laws.left(equal(x0, y0), equal(x1, y1), same)) :
        {a == N.Parallel{_, y1} : N.Category}
      %Laws.reflect(x1, y1, Boolean.Laws.right(equal(x0, y0), equal(x1, y1), same)) :
        {a == N.Parallel{x0, _} : N.Category}
      {==}
    case N.Parallel{+x0, +x1} N.Sequence{+y0, +y1}: Laws.contradiction(a, b, same)
    case N.Sequence{+x0, +x1} N.Construct{}: Laws.contradiction(a, b, same)
    case N.Sequence{+x0, +x1} N.Refute{}: Laws.contradiction(a, b, same)
    case N.Sequence{+x0, +x1} N.Tick{+y}: Laws.contradiction(a, b, same)
    case N.Sequence{+x0, +x1} N.Pile{+y}: Laws.contradiction(a, b, same)
    case N.Sequence{+x0, +x1} N.Parallel{+y0, +y1}: Laws.contradiction(a, b, same)
    case N.Sequence{+x0, +x1} N.Sequence{+y0, +y1}:
      %Laws.reflect(x0, y0, Boolean.Laws.left(equal(x0, y0), equal(x1, y1), same)) :
        {a == N.Sequence{_, y1} : N.Category}
      %Laws.reflect(x1, y1, Boolean.Laws.right(equal(x0, y0), equal(x1, y1), same)) :
        {a == N.Sequence{x0, _} : N.Category}
      {==}

law Laws.equal_boolean:
  for a: N.Category
  for b: N.Category
  {equal(a, b) == Boolean.choose(equal(a, b), N.Construct{}, N.Refute{}) : N.Category}

def Laws.equal_boolean(a, b):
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
    case N.Pile{x} N.Pile{y}: Laws.equal_boolean(x, y)
    case N.Pile{_} N.Tick{_}: {==}
    case N.Pile{_} N.Parallel{_, _}: {==}
    case N.Pile{_} N.Sequence{_, _}: {==}
    case N.Tick{_} N.Construct{}: {==}
    case N.Tick{_} N.Refute{}: {==}
    case N.Tick{_} N.Pile{_}: {==}
    case N.Tick{x} N.Tick{y}: Laws.equal_boolean(x, y)
    case N.Tick{_} N.Parallel{_, _}: {==}
    case N.Tick{_} N.Sequence{_, _}: {==}
    case N.Parallel{_, _} N.Construct{}: {==}
    case N.Parallel{_, _} N.Refute{}: {==}
    case N.Parallel{_, _} N.Pile{_}: {==}
    case N.Parallel{_, _} N.Tick{_}: {==}
    case N.Parallel{a0, a1} N.Parallel{b0, b1}:
      Boolean.Laws.both_boolean(equal(a0, b0), equal(a1, b1))
    case N.Parallel{_, _} N.Sequence{_, _}: {==}
    case N.Sequence{_, _} N.Construct{}: {==}
    case N.Sequence{_, _} N.Refute{}: {==}
    case N.Sequence{_, _} N.Pile{_}: {==}
    case N.Sequence{_, _} N.Tick{_}: {==}
    case N.Sequence{_, _} N.Parallel{_, _}: {==}
    case N.Sequence{a0, a1} N.Sequence{b0, b1}:
      Boolean.Laws.both_boolean(equal(a0, b0), equal(a1, b1))

law Laws.distinct:
  for +a: N.Category
  for +b: N.Category
  for different: {a == b : N.Category} -> {N.Refute{} == N.Construct{} : N.Category}
  {equal(a, b) == N.Refute{} : N.Category}

def Laws.distinct(a, b, different):
  %Boolean.Laws.rejection(equal(a, b), same => different(Laws.reflect(a, b, same))) :
    {equal(a, b) == _ : N.Category}
  Laws.equal_boolean(a, b)

law Laws.transitive:
  for -a: N.Category
  for -b: N.Category
  for -c: N.Category
  for first: {a == b : N.Category}
  for second: {b == c : N.Category}
  {a == c : N.Category}

def Laws.transitive(a, b, c, first, second):
  %second : {a == _ : N.Category}
  first

law Laws.map4:
  for -f: N.Category -> N.Category -> N.Category -> N.Category -> N.Category
  for -a: N.Category
  for -b: N.Category
  for -c: N.Category
  for -d: N.Category
  for -w: N.Category
  for -x: N.Category
  for -y: N.Category
  for -z: N.Category
  for first: {a == w : N.Category}
  for second: {b == x : N.Category}
  for third: {c == y : N.Category}
  for fourth: {d == z : N.Category}
  {f(a, b, c, d) == f(w, x, y, z) : N.Category}

def Laws.map4(f, a, b, c, d, w, x, y, z, first, second, third, fourth):
  %first : {f(a, b, c, d) == f(_, x, y, z) : N.Category}
  %second : {f(a, b, c, d) == f(a, _, y, z) : N.Category}
  %third : {f(a, b, c, d) == f(a, b, _, z) : N.Category}
  %fourth : {f(a, b, c, d) == f(a, b, c, _) : N.Category}
  {==}
