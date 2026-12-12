import ../N.bend as N
import ../numbers/Natural.bend as Natural
import ../logic/Equality.bend as Equality
import ../algebra/Arithmetic.bend as A
import ../collections/Pair.bend as Pair
import ./Resources.bend as Resources
import ./Schedule.bend as Schedule

def diagonal(index: N.Category, x: N.Category, y: N.Category) -> N.Category:
  match index y:
    case N.Construct{} _: N.Parallel{x, y}
    case N.Tick{i} N.Construct{}: diagonal(i, N.Construct{}, N.Tick{x})
    case N.Tick{i} N.Tick{j}: diagonal(i, N.Tick{x}, j)
    case _ _: N.Refute{}

law Laws.diagonal:
  for i: N.Category
  for x: N.Category
  for y: N.Category
  {diagonal(N.Tick{i}, x, N.Tick{y}) == diagonal(i, N.Tick{x}, y) : N.Category}

def Laws.diagonal(i, x, y):
  {==}

def branch(index: N.Category, child: N.Category) -> N.Category:
  match index:
    case N.Construct{}: N.Pile{child}
    case N.Tick{N.Construct{}}: N.Tick{child}
    case N.Tick{N.Tick{N.Construct{}}}: diagonal(child, N.Construct{}, N.Construct{})
    case N.Tick{N.Tick{N.Tick{N.Construct{}}}}:
      +xy = diagonal(child, N.Construct{}, N.Construct{})
      N.Sequence{Pair.first(xy), Pair.second(xy)}
    case N.Tick{N.Tick{N.Tick{N.Tick{i}}}}: branch(i, N.Tick{child})
    case _: N.Refute{}

law Laws.branch:
  for i: N.Category
  for child: N.Category
  {branch(N.Tick{N.Tick{N.Tick{N.Tick{i}}}}, child) == branch(i, N.Tick{child}) : N.Category}

def Laws.branch(i, child):
  {==}

def root(index: N.Category) -> N.Category:
  match index:
    case N.Construct{}: N.Construct{}
    case N.Tick{N.Construct{}}: N.Refute{}
    case N.Tick{N.Tick{i}}: branch(i, N.Construct{})
    case _: N.Refute{}

law Laws.root:
  for i: N.Category
  {root(N.Tick{N.Tick{i}}) == branch(i, N.Construct{}) : N.Category}

def Laws.root(i):
  {==}

def unfold(depth: N.Category, node: N.Category) -> N.Category:
  match depth node:
    case N.Tick{d} N.Pile{i}: N.Pile{unfold(d, root(i))}
    case N.Tick{d} N.Tick{i}: N.Tick{unfold(d, root(i))}
    case N.Tick{+d} N.Parallel{i, j}: N.Parallel{unfold(d, root(i)), unfold(d, root(j))}
    case N.Tick{+d} N.Sequence{i, j}: N.Sequence{unfold(d, root(i)), unfold(d, root(j))}
    case _ _: node

law Laws.unfold:
  for +d: N.Category
  for i: N.Category
  for j: N.Category
  {unfold(N.Tick{d}, N.Parallel{i, j}) == N.Parallel{unfold(d, root(i)), unfold(d, root(j))} : N.Category}

def Laws.unfold(d, i, j):
  {==}

def category(+index: N.Category) -> N.Category:
  unfold(index, root(index))

law Laws.category:
  for +index: N.Category
  {category(index) == unfold(index, root(index)) : N.Category}

def Laws.category(index):
  {==}

def fund(~demand: N.Category -> N.Category, fuel: N.Category, +index: N.Category, +context: N.Category,
         +available: N.Category) -> N.Category:
  match fuel available:
    case N.Tick{rest} N.Parallel{_, _}:
      +order: N.Category = N.Parallel{index, N.Parallel{context, category(index)}}
      +left = Resources.spend(Schedule.price(~demand, order), available)
      tail = fund(~demand, rest, N.Tick{index}, context, left)
      Schedule.authorize(left, order, tail, available)
    case _ _: N.Parallel{N.Construct{}, available}

law Laws.fund:
  for ~demand: N.Category -> N.Category
  for fuel: N.Category
  for +index: N.Category
  for +context: N.Category
  for +available: N.Category
  {Schedule.audit(~demand, Pair.first(fund(~demand, fuel, index, context, available)), available) ==
   N.Pile{Pair.second(fund(~demand, fuel, index, context, available))} : N.Category}

def Laws.fund(demand, fuel, index, context, available):
  match fuel available:
    case N.Tick{+rest} N.Parallel{_, _}:
      +order: N.Category = N.Parallel{index, N.Parallel{context, category(index)}}
      +left = Resources.spend(Schedule.price(~demand, order), available)
      tail = fund(~demand, rest, N.Tick{index}, context, left)
      Schedule.Laws.authorize(~demand, left, order, tail, available, {==}, Laws.fund(~demand, rest, N.Tick{index}, context, left))
    case N.Construct{} _: {==}
    case N.Refute{} _: {==}
    case N.Pile{_} _: {==}
    case N.Parallel{_, _} _: {==}
    case N.Sequence{_, _} _: {==}
    case N.Tick{_} N.Construct{}: {==}
    case N.Tick{_} N.Refute{}: {==}
    case N.Tick{_} N.Pile{_}: {==}
    case N.Tick{_} N.Tick{_}: {==}
    case N.Tick{_} N.Sequence{_, _}: {==}

law Laws.traverse:
  for +n: N.Category
  for i: N.Category
  for +x: N.Category
  for y: N.Category
  for +valid: {Natural.natural(n) == N.Construct{} : N.Category}
  {diagonal(A.add(n, i), x, A.add(n, y)) == diagonal(i, A.add(n, x), y) : N.Category}

def Laws.traverse(n, i, x, y, valid):
  match n:
    case N.Construct{}: {==}
    case N.Tick{+k}:
      %Equality.Laws.symmetry(N.Tick{A.add(k, x)}, A.add(k, N.Tick{x}), A.Laws.shift(k, x, valid)) :
        {diagonal(A.add(k, i), N.Tick{x}, A.add(k, y)) == diagonal(i, _, y) : N.Category}
      Laws.traverse(k, i, N.Tick{x}, y, valid)
    case N.Refute{}: Equality.Laws.contradiction(N.Refute{}, diagonal(i, N.Refute{}, y), valid)
    case N.Pile{_}: Equality.Laws.contradiction(N.Refute{}, diagonal(i, N.Refute{}, y), valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Refute{}, diagonal(i, N.Refute{}, y), valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(N.Refute{}, diagonal(i, N.Refute{}, y), valid)

def row(height: N.Category, offset: N.Category) -> N.Category:
  match height:
    case N.Construct{}: offset
    case N.Tick{+h}: row(h, A.add(h, N.Tick{offset}))
    case _: N.Refute{}

law Laws.row:
  for +height: N.Category
  for +offset: N.Category
  for +valid: {Natural.natural(height) == N.Construct{} : N.Category}
  {diagonal(row(height, offset), N.Construct{}, N.Construct{}) ==
   diagonal(offset, N.Construct{}, height) : N.Category}

def Laws.row(height, offset, valid):
  match height:
    case N.Construct{}: {==}
    case N.Tick{+h}:
      %Equality.Laws.symmetry(
        diagonal(row(h, A.add(h, N.Tick{offset})), N.Construct{}, N.Construct{}),
        diagonal(A.add(h, N.Tick{offset}), N.Construct{}, h),
        Laws.row(h, A.add(h, N.Tick{offset}), valid)) :
        {_ == diagonal(offset, N.Construct{}, N.Tick{h}) : N.Category}
      %A.Laws.right_zero(h, valid) :
        {diagonal(A.add(h, N.Tick{offset}), N.Construct{}, _) == diagonal(offset, N.Construct{}, N.Tick{_}) : N.Category}
      Laws.traverse(h, N.Tick{offset}, N.Construct{}, N.Construct{}, valid)
    case N.Refute{}: Equality.Laws.contradiction(N.Refute{}, diagonal(offset, N.Construct{}, height), valid)
    case N.Pile{_}: Equality.Laws.contradiction(N.Refute{}, diagonal(offset, N.Construct{}, height), valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Refute{}, diagonal(offset, N.Construct{}, height), valid)
    case N.Sequence{_, _}: Equality.Laws.contradiction(N.Refute{}, diagonal(offset, N.Construct{}, height), valid)

law Laws.cover:
  for +x: N.Category
  for +y: N.Category
  for +vx: {Natural.natural(x) == N.Construct{} : N.Category}
  for vy: {Natural.natural(y) == N.Construct{} : N.Category}
  {diagonal(row(A.add(x, y), x), N.Construct{}, N.Construct{}) == N.Parallel{x, y} : N.Category}

def Laws.cover(x, y, vx, vy):
  %Equality.Laws.symmetry(
    diagonal(row(A.add(x, y), x), N.Construct{}, N.Construct{}),
    diagonal(x, N.Construct{}, A.add(x, y)), Laws.row(A.add(x, y), x, A.Laws.sum(x, y, vx, vy))) :
    {_ == N.Parallel{x, y} : N.Category}
  %A.Laws.right_zero(x, vx) :
    {diagonal(_, N.Construct{}, A.add(x, y)) == N.Parallel{_, y} : N.Category}
  Laws.traverse(x, N.Construct{}, N.Construct{}, y, vx)

law Laws.unary:
  for +d: N.Category
  for +i: N.Category
  {N.Parallel{unfold(N.Tick{d}, branch(N.Construct{}, i)), unfold(N.Tick{d}, branch(N.Tick{N.Construct{}}, i))} ==
   N.Parallel{N.Pile{unfold(d, root(i))}, N.Tick{unfold(d, root(i))}} : N.Category}

def Laws.unary(d, i):
  {==}

law Laws.binary:
  for +d: N.Category
  for +x: N.Category
  for +y: N.Category
  for vx: {Natural.natural(x) == N.Construct{} : N.Category}
  for vy: {Natural.natural(y) == N.Construct{} : N.Category}
  {N.Parallel{unfold(N.Tick{d}, branch(N.Tick{N.Tick{N.Construct{}}}, row(A.add(x, y), x))),
              unfold(N.Tick{d}, branch(N.Tick{N.Tick{N.Tick{N.Construct{}}}}, row(A.add(x, y), x)))} ==
   N.Parallel{N.Parallel{unfold(d, root(x)), unfold(d, root(y))},
              N.Sequence{unfold(d, root(x)), unfold(d, root(y))}} : N.Category}

def Laws.binary(d, x, y, vx, vy):
  %Laws.cover(x, y, vx, vy) :
    {N.Parallel{unfold(N.Tick{d}, branch(N.Tick{N.Tick{N.Construct{}}}, row(A.add(x, y), x))),
                unfold(N.Tick{d}, branch(N.Tick{N.Tick{N.Tick{N.Construct{}}}}, row(A.add(x, y), x)))} ==
     N.Parallel{unfold(N.Tick{d}, _), unfold(N.Tick{d}, N.Sequence{Pair.first(_), Pair.second(_)})} : N.Category}
  {==}

law Laws.advance:
  for ~demand: N.Category -> N.Category
  for rest: N.Category
  for +index: N.Category
  for context: N.Category
  for time: N.Category
  for space: N.Category
  for left: N.Category
  for free: N.Category
  for paid: {Resources.spend(Schedule.price(~demand, N.Parallel{index, N.Parallel{context, category(index)}}),
                             N.Parallel{time, space}) == N.Parallel{left, free} : N.Category}
  {fund(~demand, N.Tick{rest}, index, context, N.Parallel{time, space}) ==
   N.Parallel{N.Sequence{N.Parallel{index, N.Parallel{context, category(index)}},
                         Pair.first(fund(~demand, rest, N.Tick{index}, context, N.Parallel{left, free}))},
              Pair.second(fund(~demand, rest, N.Tick{index}, context, N.Parallel{left, free}))} : N.Category}

def Laws.advance(demand, rest, index, context, time, space, left, free, paid):
  %paid :
    {fund(~demand, N.Tick{rest}, index, context, N.Parallel{time, space}) ==
     Schedule.authorize(_, N.Parallel{index, N.Parallel{context, category(index)}},
                        fund(~demand, rest, N.Tick{index}, context, _), N.Parallel{time, space}) : N.Category}
  {==}

law Laws.leaves:
  for depth: N.Category
  for node: N.Category
  {N.Parallel{unfold(N.Construct{}, node),
              N.Parallel{unfold(depth, N.Construct{}), unfold(depth, N.Refute{})}} ==
   N.Parallel{node, N.Parallel{N.Construct{}, N.Refute{}}} : N.Category}

def Laws.leaves(depth, node):
  match depth:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}
