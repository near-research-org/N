import ../N.bend as N
import ../collections/Pair.bend as Pair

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
  {category(N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{N.Construct{}}}}}}) ==
   N.Sequence{N.Construct{}, N.Construct{}} : N.Category}

def Laws.category():
  {==}
