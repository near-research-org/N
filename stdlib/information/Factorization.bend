import ../N.bend as N
import ../algebra/Monoid.bend as Monoid
import ../collections/List.bend as Items
import ../collections/Pair.bend as Pair
import ./PrefixCode.bend as PrefixCode
import ../algebra/Arithmetic.bend as Arithmetic
import ../logic/AntiUnification.bend as AntiUnification
import ../logic/Boolean.bend as Boolean
import ../logic/Equality.bend as Equality

def work(body: N.Category) -> N.Category:
  match body:
    case N.Construct{}: N.Construct{}
    case N.Sequence{N.Parallel{_, _}, rest}: N.Tick{work(rest)}
    case N.Sequence{N.Pile{N.Parallel{index, _}}, rest}:
      N.Tick{N.Tick{Arithmetic.add(index, work(rest))}}
    case N.Sequence{N.Tick{N.Pile{N.Parallel{index, _}}}, rest}:
      N.Tick{N.Tick{N.Tick{Arithmetic.add(index, work(rest))}}}
    case _: N.Refute{}

law Laws.work:
  for i: N.Category
  for s: N.Category
  for rest: N.Category
  {work(N.Sequence{N.Pile{N.Parallel{N.Tick{i}, s}}, rest}) ==
   N.Tick{work(N.Sequence{N.Pile{N.Parallel{i, s}}, rest})} : N.Category}

def Laws.work(i, s, rest):
  {==}

def copies(body: N.Category, +columns: N.Category) -> N.Category:
  match body:
    case N.Construct{}: N.Construct{}
    case N.Sequence{N.Tick{N.Pile{+ref}}, rest}:
      left = AntiUnification.instance(N.Pile{ref}, columns, N.Construct{})
      right = AntiUnification.instance(N.Pile{ref}, columns, N.Refute{})
      Arithmetic.add(Items.length(left), Arithmetic.add(Items.length(right), copies(rest, columns)))
    case N.Sequence{_, rest}: copies(rest, columns)
    case _: N.Refute{}

law Laws.copies:
  for x: N.Category
  for y: N.Category
  for columns: N.Category
  {copies(N.Sequence{N.Tick{N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}}, N.Construct{}},
          N.Sequence{N.Parallel{x, y}, columns}) ==
   Arithmetic.add(Items.length(x), Arithmetic.add(Items.length(y), N.Construct{})) : N.Category}

def Laws.copies(x, y, columns):
  %AntiUnification.Laws.orient(x) :
    {copies(N.Sequence{N.Tick{N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}}, N.Construct{}},
            N.Sequence{N.Parallel{x, y}, columns}) ==
     Arithmetic.add(Items.length(_), Arithmetic.add(Items.length(y), N.Construct{})) : N.Category}
  %AntiUnification.Laws.orient(y) :
    {copies(N.Sequence{N.Tick{N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}}, N.Construct{}},
            N.Sequence{N.Parallel{x, y}, columns}) ==
     Arithmetic.add(Items.length(AntiUnification.orient(x, N.Construct{})),
                    Arithmetic.add(Items.length(_), N.Construct{})) : N.Category}
  {==}

def replay(arguments: N.Category, +root: N.Category, tail: N.Category) -> N.Category:
  match arguments:
    case N.Construct{}: N.Sequence{root, tail}
    case N.Sequence{+columns, rest}:
      left = AntiUnification.expand(root, columns, N.Construct{})
      right = AntiUnification.expand(root, columns, N.Refute{})
      replay(rest, left, N.Sequence{right, tail})
    case _: N.Refute{}

law Laws.replay:
  for root: N.Category
  for columns: N.Category
  for tail: N.Category
  {replay(N.Sequence{columns, N.Construct{}}, root, tail) ==
   N.Sequence{AntiUnification.expand(root, columns, N.Construct{}),
              N.Sequence{AntiUnification.expand(root, columns, N.Refute{}), tail}} : N.Category}

def Laws.replay(root, columns, tail):
  {==}

def verify(graph: N.Category, sources: N.Category) -> N.Category:
  match graph:
    case N.Parallel{+root, +arguments}:
      Boolean.choose(Equality.equal(replay(arguments, root, N.Construct{}), sources),
                     N.Parallel{root, arguments}, N.Refute{})
    case _: N.Refute{}

law Laws.verify:
  for +root: N.Category
  for +arguments: N.Category
  {verify(N.Parallel{root, arguments}, replay(arguments, root, N.Construct{})) ==
   N.Parallel{root, arguments} : N.Category}

def Laws.verify(root, arguments):
  %Equality.Laws.equal(replay(arguments, root, N.Construct{})) :
    {verify(N.Parallel{root, arguments}, replay(arguments, root, N.Construct{})) ==
     Boolean.choose(_, N.Parallel{root, arguments}, N.Refute{}) : N.Category}
  {==}

def expand(forest: N.Category) -> N.Category:
  match forest:
    case N.Construct{}: N.Construct{}
    case N.Sequence{N.Parallel{root, arguments}, rest}:
      Items.reverse_into(replay(arguments, root, N.Construct{}), expand(rest))
    case _: N.Refute{}

law Laws.expand:
  for source: N.Category
  for rest: N.Category
  {expand(N.Sequence{N.Parallel{source, N.Construct{}}, rest}) == N.Sequence{source, expand(rest)} : N.Category}

def Laws.expand(source, rest):
  {==}

def parameters(arguments: N.Category, +width: N.Category) -> N.Category:
  match arguments:
    case N.Construct{}: N.Tick{N.Construct{}}
    case N.Sequence{columns, rest}:
      N.Tick{Arithmetic.add(PrefixCode.arguments(columns, width), parameters(rest, width))}
    case _: N.Refute{}

law Laws.parameters:
  for columns: N.Category
  for rest: N.Category
  for width: N.Category
  {parameters(N.Sequence{columns, rest}, width) ==
   N.Tick{Arithmetic.add(PrefixCode.arguments(columns, width), parameters(rest, width))} : N.Category}

def Laws.parameters(columns, rest, width):
  {==}

def size(forest: N.Category, +width: N.Category) -> N.Category:
  match forest:
    case N.Construct{}: N.Tick{N.Construct{}}
    case N.Sequence{N.Parallel{root, arguments}, rest}:
      N.Tick{Arithmetic.add(PrefixCode.length(root, width), Arithmetic.add(parameters(arguments, width), size(rest, width)))}
    case _: N.Refute{}

law Laws.size:
  for source: N.Category
  for rest: N.Category
  for width: N.Category
  {size(N.Sequence{N.Parallel{source, N.Construct{}}, rest}, width) ==
   N.Tick{Arithmetic.add(PrefixCode.length(source, width), N.Tick{size(rest, width)})} : N.Category}

def Laws.size(source, rest, width):
  {==}

law Laws.replay_tail:
  for arguments: N.Category
  for +root: N.Category
  for tail: N.Category
  for +suffix: N.Category
  for +valid: {Monoid.monoid(arguments) == N.Construct{} : N.Category}
  {Items.reverse_into(replay(arguments, root, tail), suffix) ==
   Items.reverse_into(tail, Items.reverse_into(replay(arguments, root, N.Construct{}), suffix)) : N.Category}

def Laws.replay_tail(arguments, root, tail, suffix, valid):
  match arguments:
    case N.Construct{}: {==}
    case N.Sequence{+columns, +rest}:
      +left = AntiUnification.expand(root, columns, N.Construct{})
      +right = AntiUnification.expand(root, columns, N.Refute{})
      %Equality.Laws.symmetry(
        Items.reverse_into(replay(rest, left, N.Sequence{right, N.Construct{}}), suffix),
        N.Sequence{right, Items.reverse_into(replay(rest, left, N.Construct{}), suffix)},
        Laws.replay_tail(rest, left, N.Sequence{right, N.Construct{}}, suffix, valid)) :
        {Items.reverse_into(replay(arguments, root, tail), suffix) == Items.reverse_into(tail, _) : N.Category}
      Laws.replay_tail(rest, left, N.Sequence{right, tail}, suffix, valid)
    case N.Refute{}: Equality.Laws.contradiction(Items.reverse_into(N.Refute{}, suffix), Items.reverse_into(tail, N.Refute{}), valid)
    case N.Tick{_}: Equality.Laws.contradiction(Items.reverse_into(N.Refute{}, suffix), Items.reverse_into(tail, N.Refute{}), valid)
    case N.Pile{_}: Equality.Laws.contradiction(Items.reverse_into(N.Refute{}, suffix), Items.reverse_into(tail, N.Refute{}), valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(Items.reverse_into(N.Refute{}, suffix), Items.reverse_into(tail, N.Refute{}), valid)

def pull(forest: N.Category) -> N.Category:
  match forest:
    case N.Sequence{N.Parallel{root, N.Construct{}}, rest}:
      N.Parallel{root, rest}
    case N.Sequence{N.Parallel{+root, N.Sequence{+columns, more}}, rest}:
      source = AntiUnification.expand(root, columns, N.Refute{})
      shared = AntiUnification.expand(root, columns, N.Construct{})
      N.Parallel{source, N.Sequence{N.Parallel{shared, more}, rest}}
    case _: N.Refute{}

law Laws.pull:
  for +root: N.Category
  for arguments: N.Category
  for rest: N.Category
  for +valid: {Monoid.monoid(arguments) == N.Construct{} : N.Category}
  {expand(N.Sequence{N.Parallel{root, arguments}, rest}) ==
   N.Sequence{Pair.first(pull(N.Sequence{N.Parallel{root, arguments}, rest})),
              expand(Pair.second(pull(N.Sequence{N.Parallel{root, arguments}, rest})))} : N.Category}

def Laws.pull(root, arguments, rest, valid):
  match arguments:
    case N.Construct{}: {==}
    case N.Sequence{+columns, more}:
      Laws.replay_tail(more, AntiUnification.expand(root, columns, N.Construct{}),
        N.Sequence{AntiUnification.expand(root, columns, N.Refute{}), N.Construct{}}, expand(rest), valid)
    case N.Refute{}: Equality.Laws.contradiction(N.Refute{}, N.Sequence{N.Refute{}, N.Refute{}}, valid)
    case N.Tick{_}: Equality.Laws.contradiction(N.Refute{}, N.Sequence{N.Refute{}, N.Refute{}}, valid)
    case N.Pile{_}: Equality.Laws.contradiction(N.Refute{}, N.Sequence{N.Refute{}, N.Refute{}}, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Refute{}, N.Sequence{N.Refute{}, N.Refute{}}, valid)
