import ../N.bend as N
import ../algebra/Monoid.bend as Monoid
import ../collections/List.bend as Items
import ../logic/AntiUnification.bend as AU
import ../logic/Boolean.bend as Boolean
import ../logic/Equality.bend as Equality

def fragment(part: N.Category) -> N.Category:
  match part:
    case N.Pile{_}: N.Sequence{N.Tick{part}, N.Construct{}}
    case _: part

law Laws.fragment:
  for p: N.Category
  {fragment(N.Pile{p}) == N.Sequence{N.Tick{N.Pile{p}}, N.Construct{}} : N.Category}

def Laws.fragment(p):
  {==}

def fragments(parts: N.Category) -> N.Category:
  match parts:
    case N.Construct{}: N.Construct{}
    case N.Sequence{part, rest}: N.Sequence{fragment(part), fragments(rest)}
    case _: N.Refute{}

law Laws.fragments:
  for p: N.Category
  for rest: N.Category
  {fragments(N.Sequence{N.Pile{p}, rest}) ==
   N.Sequence{N.Sequence{N.Tick{N.Pile{p}}, N.Construct{}}, fragments(rest)} : N.Category}

def Laws.fragments(p, rest):
  {==}

def expand(body: N.Category, +columns: N.Category, +side: N.Category) -> N.Category:
  match body:
    case N.Construct{}: N.Construct{}
    case N.Sequence{N.Tick{N.Pile{ref}}, rest}:
      Monoid.combine(AU.instance(N.Pile{ref}, columns, side), expand(rest, columns, side))
    case N.Sequence{N.Parallel{x, y}, rest}:
      N.Sequence{N.Parallel{x, y}, expand(rest, columns, side)}
    case _: N.Refute{}

law Laws.expand:
  for x: N.Category
  for y: N.Category
  for tail: N.Category
  for columns: N.Category
  for side: N.Category
  {expand(N.Sequence{N.Parallel{x, y}, tail}, columns, side) ==
   N.Sequence{N.Parallel{x, y}, expand(tail, columns, side)} : N.Category}

def Laws.expand(x, y, tail, columns, side):
  {==}

def verify(proposal: N.Category, separator: N.Category, left: N.Category, right: N.Category) -> N.Category:
  match proposal:
    case N.Parallel{parts, +columns}:
      +body = Items.join(fragments(parts), separator)
      valid = Boolean.both(Equality.equal(expand(body, columns, N.Construct{}), left),
                           Equality.equal(expand(body, columns, N.Refute{}), right))
      Boolean.choose(valid, N.Parallel{body, columns}, N.Refute{})
    case _: N.Refute{}

law Laws.verify:
  for separator: N.Category
  for left: N.Category
  for right: N.Category
  {verify(N.Refute{}, separator, left, right) == N.Refute{} : N.Category}

def Laws.verify(separator, left, right):
  {==}

def factor(+left: N.Category, +right: N.Category, +separator: N.Category) -> N.Category:
  parts = AU.factor(Items.split(left, separator), Items.split(right, separator))
  verify(parts, separator, left, right)

law Laws.factor:
  for separator: N.Category
  {factor(N.Construct{}, N.Construct{}, separator) ==
   N.Parallel{N.Construct{}, N.Construct{}} : N.Category}

def Laws.factor(separator):
  {==}
