import ../N.bend as N
import ../collections/List.bend as Items
import ../algebra/Arithmetic.bend as Arithmetic
import ../encoding/Byte.bend as Byte

def atom(value: N.Category, width: N.Category) -> N.Category:
  match value:
    case N.Parallel{_, _}:
      N.Tick{N.Tick{width}}
    case N.Pile{N.Parallel{index, _}}: N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{index}}}}}
    case N.Tick{N.Pile{N.Parallel{index, _}}}: N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{index}}}}}
    case _: N.Refute{}

law Laws.atom:
  for width: N.Category
  for index: N.Category
  for sign: N.Category
  {atom(N.Pile{N.Parallel{N.Tick{index}, sign}}, width) ==
   N.Tick{atom(N.Pile{N.Parallel{index, sign}}, width)} : N.Category}

def Laws.atom(width, index, sign):
  {==}

def length(body: N.Category, +width: N.Category) -> N.Category:
  match body:
    case N.Construct{}: N.Tick{N.Construct{}}
    case N.Sequence{x, xs}: Arithmetic.add(atom(x, width), length(xs, width))
    case _: N.Refute{}

law Laws.length:
  for width: N.Category
  for x: N.Category
  for xs: N.Category
  {length(N.Sequence{x, xs}, width) == Arithmetic.add(atom(x, width), length(xs, width)) : N.Category}

def Laws.length(width, x, xs):
  {==}

def verbatim(value: N.Category, width: N.Category) -> N.Category:
  N.Tick{Arithmetic.multiply(Items.length(value), N.Tick{width})}

law Laws.verbatim:
  for x: N.Category
  for xs: N.Category
  {verbatim(N.Sequence{x, xs}, Byte.width()) ==
   N.Tick{Arithmetic.add(Byte.width(), verbatim(xs, Byte.width()))} : N.Category}

def Laws.verbatim(x, xs):
  {==}

def argument(value: N.Category, width: N.Category) -> N.Category:
  match value:
    case N.Construct{}: N.Tick{N.Tick{N.Construct{}}}
    case N.Sequence{_, _}: N.Tick{verbatim(value, width)}
    case _: N.Tick{atom(value, width)}

law Laws.argument:
  for x: N.Category
  for tail: N.Category
  for width: N.Category
  {argument(N.Sequence{x, tail}, width) ==
   N.Tick{N.Tick{Arithmetic.add(N.Tick{width}, Arithmetic.multiply(Items.length(tail), N.Tick{width}))}} : N.Category}

def Laws.argument(x, tail, width):
  {==}

def arguments(columns: N.Category, +width: N.Category) -> N.Category:
  match columns:
    case N.Construct{}: N.Tick{N.Construct{}}
    case N.Sequence{N.Parallel{x, y}, rest}:
      Arithmetic.add(argument(x, width), Arithmetic.add(argument(y, width), arguments(rest, width)))
    case _: N.Refute{}

law Laws.arguments:
  for width: N.Category
  for x: N.Category
  for y: N.Category
  {arguments(N.Sequence{N.Parallel{x, y}, N.Construct{}}, width) ==
   Arithmetic.add(argument(x, width), Arithmetic.add(argument(y, width), N.Tick{N.Construct{}})) : N.Category}

def Laws.arguments(width, x, y):
  {==}
