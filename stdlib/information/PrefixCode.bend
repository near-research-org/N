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
      N.Tick{Arithmetic.add(argument(x, width), Arithmetic.add(argument(y, width), arguments(rest, width)))}
    case _: N.Refute{}


law Laws.arguments:
  for width: N.Category
  for x: N.Category
  for y: N.Category
  for rest: N.Category
  {arguments(N.Sequence{N.Parallel{x, y}, rest}, width) ==
   N.Tick{Arithmetic.add(argument(x, width), Arithmetic.add(argument(y, width), arguments(rest, width)))} : N.Category}

def Laws.arguments(width, x, y, rest):
  {==}

def category(program: N.Category, suffix: N.Category) -> N.Category:
  match program:
    case N.Construct{}: N.Tick{N.Tick{suffix}}
    case N.Refute{}: N.Tick{N.Tick{suffix}}
    case N.Pile{x}: N.Tick{N.Tick{N.Tick{category(x, suffix)}}}
    case N.Tick{x}: N.Tick{N.Tick{N.Tick{category(x, suffix)}}}
    case N.Parallel{x, y}: N.Tick{N.Tick{N.Tick{category(x, category(y, suffix))}}}
    case N.Sequence{x, y}: N.Tick{N.Tick{N.Tick{category(x, category(y, suffix))}}}

law Laws.category:
  for program: N.Category
  for +suffix: N.Category
  {category(program, N.Tick{suffix}) == N.Tick{category(program, suffix)} : N.Category}

def Laws.category(program, suffix):
  match program:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{x}:
      %Laws.category(x, suffix) :
        {category(program, N.Tick{suffix}) == N.Tick{N.Tick{N.Tick{_}}} : N.Category}
      {==}
    case N.Tick{x}:
      %Laws.category(x, suffix) :
        {category(program, N.Tick{suffix}) == N.Tick{N.Tick{N.Tick{_}}} : N.Category}
      {==}
    case N.Parallel{x, +y}:
      %Laws.category(x, category(y, suffix)) :
        {category(program, N.Tick{suffix}) == N.Tick{N.Tick{N.Tick{_}}} : N.Category}
      %Laws.category(y, suffix) :
        {category(program, N.Tick{suffix}) == N.Tick{N.Tick{N.Tick{category(x, _)}}} : N.Category}
      {==}
    case N.Sequence{x, +y}:
      %Laws.category(x, category(y, suffix)) :
        {category(program, N.Tick{suffix}) == N.Tick{N.Tick{N.Tick{_}}} : N.Category}
      %Laws.category(y, suffix) :
        {category(program, N.Tick{suffix}) == N.Tick{N.Tick{N.Tick{category(x, _)}}} : N.Category}
      {==}

law Laws.literal:
  for x: N.Category
  for y: N.Category
  for width: N.Category
  {atom(N.Parallel{x, y}, width) ==
   N.Tick{N.Tick{width}} : N.Category}

def Laws.literal(x, y, width):
  {==}

law Laws.references:
  for i: N.Category
  for s: N.Category
  for width: N.Category
  {N.Parallel{atom(N.Pile{N.Parallel{i, s}}, width), atom(N.Tick{N.Pile{N.Parallel{i, s}}}, width)} ==
   N.Parallel{N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{i}}}}}, N.Tick{N.Tick{N.Tick{N.Tick{N.Tick{i}}}}}} : N.Category}

def Laws.references(i, s, width):
  {==}

law Laws.terminators:
  for width: N.Category
  {N.Parallel{length(N.Construct{}, width), N.Parallel{arguments(N.Construct{}, width), verbatim(N.Construct{}, width)}} ==
   N.Parallel{N.Tick{N.Construct{}}, N.Parallel{N.Tick{N.Construct{}}, N.Tick{N.Construct{}}}} : N.Category}

def Laws.terminators(width):
  {==}

law Laws.verbatim_step:
  for x: N.Category
  for xs: N.Category
  for width: N.Category
  {verbatim(N.Sequence{x, xs}, width) ==
   N.Tick{N.Tick{Arithmetic.add(width, Arithmetic.multiply(Items.length(xs), N.Tick{width}))}} : N.Category}

def Laws.verbatim_step(x, xs, width):
  {==}

law Laws.argument_tags:
  for x: N.Category
  for y: N.Category
  for i: N.Category
  for sign: N.Category
  for width: N.Category
  {N.Parallel{argument(N.Parallel{x, y}, width), N.Parallel{argument(N.Pile{N.Parallel{i, sign}}, width), argument(N.Tick{N.Pile{N.Parallel{i, sign}}}, width)}} ==
   N.Parallel{N.Tick{atom(N.Parallel{x, y}, width)}, N.Parallel{N.Tick{atom(N.Pile{N.Parallel{i, sign}}, width)}, N.Tick{atom(N.Tick{N.Pile{N.Parallel{i, sign}}}, width)}}} : N.Category}

def Laws.argument_tags(x, y, i, sign, width):
  {==}

law Laws.empty_argument:
  for width: N.Category
  {argument(N.Construct{}, width) ==
   N.Tick{verbatim(N.Construct{}, width)} : N.Category}

def Laws.empty_argument(width):
  {==}

law Laws.leaves:
  for suffix: N.Category
  {N.Parallel{category(N.Construct{}, suffix), category(N.Refute{}, suffix)} ==
   N.Parallel{N.Tick{N.Tick{suffix}}, N.Tick{N.Tick{suffix}}} : N.Category}

def Laws.leaves(suffix):
  {==}

law Laws.unary:
  for x: N.Category
  for suffix: N.Category
  {N.Parallel{category(N.Pile{x}, suffix), category(N.Tick{x}, suffix)} ==
   N.Parallel{N.Tick{N.Tick{N.Tick{category(x, suffix)}}}, N.Tick{N.Tick{N.Tick{category(x, suffix)}}}} : N.Category}

def Laws.unary(x, suffix):
  {==}

law Laws.binary:
  for x: N.Category
  for y: N.Category
  for suffix: N.Category
  {N.Parallel{category(N.Parallel{x, y}, suffix), category(N.Sequence{x, y}, suffix)} ==
   N.Parallel{N.Tick{N.Tick{N.Tick{category(x, category(y, suffix))}}}, N.Tick{N.Tick{N.Tick{category(x, category(y, suffix))}}}} : N.Category}

def Laws.binary(x, y, suffix):
  {==}
