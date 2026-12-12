import ../N.bend as N
import ../algebra/Monoid.bend as Monoid
import ../collections/Array.bend as Arr
import ../collections/List.bend as Items
import ../collections/Pair.bend as Pair
import ./Boolean.bend as Boolean
import ./Equality.bend as Equality

def orient(value: N.Category, sign: N.Category) -> N.Category:
  match value:
    case N.Pile{N.Parallel{i, s}}: N.Pile{N.Parallel{i, N.superposition(sign, s)}}
    case _: N.superposition(sign, value)

law Laws.orient:
  for value: N.Category
  {orient(value, N.Construct{}) == value : N.Category}

def Laws.orient(value):
  match value:
    case N.Pile{N.Parallel{_, _}}: {==}
    case N.Pile{N.Construct{}}: {==}
    case N.Pile{N.Refute{}}: {==}
    case N.Pile{N.Pile{_}}: {==}
    case N.Pile{N.Tick{_}}: {==}
    case N.Pile{N.Sequence{_, _}}: {==}
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

def lift(direct: N.Category, dual: N.Category, column: N.Category, +columns: N.Category) -> N.Category:
  match direct:
    case N.Pile{i}: N.Parallel{N.Pile{N.Parallel{i, N.Construct{}}}, columns}
    case _:
      match dual:
        case N.Pile{i}: N.Parallel{N.Pile{N.Parallel{i, N.Refute{}}}, columns}
        case _:
          N.Parallel{N.Pile{N.Parallel{Items.length(columns), N.Construct{}}},
                     Monoid.combine(columns, N.Sequence{column, N.Construct{}})}

law Laws.lift:
  for column: N.Category
  for rest: N.Category
  for dual: N.Category
  {Pair.second(lift(Items.index(N.Sequence{column, rest}, column, N.Construct{}),
                    dual, column, N.Sequence{column, rest})) == N.Sequence{column, rest} : N.Category}

def Laws.lift(column, rest, dual):
  %Items.Laws.index(column, rest, N.Construct{}) :
    {Pair.second(lift(Items.index(N.Sequence{column, rest}, column, N.Construct{}),
                      dual, column, N.Sequence{column, rest})) ==
     Pair.second(lift(_, dual, column, N.Sequence{column, rest})) : N.Category}
  {==}

def share(same: N.Category, +x: N.Category, +y: N.Category, +columns: N.Category) -> N.Category:
  match same:
    case N.Construct{}: N.Parallel{x, columns}
    case _:
      +column: N.Category = N.Parallel{x, y}
      dual: N.Category = N.Parallel{orient(x, N.Refute{}), orient(y, N.Refute{})}
      lift(Items.index(columns, column, N.Construct{}),
           Items.index(columns, dual, N.Construct{}), column, columns)

law Laws.share:
  for x: N.Category
  for columns: N.Category
  {share(Equality.equal(x, x), x, x, columns) == N.Parallel{x, columns} : N.Category}

def Laws.share(x, columns):
  %Equality.Laws.equal(x) :
    {share(Equality.equal(x, x), x, x, columns) == share(_, x, x, columns) : N.Category}
  {==}

def common(x: N.Category, y: N.Category) -> N.Category:
  match x:
    case N.Pile{N.Parallel{_, _}}: N.Refute{}
    case N.Tick{N.Pile{N.Parallel{_, _}}}: N.Refute{}
    case _: Equality.equal(x, y)

law Laws.common:
  for i: N.Category
  for sign: N.Category
  for y: N.Category
  {N.Parallel{common(N.Pile{N.Parallel{i, sign}}, y),
              common(N.Tick{N.Pile{N.Parallel{i, sign}}}, y)} ==
   N.Parallel{N.Refute{}, N.Refute{}} : N.Category}

def Laws.common(i, sign, y):
  {==}

def align(left: N.Category, right: N.Category, columns: N.Category, body: N.Category) -> N.Category:
  match left right:
    case N.Construct{} N.Construct{}: N.Parallel{Items.reverse(body), columns}
    case N.Sequence{+x, xs} N.Sequence{+y, ys}:
      +step = share(common(x, y), x, y, columns)
      align(xs, ys, Pair.second(step), N.Sequence{Pair.first(step), body})
    case _ _: N.Refute{}

law Laws.align:
  for a: N.Category
  for b: N.Category
  for xs: N.Category
  for ys: N.Category
  for columns: N.Category
  for body: N.Category
  {align(N.Sequence{N.Parallel{a, b}, xs}, N.Sequence{N.Parallel{a, b}, ys}, columns, body) ==
   align(xs, ys, columns, N.Sequence{N.Parallel{a, b}, body}) : N.Category}

def Laws.align(a, b, xs, ys, columns, body):
  %Laws.share(N.Parallel{a, b}, columns) :
    {align(N.Sequence{N.Parallel{a, b}, xs}, N.Sequence{N.Parallel{a, b}, ys}, columns, body) ==
     align(xs, ys, Pair.second(_), N.Sequence{Pair.first(_), body}) : N.Category}
  {==}

def factor(left: N.Category, right: N.Category) -> N.Category:
  align(left, right, N.Construct{}, N.Construct{})

law Laws.factor:
  for x: N.Category
  for xs: N.Category
  {factor(N.Sequence{x, xs}, N.Construct{}) == N.Refute{} : N.Category}

def Laws.factor(x, xs):
  {==}

def project(column: N.Category, sign: N.Category, side: N.Category) -> N.Category:
  match column:
    case N.Parallel{x, y}: orient(Boolean.choose(side, x, y), sign)
    case _: N.Refute{}

law Laws.project:
  for x: N.Category
  for y: N.Category
  for sign: N.Category
  for side: N.Category
  {project(N.Parallel{x, y}, sign, side) ==
   orient(Boolean.choose(side, x, y), sign) : N.Category}

def Laws.project(x, y, sign, side):
  {==}

def instance(atom: N.Category, columns: N.Category, side: N.Category) -> N.Category:
  match atom:
    case N.Pile{N.Parallel{i, sign}}:
      project(Arr.get(columns, i), sign, side)
    case _: atom

law Laws.instance:
  for x: N.Category
  for y: N.Category
  for rest: N.Category
  {instance(N.Pile{N.Parallel{N.Construct{}, N.Construct{}}},
    N.Sequence{N.Parallel{x, y}, rest}, N.Construct{}) == x : N.Category}

def Laws.instance(x, y, rest):
  Laws.orient(x)

def expand(body: N.Category, +columns: N.Category, +side: N.Category) -> N.Category:
  match body:
    case N.Construct{}: N.Construct{}
    case N.Sequence{atom, rest}: N.Sequence{instance(atom, columns, side), expand(rest, columns, side)}
    case _: N.Refute{}

law Laws.expand:
  for x: N.Category
  for y: N.Category
  for rest: N.Category
  for body: N.Category
  {expand(N.Sequence{N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}, body},
    N.Sequence{N.Parallel{x, y}, rest}, N.Construct{}) ==
   N.Sequence{x, expand(body, N.Sequence{N.Parallel{x, y}, rest}, N.Construct{})} : N.Category}

def Laws.expand(x, y, rest, body):
  %Laws.instance(x, y, rest) :
    {expand(N.Sequence{N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}, body},
      N.Sequence{N.Parallel{x, y}, rest}, N.Construct{}) ==
     N.Sequence{_, expand(body, N.Sequence{N.Parallel{x, y}, rest}, N.Construct{})} : N.Category}
  {==}

def binding(column: N.Category, sign: N.Category) -> N.Category:
  match column sign:
    case N.Parallel{_, _} N.Construct{}: N.Construct{}
    case N.Parallel{_, _} N.Refute{}: N.Construct{}
    case _ _: N.Refute{}

law Laws.binding:
  for x: N.Category
  for y: N.Category
  for sign: N.Category
  {N.Parallel{binding(N.Parallel{x, y}, N.Construct{}), N.Parallel{binding(N.Parallel{x, y}, N.Refute{}), binding(N.Refute{}, sign)}} ==
   N.Parallel{N.Construct{}, N.Parallel{N.Construct{}, N.Refute{}}} : N.Category}

def Laws.binding(x, y, sign):
  {==}

def resolved(atom: N.Category, columns: N.Category) -> N.Category:
  match atom:
    case N.Parallel{_, _}: N.Construct{}
    case N.Pile{N.Parallel{i, sign}}: binding(Arr.get(columns, i), sign)
    case _: N.Refute{}

law Laws.resolved:
  for i: N.Category
  for sign: N.Category
  for columns: N.Category
  {resolved(N.Pile{N.Parallel{i, sign}}, columns) ==
   binding(Arr.get(columns, i), sign) : N.Category}

def Laws.resolved(i, sign, columns):
  {==}

def scoped(body: N.Category, +columns: N.Category) -> N.Category:
  match body:
    case N.Construct{}: N.Construct{}
    case N.Sequence{atom, rest}: Boolean.choose(resolved(atom, columns), scoped(rest, columns), N.Refute{})
    case _: N.Refute{}

law Laws.scoped:
  for atom: N.Category
  for rest: N.Category
  for columns: N.Category
  {scoped(N.Sequence{atom, rest}, columns) ==
   Boolean.choose(resolved(atom, columns), scoped(rest, columns), N.Refute{}) : N.Category}

def Laws.scoped(atom, rest, columns):
  {==}

law Laws.scoped_literals:
  for x: N.Category
  for y: N.Category
  for rest: N.Category
  for columns: N.Category
  {N.Parallel{scoped(N.Construct{}, columns), scoped(N.Sequence{N.Parallel{x, y}, rest}, columns)} ==
   N.Parallel{N.Construct{}, scoped(rest, columns)} : N.Category}

def Laws.scoped_literals(x, y, rest, columns):
  {==}

def preserves(proposal: N.Category, left: N.Category, right: N.Category) -> N.Category:
  match proposal:
    case N.Parallel{+body, +columns}:
      Boolean.both(scoped(body, columns),
        Boolean.both(Equality.equal(expand(body, columns, N.Construct{}), left),
                     Equality.equal(expand(body, columns, N.Refute{}), right)))
    case _: N.Refute{}

law Laws.preserves:
  for +body: N.Category
  for +columns: N.Category
  for valid: {scoped(body, columns) == N.Construct{} : N.Category}
  {preserves(N.Parallel{body, columns},
             expand(body, columns, N.Construct{}), expand(body, columns, N.Refute{})) ==
   N.Construct{} : N.Category}

def Laws.preserves(body, columns, valid):
  +a = expand(body, columns, N.Construct{})
  +b = expand(body, columns, N.Refute{})
  %valid : {preserves(N.Parallel{body, columns}, a, b) == Boolean.both(_, N.Construct{}) : N.Category}
  %Equality.Laws.equal(N.Parallel{a, b}) :
    {preserves(N.Parallel{body, columns}, a, b) == Boolean.both(scoped(body, columns), _) : N.Category}
  {==}

law Laws.scope_required:
  for +body: N.Category
  for +columns: N.Category
  for left: N.Category
  for right: N.Category
  for ok: {preserves(N.Parallel{body, columns}, left, right) == N.Construct{} : N.Category}
  {scoped(body, columns) ==
   N.Construct{} : N.Category}

def Laws.scope_required(body, columns, left, right, ok):
  Boolean.Laws.left(scoped(body, columns),
    Boolean.both(Equality.equal(expand(body, columns, N.Construct{}), left), Equality.equal(expand(body, columns, N.Refute{}), right)), ok)

law Laws.unscoped:
  for body: N.Category
  for columns: N.Category
  for left: N.Category
  for right: N.Category
  for invalid: {scoped(body, columns) == N.Refute{} : N.Category}
  {preserves(N.Parallel{body, columns}, left, right) ==
   N.Refute{} : N.Category}

def Laws.unscoped(body, columns, left, right, invalid):
  %invalid : {preserves(N.Parallel{body, columns}, left, right) ==
    Boolean.both(_, Boolean.both(Equality.equal(expand(body, columns, N.Construct{}), left),
                                Equality.equal(expand(body, columns, N.Refute{}), right))) : N.Category}
  {==}

law Laws.missing:
  for i: N.Category
  for sign: N.Category
  for side: N.Category
  for columns: N.Category
  for absent: {Arr.get(columns, i) == N.Refute{} : N.Category}
  {instance(N.Pile{N.Parallel{i, sign}}, columns, side) == N.Refute{} : N.Category}

def Laws.missing(i, sign, side, columns, absent):
  %absent : {instance(N.Pile{N.Parallel{i, sign}}, columns, side) == project(_, sign, side) : N.Category}
  {==}

law Laws.instance_sides:
  for sign: N.Category
  for x: N.Category
  for y: N.Category
  for rest: N.Category
  {N.Parallel{instance(N.Pile{N.Parallel{N.Construct{}, sign}}, N.Sequence{N.Parallel{x, y}, rest}, N.Construct{}), instance(N.Pile{N.Parallel{N.Construct{}, sign}}, N.Sequence{N.Parallel{x, y}, rest}, N.Refute{})} ==
   N.Parallel{orient(x, sign), orient(y, sign)} : N.Category}

def Laws.instance_sides(sign, x, y, rest):
  {==}

law Laws.expand_step:
  for atom: N.Category
  for body: N.Category
  for columns: N.Category
  for side: N.Category
  {expand(N.Sequence{atom, body}, columns, side) ==
   N.Sequence{instance(atom, columns, side), expand(body, columns, side)} : N.Category}

def Laws.expand_step(atom, body, columns, side):
  {==}

law Laws.lift_direct:
  for i: N.Category
  for dual: N.Category
  for column: N.Category
  for columns: N.Category
  {lift(N.Pile{i}, dual, column, columns) ==
   N.Parallel{N.Pile{N.Parallel{i, N.Construct{}}}, columns} : N.Category}

def Laws.lift_direct(i, dual, column, columns):
  {==}

law Laws.lift_dual:
  for i: N.Category
  for column: N.Category
  for columns: N.Category
  {lift(N.Refute{}, N.Pile{i}, column, columns) ==
   N.Parallel{N.Pile{N.Parallel{i, N.Refute{}}}, columns} : N.Category}

def Laws.lift_dual(i, column, columns):
  {==}

law Laws.lift_fresh:
  for column: N.Category
  for columns: N.Category
  {lift(N.Refute{}, N.Refute{}, column, columns) ==
   N.Parallel{N.Pile{N.Parallel{Items.length(columns), N.Construct{}}}, Monoid.combine(columns, N.Sequence{column, N.Construct{}})} : N.Category}

def Laws.lift_fresh(column, columns):
  {==}

law Laws.share_distinct:
  for x: N.Category
  for y: N.Category
  for columns: N.Category
  {share(N.Refute{}, x, y, columns) ==
   lift(Items.index(columns, N.Parallel{x, y}, N.Construct{}),
        Items.index(columns, N.Parallel{orient(x, N.Refute{}), orient(y, N.Refute{})}, N.Construct{}), N.Parallel{x, y}, columns) : N.Category}

def Laws.share_distinct(x, y, columns):
  {==}

law Laws.common_literal:
  for a: N.Category
  for b: N.Category
  for y: N.Category
  {common(N.Parallel{a, b}, y) ==
   Equality.equal(N.Parallel{a, b}, y) : N.Category}

def Laws.common_literal(a, b, y):
  {==}

law Laws.align_step:
  for x: N.Category
  for y: N.Category
  for xs: N.Category
  for ys: N.Category
  for columns: N.Category
  for body: N.Category
  {align(N.Sequence{x, xs}, N.Sequence{y, ys}, columns, body) ==
   align(xs, ys, Pair.second(share(common(x, y), x, y, columns)),
         N.Sequence{Pair.first(share(common(x, y), x, y, columns)), body}) : N.Category}

def Laws.align_step(x, y, xs, ys, columns, body):
  {==}

law Laws.align_end:
  for columns: N.Category
  for body: N.Category
  {align(N.Construct{}, N.Construct{}, columns, body) ==
   N.Parallel{Items.reverse(body), columns} : N.Category}

def Laws.align_end(columns, body):
  {==}

law Laws.align_mismatch:
  for x: N.Category
  for xs: N.Category
  for columns: N.Category
  for body: N.Category
  {N.Parallel{align(N.Construct{}, N.Sequence{x, xs}, columns, body), align(N.Sequence{x, xs}, N.Construct{}, columns, body)} ==
   N.Parallel{N.Refute{}, N.Refute{}} : N.Category}

def Laws.align_mismatch(x, xs, columns, body):
  {==}

law Laws.factor_alignment:
  for left: N.Category
  for right: N.Category
  {factor(left, right) ==
   align(left, right, N.Construct{}, N.Construct{}) : N.Category}

def Laws.factor_alignment(left, right):
  {==}

law Laws.reject:
  for left: N.Category
  for right: N.Category
  {preserves(N.Refute{}, left, right) ==
   N.Refute{} : N.Category}

def Laws.reject(left, right):
  {==}

law Laws.instance_at:
  for i: N.Category
  for sign: N.Category
  for side: N.Category
  for columns: N.Category
  for x: N.Category
  for y: N.Category
  for found: {Arr.get(columns, i) == N.Parallel{x, y} : N.Category}
  {instance(N.Pile{N.Parallel{i, sign}}, columns, side) ==
   orient(Boolean.choose(side, x, y), sign) : N.Category}

def Laws.instance_at(i, sign, side, columns, x, y, found):
  %found :
    {instance(N.Pile{N.Parallel{i, sign}}, columns, side) == project(_, sign, side) : N.Category}
  {==}

law Laws.reconstruction:
  for +body: N.Category
  for +columns: N.Category
  for +left: N.Category
  for +right: N.Category
  for +valid: {preserves(N.Parallel{body, columns}, left, right) == N.Construct{} : N.Category}
  {N.Parallel{expand(body, columns, N.Construct{}), expand(body, columns, N.Refute{})} ==
   N.Parallel{left, right} : N.Category}

def Laws.reconstruction(body, columns, left, right, valid):
  +a = expand(body, columns, N.Construct{})
  +b = expand(body, columns, N.Refute{})
  Equality.Laws.reflect(N.Parallel{a, b}, N.Parallel{left, right},
    Boolean.Laws.right(scoped(body, columns), Equality.equal(N.Parallel{a, b}, N.Parallel{left, right}), valid))

law Laws.impossible_pair:
  for +x: N.Category
  for +y: N.Category
  for ok: {N.Refute{} == N.Parallel{x, y} : N.Category}
  {N.Refute{} ==
   N.Construct{} : N.Category}

def Laws.impossible_pair(x, y, ok):
  %Equality.Laws.symmetry(N.Refute{}, N.Parallel{x, y}, ok) :
    {Equality.equal(_, N.Parallel{x, y}) == N.Construct{} : N.Category}
  Equality.Laws.equal(N.Parallel{x, y})

law Laws.accepted:
  for flag: N.Category
  for a: N.Category
  for b: N.Category
  for +x: N.Category
  for +y: N.Category
  for ok: {Boolean.choose(flag, N.Parallel{a, b}, N.Refute{}) == N.Parallel{x, y} : N.Category}
  {flag ==
   N.Construct{} : N.Category}

def Laws.accepted(flag, a, b, x, y, ok):
  match flag:
    case N.Construct{}: {==}
    case N.Refute{}: Equality.Laws.contradiction(flag, N.Construct{}, Laws.impossible_pair(x, y, ok))
    case N.Pile{_}: Equality.Laws.contradiction(flag, N.Construct{}, Laws.impossible_pair(x, y, ok))
    case N.Tick{_}: Equality.Laws.contradiction(flag, N.Construct{}, Laws.impossible_pair(x, y, ok))
    case N.Parallel{_, _}: Equality.Laws.contradiction(flag, N.Construct{}, Laws.impossible_pair(x, y, ok))
    case N.Sequence{_, _}: Equality.Laws.contradiction(flag, N.Construct{}, Laws.impossible_pair(x, y, ok))

law Laws.reverse_orientation:
  for value: N.Category
  {orient(orient(value, N.Refute{}), N.Refute{}) ==
   value : N.Category}

def Laws.reverse_orientation(value):
  match value:
    case N.Pile{N.Parallel{i, s}}:
      %N.Laws.polarity(s) : {orient(orient(value, N.Refute{}), N.Refute{}) == N.Pile{N.Parallel{i, _}} : N.Category}
      {==}
    case N.Pile{N.Construct{}}: {==}
    case N.Pile{N.Refute{}}: {==}
    case N.Pile{N.Pile{_}}: N.Laws.polarity(value)
    case N.Pile{N.Tick{_}}: N.Laws.polarity(value)
    case N.Pile{N.Sequence{_, _}}: N.Laws.polarity(value)
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Tick{_}: N.Laws.polarity(value)
    case N.Parallel{_, _}: N.Laws.polarity(value)
    case N.Sequence{_, _}: N.Laws.polarity(value)

law Laws.chosen:
  for +flag: N.Category
  for +a: N.Category
  for +b: N.Category
  for +x: N.Category
  for +y: N.Category
  for +ok: {Boolean.choose(flag, N.Parallel{a, b}, N.Refute{}) == N.Parallel{x, y} : N.Category}
  {N.Parallel{x, y} ==
   N.Parallel{a, b} : N.Category}

def Laws.chosen(flag, a, b, x, y, ok):
  %Laws.accepted(flag, a, b, x, y, ok) :
    {N.Parallel{x, y} == Boolean.choose(_, N.Parallel{a, b}, N.Refute{}) : N.Category}
  Equality.Laws.symmetry(Boolean.choose(flag, N.Parallel{a, b}, N.Refute{}), N.Parallel{x, y}, ok)

law Laws.orient_reference:
  for i: N.Category
  for sign: N.Category
  for direction: N.Category
  {orient(N.Pile{N.Parallel{i, sign}}, direction) ==
   N.Pile{N.Parallel{i, N.superposition(direction, sign)}} : N.Category}

def Laws.orient_reference(i, sign, direction):
  {==}

law Laws.orient_literal:
  for x: N.Category
  for y: N.Category
  for direction: N.Category
  {orient(N.Parallel{x, y}, direction) ==
   N.superposition(direction, N.Parallel{x, y}) : N.Category}

def Laws.orient_literal(x, y, direction):
  {==}

law Laws.fresh_lookup:
  for columns: N.Category
  for column: N.Category
  for valid: {Monoid.monoid(columns) == N.Construct{} : N.Category}
  {Arr.get(Monoid.combine(columns, N.Sequence{column, N.Construct{}}), Items.length(columns)) ==
   column : N.Category}

def Laws.fresh_lookup(columns, column, valid):
  match columns:
    case N.Construct{}: {==}
    case N.Sequence{_, rest}: Laws.fresh_lookup(rest, column, valid)
    case N.Refute{}: Equality.Laws.contradiction(N.Refute{}, column, valid)
    case N.Pile{_}: Equality.Laws.contradiction(N.Refute{}, column, valid)
    case N.Tick{_}: Equality.Laws.contradiction(N.Refute{}, column, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(N.Refute{}, column, valid)

law Laws.fresh_instance:
  for +columns: N.Category
  for +x: N.Category
  for +y: N.Category
  for +side: N.Category
  for valid: {Monoid.monoid(columns) == N.Construct{} : N.Category}
  {instance(Pair.first(lift(N.Refute{}, N.Refute{}, N.Parallel{x, y}, columns)),
            Pair.second(lift(N.Refute{}, N.Refute{}, N.Parallel{x, y}, columns)), side) ==
   Boolean.choose(side, x, y) : N.Category}

def Laws.fresh_instance(columns, x, y, side, valid):
  %Equality.Laws.symmetry(Arr.get(Monoid.combine(columns, N.Sequence{N.Parallel{x, y}, N.Construct{}}), Items.length(columns)),
      N.Parallel{x, y}, Laws.fresh_lookup(columns, N.Parallel{x, y}, valid)) :
    {project(_, N.Construct{}, side) == Boolean.choose(side, x, y) : N.Category}
  Laws.orient(Boolean.choose(side, x, y))

law Laws.factor_fresh:
  for x: N.Category
  for y: N.Category
  for xs: N.Category
  for ys: N.Category
  for distinct: {common(x, y) == N.Refute{} : N.Category}
  {factor(N.Sequence{x, xs}, N.Sequence{y, ys}) ==
   align(xs, ys, N.Sequence{N.Parallel{x, y}, N.Construct{}}, N.Sequence{N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}, N.Construct{}}) : N.Category}

def Laws.factor_fresh(x, y, xs, ys, distinct):
  %distinct :
    {factor(N.Sequence{x, xs}, N.Sequence{y, ys}) ==
     align(xs, ys, Pair.second(share(_, x, y, N.Construct{})), N.Sequence{Pair.first(share(_, x, y, N.Construct{})), N.Construct{}}) : N.Category}
  {==}

law Laws.instance_literal:
  for x: N.Category
  for y: N.Category
  for columns: N.Category
  for side: N.Category
  {instance(N.Parallel{x, y}, columns, side) ==
   N.Parallel{x, y} : N.Category}

def Laws.instance_literal(x, y, columns, side):
  {==}


law Laws.literal_trace:
  for +items: N.Category
  for +columns: N.Category
  for +body: N.Category
  for +side: N.Category
  for valid: {scoped(items, N.Construct{}) == N.Construct{} : N.Category}
  {N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}} ==
   N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}} : N.Category}

def Laws.literal_trace(items, columns, body, side, valid):
  match items:
    case N.Construct{}: {==}
    case N.Sequence{N.Parallel{+x, +y}, +rest}:
      +next: N.Category = N.Sequence{N.Parallel{x, y}, body}
      %Equality.Laws.symmetry(align(items, items, columns, body),
          align(rest, rest, columns, next), Laws.align(x, y, rest, rest, columns, body)) :
        {N.Parallel{_, N.Parallel{expand(items, columns, side), scoped(items, columns)}} == N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}} : N.Category}
      %Laws.literal_trace(rest, columns, next, side, valid) :
        {N.Parallel{align(rest, rest, columns, next), N.Parallel{expand(items, columns, side), scoped(items, columns)}} ==
         N.Parallel{Pair.first(_), N.Parallel{N.Sequence{N.Parallel{x, y}, Pair.first(Pair.second(_))}, Pair.second(Pair.second(_))}} : N.Category}
      {==}
    case N.Sequence{N.Construct{}, _}: Equality.Laws.contradiction(
      N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}},
      N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}}, valid)
    case N.Sequence{N.Refute{}, _}: Equality.Laws.contradiction(
      N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}},
      N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}}, valid)
    case N.Sequence{N.Pile{N.Construct{}}, _}: Equality.Laws.contradiction(
      N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}},
      N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}}, valid)
    case N.Sequence{N.Pile{N.Refute{}}, _}: Equality.Laws.contradiction(
      N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}},
      N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}}, valid)
    case N.Sequence{N.Pile{N.Pile{_}}, _}: Equality.Laws.contradiction(
      N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}},
      N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}}, valid)
    case N.Sequence{N.Pile{N.Tick{_}}, _}: Equality.Laws.contradiction(
      N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}},
      N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}}, valid)
    case N.Sequence{N.Pile{N.Sequence{_, _}}, _}: Equality.Laws.contradiction(
      N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}},
      N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}}, valid)
    case N.Sequence{N.Pile{N.Parallel{_, _}}, _}: Equality.Laws.contradiction(
      N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}},
      N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}}, valid)
    case N.Sequence{N.Tick{_}, _}: Equality.Laws.contradiction(
      N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}},
      N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}}, valid)
    case N.Sequence{N.Sequence{_, _}, _}: Equality.Laws.contradiction(
      N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}},
      N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}}, valid)
    case N.Refute{}: Equality.Laws.contradiction(
      N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}},
      N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}}, valid)
    case N.Pile{_}: Equality.Laws.contradiction(
      N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}},
      N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}}, valid)
    case N.Tick{_}: Equality.Laws.contradiction(
      N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}},
      N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}}, valid)
    case N.Parallel{_, _}: Equality.Laws.contradiction(
      N.Parallel{align(items, items, columns, body), N.Parallel{expand(items, columns, side), scoped(items, columns)}},
      N.Parallel{N.Parallel{Items.reverse_into(body, items), columns}, N.Parallel{items, N.Construct{}}}, valid)

law Laws.factor_literals:
  for +items: N.Category
  for +valid: {scoped(items, N.Construct{}) == N.Construct{} : N.Category}
  {factor(items, items) ==
   N.Parallel{items, N.Construct{}} : N.Category}

def Laws.factor_literals(items, valid):
  %Laws.literal_trace(items, N.Construct{}, N.Construct{}, N.Construct{}, valid) :
    {factor(items, items) == Pair.first(_) : N.Category}
  {==}

law Laws.literal_expansion:
  for +items: N.Category
  for +columns: N.Category
  for +side: N.Category
  for +valid: {scoped(items, N.Construct{}) == N.Construct{} : N.Category}
  {expand(items, columns, side) ==
   items : N.Category}

def Laws.literal_expansion(items, columns, side, valid):
  %Laws.literal_trace(items, columns, N.Construct{}, side, valid) :
    {expand(items, columns, side) == Pair.first(Pair.second(_)) : N.Category}
  {==}

law Laws.literal_reconstruction:
  for +items: N.Category
  for +valid: {scoped(items, N.Construct{}) == N.Construct{} : N.Category}
  {preserves(factor(items, items), items, items) ==
   N.Construct{} : N.Category}

def Laws.literal_reconstruction(items, valid):
  %Equality.Laws.symmetry(factor(items, items), N.Parallel{items, N.Construct{}}, Laws.factor_literals(items, valid)) :
    {preserves(_, items, items) == N.Construct{} : N.Category}
  %Laws.literal_expansion(items, N.Construct{}, N.Construct{}, valid) :
    {preserves(N.Parallel{items, N.Construct{}}, _, items) == N.Construct{} : N.Category}
  %Laws.literal_expansion(items, N.Construct{}, N.Refute{}, valid) :
    {preserves(N.Parallel{items, N.Construct{}}, expand(items, N.Construct{}, N.Construct{}), _) == N.Construct{} : N.Category}
  Laws.preserves(items, N.Construct{}, valid)

law Laws.invalid_suffix:
  for prefix: N.Category
  for tail: N.Category
  for +columns: N.Category
  for invalid: {scoped(tail, columns) == N.Refute{} : N.Category}
  {scoped(Monoid.combine(prefix, tail), columns) ==
   N.Refute{} : N.Category}

def Laws.invalid_suffix(prefix, tail, columns, invalid):
  match prefix:
    case N.Construct{}: invalid
    case N.Sequence{+atom, rest}:
      %Equality.Laws.symmetry(scoped(Monoid.combine(rest, tail), columns), N.Refute{},
          Laws.invalid_suffix(rest, tail, columns, invalid)) :
        {Boolean.choose(resolved(atom, columns), _, N.Refute{}) == N.Refute{} : N.Category}
      Boolean.Laws.idempotent(resolved(atom, columns), N.Refute{})
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}

law Laws.dangling_at:
  for +prefix: N.Category
  for +i: N.Category
  for +sign: N.Category
  for +rest: N.Category
  for +columns: N.Category
  for left: N.Category
  for right: N.Category
  for absent: {Arr.get(columns, i) == N.Refute{} : N.Category}
  {preserves(N.Parallel{Monoid.combine(prefix, N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}), columns}, left, right) ==
   N.Refute{} : N.Category}

def Laws.dangling_at(prefix, i, sign, rest, columns, left, right, absent):
  +tail: N.Category = N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}
  Laws.unscoped(Monoid.combine(prefix, tail), columns, left, right,
    Laws.invalid_suffix(prefix, tail, columns,
      %absent : {scoped(tail, columns) == Boolean.choose(binding(_, sign), scoped(rest, columns), N.Refute{}) : N.Category}; {==}))

law Laws.binding_sign:
  for x: N.Category
  for y: N.Category
  for sign: N.Category
  {binding(N.Parallel{x, y}, sign) ==
   Boolean.either(Equality.equal(sign, N.Construct{}), Equality.equal(sign, N.Refute{})) : N.Category}

def Laws.binding_sign(x, y, sign):
  match sign:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

law Laws.reference_scope:
  for i: N.Category
  for sign: N.Category
  for rest: N.Category
  for columns: N.Category
  for x: N.Category
  for y: N.Category
  for found: {Arr.get(columns, i) == N.Parallel{x, y} : N.Category}
  {scoped(N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, columns) ==
   Boolean.choose(binding(N.Parallel{x, y}, sign), scoped(rest, columns), N.Refute{}) : N.Category}

def Laws.reference_scope(i, sign, rest, columns, x, y, found):
  %found : {scoped(N.Sequence{N.Pile{N.Parallel{i, sign}}, rest}, columns) ==
            Boolean.choose(binding(_, sign), scoped(rest, columns), N.Refute{}) : N.Category}
  {==}

law Laws.common_suffix:
  for +items: N.Category
  for +columns: N.Category
  for +body: N.Category
  for +valid: {scoped(items, N.Construct{}) == N.Construct{} : N.Category}
  {align(items, items, columns, body) ==
   N.Parallel{Items.reverse_into(body, items), columns} : N.Category}

def Laws.common_suffix(items, columns, body, valid):
  %Laws.literal_trace(items, columns, body, N.Construct{}, valid) :
    {align(items, items, columns, body) == Pair.first(_) : N.Category}
  {==}

law Laws.literal_scope:
  for +items: N.Category
  for +columns: N.Category
  for +valid: {scoped(items, N.Construct{}) == N.Construct{} : N.Category}
  {scoped(items, columns) ==
   N.Construct{} : N.Category}

def Laws.literal_scope(items, columns, valid):
  %Laws.literal_trace(items, columns, N.Construct{}, N.Construct{}, valid) :
    {scoped(items, columns) == Pair.second(Pair.second(_)) : N.Category}
  {==}

law Laws.fresh_reconstruction:
  for +x: N.Category
  for +y: N.Category
  for +items: N.Category
  for +valid: {scoped(items, N.Construct{}) == N.Construct{} : N.Category}
  for distinct: {common(x, y) == N.Refute{} : N.Category}
  {preserves(factor(N.Sequence{x, items}, N.Sequence{y, items}), N.Sequence{x, items}, N.Sequence{y, items}) ==
   N.Construct{} : N.Category}

def Laws.fresh_reconstruction(x, y, items, valid, distinct):
  +columns: N.Category = N.Sequence{N.Parallel{x, y}, N.Construct{}}
  +ref: N.Category = N.Pile{N.Parallel{N.Construct{}, N.Construct{}}}
  +body: N.Category = N.Sequence{ref, items}
  +a: N.Category = N.Sequence{x, items}
  +b: N.Category = N.Sequence{y, items}
  %Equality.Laws.symmetry(factor(a, b), align(items, items, columns, N.Sequence{ref, N.Construct{}}),
      Laws.factor_fresh(x, y, items, items, distinct)) :
    {preserves(_, a, b) == N.Construct{} : N.Category}
  %Equality.Laws.symmetry(align(items, items, columns, N.Sequence{ref, N.Construct{}}), N.Parallel{body, columns},
      Laws.common_suffix(items, columns, N.Sequence{ref, N.Construct{}}, valid)) :
    {preserves(_, a, b) == N.Construct{} : N.Category}
  %Laws.orient(x) : {preserves(N.Parallel{body, columns}, N.Sequence{_, items}, b) == N.Construct{} : N.Category}
  %Laws.orient(y) : {preserves(N.Parallel{body, columns}, N.Sequence{orient(x, N.Construct{}), items}, N.Sequence{_, items}) == N.Construct{} : N.Category}
  %Laws.literal_expansion(items, columns, N.Construct{}, valid) :
    {preserves(N.Parallel{body, columns}, N.Sequence{orient(x, N.Construct{}), _}, N.Sequence{orient(y, N.Construct{}), items}) == N.Construct{} : N.Category}
  %Laws.literal_expansion(items, columns, N.Refute{}, valid) :
    {preserves(N.Parallel{body, columns}, expand(body, columns, N.Construct{}), N.Sequence{orient(y, N.Construct{}), _}) == N.Construct{} : N.Category}
  Laws.preserves(body, columns, Laws.literal_scope(items, columns, valid))
