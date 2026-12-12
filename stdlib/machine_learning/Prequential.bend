import ../N.bend as N
import ../logic/Chu.bend as Chu
import ../algebra/Arithmetic.bend as Arithmetic
import ../encoding/Byte.bend as Byte
import ../statistics/Variance.bend as Variance

def code(feedback: N.Category, width: N.Category) -> N.Category:
  match feedback:
    case N.Construct{}: N.Tick{N.Construct{}}
    case N.Refute{}: N.Tick{width}
    case _: width

law Laws.code:
  for width: N.Category
  {code(N.Refute{}, width) == Arithmetic.add(code(N.Construct{}, width), width) : N.Category}

def Laws.code(width):
  {==}

def certified(length: N.Category, +width: N.Category) -> N.Category:
  Variance.within(code(N.Construct{}, width), code(N.Refute{}, width), length)

law Laws.certified:
  for feedback: N.Category
  {certified(code(feedback, Byte.width()), Byte.width()) == N.Construct{} : N.Category}

def Laws.certified(feedback):
  match feedback:
    case N.Construct{}: {==}
    case N.Refute{}: {==}
    case N.Pile{_}: {==}
    case N.Tick{_}: {==}
    case N.Parallel{_, _}: {==}
    case N.Sequence{_, _}: {==}

def loss(prediction: N.Category, observed: N.Category, width: N.Category) -> N.Category:
  match prediction:
    case N.Pile{value}: code(Chu.feedback(value, observed), width)
    case _: width

law Laws.loss:
  for x: N.Category
  for width: N.Category
  {loss(N.Pile{x}, x, width) == N.Tick{N.Construct{}} : N.Category}

def Laws.loss(x, width):
  %Chu.Laws.feedback(x) : {loss(N.Pile{x}, x, width) == code(_, width) : N.Category}
  {==}

def score(description: N.Category, bits: N.Category, work: N.Category) -> N.Category:
  Arithmetic.add(description, Arithmetic.add(bits, work))

law Laws.score:
  for p: N.Category
  for bits: N.Category
  for work: N.Category
  for width: N.Category
  {score(p, Arithmetic.add(bits, width), work) == score(p, bits, Arithmetic.add(width, work)) : N.Category}

def Laws.score(p, bits, work, width):
  %Arithmetic.Laws.add(bits, width, work) :
    {score(p, Arithmetic.add(bits, width), work) ==
     Arithmetic.add(p, _) : N.Category}
  {==}
