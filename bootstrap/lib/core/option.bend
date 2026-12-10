# Generic `Maybe` combinators for Stage-0 bootstrap modules.
import Base
import ./control.bend as Ctrl

def opt_is_some(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def opt_unwrap_or(-A: Data, m: Maybe<&2, A>, d: A) -> A:
  match m:
    case None{}:
      d
    case Some{x}:
      x

def opt_map(-A: Data, -B: Data, m: Maybe<&2, A>, f: A -> B) -> Maybe<&2, B>:
  match m:
    case None{}:
      None{}
    case Some{x}:
      Some{f(x)}

def opt_any(-A: Data, m: Maybe<&2, A>, p: A -> Bool) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      p(x)

def opt_or_else(-A: Data, m: Maybe<&2, A>, alt: Unit -> Maybe<&2, A>) -> Maybe<&2, A>:
  match m:
    case None{}:
      alt(Unit{})
    case Some{x}:
      Some{x}
