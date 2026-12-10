# Generic `Maybe` combinators for Stage-0 bootstrap modules.
import Base
import ./control.bend as Ctrl

def opt_is_some(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def opt_is_none(-A: Data, m: Maybe<&2, A>) -> Bool:
  Bool.not(opt_is_some(A, m))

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

def opt_and_then(-A: Data, -B: Data, m: Maybe<&2, A>, f: A -> Maybe<&2, B>) -> Maybe<&2, B>:
  match m:
    case None{}:
      None{}
    case Some{x}:
      f(x)

def opt_filter(-A: Data, m: Maybe<&2, A>, p: A -> Bool) -> Maybe<&2, A>:
  match m:
    case None{}:
      None{}
    case Some{+x}:
      Bool.pick(Maybe<&2, A>, p(x), Some{x}, None{})

def opt_any(-A: Data, m: Maybe<&2, A>, p: A -> Bool) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      p(x)

def opt_all(-A: Data, m: Maybe<&2, A>, p: A -> Bool) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{x}:
      p(x)

def opt_or(-A: Data, m1: Maybe<&2, A>, m2: Maybe<&2, A>) -> Maybe<&2, A>:
  match m1:
    case Some{x}:
      Some{x}
    case None{}:
      m2

def opt_or_else(-A: Data, m: Maybe<&2, A>, alt: Unit -> Maybe<&2, A>) -> Maybe<&2, A>:
  match m:
    case None{}:
      alt(Unit{})
    case Some{x}:
      Some{x}

def opt_prepend(-A: Data, head: A, tail: Maybe<&2, List<&2, A>>) -> Maybe<&2, List<&2, A>>:
  opt_map(List<&2, A>, List<&2, A>, tail, xs => Con{head, xs})

def opt_zip(
  -A: Data, -B: Data, ma: Maybe<&2, A>, mb: Maybe<&2, B>
) -> Maybe<&2, Sigma<&2, &2, A, _ => B>>:
  match ma mb:
    case Some{a} Some{b}:
      Some{(a, b)}
    case _ _:
      None{}
