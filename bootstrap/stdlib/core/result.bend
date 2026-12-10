# Generic `Result` combinators for Stage-0 bootstrap modules.
import Base

def res_is_ok(-E: Data, -A: Data, r: Result<&2, &2, E, A>) -> Bool:
  match r:
    case Done{_}:
      True{}
    case Fail{_}:
      False{}

def res_is_err(-E: Data, -A: Data, r: Result<&2, &2, E, A>) -> Bool:
  Bool.not(res_is_ok(E, A, r))

def res_unwrap_or(-E: Data, -A: Data, r: Result<&2, &2, E, A>, d: A) -> A:
  match r:
    case Done{x}:
      x
    case Fail{_}:
      d

def res_err_or(-E: Data, -A: Data, r: Result<&2, &2, E, A>, d: E) -> E:
  match r:
    case Done{_}:
      d
    case Fail{e}:
      e

def res_to_opt(-E: Data, -A: Data, r: Result<&2, &2, E, A>) -> Maybe<&2, A>:
  match r:
    case Done{x}:
      Some{x}
    case Fail{_}:
      None{}

def res_from_opt(-E: Data, -A: Data, m: Maybe<&2, A>, err: E) -> Result<&2, &2, E, A>:
  match m:
    case Some{x}:
      Done{x}
    case None{}:
      Fail{err}

def res_map(-E: Data, -A: Data, -B: Data, r: Result<&2, &2, E, A>, f: A -> B) -> Result<&2, &2, E, B>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{x}:
      Done{f(x)}

def res_map_err(-E: Data, -F: Data, -A: Data, r: Result<&2, &2, E, A>, f: E -> F) -> Result<&2, &2, F, A>:
  match r:
    case Fail{e}:
      Fail{f(e)}
    case Done{x}:
      Done{x}

def res_and_then(
  -E: Data, -A: Data, -B: Data,
  r: Result<&2, &2, E, A>, f: A -> Result<&2, &2, E, B>
) -> Result<&2, &2, E, B>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{x}:
      f(x)

def res_zip(
  -E: Data, -A: Data, -B: Data,
  ra: Result<&2, &2, E, A>, rb: Result<&2, &2, E, B>
) -> Result<&2, &2, E, Sigma<&2, &2, A, _ => B>>:
  match ra rb:
    case Fail{e} _:
      Fail{e}
    case _ Fail{e}:
      Fail{e}
    case Done{a} Done{b}:
      Done{(a, b)}
