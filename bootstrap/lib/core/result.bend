# Generic `Result` combinators for Stage-0 bootstrap modules.
import Base

def res_is_ok(-E: Data, -A: Data, r: Result<&2, &2, E, A>) -> Bool:
  match r:
    case Done{_}:
      True{}
    case Fail{_}:
      False{}

def res_to_opt(-E: Data, -A: Data, r: Result<&2, &2, E, A>) -> Maybe<&2, A>:
  match r:
    case Done{x}:
      Some{x}
    case Fail{_}:
      None{}

def res_err_or(-E: Data, -A: Data, r: Result<&2, &2, E, A>, d: E) -> E:
  match r:
    case Done{_}:
      d
    case Fail{e}:
      e

def res_map(-E: Data, -A: Data, -B: Data, r: Result<&2, &2, E, A>, f: A -> B) -> Result<&2, &2, E, B>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{x}:
      Done{f(x)}

def res_and_then(
  -E: Data, -A: Data, -B: Data,
  r: Result<&2, &2, E, A>, f: A -> Result<&2, &2, E, B>
) -> Result<&2, &2, E, B>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{x}:
      f(x)
