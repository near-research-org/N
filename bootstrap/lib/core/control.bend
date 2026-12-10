# Lazy conditional branching for Bend 2's eager strict evaluation semantics.
import Base

def when(-A: Type, c: Bool, t: Unit -> A, e: Unit -> A) -> A:
  match c:
    case True{}:
      t(Unit{})
    case False{}:
      e(Unit{})
