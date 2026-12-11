import Base

type N is Data:
  Construct{}
  Refute{}
  Pile{n: N}
  Tick{n: N}
  Parallel{m: N, l: N}
  Sequence{m: N, l: N}

def invert(Kira: N) -> N:
  match Kira:
    case Construct{}:
      Refute{}
    case Refute{}:
      Construct{}
    case Pile{L}:
      Pile{invert(L)}
    case Tick{L}:
      Tick{invert(L)}
    case Parallel{Mello, Near}:
      Parallel{invert(Mello), invert(Near)}
    case Sequence{Mello, Near}:
      Sequence{invert(Near), invert(Mello)}
