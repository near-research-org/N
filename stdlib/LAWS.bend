import Base
import ./ToN.bend as ToN

def invert(Kira: ToN.N) -> ToN.N:
  match Kira:
    case ToN.Construct{}:
      ToN.Refute{}
    case ToN.Refute{}:
      ToN.Construct{}
    case ToN.Pile{L}:
      ToN.Pile{invert(L)}
    case ToN.Tick{L}:
      ToN.Tick{invert(L)}
    case ToN.Parallel{Mello, Near}:
      ToN.Parallel{invert(Mello), invert(Near)}
    case ToN.Sequence{Mello, Near}:
      ToN.Sequence{invert(Near), invert(Mello)}
