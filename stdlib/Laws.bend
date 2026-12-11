import Base
import ./ToN.bend as ToN

def invert(Kira: ToN.N) -> ToN.N:
  match Kira:
    case ToN.Construct{}:
      ToN.Refute{}
    case ToN.Refute{}:
      ToN.Construct{}
