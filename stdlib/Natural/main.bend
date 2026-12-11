import ../ToN/main.bend as N

def zero() -> N.Category:
  N.Construct{}

def successor(n: N.Category) -> N.Category:
  N.Tick{n}

def natural(category: N.Category) -> N.Category:
  match category:
    case N.Construct{}:
      N.Construct{}
    case N.Tick{n}:
      natural(n)
    case _:
      N.Refute{}
