import ../ToN/main.bend as N

def zero() -> N.Category:
  N.Construct{}

def successor(n: N.Category) -> N.Category:
  N.Tick{n}
