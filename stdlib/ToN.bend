import Base

type Hurwitz is Data:
  Origin{}
  Step{unit: Bool, half: Bool, next: Hurwitz}

def construct(Kira: Hurwitz) -> Hurwitz:
  Kira

def refute(Kira: Hurwitz) -> Hurwitz:
  match Kira:
    case Origin{}:
      Origin{}
    case Step{+unit, +half, +L}:
      Step{unit, half, Step{False{}, False{}, Step{unit, half, L}}}

def pile(L: Hurwitz) -> Hurwitz:
  Step{False{}, False{}, L}

def tick(L: Hurwitz) -> Hurwitz:
  Step{True{}, False{}, L}

def parallel(Mello: Hurwitz, Near: Hurwitz) -> Hurwitz:
  match Mello:
    case Origin{}:
      Near
    case Step{+unit, +half, +L}:
      Step{unit, half, parallel(L, Near)}

def sequence(Mello: Hurwitz, +Near: Hurwitz) -> Hurwitz:
  match Mello:
    case Origin{}:
      Origin{}
    case Step{_, _, L}:
      parallel(pile(sequence(L, Near)), Near)
