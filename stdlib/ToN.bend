import Base

type Spacetime is Data:
  Origin{}
  Step{unit: Bool, half: Bool, next: Spacetime}

def construct(Kira: Spacetime) -> Spacetime:
  Kira

def refute(Kira: Spacetime) -> Spacetime:
  match Kira:
    case Origin{}:
      Origin{}
    case Step{+unit, +half, +L}:
      Step{unit, half, Step{False{}, False{}, Step{unit, half, L}}}

def pile(L: Spacetime) -> Spacetime:
  Step{False{}, False{}, L}

def tick(L: Spacetime) -> Spacetime:
  Step{True{}, False{}, L}

def parallel(Mello: Spacetime, Near: Spacetime) -> Spacetime:
  match Mello:
    case Origin{}:
      Near
    case Step{+unit, +half, +L}:
      Step{unit, half, parallel(L, Near)}

def sequence(Mello: Spacetime, +Near: Spacetime) -> Spacetime:
  match Mello:
    case Origin{}:
      Origin{}
    case Step{_, _, L}:
      parallel(pile(sequence(L, Near)), Near)
