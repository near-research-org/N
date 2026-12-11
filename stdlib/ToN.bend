type Particle is Data:
  Birth{}
  Step{unit: Bool, half: Bool, next: Particle}

def construct(Kira: Particle) -> Particle:
  Kira

def refute(Kira: Particle) -> Particle:
  match Kira:
    case Birth{}:
      Birth{}
    case Step{+unit, +half, +L}:
      Step{unit, half, Step{False{}, False{}, Step{unit, half, L}}}

def pile(L: Particle) -> Particle:
  Step{False{}, False{}, L}

def tick(L: Particle) -> Particle:
  Step{True{}, False{}, L}

def parallel(Mello: Particle, Near: Particle) -> Particle:
  match Mello:
    case Birth{}:
      Near
    case Step{+unit, +half, +L}:
      Step{unit, half, parallel(L, Near)}

def sequence(Mello: Particle, +Near: Particle) -> Particle:
  match Mello:
    case Birth{}:
      Birth{}
    case Step{_, _, L}:
      parallel(pile(sequence(L, Near)), Near)
