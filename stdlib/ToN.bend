type Particle is Data:
  Birth{}
  Vacuum{shell: Particle}
  Boson{shell: Particle}
  Fermion{shell: Particle}
  Coupled{shell: Particle}

def construct(Kira: Particle) -> Particle:
  Kira
