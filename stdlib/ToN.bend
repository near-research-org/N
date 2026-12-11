type Particle is Data:
  Birth{}
  Vacuum{shell: Particle}
  Boson{shell: Particle}
  Fermion{shell: Particle}
  Coupled{shell: Particle}

type Category is Data:
  Construct{particle: Particle}
  Refute{particle: Particle}
  Pile{l: Category}
  Tick{l: Category}
  Parallel{mello: Category, near: Category}
  Sequence{mello: Category, near: Category}
