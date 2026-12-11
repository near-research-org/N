import Base

type N is Data:
  Construct{}
  Refute{}
  Pile{n: N}
  Tick{n: N}
  Parallel{m: N, l: N}
  Sequence{m: N, l: N}
