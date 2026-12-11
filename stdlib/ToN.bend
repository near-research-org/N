type Category is Data:
  Construct{}
  Refute{}
  Pile{l: Category}
  Tick{l: Category}
  Parallel{mello: Category, near: Category}
  Sequence{mello: Category, near: Category}

def polarity(Kira: Category) -> Category:
  match Kira:
    case Construct{}:
      Refute{}
    case Refute{}:
      Construct{}
    case Pile{L}:
      Pile{polarity(L)}
    case Tick{L}:
      Tick{polarity(L)}
    case Parallel{Mello, Near}:
      Parallel{polarity(Mello), polarity(Near)}
    case Sequence{Mello, Near}:
      Sequence{polarity(Near), polarity(Mello)}

def evolution(Kira: Category) -> Category:
  match Kira:
    case Construct{}:
      Tick{Construct{}}
    case Refute{}:
      Tick{Refute{}}
    case Pile{L}:
      Pile{evolution(L)}
    case Tick{L}:
      Tick{evolution(L)}
    case Parallel{Mello, Near}:
      Parallel{evolution(Mello), evolution(Near)}
    case Sequence{Mello, Near}:
      Sequence{evolution(Mello), evolution(Near)}
