type Category is Data:
  Construct{}
  Refute{}
  Pile{l: Category}
  Tick{l: Category}
  Parallel{mello: Category, near: Category}
  Sequence{mello: Category, near: Category}

def Category.polarity(Kira: Category) -> Category:
  match Kira:
    case Construct{}:
      Refute{}
    case Refute{}:
      Construct{}
    case Pile{L}:
      Pile{Category.polarity(L)}
    case Tick{L}:
      Tick{Category.polarity(L)}
    case Parallel{Mello, Near}:
      Parallel{Category.polarity(Mello), Category.polarity(Near)}
    case Sequence{Mello, Near}:
      Sequence{Category.polarity(Near), Category.polarity(Mello)}

def Category.evolution(Kira: Category) -> Category:
  match Kira:
    case Construct{}:
      Tick{Construct{}}
    case Refute{}:
      Tick{Refute{}}
    case Pile{L}:
      Pile{Category.evolution(L)}
    case Tick{L}:
      Tick{Category.evolution(L)}
    case Parallel{Mello, Near}:
      Parallel{Category.evolution(Mello), Category.evolution(Near)}
    case Sequence{Mello, Near}:
      Sequence{Category.evolution(Mello), Category.evolution(Near)}

def Category.superposition(Kira: Category, +L: Category) -> Category:
  match Kira:
    case Construct{}:
      L
    case Refute{}:
      Category.polarity(L)
    case Pile{Near}:
      Pile{Category.superposition(Near, L)}
    case Tick{Near}:
      Tick{Category.superposition(Near, L)}
    case Parallel{Mello, Near}:
      Parallel{Category.superposition(Mello, L), Category.superposition(Near, L)}
    case Sequence{Mello, Near}:
      Category.superposition(Mello, Category.superposition(Near, L))

law polarity:
  for category: Category
  {Category.polarity(Category.polarity(category)) == category : Category}

law evolution:
  for category: Category
  {Category.evolution(Category.polarity(category)) == Category.polarity(Category.evolution(category)) : Category}

law superposition:
  for category: Category
  for +L: Category
  {Category.evolution(Category.superposition(category, L)) == Category.superposition(category, Category.evolution(L)) : Category}
