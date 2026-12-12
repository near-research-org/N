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

law Laws.polarity:
  for category: Category
  {polarity(polarity(category)) == category : Category}

def Laws.polarity(category):
  match category:
    case Construct{}:
      -step: {polarity(Construct{}) == Refute{} : Category} = {==}
      {==}
    case Refute{}:
      -step: {polarity(Refute{}) == Construct{} : Category} = {==}
      {==}
    case Pile{L}:
      -step: {polarity(Pile{L}) == Pile{polarity(L)} : Category} = {==}
      %Laws.polarity(L) : {polarity(polarity(category)) == Pile{_} : Category}
      {==}
    case Tick{L}:
      -step: {polarity(Tick{L}) == Tick{polarity(L)} : Category} = {==}
      %Laws.polarity(L) : {polarity(polarity(category)) == Tick{_} : Category}
      {==}
    case Parallel{Mello, Near}:
      -step: {polarity(Parallel{Mello, Near}) == Parallel{polarity(Mello), polarity(Near)} : Category} = {==}
      %Laws.polarity(Mello) :
        {polarity(polarity(category)) ==
         Parallel{_, Near} : Category}
      %Laws.polarity(Near) :
        {polarity(polarity(category)) ==
         Parallel{polarity(polarity(Mello)), _} : Category}
      {==}
    case Sequence{Mello, Near}:
      -step: {polarity(Sequence{Mello, Near}) == Sequence{polarity(Near), polarity(Mello)} : Category} = {==}
      %Laws.polarity(Mello) :
        {polarity(polarity(category)) ==
         Sequence{_, Near} : Category}
      %Laws.polarity(Near) :
        {polarity(polarity(category)) ==
         Sequence{polarity(polarity(Mello)), _} : Category}
      {==}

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

law Laws.evolution:
  for category: Category
  {evolution(polarity(category)) == polarity(evolution(category)) : Category}

def Laws.evolution(category):
  match category:
    case Construct{}:
      -step: {evolution(Construct{}) == Tick{Construct{}} : Category} = {==}
      {==}
    case Refute{}:
      -step: {evolution(Refute{}) == Tick{Refute{}} : Category} = {==}
      {==}
    case Pile{L}:
      -step: {evolution(Pile{L}) == Pile{evolution(L)} : Category} = {==}
      %Laws.evolution(L) : {evolution(polarity(category)) == Pile{_} : Category}
      {==}
    case Tick{L}:
      -step: {evolution(Tick{L}) == Tick{evolution(L)} : Category} = {==}
      %Laws.evolution(L) : {evolution(polarity(category)) == Tick{_} : Category}
      {==}
    case Parallel{Mello, Near}:
      -step: {evolution(Parallel{Mello, Near}) == Parallel{evolution(Mello), evolution(Near)} : Category} = {==}
      %Laws.evolution(Mello) :
        {evolution(polarity(category)) ==
         Parallel{_, polarity(evolution(Near))} : Category}
      %Laws.evolution(Near) :
        {evolution(polarity(category)) ==
         Parallel{evolution(polarity(Mello)), _} : Category}
      {==}
    case Sequence{Mello, Near}:
      -step: {evolution(Sequence{Mello, Near}) == Sequence{evolution(Mello), evolution(Near)} : Category} = {==}
      %Laws.evolution(Near) :
        {evolution(polarity(category)) ==
         Sequence{_, polarity(evolution(Mello))} : Category}
      %Laws.evolution(Mello) :
        {evolution(polarity(category)) ==
         Sequence{evolution(polarity(Near)), _} : Category}
      {==}

def superposition(Kira: Category, +L: Category) -> Category:
  match Kira:
    case Construct{}:
      L
    case Refute{}:
      polarity(L)
    case Pile{Near}:
      Pile{superposition(Near, L)}
    case Tick{Near}:
      Tick{superposition(Near, L)}
    case Parallel{Mello, Near}:
      Parallel{superposition(Mello, L), superposition(Near, L)}
    case Sequence{Mello, Near}:
      superposition(Mello, superposition(Near, L))

law Laws.superposition:
  for category: Category
  for +L: Category
  {evolution(superposition(category, L)) == superposition(category, evolution(L)) : Category}

def Laws.superposition(category, L):
  match category:
    case Construct{}:
      -step: {superposition(Construct{}, L) == L : Category} = {==}
      {==}
    case Refute{}:
      -step: {superposition(Refute{}, L) == polarity(L) : Category} = {==}
      Laws.evolution(L)
    case Pile{Near}:
      -step: {superposition(Pile{Near}, L) == Pile{superposition(Near, L)} : Category} = {==}
      %Laws.superposition(Near, L) : {evolution(superposition(category, L)) == Pile{_} : Category}
      {==}
    case Tick{Near}:
      -step: {superposition(Tick{Near}, L) == Tick{superposition(Near, L)} : Category} = {==}
      %Laws.superposition(Near, L) : {evolution(superposition(category, L)) == Tick{_} : Category}
      {==}
    case Parallel{Mello, Near}:
      -step: {superposition(Parallel{Mello, Near}, L) == Parallel{superposition(Mello, L), superposition(Near, L)} : Category} = {==}
      %Laws.superposition(Mello, L) :
        {evolution(superposition(category, L)) ==
         Parallel{_, superposition(Near, evolution(L))} : Category}
      %Laws.superposition(Near, L) :
        {evolution(superposition(category, L)) ==
         Parallel{evolution(superposition(Mello, L)), _} : Category}
      {==}
    case Sequence{Mello, +Near}:
      -step: {superposition(Sequence{Mello, Near}, L) == superposition(Mello, superposition(Near, L)) : Category} = {==}
      %Laws.superposition(Near, L) :
        {evolution(superposition(category, L)) ==
         superposition(Mello, _) : Category}
      Laws.superposition(Mello, superposition(Near, L))
