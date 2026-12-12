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
    case Construct{}: {==}
    case Refute{}: {==}
    case Pile{L}:
      %Laws.polarity(L) : {polarity(polarity(category)) == Pile{_} : Category}
      {==}
    case Tick{L}:
      %Laws.polarity(L) : {polarity(polarity(category)) == Tick{_} : Category}
      {==}
    case Parallel{Mello, Near}:
      %Laws.polarity(Mello) :
        {polarity(polarity(category)) ==
         Parallel{_, Near} : Category}
      %Laws.polarity(Near) :
        {polarity(polarity(category)) ==
         Parallel{polarity(polarity(Mello)), _} : Category}
      {==}
    case Sequence{Mello, Near}:
      %Laws.polarity(Mello) :
        {polarity(polarity(category)) ==
         Sequence{_, Near} : Category}
      %Laws.polarity(Near) :
        {polarity(polarity(category)) ==
         Sequence{polarity(polarity(Mello)), _} : Category}
      {==}

law Laws.polarity_constructors:
  for inner: Category
  for left: Category
  for right: Category
  {Parallel{Parallel{polarity(Construct{}), polarity(Refute{})},
            Parallel{Parallel{polarity(Pile{inner}), polarity(Tick{inner})},
                     Parallel{polarity(Parallel{left, right}),
                              polarity(Sequence{left, right})}}} ==
   Parallel{Parallel{Refute{}, Construct{}},
            Parallel{Parallel{Pile{polarity(inner)}, Tick{polarity(inner)}},
                     Parallel{Parallel{polarity(left), polarity(right)},
                              Sequence{polarity(right), polarity(left)}}}} : Category}

def Laws.polarity_constructors(inner, left, right):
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
    case Construct{}: {==}
    case Refute{}: {==}
    case Pile{L}:
      %Laws.evolution(L) : {evolution(polarity(category)) == Pile{_} : Category}
      {==}
    case Tick{L}:
      %Laws.evolution(L) : {evolution(polarity(category)) == Tick{_} : Category}
      {==}
    case Parallel{Mello, Near}:
      %Laws.evolution(Mello) :
        {evolution(polarity(category)) ==
         Parallel{_, polarity(evolution(Near))} : Category}
      %Laws.evolution(Near) :
        {evolution(polarity(category)) ==
         Parallel{evolution(polarity(Mello)), _} : Category}
      {==}
    case Sequence{Mello, Near}:
      %Laws.evolution(Near) :
        {evolution(polarity(category)) ==
         Sequence{_, polarity(evolution(Mello))} : Category}
      %Laws.evolution(Mello) :
        {evolution(polarity(category)) ==
         Sequence{evolution(polarity(Near)), _} : Category}
      {==}

law Laws.evolution_constructors:
  for inner: Category
  for left: Category
  for right: Category
  {Parallel{Parallel{evolution(Construct{}), evolution(Refute{})},
            Parallel{Parallel{evolution(Pile{inner}), evolution(Tick{inner})},
                     Parallel{evolution(Parallel{left, right}),
                              evolution(Sequence{left, right})}}} ==
   Parallel{Parallel{Tick{Construct{}}, Tick{Refute{}}},
            Parallel{Parallel{Pile{evolution(inner)}, Tick{evolution(inner)}},
                     Parallel{Parallel{evolution(left), evolution(right)},
                              Sequence{evolution(left), evolution(right)}}}} : Category}

def Laws.evolution_constructors(inner, left, right):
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
    case Construct{}: {==}
    case Refute{}:
      Laws.evolution(L)
    case Pile{Near}:
      %Laws.superposition(Near, L) : {evolution(superposition(category, L)) == Pile{_} : Category}
      {==}
    case Tick{Near}:
      %Laws.superposition(Near, L) : {evolution(superposition(category, L)) == Tick{_} : Category}
      {==}
    case Parallel{Mello, Near}:
      %Laws.superposition(Mello, L) :
        {evolution(superposition(category, L)) ==
         Parallel{_, superposition(Near, evolution(L))} : Category}
      %Laws.superposition(Near, L) :
        {evolution(superposition(category, L)) ==
         Parallel{evolution(superposition(Mello, L)), _} : Category}
      {==}
    case Sequence{Mello, +Near}:
      %Laws.superposition(Near, L) :
        {evolution(superposition(category, L)) ==
         superposition(Mello, _) : Category}
      Laws.superposition(Mello, superposition(Near, L))

law Laws.superposition_constructors:
  for inner: Category
  for left: Category
  for right: Category
  for +value: Category
  {Parallel{Parallel{superposition(Construct{}, value), superposition(Refute{}, value)},
            Parallel{Parallel{superposition(Pile{inner}, value), superposition(Tick{inner}, value)},
                     Parallel{superposition(Parallel{left, right}, value),
                              superposition(Sequence{left, right}, value)}}} ==
   Parallel{Parallel{value, polarity(value)},
            Parallel{Parallel{Pile{superposition(inner, value)}, Tick{superposition(inner, value)}},
                     Parallel{Parallel{superposition(left, value), superposition(right, value)},
                              superposition(left, superposition(right, value))}}} : Category}

def Laws.superposition_constructors(inner, left, right, value):
  {==}
