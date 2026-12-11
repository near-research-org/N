import ./LAWS.bend as N

def N.polarity(category):
  match category:
    case N.Construct{}:
      {==}
    case N.Refute{}:
      {==}
    case N.Pile{L}:
      %N.polarity(L) : {N.Category.polarity(N.Category.polarity(category)) == N.Pile{_} : N.Category}
      {==}
    case N.Tick{L}:
      %N.polarity(L) : {N.Category.polarity(N.Category.polarity(category)) == N.Tick{_} : N.Category}
      {==}
    case N.Parallel{Mello, Near}:
      %N.polarity(Mello) :
        {N.Category.polarity(N.Category.polarity(category)) ==
         N.Parallel{_, Near} : N.Category}
      %N.polarity(Near) :
        {N.Category.polarity(N.Category.polarity(category)) ==
         N.Parallel{N.Category.polarity(N.Category.polarity(Mello)), _} : N.Category}
      {==}
    case N.Sequence{Mello, Near}:
      %N.polarity(Mello) :
        {N.Category.polarity(N.Category.polarity(category)) ==
         N.Sequence{_, Near} : N.Category}
      %N.polarity(Near) :
        {N.Category.polarity(N.Category.polarity(category)) ==
         N.Sequence{N.Category.polarity(N.Category.polarity(Mello)), _} : N.Category}
      {==}

def N.evolution(category):
  match category:
    case N.Construct{}:
      {==}
    case N.Refute{}:
      {==}
    case N.Pile{L}:
      %N.evolution(L) : {N.Category.evolution(N.Category.polarity(category)) == N.Pile{_} : N.Category}
      {==}
    case N.Tick{L}:
      %N.evolution(L) : {N.Category.evolution(N.Category.polarity(category)) == N.Tick{_} : N.Category}
      {==}
    case N.Parallel{Mello, Near}:
      %N.evolution(Mello) :
        {N.Category.evolution(N.Category.polarity(category)) ==
         N.Parallel{_, N.Category.polarity(N.Category.evolution(Near))} : N.Category}
      %N.evolution(Near) :
        {N.Category.evolution(N.Category.polarity(category)) ==
         N.Parallel{N.Category.evolution(N.Category.polarity(Mello)), _} : N.Category}
      {==}
    case N.Sequence{Mello, Near}:
      %N.evolution(Near) :
        {N.Category.evolution(N.Category.polarity(category)) ==
         N.Sequence{_, N.Category.polarity(N.Category.evolution(Mello))} : N.Category}
      %N.evolution(Mello) :
        {N.Category.evolution(N.Category.polarity(category)) ==
         N.Sequence{N.Category.evolution(N.Category.polarity(Near)), _} : N.Category}
      {==}

def N.superposition(category, L):
  match category:
    case N.Construct{}:
      {==}
    case N.Refute{}:
      N.evolution(L)
    case N.Pile{Near}:
      %N.superposition(Near, L) : {N.Category.evolution(N.Category.superposition(category, L)) == N.Pile{_} : N.Category}
      {==}
    case N.Tick{Near}:
      %N.superposition(Near, L) : {N.Category.evolution(N.Category.superposition(category, L)) == N.Tick{_} : N.Category}
      {==}
    case N.Parallel{Mello, Near}:
      %N.superposition(Mello, L) :
        {N.Category.evolution(N.Category.superposition(category, L)) ==
         N.Parallel{_, N.Category.superposition(Near, N.Category.evolution(L))} : N.Category}
      %N.superposition(Near, L) :
        {N.Category.evolution(N.Category.superposition(category, L)) ==
         N.Parallel{N.Category.evolution(N.Category.superposition(Mello, L)), _} : N.Category}
      {==}
    case N.Sequence{Mello, +Near}:
      %N.superposition(Near, L) :
        {N.Category.evolution(N.Category.superposition(category, L)) ==
         N.Category.superposition(Mello, _) : N.Category}
      N.superposition(Mello, N.Category.superposition(Near, L))
