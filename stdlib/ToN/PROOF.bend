import ./LAWS.bend as Laws
import ./MAIN.bend as N

def Laws.polarity(category):
  match category:
    case N.Construct{}:
      {==}
    case N.Refute{}:
      {==}
    case N.Pile{L}:
      %Laws.polarity(L) : {N.polarity(N.polarity(category)) == N.Pile{_} : N.Category}
      {==}
    case N.Tick{L}:
      %Laws.polarity(L) : {N.polarity(N.polarity(category)) == N.Tick{_} : N.Category}
      {==}
    case N.Parallel{Mello, Near}:
      %Laws.polarity(Mello) :
        {N.polarity(N.polarity(category)) ==
         N.Parallel{_, Near} : N.Category}
      %Laws.polarity(Near) :
        {N.polarity(N.polarity(category)) ==
         N.Parallel{N.polarity(N.polarity(Mello)), _} : N.Category}
      {==}
    case N.Sequence{Mello, Near}:
      %Laws.polarity(Mello) :
        {N.polarity(N.polarity(category)) ==
         N.Sequence{_, Near} : N.Category}
      %Laws.polarity(Near) :
        {N.polarity(N.polarity(category)) ==
         N.Sequence{N.polarity(N.polarity(Mello)), _} : N.Category}
      {==}

def Laws.evolution(category):
  match category:
    case N.Construct{}:
      {==}
    case N.Refute{}:
      {==}
    case N.Pile{L}:
      %Laws.evolution(L) : {N.evolution(N.polarity(category)) == N.Pile{_} : N.Category}
      {==}
    case N.Tick{L}:
      %Laws.evolution(L) : {N.evolution(N.polarity(category)) == N.Tick{_} : N.Category}
      {==}
    case N.Parallel{Mello, Near}:
      %Laws.evolution(Mello) :
        {N.evolution(N.polarity(category)) ==
         N.Parallel{_, N.polarity(N.evolution(Near))} : N.Category}
      %Laws.evolution(Near) :
        {N.evolution(N.polarity(category)) ==
         N.Parallel{N.evolution(N.polarity(Mello)), _} : N.Category}
      {==}
    case N.Sequence{Mello, Near}:
      %Laws.evolution(Near) :
        {N.evolution(N.polarity(category)) ==
         N.Sequence{_, N.polarity(N.evolution(Mello))} : N.Category}
      %Laws.evolution(Mello) :
        {N.evolution(N.polarity(category)) ==
         N.Sequence{N.evolution(N.polarity(Near)), _} : N.Category}
      {==}

def Laws.superposition(category, L):
  match category:
    case N.Construct{}:
      {==}
    case N.Refute{}:
      Laws.evolution(L)
    case N.Pile{Near}:
      %Laws.superposition(Near, L) : {N.evolution(N.superposition(category, L)) == N.Pile{_} : N.Category}
      {==}
    case N.Tick{Near}:
      %Laws.superposition(Near, L) : {N.evolution(N.superposition(category, L)) == N.Tick{_} : N.Category}
      {==}
    case N.Parallel{Mello, Near}:
      %Laws.superposition(Mello, L) :
        {N.evolution(N.superposition(category, L)) ==
         N.Parallel{_, N.superposition(Near, N.evolution(L))} : N.Category}
      %Laws.superposition(Near, L) :
        {N.evolution(N.superposition(category, L)) ==
         N.Parallel{N.evolution(N.superposition(Mello, L)), _} : N.Category}
      {==}
    case N.Sequence{Mello, +Near}:
      %Laws.superposition(Near, L) :
        {N.evolution(N.superposition(category, L)) ==
         N.superposition(Mello, _) : N.Category}
      Laws.superposition(Mello, N.superposition(Near, L))
