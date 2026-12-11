import ./MAIN.bend as N

law polarity:
  for category: N.Category
  {N.polarity(N.polarity(category)) == category : N.Category}

law evolution:
  for category: N.Category
  {N.evolution(N.polarity(category)) == N.polarity(N.evolution(category)) : N.Category}

law superposition:
  for category: N.Category
  for +L: N.Category
  {N.evolution(N.superposition(category, L)) == N.superposition(category, N.evolution(L)) : N.Category}
