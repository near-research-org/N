import ../stdlib/N.bend as N

def weight(length: N.Category) -> N.Category:
  N.Parallel{N.Tick{N.Construct{}}, length}

law Laws.weight:
  for length: N.Category
  {N.Parallel{weight(N.Construct{}), weight(N.Tick{length})} ==
   N.Parallel{N.Parallel{N.Tick{N.Construct{}}, N.Construct{}},
              N.Parallel{N.Tick{N.Construct{}}, N.Tick{length}}} : N.Category}

def Laws.weight(length):
  {==}
