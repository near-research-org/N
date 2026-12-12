import ../N.bend as N
import ../collections/Pair.bend as Pair

def model(parameters: N.Category, +state: N.Category, samples: N.Category) -> N.Category:
  N.Parallel{N.Parallel{parameters, Pair.first(state)}, N.Parallel{Pair.second(state), samples}}

law Laws.model:
  for parameters: N.Category
  for local: N.Category
  for global: N.Category
  for samples: N.Category
  {model(parameters, N.Parallel{local, global}, samples) ==
   N.Parallel{N.Parallel{parameters, local}, N.Parallel{global, samples}} : N.Category}

def Laws.model(parameters, local, global, samples):
  {==}

def parameters(live: N.Category) -> N.Category:
  Pair.first(Pair.first(live))

law Laws.parameters:
  for values: N.Category
  for state: N.Category
  for samples: N.Category
  {parameters(model(values, state, samples)) == values : N.Category}

def Laws.parameters(values, state, samples):
  {==}

def state(+live: N.Category) -> N.Category:
  N.Parallel{Pair.second(Pair.first(live)), Pair.first(Pair.second(live))}

law Laws.state:
  for values: N.Category
  for local: N.Category
  for global: N.Category
  for samples: N.Category
  {state(model(values, N.Parallel{local, global}, samples)) == N.Parallel{local, global} : N.Category}

def Laws.state(values, local, global, samples):
  {==}

def samples(live: N.Category) -> N.Category:
  Pair.second(Pair.second(live))

law Laws.samples:
  for values: N.Category
  for state: N.Category
  for history: N.Category
  {samples(model(values, state, history)) == history : N.Category}

def Laws.samples(values, state, history):
  {==}

def update(+live: N.Category, next: N.Category) -> N.Category:
  model(parameters(live), next, samples(live))

law Laws.update:
  for live: N.Category
  for next: N.Category
  {N.Parallel{parameters(update(live, next)), samples(update(live, next))} ==
   N.Parallel{parameters(live), samples(live)} : N.Category}

def Laws.update(live, next):
  {==}

law Laws.replace:
  for +live: N.Category
  for local: N.Category
  for global: N.Category
  {state(update(live, N.Parallel{local, global})) == N.Parallel{local, global} : N.Category}

def Laws.replace(live, local, global):
  Laws.state(parameters(live), local, global, samples(live))
