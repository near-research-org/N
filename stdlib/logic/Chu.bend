import ../N.bend as N
import ./Equality.bend as Equality

def interaction(input: N.Category, output: N.Category) -> N.Category:
  N.Sequence{input, output}

law Laws.interaction:
  for input: N.Category
  for output: N.Category
  {N.polarity(interaction(input, output)) ==
   interaction(N.polarity(output), N.polarity(input)) : N.Category}

def Laws.interaction(input, output):
  {==}

def feedback(prediction: N.Category, observed: N.Category) -> N.Category:
  Equality.equal(prediction, observed)

law Laws.feedback:
  for observation: N.Category
  {feedback(observation, observation) == N.Construct{} : N.Category}

def Laws.feedback(observation):
  Equality.Laws.equal(observation)
