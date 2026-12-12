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

law Laws.endpoints:
  for input: N.Category
  for output: N.Category
  {interaction(input, output) == N.Sequence{input, output} : N.Category}

def Laws.endpoints(input, output):
  {==}

law Laws.agreement:
  for prediction: N.Category
  for observed: N.Category
  {feedback(prediction, observed) == Equality.equal(prediction, observed) : N.Category}

def Laws.agreement(prediction, observed):
  {==}

law Laws.disagreement:
  for +prediction: N.Category
  for +observed: N.Category
  for different: {prediction == observed : N.Category} -> {N.Refute{} == N.Construct{} : N.Category}
  {feedback(prediction, observed) == N.Refute{} : N.Category}

def Laws.disagreement(prediction, observed, different):
  Equality.Laws.distinct(prediction, observed, different)
