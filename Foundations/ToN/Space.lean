prelude

universe «1»

abbrev Space : Type («1» + 1) := Type «1»

private inductive NoPoints : Type «1» where

def Space.empty : Space.{«1»} := NoPoints.{«1»}
