import FTN

/-- Print exact finite readings from the shared theory. No alternate model in the runner. -/
def main (args : List String) : IO Unit := do
  let count := (args.head? >>= String.toNat?).getD 20
  IO.println "tick,spin,force"
  for t in [1:count + 1] do
    IO.println s!"{t},{N.tickSpin t},{N.tickForce t}"
