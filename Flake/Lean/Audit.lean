/-! Run the single-root axiom auditor once for each requested module. -/

/-- An empty allowlist excludes even the standard Lean axioms. -/
def main (modules : List String) : IO UInt32 := do
  if modules.isEmpty then
    throw <| IO.userError "expected at least one module to audit"
  let mut status := 0
  for name in modules do
    let child ← IO.Process.spawn {
      cmd := "axiom-audit"
      args := #["--root", name, "--modules", name, "--allow="]
    }
    let code ← child.wait
    if code != 0 then status := code
  if status == 0 then
    IO.println s!"n-audit: checked {modules.length} modules with an empty axiom allowlist."
  return status
