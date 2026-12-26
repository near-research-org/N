module
prelude

/-!
# N's verification rules

The caller supplies names, a way to compare two names, and rows in source
order. This file imports nothing. A check selects one of two outcomes, so
the caller chooses how to represent acceptance and rejection.
-/

namespace N.Verifier

/-- Choose the first outcome on success and the second on failure. -/
public abbrev Check := ∀ (Result : Type), Result → Result → Result

/-- Compare two names without depending on a representation of text. -/
public abbrev Compare (Name : Type) := Name → Name → Check

/-- A block is a fold. Each row supplies its name, its value and the rest. -/
public abbrev Rows (Name : Type) :=
  ∀ {State : Type 1}, (Name → Name → State → State) → State → State

-- Inline at the call site, where concrete data types are known.

/-- Accept unconditionally. -/
@[expose, macro_inline] public def accept : Check := fun _ yes _ => yes

/-- Reject unconditionally. -/
@[expose, macro_inline] public def reject : Check := fun _ _ no => no

/-- Both checks must succeed. -/
@[expose, macro_inline] public def both (a b : Check) : Check := fun R yes no => a R (b R yes no) no

/-- The name and symbol in both headers must agree. -/
@[expose, macro_inline] public def matches {Name : Type} (same : Compare Name)
    (name symbol otherName otherSymbol : Name) : Check :=
  both (same name otherName) (same symbol otherSymbol)

/-- Require a nonempty block. Each row adds a constraint on every later row. -/
@[expose, macro_inline] public def checkRows {Name : Type} (rows : Rows Name)
    (compatible : Name → Name → Compare Name) : Check :=
  let nonempty := rows (State := Check) (fun _ _ _ => accept) reject
  let step := fun (name value : Name) (rest : Compare Name → Check) (allowed : Compare Name) =>
    let next := fun n v => both (allowed n v) (compatible name value n v)
    both (allowed name value) (rest next)
  let scan := rows (State := Compare Name → Check) step (fun _ => accept)
  both nonempty (scan fun _ _ => accept)

/-- Two fields cannot have the same name, even if their values agree. -/
@[expose, macro_inline] public def validFields {Name : Type} (same : Compare Name) (rows : Rows Name) : Check :=
  checkRows rows fun name _ other _ R yes no => same name other R no yes

/-- Equal names require equal symbols. Different names require different
symbols. Repeating exactly the same pair is a separate, valid tick. -/
@[expose, macro_inline] public def validPhases {Name : Type} (same : Compare Name) (rows : Rows Name) : Check :=
  checkRows rows fun name symbol otherName otherSymbol R yes no =>
    let sameSymbol := same symbol otherSymbol
    same name otherName R (sameSymbol R yes no) (sameSymbol R no yes)

/-- Decide the whole declaration. The caller supplies the result for each outcome,
so the rules need neither strings nor a diagnostic type. -/
@[expose, macro_inline] public def verify {Name Result : Type} (same : Compare Name)
    (name symbol : Name) (fields : Rows Name)
    (subject alias : Name) (phases : Rows Name)
    (ok badAlias badFields wrongSubject badPhases : Result) : Result :=
  let cycle := validPhases same phases Result ok badPhases
  let target := matches same name symbol subject alias Result cycle wrongSubject
  let body := validFields same fields Result target badFields
  same name symbol Result badAlias body

end N.Verifier
