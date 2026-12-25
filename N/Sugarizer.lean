module
public import Verifier
public meta import Verifier
public meta import Lean.Elab.Command

/-! N declarations and ordered phase lists share the same row syntax. -/
namespace Sugarizer
public meta section
open Lean

private def text (id : Ident) : String := id.getId.toString
private def child (id : Ident) := mkIdentFrom id (id.getId ++ `dynamics)

/-- Declare a subject, its short alias and its initial fields. -/
syntax (name := defineN) withPosition("define " ident " as " ident
  (colGt "with " ident " as " ident)+) : command
/-- Attach an ordered, repeating phase table to the declared subject. -/
syntax (name := dynamizeN) withPosition("dynamize " ident " as " ident
  (colGt "with " ident " as " ident)+) : command

macro_rules
  | `(define $name:ident as $sym:ident $[with $key:ident as $value:ident]*) => do
    let fields := (key.map text).toList.zip (value.map text).toList
    unless N.validFields fields do
      Macro.throwErrorAt name "each field must be defined exactly once"
    `(@[expose] public def $name : N.Definition :=
        ⟨$(quote (text name)), $(quote (text sym)), $(quote fields)⟩
      public abbrev $sym := $name)
  | `(dynamize $name:ident as $sym:ident $[with $key:ident as $value:ident]*) => do
    let phases := (key.map text).toList.zip (value.map text).toList
    unless N.validPhases phases do
      Macro.throwErrorAt name "a phase name and its alias must always occur together"
    let first :: rest := phases | Macro.throwErrorAt name "expected at least one phase"
    `(@[expose] public def $(child name) : N.Dynamics :=
        N.Definition.dynamize $name $(quote (text name)) $(quote (text sym))
          (by decide) $(quote first) $(quote rest)
      public abbrev $(child sym) := $(child name))

end
end Sugarizer
