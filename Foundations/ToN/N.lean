prelude

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L26-L30
-- With prelude alone, Lean lacks the runtime markers lcErased and lcAny
-- used when compiling inductive types and structures. This import also makes axioms available.
-- Run `lake build +Foundations.CheckAxioms` to catch direct or indirect uses in N.
import Init.Prelude

namespace N

local syntax (name := primeLevel) "prime_level " orelse(num, ident) : command

local macro_rules (kind := primeLevel)
  | command => do
    let input := command.getArg 1
    let name := match input.getArg 0 with
      | .atom info digits => Lean.Syntax.ident info digits.toRawSubstring (.mkSimple digits) .nil
      | _ => input
    let names := Lean.mkNullNode (Array.empty.push name)
    let args := (Array.empty.push (Lean.mkAtom "universe")).push names
    return (Lean.mkNode `Lean.Parser.Command.universe args).raw

prime_level 1

inductive Nonempty (α : Sort «1») : Prop where
  | intro (value : α) : Nonempty α

inductive Time.Prime (before : Sort «1») : Sort («1» + 1) where
  | private previous : before → Time.Prime before
  | private self

def Time.Prime.next (before : Sort «1») : Time.Prime.{«1» + 1} (Time.Prime.{«1»} before) :=
  .self

theorem Time.Prime.next_nonempty (before : Sort «1») :
    N.Nonempty (Time.Prime (Time.Prime before)) :=
  N.Nonempty.intro (Time.Prime.next before)

structure Space.Prime {before : Sort «1»} : Sort («1» + 1) where
  memory : Time.Prime.{«1»} before

end N
