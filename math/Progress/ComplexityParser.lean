import SAT

/-! Executable parsing for the actual prefix encoding used by the SAT target.
No complexity bound for a Turing machine is assumed by this module. -/
namespace Complexity

def parseUnary : Word → Option (ℕ × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => do
      let (n, tail) ← parseUnary rest
      pure (n + 1, tail)

def parseFormula : ℕ → Word → Option (Formula × Word)
  | 0, _ => none
  | fuel + 1, false :: false :: rest => do
      let (n, tail) ← parseUnary rest
      pure (.var n, tail)
  | fuel + 1, false :: true :: rest => do
      let (f, tail) ← parseFormula fuel rest
      pure (.neg f, tail)
  | fuel + 1, true :: false :: rest => do
      let (f, tail) ← parseFormula fuel rest
      let (g, tail') ← parseFormula fuel tail
      pure (.conj f g, tail')
  | fuel + 1, true :: true :: rest => do
      let (f, tail) ← parseFormula fuel rest
      let (g, tail') ← parseFormula fuel tail
      pure (.disj f g, tail')
  | _ + 1, _ => none

theorem parseUnary_encode (n : ℕ) (rest : Word) :
    parseUnary (List.replicate n true ++ false :: rest) = some (n, rest) := by
  induction n with
  | zero => simp [parseUnary]
  | succ n ih => simp [List.replicate_succ, parseUnary, ih]

theorem Formula.encode_length_pos (f : Formula) : 0 < f.encode.length := by
  cases f <;> simp [Formula.encode]

/-- Every encoded formula is parsed with its exact unconsumed suffix. -/
theorem parseFormula_encode (f : Formula) (fuel : ℕ) (rest : Word)
    (h : f.encode.length ≤ fuel) :
    parseFormula fuel (f.encode ++ rest) = some (f, rest) := by
  induction f generalizing fuel rest with
  | var n =>
      cases fuel with
      | zero => have := (Formula.var n).encode_length_pos; omega
      | succ fuel => simp [Formula.encode, parseFormula, List.append_assoc, parseUnary_encode]
  | neg f ih =>
      cases fuel with
      | zero => have := (Formula.neg f).encode_length_pos; omega
      | succ fuel =>
          have hf : f.encode.length ≤ fuel := by simp [Formula.encode] at h; omega
          simp [Formula.encode, parseFormula, ih fuel rest hf]
  | conj f g ihf ihg =>
      cases fuel with
      | zero => have := (Formula.conj f g).encode_length_pos; omega
      | succ fuel =>
          have hf : f.encode.length ≤ fuel := by simp [Formula.encode] at h; omega
          have hg : g.encode.length ≤ fuel := by simp [Formula.encode] at h; omega
          simp [Formula.encode, parseFormula, List.append_assoc,
            ihf fuel (g.encode ++ rest) hf, ihg fuel rest hg]
  | disj f g ihf ihg =>
      cases fuel with
      | zero => have := (Formula.disj f g).encode_length_pos; omega
      | succ fuel =>
          have hf : f.encode.length ≤ fuel := by simp [Formula.encode] at h; omega
          have hg : g.encode.length ≤ fuel := by simp [Formula.encode] at h; omega
          simp [Formula.encode, parseFormula, List.append_assoc,
            ihf fuel (g.encode ++ rest) hf, ihg fuel rest hg]

def decodeFormula (word : Word) : Option Formula :=
  match parseFormula word.length word with
  | some (f, []) => some f
  | _ => none

theorem decodeFormula_encode (f : Formula) : decodeFormula f.encode = some f := by
  have h := parseFormula_encode f f.encode.length [] le_rfl
  simp only [List.append_nil] at h
  simp [decodeFormula, h]

theorem Formula.encode_injective : Function.Injective Formula.encode := by
  intro f g h
  have hd := congrArg decodeFormula h
  simpa only [decodeFormula_encode, Option.some.injEq] using hd

theorem parseUnary_sound (word rest : Word) (n : ℕ)
    (h : parseUnary word = some (n, rest)) :
    word = List.replicate n true ++ false :: rest := by
  induction word generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons a tail ih =>
      cases a with
      | false =>
          simp [parseUnary] at h
          rcases h with ⟨rfl, rfl⟩
          simp
      | true =>
          cases hp : parseUnary tail with
          | none => simp [parseUnary, hp] at h
          | some v =>
              rcases v with ⟨k, r⟩
              simp [parseUnary, hp] at h
              rcases h with ⟨rfl, rfl⟩
              simpa [List.replicate_succ] using congrArg (List.cons true) (ih r k hp)

/-- A successful parse consumes exactly an encoding, never a malformed prefix. -/
theorem parseFormula_sound (fuel : ℕ) (word rest : Word) (f : Formula)
    (h : parseFormula fuel word = some (f, rest)) : word = f.encode ++ rest := by
  induction fuel generalizing word rest f with
  | zero => simp [parseFormula] at h
  | succ fuel ih =>
      cases word with
      | nil => simp [parseFormula] at h
      | cons a tail =>
          cases tail with
          | nil => simp [parseFormula] at h
          | cons b tail =>
              cases a <;> cases b
              · cases hp : parseUnary tail with
                | none => simp [parseFormula, hp] at h
                | some v =>
                    rcases v with ⟨n, r⟩
                    simp [parseFormula, hp] at h
                    rcases h with ⟨rfl, rfl⟩
                    simp [Formula.encode, parseUnary_sound tail r n hp]
              · cases hp : parseFormula fuel tail with
                | none => simp [parseFormula, hp] at h
                | some v =>
                    rcases v with ⟨p, r⟩
                    simp [parseFormula, hp] at h
                    rcases h with ⟨rfl, rfl⟩
                    simp [Formula.encode, ih tail r p hp]
              · cases hp : parseFormula fuel tail with
                | none => simp [parseFormula, hp] at h
                | some v =>
                    rcases v with ⟨p, r⟩
                    cases hq : parseFormula fuel r with
                    | none => simp [parseFormula, hp, hq] at h
                    | some v =>
                        rcases v with ⟨q, r'⟩
                        simp [parseFormula, hp, hq] at h
                        rcases h with ⟨rfl, rfl⟩
                        simp [Formula.encode, ih tail r p hp, ih r r' q hq, List.append_assoc]
              · cases hp : parseFormula fuel tail with
                | none => simp [parseFormula, hp] at h
                | some v =>
                    rcases v with ⟨p, r⟩
                    cases hq : parseFormula fuel r with
                    | none => simp [parseFormula, hp, hq] at h
                    | some v =>
                        rcases v with ⟨q, r'⟩
                        simp [parseFormula, hp, hq] at h
                        rcases h with ⟨rfl, rfl⟩
                        simp [Formula.encode, ih tail r p hp, ih r r' q hq, List.append_assoc]

theorem decodeFormula_eq_some_iff (word : Word) (f : Formula) :
    decodeFormula word = some f ↔ f.encode = word := by
  constructor
  · intro h
    unfold decodeFormula at h
    split at h
    next p hp =>
      have hf : p = f := Option.some.inj h
      subst p
      have he : word = f.encode := by
        simpa using parseFormula_sound word.length word [] f hp
      exact he.symm
    next => contradiction
  · rintro rfl
    exact decodeFormula_encode f

end Complexity

#print axioms Complexity.parseFormula_encode
#print axioms Complexity.decodeFormula_encode
#print axioms Complexity.Formula.encode_injective
#print axioms Complexity.parseFormula_sound
#print axioms Complexity.decodeFormula_eq_some_iff
