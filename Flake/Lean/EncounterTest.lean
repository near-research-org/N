import Physics.Encounter

/-!
Compare two observations of a closed Studio run. The ordered symbols follow
an existing Fermion orbit. Returning to those symbols need not return the sites.
-/

namespace EncounterTest

open N.World Physics.Encounter Physics.Fermions Math.FTN

private abbrev fermions := Fermion.exportCyclicTensor
private abbrev primes := Prime.exportCyclicTensor

/-- The third exported Fermion orbit, starting at its third row (W, γ). -/
def mixed (n : Nat) : Fermion :=
  fermions.value (fermions.stepN n (fermions.atPhase ⟨2, Nat.lt_succ_self 2⟩ ⟨2, Nat.le_succ 3⟩))

/-- The exported single-Prime orbit, starting at τ. -/
def spin (n : Nat) : Prime :=
  primes.value (primes.stepN n (primes.atPhase ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 3⟩))

theorem mixed_trace :
    [0, 1, 2, 3, 4].map mixed = [b, ντ, t, ττ, b] := rfl

private theorem four_steps {α : Type} (tensor : N.CyclicTensor α)
    (s : tensor.State) (h : tensor.orbitPeriod s = 4) (n : Nat) :
    tensor.stepN (n + 4) s = tensor.stepN n s := by
  induction n with
  | zero =>
    change tensor.stepN 4 s = s
    exact h ▸ tensor.step_closed s
  | succ n ih => exact congrArg tensor.step ih

theorem mixed_period (n : Nat) : mixed (n + 4) = mixed n :=
  congrArg fermions.value (four_steps fermions _ rfl n)

theorem spin_period (n : Nat) : spin (n + 4) = spin n :=
  congrArg primes.value (four_steps primes _ rfl n)

/-- The viewer’s + here means an ordered pair, not addition of trits. -/
def duo (a b : Prime) : Fermion := N.pair Prime Prime a b

/-- The third orbit factors into ordinary spins one quarter turn apart. -/
theorem mixed_components : ∀ n : Nat, mixed n = duo (spin (n + 2)) (spin (n + 1))
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => by
    rw [mixed_period n, spin_period (n + 2), spin_period (n + 1)]
    exact mixed_components n

/-- Convert a viewer phase to the corresponding FTN value. -/
def primeValue : Phase → Prime
  | .tau => τ
  | .iota => ι
  | .pi => π
  | .iotaPrime => «ι′»

/-- Forget positions, retaining the order of the two rays. -/
def pairValue : Scene → Option Fermion
  | .single _ => none
  | .pair a b => some (duo (primeValue a.phase) (primeValue b.phase))

private theorem partner_phase (a b : Ray) : (partner a b).phase = b.phase.next := by
  unfold partner
  dsimp only
  split <;> rfl

/-- A pivot or push changes the landing sites, but the two symbols advance independently. -/
theorem pair_projection (a b : Ray) :
    pairValue (step (.pair a b)) = pairValue (.pair (free a) (free b)) := by
  dsimp only [step]
  split
  · split <;> dsimp only [pairValue] <;> rw [partner_phase] <;> rfl
  · rfl

/-- The isolated red phase returns to τ after moving by (1,0,1). -/
theorem isolated_shift :
    [0, 1, 2, 3, 4].map isolated.frame = [
      .single ⟨.red, .tau, (-1, 0, -1)⟩,
      .single ⟨.red, .iota, (0, 0, -1)⟩,
      .single ⟨.red, .pi, (0, 0, -1)⟩,
      .single ⟨.red, .iotaPrime, (0, 0, 0)⟩,
      .single ⟨.red, .tau, (0, 0, 0)⟩] := rfl

/-- The first adjacent frame is tick six. -/
theorem approach_gaps :
    [0, 1, 2, 3, 4, 5, 6].map (fun n => (approach.frame n).gap) =
    [some 7, some 6, some 5, some 4, some 3, some 2, some 1] := rfl

/-- Project a scene to the occupied sites in ray order. -/
def sites : Scene → List Site
  | .single a => [a.pos]
  | .pair a b => [a.pos, b.pos]

/-- Independent steps would coincide. The interaction pushes the turning ray along −x. -/
theorem contact_push :
    let a : Ray := ⟨.red, .pi, (1, 0, 0)⟩
    let b : Ray := ⟨.cyan, .iota, (1, 0, 1)⟩
    approach.frame 6 = .pair a b ∧ (free a).pos = (free b).pos ∧
    sites (approach.frame 7) = [(1, 0, 1), (0, 0, 1)] :=
  ⟨rfl, rfl, rfl⟩

/-- The symbols recur four ticks after contact, at different sites. -/
theorem sites_differ : sites (approach.frame 6) ≠ sites (approach.frame 10) := by decide

/-- From tick eight onward the entire scene repeats every four ticks. -/
theorem spatial_period (n : Nat) : approach.frame (n + 12) = approach.frame (n + 8) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

/-- At and after contact the rays remain adjacent. Their projection agrees with
the imported symbolic orbit. Ticks six and seven precede the spatial cycle. -/
theorem paired : ∀ n : Nat,
    (approach.frame (n + 6)).gap = some 1 ∧
    pairValue (approach.frame (n + 6)) = some (mixed n)
  | 0 => ⟨rfl, rfl⟩
  | 1 => ⟨rfl, rfl⟩
  | 2 => ⟨rfl, rfl⟩
  | 3 => ⟨rfl, rfl⟩
  | 4 => ⟨rfl, rfl⟩
  | 5 => ⟨rfl, rfl⟩
  | n + 6 => by
    rw [spatial_period n, mixed_period (n + 2)]
    exact paired (n + 2)

end EncounterTest
