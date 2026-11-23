import CommutativeMonoids
import Mathlib.Tactic

/-!
The native two-prime ring spun into itself is a four-cycle with carry.
H consists of the states whose low dial is at the origin. Its annihilator band is represented
by the constant character and the parity character of this actual four-cycle.
The subgroup cutoff and band projection commute. Their joint complement is nonzero and
positive, including at p=2. This finite subgroup result makes no assertion about the
interval cutoffs or prime/archimedean correction in zeta's Weil form.
-/
namespace NTwoTowerCompression
open FTM.CommutativeMonoids
open scoped BigOperators
noncomputable section

private instance : DecidableEq Two := Classical.decEq Two
private instance : Fintype Two where
  elems := {.a, .b}
  complete := by intro x; cases x <;> simp
private lemma two_univ : (Finset.univ : Finset Two) = {.a, .b} := by ext x; cases x <;> simp

abbrev State := Two × Two

def total (f : State → ℝ) : ℝ := f (.a,.a) + f (.a,.b) + f (.b,.a) + f (.b,.b)
def inner (f g : State → ℝ) : ℝ := total (fun x => f x * g x)
def parity (x : State) : ℝ := match x.1 with | .a => 1 | .b => -1

/-- The carry table of the native two-ring spun into another two-ring. -/
theorem tower_forward (x : State) : (p.together p).spin.forward x =
    match x with
    | (.a,.a) => (.b,.a)
    | (.b,.a) => (.a,.b)
    | (.a,.b) => (.b,.b)
    | (.b,.b) => (.a,.a) := by
  rcases x with ⟨x,y⟩
  cases x <;> cases y <;> rfl

/-- This character changes sign under the actual carry spin on the native 2×2 tower. -/
theorem parity_rotates (x : State) :
    parity ((p.together p).spin.forward x) = -parity x := by
  rw [tower_forward]
  rcases x with ⟨x,y⟩
  cases x <;> cases y <;> norm_num [parity]

/-- Position cutoff onto the self-annihilating subgroup H: the low dial is at origin. -/
def A (f : State → ℝ) (x : State) : ℝ := match x.1 with | .a => f x | .b => 0

/-- Averaging the high dial holds the low dial fixed: averaging over a coset of H. -/
def B (f : State → ℝ) (x : State) : ℝ := (f (x.1,.a) + f (x.1,.b)) / 2

/-- Fourier-band projection onto the two characters 1 and parity, each of norm squared 4. -/
def band (f : State → ℝ) (x : State) : ℝ :=
  (total f + parity x * total (fun y => parity y * f y)) / 4

theorem band_eq_coset_average (f : State → ℝ) : band f = B f := by
  funext x
  rcases x with ⟨x,y⟩
  cases x <;> cases y <;> simp [band, B, total, parity] <;> ring

theorem A_idempotent (f : State → ℝ) : A (A f) = A f := by
  funext x
  rcases x with ⟨x,y⟩
  cases x <;> cases y <;> rfl

theorem B_idempotent (f : State → ℝ) : B (B f) = B f := by
  funext x
  simp only [B]
  ring

theorem subgroup_and_band_commute (f : State → ℝ) : A (B f) = B (A f) := by
  funext x
  rcases x with ⟨x,y⟩
  cases x <;> cases y <;> simp [A, B]

/-- Joint complement (I−A)(I−B). The commutation is essential to positivity. -/
def R (f : State → ℝ) (x : State) : ℝ := f x - A f x - B f x + A (B f) x

theorem R_explicit (f : State → ℝ) : R f = fun x => match x with
    | (.a,_) => 0
    | (.b,.a) => (f (.b,.a) - f (.b,.b)) / 2
    | (.b,.b) => (f (.b,.b) - f (.b,.a)) / 2 := by
  funext x
  rcases x with ⟨x,y⟩
  cases x <;> cases y <;> simp [R, A, B] <;> ring

theorem R_idempotent (f : State → ℝ) : R (R f) = R f := by
  rw [R_explicit, R_explicit]
  funext x
  rcases x with ⟨x,y⟩
  cases x <;> cases y <;> simp <;> ring

theorem R_constraints (f : State → ℝ) : A (R f) = 0 ∧ B (R f) = 0 := by
  rw [R_explicit]
  constructor <;> funext x <;> rcases x with ⟨x,y⟩ <;>
    cases x <;> cases y <;> simp [A, B] <;> ring

theorem R_energy (f : State → ℝ) :
    inner f (R f) = (f (.b,.a) - f (.b,.b)) ^ 2 / 2 := by
  rw [R_explicit]
  simp [inner, total]
  ring

theorem R_nonnegative (f : State → ℝ) : 0 ≤ inner f (R f) := by
  rw [R_energy]
  positivity

def survivor : State → ℝ
  | (.b,.a) => 1
  | (.b,.b) => -1
  | _ => 0

theorem survivor_fixed : R survivor = survivor := by
  rw [R_explicit]
  funext x
  rcases x with ⟨x,y⟩
  cases x <;> cases y <;> norm_num [survivor]

theorem survivor_positive : inner survivor (R survivor) = 2 := by
  rw [R_energy]
  norm_num [survivor]

#print axioms tower_forward
#print axioms parity_rotates
#print axioms band_eq_coset_average
#print axioms subgroup_and_band_commute
#print axioms R_idempotent
#print axioms R_constraints
#print axioms R_energy
#print axioms R_nonnegative
#print axioms survivor_positive
end
end NTwoTowerCompression
