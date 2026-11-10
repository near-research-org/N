import FTN

/-!
Exact port of `physics/ToE/src/suite/color.py`. The quaternion chosen there is
(1/2,1/2,1/2,1/2): a 120-degree spatial turn about the diagonal. Its lift has
order six. These are exact algebraic facts, not measurements derived from FTN.
The choice to identify cyclic relabeling of three axes with physical colour,
and the assignment of electric charge to triality, remain model choices.
-/
namespace Physics.ParticleAlgebra.Color

noncomputable def twist : Quaternion ℝ := ⟨1/2,1/2,1/2,1/2⟩
def axisI : Quaternion ℝ := ⟨0,1,0,0⟩
def axisJ : Quaternion ℝ := ⟨0,0,1,0⟩
def axisK : Quaternion ℝ := ⟨0,0,0,1⟩

theorem twist_unit : Quaternion.normSq twist = 1 := by
  norm_num [twist, Quaternion.normSq_def']

theorem axis_cycle :
    twist * axisI * star twist = axisJ ∧
    twist * axisJ * star twist = axisK ∧
    twist * axisK * star twist = axisI := by
  constructor
  · ext <;> norm_num [twist,axisI,axisJ,axisK]
  constructor <;> ext <;> norm_num [twist,axisI,axisJ,axisK]

theorem twist_cubed : twist^3 = -1 := by
  ext <;> norm_num [twist,pow_succ]

theorem twist_sixth : twist^6 = 1 := by
  rw [show 6=3*2 by decide,pow_mul,twist_cubed]
  norm_num

theorem twist_order : orderOf twist = 6 := by
  apply (orderOf_eq_iff (by decide : 0 < 6)).mpr
  refine ⟨twist_sixth, ?_⟩
  intro m hm hm0
  interval_cases m <;> intro h
  all_goals have hr := congrArg (fun x : Quaternion ℝ => x.re) h
  all_goals norm_num [twist,pow_succ] at hr

theorem twist_pow_eq_one_iff (n : ℕ) : twist^n = 1 ↔ 6 ∣ n := by
  rw [← orderOf_dvd_iff_pow_eq_one,twist_order]

/-- Actual bridge: the six-clock of unchanged FTN has exactly the same return
indices as this chosen lifted turn. It does not select the colour quotient. -/
theorem twist_returns_iff_ftn_clock (n : ℕ) :
    twist^n = 1 ↔ N.Home 6 (n : ℝ) := by
  rw [twist_pow_eq_one_iff,N.home_iff (by decide)]

/-- The spin-parity/triality split is the actual Chinese-remainder isomorphism. -/
def split : ZMod 6 ≃+* ZMod 2 × ZMod 3 :=
  ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)

theorem split_integer (n : ℤ) : split (n : ZMod 6) = ((n : ZMod 2),(n : ZMod 3)) := by
  rw [map_intCast]
  rfl

/-- Exactly the integer-to-label formula coded in the old script. The final
coordinate is charge IN THIRDS modulo an integer, not full electric charge. -/
def labels (n : ℤ) : ZMod 2 × ZMod 3 × ZMod 3 :=
  ((n : ZMod 2),(n : ZMod 3),((2*n : ℤ) : ZMod 3))

theorem label_table :
    labels 1 = (1,1,2) ∧ labels (-1) = (1,2,1) ∧
    labels 2 = (0,2,1) ∧ labels 0 = (0,0,0) ∧
    labels 3 = (1,0,0) ∧ labels (-3) = (1,0,0) := by
  decide

def objectTwists : List (String × ℤ) :=
  [("quark",1),("antiquark",-1),("diquark",2),("meson",0),
   ("baryon",3),("antibaryon",-3),("tetraquark",0),("pentaquark",3)]

def labelRows : List (String × ℕ × ℕ × ℕ) := objectTwists.map fun (name,n) =>
  let v := labels n
  (name,v.1.val,v.2.1.val,v.2.2.val)

/-- A central phase acting on each colour label has the same squared action
on every ordered two-colour pair. Triality alone therefore does not specify
a particular three-dimensional diquark representation. -/
def PairAmplitude := Fin 3 × Fin 3 → ℂ

noncomputable def centerOnPair (ζ : ℂ) (v : PairAmplitude) : PairAmplitude :=
  fun ij => ζ*(ζ*v ij)

theorem two_colour_phase (ζ : ℂ) (v : PairAmplitude) :
    centerOnPair ζ v = fun ij => ζ^2*v ij := by
  funext ij
  unfold centerOnPair
  ring

def Symmetric (v : PairAmplitude) : Prop := ∀ i j, v (i,j) = v (j,i)
def Antisymmetric (v : PairAmplitude) : Prop := ∀ i j, v (i,j) = -v (j,i)

def diagonalPair : PairAmplitude := fun ij => if ij = (0,0) then 1 else 0

/-- An explicit symmetric, non-antisymmetric pair has the same center action
as every two-colour pair. Center triality cannot select the antisymmetric sector. -/
theorem symmetric_pair_counterexample :
    Symmetric diagonalPair ∧ ¬ Antisymmetric diagonalPair ∧
    ∀ ζ : ℂ, centerOnPair ζ diagonalPair = fun ij => ζ^2*diagonalPair ij := by
  refine ⟨?_, ?_, fun ζ => two_colour_phase ζ diagonalPair⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonalPair]
  · intro h
    have hh := h 0 0
    norm_num [diagonalPair] at hh

theorem two_colour_dimensions :
    Fintype.card (Fin 3 × Fin 3) = 9 ∧
    ((Finset.univ : Finset (Fin 3)).powersetCard 2).card = 3 ∧
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun ij => ij.1 ≤ ij.2)).card = 6 := by
  decide

/-- The period-three center has two nontrivial charge-in-thirds characters;
triality alone does not select which one the script calls electric charge. -/
def conjugateCharge (n : ℤ) : ZMod 3 := (n : ZMod 3)

theorem charge_assignment_not_selected_by_triality :
    conjugateCharge 1 ≠ (labels 1).2.2 ∧
    conjugateCharge 3 = (labels 3).2.2 := by
  decide

end Physics.ParticleAlgebra.Color
#print axioms Physics.ParticleAlgebra.Color.axis_cycle
#print axioms Physics.ParticleAlgebra.Color.twist_order
#print axioms Physics.ParticleAlgebra.Color.twist_returns_iff_ftn_clock
#print axioms Physics.ParticleAlgebra.Color.split_integer
#print axioms Physics.ParticleAlgebra.Color.label_table
#print axioms Physics.ParticleAlgebra.Color.two_colour_dimensions
#print axioms Physics.ParticleAlgebra.Color.symmetric_pair_counterexample
#print axioms Physics.ParticleAlgebra.Color.charge_assignment_not_selected_by_triality
#eval Physics.ParticleAlgebra.Color.labelRows
