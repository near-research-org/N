import Kinematics
import ModelCalculations

/-! Executable exact-rational values from the same closed-form model formulas.
This replays calculations with their original inputs; it is not a new claim
that these inputs or physical formulas follow from FTN. -/
namespace Physics.Replay

def circularG (n : ℚ) : ℚ := (n+1)/n

theorem circularG_cast (n : ℚ) :
    (circularG n : ℝ) = ModelCalculations.circularG (n : ℝ) := by
  simp [circularG, ModelCalculations.circularG]

def muonLifetime : ℚ := (21969811/10000000)*(293/10)
def electronGResidual : ℚ := (2.00231930436-2)/2
def muonGResidual : ℚ := (2.00233184-2)/2
def quadrupole (coupling : ℚ) : ℚ := coupling^2/180

theorem replay_values :
    muonLifetime = 64.37154623 ∧ electronGResidual = 0.00115965218 ∧
    muonGResidual = 0.00116592 ∧ quadrupole 2 = 1/45 := by
  norm_num [muonLifetime, electronGResidual, muonGResidual, quadrupole]

def modelValues : List (String × ℚ) :=
  [("muon_lifetime_microseconds_model_inputs", muonLifetime),
   ("circular_g_exponent_half", circularG (1/2)),
   ("circular_g_exponent_one", circularG 1),
   ("circular_g_exponent_two", circularG 2),
   ("circular_g_exponent_four", circularG 4),
   ("circular_g_exponent_sixteen", circularG 16),
   ("electron_anomaly_residual", electronGResidual),
   ("muon_anomaly_residual", muonGResidual),
   ("quadrupole_coupling_two", quadrupole 2)]

end Physics.Replay
#print axioms Physics.Replay.circularG_cast
#print axioms Physics.Replay.replay_values
#eval Physics.Replay.modelValues
