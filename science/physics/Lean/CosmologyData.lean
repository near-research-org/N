import FTN

/-!
Executable port of the full-universe comparison in ToE/src/suite/cosmology.py.
The Pantheon data, diagonal uncertainties, coasting/LCDM expansion laws and
fitted parameters remain explicit inputs. This is not an FTN-derived expansion
law. Float quadrature/optimization below is numerical, not a kernel theorem.
The exact least-squares identity is proved separately.

Numerical adaptation: the same luminosity-distance integral is evaluated by
256-panel composite Simpson quadrature; the same Omega_m interval [0.05,1]
is minimized by 40 golden-section iterations. H0 is fitted analytically by
the original weighted additive-offset formula. Covariance is still omitted.
-/
namespace Physics.CosmologyData
open Lean Finset

noncomputable def residualSum {ι : Type*} (S : Finset ι) (w x : ι → ℝ) (c : ℝ) : ℝ :=
  ∑ i ∈ S, w i * (x i - c)^2

/-- The offset optimization used by the actual data fit, in exact arithmetic. -/
theorem offset_square_decomposition {ι : Type*} (S : Finset ι) (w x : ι → ℝ)
    (m c : ℝ) (hcenter : ∑ i ∈ S, w i * (x i - m) = 0) :
    residualSum S w x c = residualSum S w x m + (∑ i ∈ S, w i)*(c-m)^2 := by
  unfold residualSum
  calc
    (∑ i ∈ S, w i * (x i-c)^2) =
        ∑ i ∈ S, (w i*(x i-m)^2 - 2*(c-m)*(w i*(x i-m)) + (c-m)^2*w i) := by
      apply sum_congr rfl
      intro i hi
      ring
    _ = (∑ i ∈ S, w i*(x i-m)^2) + (∑ i ∈ S, w i)*(c-m)^2 := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [hcenter]
      ring

theorem offset_minimal {ι : Type*} (S : Finset ι) (w x : ι → ℝ)
    (m : ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hcenter : ∑ i ∈ S, w i * (x i - m) = 0) (c : ℝ) :
    residualSum S w x m ≤ residualSum S w x c := by
  rw [offset_square_decomposition S w x m c hcenter]
  have hs : 0 ≤ ∑ i ∈ S, w i := sum_nonneg hw
  nlinarith [sq_nonneg (c-m)]

noncomputable def weightedMean {ι : Type*} (S : Finset ι) (w x : ι → ℝ) : ℝ :=
  (∑ i ∈ S, w i*x i)/(∑ i ∈ S, w i)

theorem weighted_mean_centered {ι : Type*} (S : Finset ι) (w x : ι → ℝ)
    (hW : (∑ i ∈ S, w i) ≠ 0) :
    ∑ i ∈ S, w i*(x i-weightedMean S w x) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, weightedMean]
  field_simp
  ring

/-- The fitted offset in the Python and Lean calculations is the global
least-squares optimum, not an extra optimization conjecture. -/
theorem weighted_mean_minimal {ι : Type*} (S : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hW : (∑ i ∈ S, w i) ≠ 0) (c : ℝ) :
    residualSum S w x (weightedMean S w x) ≤ residualSum S w x c :=
  offset_minimal S w x _ hw (weighted_mean_centered S w x hW) c

structure Observation where
  z : Float
  mu : Float
  err : Float

def fields (s : String) : Array String :=
  ((s.replace "\t" " ").splitOn " ").filter (fun s => !s.isEmpty) |>.toArray

def number (s : String) : IO Float := do
  match Json.parse s with
  | .error e => throw (IO.userError s!"Invalid number {s}: {e}")
  | .ok j =>
    match Float.fromJson? j with
    | .error e => throw (IO.userError s!"Invalid float {s}: {e}")
    | .ok x => pure x

def readObservations (path : System.FilePath) : IO (Array Observation) := do
  let text ← IO.FS.readFile path
  let lines := (text.splitOn "\n").filter (fun l => !l.trimAscii.toString.isEmpty)
  let header := fields (lines.head!)
  let column (name : String) : IO Nat := do
    let n := header.toList.idxOf name
    if n ≥ header.size then throw (IO.userError s!"Missing column {name}")
    pure n
  let iz ← column "zHD"
  let im ← column "MU_SH0ES"
  let ie ← column "MU_SH0ES_ERR_DIAG"
  let ic ← column "IS_CALIBRATOR"
  let mut result := #[]
  for line in lines.drop 1 do
    let row := fields line
    if row.size != header.size then throw (IO.userError "Malformed Pantheon row")
    let z ← number row[iz]!
    let cal ← number row[ic]!
    if z > 0.01 && cal == 0 then
      let mu ← number row[im]!
      let err ← number row[ie]!
      if err ≤ 0 then throw (IO.userError "Nonpositive distance uncertainty")
      result := result.push ⟨z,mu,err⟩
  if result.isEmpty then throw (IO.userError "No selected supernova data")
  return result

def cLight : Float := 299792.458
def piApprox : Float := 3.141592653589793
def log10 (x : Float) : Float := x.log / (10 : Float).log
def coast (z : Float) : Float := (1+z)*(1+z).log
def inverseExpansion (om z : Float) : Float :=
  1 / (om*(1+z)*(1+z)*(1+z)+1-om).sqrt

def lcdm (om z : Float) : Float := Id.run do
  let panels := 256
  let h := z/panels.toFloat
  let mut acc := inverseExpansion om 0 + inverseExpansion om z
  for i in [1:panels] do
    let weight : Float := if i%2==1 then 4 else 2
    acc := acc + weight * inverseExpansion om (i.toFloat*h)
  return (1+z)*h*acc/3

structure Fit where
  h0 : Float
  chi2 : Float
  offset : Float

def fitH0 (data : Array Observation) (distance : Float → Float) : Fit := Id.run do
  let mut offsets : Array (Float × Float) := #[]
  let mut sumW := 0
  let mut sumWX := 0
  for d in data do
    let off := d.mu - (5*log10 (cLight*distance d.z)+25)
    let w := 1/(d.err*d.err)
    offsets := offsets.push (off,w)
    sumW := sumW+w
    sumWX := sumWX+w*off
  let s := sumWX/sumW
  let chi := offsets.foldl (fun total (off,w) => total+w*(off-s)*(off-s)) 0
  return ⟨((-s/5)*(10 : Float).log).exp,chi,s⟩

def bestMatter (data : Array Observation) : Float := Id.run do
  let ratio := ((5 : Float).sqrt-1)/2
  let mut lo := 0.05
  let mut hi := 1
  let mut x := hi-ratio*(hi-lo)
  let mut y := lo+ratio*(hi-lo)
  let mut fx := (fitH0 data (lcdm x)).chi2
  let mut fy := (fitH0 data (lcdm y)).chi2
  for _ in [:40] do
    if fx < fy then
      hi := y
      y := x
      fy := fx
      x := hi-ratio*(hi-lo)
      fx := (fitH0 data (lcdm x)).chi2
    else
      lo := x
      x := y
      fx := fy
      y := lo+ratio*(hi-lo)
      fy := (fitH0 data (lcdm y)).chi2
  return (lo+hi)/2

def emit (id : String) (statistics : List (String × Float)) : IO Unit :=
  IO.println ((Json.mkObj [
    ("id",toJson id),
    ("status",toJson "conditional_global_model_calculation"),
    ("statistics",Json.mkObj (statistics.map fun (k,v) => (k,toJson v)))]).compress)

def run (path : System.FilePath) : IO Unit := do
  let data ← readObservations path
  let fc := fitH0 data coast
  let om := bestMatter data
  let fl := fitH0 data (lcdm om)
  let fm := fitH0 data (lcdm 1)
  emit "supernova_global_comparison" [
    ("observations",data.size.toFloat), ("coasting_h0",fc.h0),("coasting_chi2",fc.chi2),
    ("lcdm_omega_m",om),("lcdm_h0",fl.h0),("lcdm_chi2",fl.chi2),
    ("matter_h0",fm.h0),("matter_chi2",fm.chi2)]
  for z in #[0.5,1.0,2.0] do
    emit s!"distance_difference_z_{z}" [
      ("z",z),("magnitudes",5*log10 (coast z/lcdm om z)+5*log10 (fl.h0/fc.h0))]
  emit "coasting_age_and_acceleration" [
    ("fitted_age_gyr",977.8/fc.h0),("age_at_reference_h0_gyr",977.8/67.4),
    ("acceleration_m_per_s2",cLight*1000*fc.h0/3.086e19/(2*piApprox))]
  for (name,start) in #[("short_history",3000*(1 : Float).exp),
                       ("light_element_temperature",1.16e10),("planck_temperature",1.4e32)] do
    emit ("coasting_cmb_"++name) [
      ("ell",piApprox*(1091 : Float).log*(3 : Float).sqrt/(start/3000).log)]
  let seconds := 977.8/67.4*1e9*3.156e7*2.35e-4/0.08e6
  emit "coasting_light_element_time" [
    ("years",seconds/3.156e7),("seconds",seconds)]

end Physics.CosmologyData

#print axioms Physics.CosmologyData.offset_square_decomposition
#print axioms Physics.CosmologyData.offset_minimal
#print axioms Physics.CosmologyData.weighted_mean_centered
#print axioms Physics.CosmologyData.weighted_mean_minimal

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] => Physics.CosmologyData.run path; pure 0
  | _ => throw (IO.userError "Expected path to Pantheon+ data file")
