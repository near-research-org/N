import FTN

/-! Deterministic bounded nonlinear least squares for the existing particle
model. This is a projected, diagonally damped Gauss–Newton method, not SciPy's
TRF implementation. The caller supplies exactly the original residuals and
box bounds. Variables are rescaled to [0,1]; finite-difference derivatives,
partial-pivot linear solves and acceptance tests use Float arithmetic.

The real clipping lemmas below are exact. They are not a formal certificate
that this numerical optimizer reaches a global or local optimum. The result
reports its stopping reason, loss and projected-gradient diagnostic so fit
quality can be compared against the original implementation. -/
namespace Physics.ParticleFit.Optimizer

noncomputable def clipReal (lower upper x : ℝ) : ℝ := max lower (min upper x)

theorem clipReal_bounds (lower upper x : ℝ) (h : lower ≤ upper) :
    lower ≤ clipReal lower upper x ∧ clipReal lower upper x ≤ upper := by
  exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem clipReal_fixed (lower upper x : ℝ) (hl : lower ≤ x) (hu : x ≤ upper) :
    clipReal lower upper x = x := by simp [clipReal, min_eq_right hu, max_eq_right hl]

theorem clipReal_distance (lower upper x y : ℝ) (h : lower ≤ upper)
    (hl : lower ≤ y) (hu : y ≤ upper) :
    |clipReal lower upper x - y| ≤ |x-y| := by
  by_cases hxl : x < lower
  · have he : clipReal lower upper x = lower := by
      simp [clipReal, min_eq_right (hxl.le.trans h), max_eq_left hxl.le]
    rw [he, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · by_cases hxu : upper < x
    · have he : clipReal lower upper x = upper := by
        simp [clipReal, min_eq_left hxu.le, max_eq_right h]
      rw [he, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [clipReal_fixed lower upper x (by linarith) (by linarith)]

def clamp (x : Float) : Float := max 0 (min 1 x)
def sumSquares (r : Array Float) : Float := r.foldl (fun s x => s+x*x) 0
def maximumAbs (r : Array Float) : Float := r.foldl (fun s x => max s x.abs) 0
def finiteArray (r : Array Float) : Bool := r.all Float.isFinite

def unscale (z lower upper : Array Float) : Array Float :=
  (Array.range z.size).map fun i => lower[i]! + z[i]!*(upper[i]!-lower[i]!)

def scale (p lower upper : Array Float) : Array Float :=
  (Array.range p.size).map fun i =>
    if upper[i]! == lower[i]! then 0
    else clamp ((p[i]!-lower[i]!)/(upper[i]!-lower[i]!))

/-- Dense partial-pivot elimination for the small normal equations (at most
eight free parameters in the migrated particle models). -/
def solve (matrix : Array (Array Float)) (rhs : Array Float) : Option (Array Float) := Id.run do
  let n := rhs.size
  let mut A := (Array.range n).map fun i => matrix[i]!.push rhs[i]!
  for k in [:n] do
    let mut pivot := k
    for i in [k+1:n] do
      if (A[i]!)[k]!.abs > (A[pivot]!)[k]!.abs then pivot := i
    let row := A[k]!
    A := (A.set! k A[pivot]!).set! pivot row
    let value := (A[k]!)[k]!
    if !value.isFinite || value.abs < 1.0e-30 then return none
    for i in [k+1:n] do
      let factor := (A[i]!)[k]! / value
      let mut row := A[i]!
      for j in [k:n+1] do
        row := row.set! j (row[j]! - factor*(A[k]!)[j]!)
      A := A.set! i row
  let mut x := Array.replicate n (0 : Float)
  for reverseIndex in [:n] do
    let i := n-1-reverseIndex
    let mut value := (A[i]!)[n]!
    for j in [i+1:n] do value := value - (A[i]!)[j]!*x[j]!
    x := x.set! i (value/(A[i]!)[i]!)
  if finiteArray x then return some x else return none

structure FitResult where
  parameters : Array Float
  objective : Float
  iterations : Nat
  converged : Bool
  /-- Last evaluated projected-gradient norm. It is evaluated at the returned
  point on gradient/no-improvement termination; a step/iteration-limit return
  can retain the diagnostic from just before its last accepted step. -/
  projectedGradient : Float
  evaluations : Nat
  termination : String
  deriving Repr

def fit (residual : Array Float → Array Float) (initial lower upper : Array Float)
    (maxIterations : Nat := 160) : FitResult := Id.run do
  let n := initial.size
  if lower.size != n || upper.size != n || !finiteArray initial ||
      !finiteArray lower || !finiteArray upper then
    return ⟨initial, 1.0/0.0, 0, false, 1.0/0.0, 0, "invalid bounds or initial values"⟩
  for i in [:n] do
    if lower[i]! > upper[i]! then
      return ⟨initial, 1.0/0.0, 0, false, 1.0/0.0, 0, "empty parameter interval"⟩
  let mut z := scale initial lower upper
  let mut r := residual (unscale z lower upper)
  let mut evaluations := 1
  let mut loss := sumSquares r
  let mut damping : Float := 0.001
  let mut projectedGradient : Float := 1.0/0.0
  if !finiteArray r || !loss.isFinite then
    return ⟨unscale z lower upper, loss, 0, false, projectedGradient, evaluations, "nonfinite initial residual"⟩
  for iteration in [:maxIterations] do
    -- Forward differences except at the upper bound, where a backward step
    -- keeps the perturbed parameters inside the original box.
    let mut columns : Array (Array Float) := #[]
    for j in [:n] do
      let step : Float := if z[j]! ≤ 0.99999 then 0.00001 else -0.00001
      let trial := z.set! j (clamp (z[j]!+step))
      let actualStep := trial[j]!-z[j]!
      let test := residual (unscale trial lower upper)
      evaluations := evaluations+1
      if test.size != r.size || !finiteArray test then
        return ⟨unscale z lower upper, loss, iteration, false, projectedGradient, evaluations,
          "invalid residual at derivative probe"⟩
      columns := columns.push ((Array.range r.size).map fun i => (test[i]!-r[i]!)/actualStep)
    let gradient := (Array.range n).map fun j =>
      (Array.range r.size).foldl (fun s i => s+(columns[j]!)[i]!*r[i]!) (0 : Float)
    let hessian := (Array.range n).map fun j => (Array.range n).map fun k =>
      (Array.range r.size).foldl (fun s i => s+(columns[j]!)[i]!*(columns[k]!)[i]!) (0 : Float)
    let active := (Array.range n).map fun j =>
      (z[j]! ≤ 0.000000001 && gradient[j]! > 0) ||
      (z[j]! ≥ 0.999999999 && gradient[j]! < 0) || lower[j]! == upper[j]!
    let projected := (Array.range n).map fun j => if active[j]! then 0 else gradient[j]!
    projectedGradient := maximumAbs projected
    if projectedGradient < 0.00000001 || loss < 1.0e-24 then
      return ⟨unscale z lower upper, loss, iteration, true, projectedGradient, evaluations,
        "projected gradient tolerance"⟩
    let mut accepted := false
    let mut finalStep : Float := 0
    let mut finalImprovement : Float := 0
    for _ in [:16] do
      if !accepted then
        let matrix := (Array.range n).map fun j => (Array.range n).map fun k =>
          if active[j]! || active[k]! then (if j == k then (1 : Float) else 0)
          else (hessian[j]!)[k]! +
            (if j == k then damping*max (hessian[j]!)[j]! 0.00000001 else 0)
        let rhs := (Array.range n).map fun j => if active[j]! then 0 else -gradient[j]!
        match solve matrix rhs with
        | none => damping := min (damping*10) 1.0e20
        | some direction =>
          let trial := (Array.range n).map fun j => clamp (z[j]!+direction[j]!)
          let displacement := (Array.range n).map fun j => trial[j]!-z[j]!
          let rr := residual (unscale trial lower upper)
          evaluations := evaluations+1
          let trialLoss := sumSquares rr
          if rr.size == r.size && finiteArray rr && trialLoss.isFinite && trialLoss < loss then
            let linear := (Array.range n).foldl (fun s j => s+gradient[j]!*displacement[j]!) (0 : Float)
            let quadratic := (Array.range n).foldl (fun s j =>
              s+(Array.range n).foldl (fun t k => t+displacement[j]!*(hessian[j]!)[k]!*displacement[k]!) (0 : Float)) (0 : Float)
            let predicted := -2*linear-quadratic
            let ratio := (loss-trialLoss)/max predicted 1.0e-30
            if ratio > 0.75 then damping := max (damping/3) 1.0e-12
            else if ratio < 0.25 then damping := min (damping*2) 1.0e20
            finalStep := maximumAbs displacement
            finalImprovement := loss-trialLoss
            z := trial
            r := rr
            loss := trialLoss
            accepted := true
          else damping := min (damping*5) 1.0e20
    if !accepted then
      return ⟨unscale z lower upper, loss, iteration+1, false, projectedGradient, evaluations,
        "no improving damped step"⟩
    if finalStep < 1.0e-10 && finalImprovement < 1.0e-12*(1+loss) then
      return ⟨unscale z lower upper, loss, iteration+1, false, projectedGradient, evaluations,
        "step tolerance; gradient not certified"⟩
  return ⟨unscale z lower upper, loss, maxIterations, false, projectedGradient, evaluations,
    "iteration limit"⟩

end Physics.ParticleFit.Optimizer

#print axioms Physics.ParticleFit.Optimizer.clipReal_bounds
#print axioms Physics.ParticleFit.Optimizer.clipReal_fixed
#print axioms Physics.ParticleFit.Optimizer.clipReal_distance
