import FTN

/-! Executable port of the actual finite radial Hamiltonian and first-order
spin corrections in spectrum.py. The grid, boundary convention and all model
parameters are retained. Eigenvalues use Sturm bisection and eigenvectors use
inverse iteration instead of SciPy/LAPACK. Float outputs are numerical model
calculations, not kernel proofs of continuum spectra or FTN predictions. -/
namespace Physics.ParticleSpectrum.Numerics
open Lean

structure Parameters where
  light : Float
  strange : Float
  charm : Float
  bottom : Float
  alpha : Float
  tension : Float
  smear : Float
  offset : Float
  deriving Repr

/-- The literal initial parameter vector in spectrum.py, before any fit. -/
def initialParameters : Parameters := ⟨330, 480, 1500, 4800, 0.4, 0.18, 5, 0⟩
def mass (p : Parameters) (flavour : String) : Float :=
  if flavour == "n" then p.light else if flavour == "s" then p.strange
  else if flavour == "c" then p.charm else p.bottom
def hc : Float := 197.327
def pi : Float := 3.141592653589793

structure Grid where
  radius : Array Float
  diagonal : Array Float
  offDiagonal : Float
  spacing : Float
  deriving Repr

/-- Same 1500-point, R=12 fm radial finite difference operator as the old suite. -/
def grid (p : Parameters) (m₁ m₂ : Float) (L : Nat)
    (N : Nat := 1500) (R : Float := 12) : Grid := Id.run do
  let h := R / N.toFloat
  let μ := m₁*m₂/(m₁+m₂)
  let k := hc*hc/(2*μ)
  let r := (Array.range N).map fun i => (i+1).toFloat*h
  let σ := p.tension*1000/hc
  let d := r.map fun x => 2*k/(h*h) + k*L.toFloat*(L+1).toFloat/(x*x)
    - 4*p.alpha/3*hc/x + σ*x
  return ⟨r, d, -k/(h*h), h⟩

theorem grid_size (p : Parameters) (m₁ m₂ : Float) (L N : Nat) (R : Float) :
    (grid p m₁ m₂ L N R).diagonal.size = N := by
  simp [grid]

def guardedPivot (x : Float) : Float :=
  if x.abs < 1.0e-18 then (if x ≤ 0 then -1.0e-18 else 1.0e-18) else x

/-- LDL pivots count eigenvalues below the requested value. Numerical guard
only avoids a zero Float pivot; the exact Sturm theorem is not claimed here. -/
def belowCount (g : Grid) (x : Float) : Nat := Id.run do
  if g.diagonal.isEmpty then return 0
  let mut pivot := g.diagonal[0]! - x
  let mut count := if pivot < 0 then 1 else 0
  for i in [1:g.diagonal.size] do
    pivot := g.diagonal[i]! - x - g.offDiagonal*g.offDiagonal/guardedPivot pivot
    if pivot < 0 then count := count+1
  return count

def eigenvalue (g : Grid) (index : Nat) : Float := Id.run do
  let radius := 2*g.offDiagonal.abs
  let mut lo := g.diagonal.foldl min g.diagonal[0]! - radius - 1
  let mut hi := g.diagonal.foldl max g.diagonal[0]! + radius + 1
  for _ in [:90] do
    let mid := (lo+hi)/2
    if belowCount g mid ≤ index then lo := mid else hi := mid
  return (lo+hi)/2

def normalize (v : Array Float) : Array Float :=
  let norm := (v.foldl (fun s x => s+x*x) 0).sqrt
  v.map (· / norm)

/-- Thomas elimination on the same symmetric tridiagonal matrix. -/
def solveShifted (g : Grid) (shift : Float) (rhs : Array Float) : Array Float := Id.run do
  let n := g.diagonal.size
  let mut diagonal := g.diagonal.map (· - shift)
  let mut b := rhs
  for i in [1:n] do
    let w := g.offDiagonal / guardedPivot diagonal[i-1]!
    diagonal := diagonal.set! i (diagonal[i]! - w*g.offDiagonal)
    b := b.set! i (b[i]! - w*b[i-1]!)
  let mut v := Array.replicate n (0 : Float)
  if n > 0 then
    v := v.set! (n-1) (b[n-1]! / guardedPivot diagonal[n-1]!)
    for j in [:n-1] do
      let i := n-2-j
      v := v.set! i ((b[i]! - g.offDiagonal*v[i+1]!) / guardedPivot diagonal[i]!)
  return v

def eigenvector (g : Grid) (eigen : Float) : Array Float := Id.run do
  let mut v := normalize (Array.replicate g.diagonal.size (1 : Float))
  for _ in [:6] do
    v := normalize (solveShifted g (eigen + 1.0e-8) v)
  return v

def residual (g : Grid) (eigen : Float) (v : Array Float) : Float := Id.run do
  let mut worst : Float := 0
  for i in [:v.size] do
    let left := if i > 0 then v[i-1]! else 0
    let right := if i+1 < v.size then v[i+1]! else 0
    let e := ((g.diagonal[i]! - eigen)*v[i]! + g.offDiagonal*(left+right)).abs
    worst := max worst e
  return worst

def spinOrbitTensor (L S J : Nat) : Float × Float :=
  if S == 0 || L == 0 then (0, 0) else
    let l := L.toFloat; let j := J.toFloat
    let ls := (j*(j+1)-l*(l+1)-2)/2
    let tensor := if J+1 == L then -2*(l+1)/(2*l-1)
      else if J == L then 2 else -2*l/(2*l+3)
    (ls, tensor/6)

structure Result where
  value : Float
  radialEnergy : Float
  spinSpin : Float
  spinOrbit : Float
  tensor : Float
  residual : Float
  normError : Float
  deriving Repr

def meson (p : Parameters) (q₁ q₂ : String) (n L S J : Nat) : Result := Id.run do
  let m₁ := mass p q₁; let m₂ := mass p q₂
  let g := grid p m₁ m₂ L
  let E := eigenvalue g (n-1)
  let v := eigenvector g E
  -- SciPy's normalized vector was divided by sqrt(h); its squared entries
  -- times dr therefore equal the normalized vector squares used here.
  let u2 := v.map fun x => x*x
  let σ := p.tension*1000/hc
  let sw := p.smear
  let factor := sw / pi.sqrt
  let mut overlap : Float := 0
  let mut i₃ : Float := 0
  let mut i₁ : Float := 0
  for i in [:g.radius.size] do
    let r := g.radius[i]!
    let density := factor*factor*factor * (-(sw*r)*(sw*r)).exp
    overlap := overlap + u2[i]!*density
    i₃ := i₃ + u2[i]!/(r*r*r)
    i₁ := i₁ + u2[i]!/r
  let ss := if S == 1 then 0.25 else -0.75
  let Ess := 32*pi*p.alpha/(9*m₁*m₂)*hc*hc*hc*overlap*ss
  let (ls,t) := spinOrbitTensor L S J
  let Els := (2*p.alpha*hc*i₃*hc*hc - σ/2*i₁*hc*hc)/(m₁*m₂)*ls
  let Et := 4*p.alpha*hc*hc*hc/(m₁*m₂)*i₃*t
  return ⟨m₁+m₂+E+Ess+Els+Et+p.offset, E, Ess, Els, Et,
    residual g E v, (u2.foldl (·+·) 0 - 1).abs⟩

end Physics.ParticleSpectrum.Numerics

#print axioms Physics.ParticleSpectrum.Numerics.grid_size
