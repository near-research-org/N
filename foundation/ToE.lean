import FTN

/-!
# Theory of Everything · physics scratchpad

## Active neutrinos in vacuum

This module builds on FTN's Hamilton algebra and Hurwitz order. The
matter labels and the propagation basis have different jobs. The former
distinguish the three preparations. The latter resolve one state into
orthogonal mass modes. No detector sees three separate trajectories.

The neutral rows use the construction of ToN.HurwitzFamily.row on the
empty and complementary states. The original sources of the mixing
calculation are 9cd7cc0:ToE/neutrino/neutrino.bend and
d4e7889:world_model/lib/cluster4_leptons_neutrinos.n. We retain the
CSD(3) choice (0,1,1), (1,3,1), r = 1/10. Both cubic orientations are
proved below. The viewer uses the negative orientation for neutrinos.
-/
namespace ToE
namespace Leptons
open FTN.Hamilton FTN.Hamilton.Exact

-- The opposite choices of phase have the same real part.
def phase (positive : Bool) := Units.point (.inr (!positive,!positive,!positive)) false

theorem cubic (s : Bool) :
    let p := value (phase s)
    HasNorm p 1 ∧ same (times (times p p) p) (value (.integral (scalar 1))) ∧
    ¬ same p (value (.integral (scalar 1))) := by
  cases s <;> exact ⟨rfl,rfl,fun h => Int.noConfusion (congrArg Q.w h)⟩

inductive Flavor where | electron | muon | tau
open Flavor

def u : Flavor → Int | electron => 0 | muon => 1 | tau => 1
def w : Flavor → Int | electron => 1 | muon => 3 | tau => 1

abbrev Matrix := Flavor → Flavor → Q Int

-- M = 2(n uuᵀ + phase wwᵀ). The archived r = 1/10 has n = 10.
def texture (n : Int) (s : Bool) : Matrix := fun a b =>
  add (scalar (2*n*u a*u b)) (scale (w a*w b) (value (phase s)).num)

def gram (m : Matrix) : Matrix := fun a b =>
  let term := fun t => mul (conj (m t a)) (m t b)
  add (add (term electron) (term muon)) (term tau)

def trace (h : Matrix) := (h electron electron).w + (h muon muon).w + (h tau tau).w

def minors (h : Matrix) :=
  let minor := fun a b => (h a a).w * (h b b).w - norm (h a b)
  minor electron muon + minor muon tau + minor tau electron

def oriented (h : Matrix) := mul (mul (h electron muon) (h muon tau)) (h tau electron)

-- The two original real columns are perpendicular to z = (-2,1,-1).
-- This gives the massless direction without a determinant oracle.
theorem zeroMode (n : Int) (s : Bool) (a : Flavor) :
    let m := texture n s
    add (scale (-2) (m a electron)) (m a muon) = m a tau := by
  have three (p : Q Int) :
      add (scale (-2) (scale 1 p)) (scale 3 p) = scale 1 p := by
    have coeff (t : Int) : -2*(1*t)+3*t = 1*t := by
      rw [Scalar.one_mul,← add_mul]
      exact Scalar.one_mul _
    apply Q.eq <;> exact coeff _
  have pair (v : Int) (p : Q Int) :
      add (scale (-2) (add (scalar 0) (scale 1 p))) (add (scalar v) (scale 3 p)) =
        add (scalar v) (scale 1 p) := by
    have z : add (scalar 0) (scale 1 p) = scale 1 p := by
      apply Q.eq <;> exact Scalar.zero_add _
    rw [z]
    have assoc (x y z : Q Int) : add x (add y z) = add y (add x z) := by
      apply Q.eq <;> exact add_left_comm _ _ _
    rw [assoc,three]
  have scaleScale (a b : Int) (p : Q Int) : scale (a*b) p = scale b (scale a p) := by
    rw [Scalar.mul_comm]
    apply Q.eq <;> exact Scalar.mul_assoc _ _ _
  unfold texture
  dsimp only [u,w]
  rw [mul_zero,scaleScale _ 1,scaleScale _ 3]
  exact pair _ _

-- Divide H by 20² for the normalization u uᵀ + (phase/10) w wᵀ.
-- Its trace is 361/100 and its principal minors sum to 9/25.
theorem csd (s : Bool) :
    let m := texture 10 s
    let h := gram m
    trace h = 1444 ∧ minors h = 57600 ∧
    trace h = 361 * norm (m electron electron) ∧
    (oriented h).x = (if s then 1536000 else -1536000) := by
  cases s <;> exact ⟨rfl,rfl,rfl,rfl⟩

-- Changing only n keeps the null mode but changes the shape invariant
-- (trace H)² / sum of principal minors. A global scale cannot repair it.
theorem freeWeight :
    let h := gram (texture 10 true)
    let g := gram (texture 9 true)
    trace g = 1204 ∧ minors g = 46656 ∧
    trace g * trace g * minors h ≠ trace h * trace h * minors g := by
  refine ⟨rfl,rfl,?_⟩
  change (1204 : Int)*1204*57600 ≠ 1444*1444*46656
  decide

end Leptons
#print axioms Leptons.cubic
#print axioms Leptons.zeroMode
#print axioms Leptons.csd
#print axioms Leptons.freeWeight

namespace Neutrino
open FTN.Hamilton FTN.Hamilton.Exact Leptons Leptons.Flavor

def axis : Flavor → Q Int | electron => i | muon => j | tau => k
def next : Flavor → Flavor | electron => muon | muon => tau | tau => electron
def flavours := [electron,muon,tau]

-- Double the coordinates of the half-unit and move one full lattice
-- unit along the family's signed axis. The conjugate *matter label*
-- reverses all four signs. Complex conjugation below is a separate map.
def row2 (anti : Bool) (f : Flavor) : Q Int :=
  let base := (value (Units.point (.inr (true,true,true)) false)).num
  let q := add base (scale (-2) (axis f))
  if anti then neg q else q

def cycle (q : Q Int) : Q Int := ⟨q.w,q.z,q.x,q.y⟩

theorem labels (a : Bool) (f : Flavor) :
    norm (row2 a f) = 12 ∧ row2 (!a) f = neg (row2 a f) ∧
    cycle (row2 a f) = row2 a (next f) ∧
    mul (mul ⟨1,1,1,1⟩ (row2 a f)) ⟨1,-1,-1,-1⟩ =
      scale 4 (row2 a (next f)) := by
  cases a <;> cases f <;> exact ⟨rfl,rfl,rfl,rfl⟩

def readSlot (q : Q Int) : Flavor :=
  if q.x.natAbs = 3 then electron else if q.y.natAbs = 3 then muon else tau

theorem readBack (a : Bool) (f : Flavor) : readSlot (row2 a f) = f := by
  cases a <;> cases f <;> rfl

theorem separates (a : Bool) (f g : Flavor) : row2 a f = row2 a g ↔ f = g :=
  ⟨fun h => (readBack a f).symm.trans ((congrArg readSlot h).trans (readBack a g)),
    congrArg (row2 a)⟩

-- Choose the representative ν_L, with spin opposite a unit momentum.
-- The charge conjugate preparation uses the opposite helicity.
def spin (anti : Bool) (f : Flavor) := if anti then axis f else neg (axis f)
theorem helicity (a : Bool) (f : Flavor) :
    dot (spin a f) (axis f) = (if a then 1 else -1) := by
  cases a <;> cases f <;> rfl

#print axioms labels
#print axioms separates
#print axioms helicity

/-! ### CSD(3) spectral projectors and flavour observations

Use the alignment, r = 1/10 and either cubic phase of Leptons.texture.
The projectors and probabilities below are computed from its Gram matrix.
The alignment and weight are model inputs. The observation bands never
enter the matrix. See d4e7889:world_model/lib/cluster4_leptons_neutrinos.n
and obs_flavor_and_mixing.n, and 9cd7cc0:nc/toe/data/leptons_bosons_data.n.
-/
def H (s : Bool) := gram (texture 10 s)
def tr := trace (H true)
def disc := tr*tr - 4*minors (H true)
def z : Flavor → Int | electron => -2 | muon => 1 | tau => -1
def identity : Matrix
  | electron, electron => scalar 1
  | electron, muon => scalar 0
  | electron, tau => scalar 0
  | muon, electron => scalar 0
  | muon, muon => scalar 1
  | muon, tau => scalar 0
  | tau, electron => scalar 0
  | tau, muon => scalar 0
  | tau, tau => scalar 1

-- P/6 projects off the null vector. Write d = √disc. The two nonzero
-- eigenvalues are (tr ± d)/2 and the projectors are (d P ± K)/(12 d).
def P : Matrix := fun a b => add (scale 6 (identity a b)) (scalar (-(z a*z b)))
def K (s : Bool) : Matrix := fun a b => add (scale 12 (H s a b)) (scale (-tr) (P a b))

def product (m n : Matrix) : Matrix := fun a b =>
  let term t := mul (m a t) (n t b)
  add (add (term electron) (term muon)) (term tau)

-- Equalities of the constant and radical coefficients certify orthogonal
-- idempotents and both eigenvalue equations after clearing denominators.
def Spectral (s : Bool) (a b : Flavor) : Prop :=
  product P P a b = scale 6 (P a b) ∧
  product P (K s) a b = scale 6 (K s a b) ∧
  product (K s) P a b = scale 6 (K s a b) ∧
  product (K s) (K s) a b = scale (6*disc) (P a b) ∧
  scale 2 (product (H s) P a b) = add (scale tr (P a b)) (K s a b) ∧
  scale 2 (product (H s) (K s) a b) = add (scale tr (K s a b)) (scale disc (P a b)) ∧
  conj (K s a b) = K s b a ∧ conj (P a b) = P b a

set_option maxHeartbeats 2000000 in
theorem spectral (s : Bool) (a b : Flavor) : Spectral s a b := by
  cases s <;> cases a <;> cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem invariants (s : Bool) :
    trace (H s) = tr ∧ tr = 1444 ∧ minors (H s) = 240*240 ∧
    disc = 1854736 ∧ 0 < disc ∧ disc < tr*tr ∧
    trace P = 12 ∧ trace (K s) = 0 ∧
    (oriented (H s)).x = (if s then 1536000 else -1536000) := by
  cases s <;> exact ⟨rfl,rfl,rfl,rfl,by decide,by decide,rfl,rfl,rfl⟩

-- A pair (a,b) denotes a + b√disc. The positive root fixes the sign.
abbrev Quad := Int × Int
def positive (x : Quad) : Bool :=
  let a := x.1
  let b := x.2
  if b < 0 then decide (0 < a ∧ b*b*disc < a*a)
  else if a < 0 then decide (a*a < b*b*disc)
  else decide (0 < a ∨ 0 < b)

def subQ (x y : Quad) : Quad := (x.1-y.1,x.2-y.2)
def timesQ (n : Int) (x : Quad) : Quad := (n*x.1,n*x.2)
def mulQ (x y : Quad) : Quad := (x.1*y.1 + disc*x.2*y.2, x.1*y.2 + x.2*y.1)

-- Strict lower and upper comparisons for a ratio with positive denominator.
def inside (x y : Quad) (lo hi den : Int) : Bool :=
  decide (0 < den) && positive y &&
  positive (subQ (timesQ den x) (timesQ lo y)) &&
  positive (subQ (timesQ hi y) (timesQ den x))

def top (s : Bool) (a : Flavor) : Quad := ((K s a a).w, (P a a).w)
def bottom (s : Bool) (a : Flavor) : Quad := (-(K s a a).w, (P a a).w)
def denom : Quad := (0,12)

def pmns (s : Bool) : Bool :=
  let x := top s electron
  let c := subQ denom x
  let y := bottom s electron
  let a := top s muon
  let b := top s tau
  let small : Quad := (tr,-1)
  let large : Quad := (tr,1)
  -- Daya Bay reactor fraction, raw disappearance 4x(1−x), NuFIT 6
  -- with and without SK and NuFIT 5.3. Each comparison uses the same x.
  inside x denom 214 226 10000 &&
  inside x denom 213 227 10000 &&
  inside (timesQ 4 (mulQ x c)) (mulQ denom denom) 827 875 10000 &&
  inside x denom (2215-56) (2215+56) 100000 &&
  inside x denom (2195-54) (2195+54) 100000 &&
  inside x denom (2224-56) (2224+56) 100000 &&
  inside y c (308-12) (308+12) 1000 &&
  inside y c (307-12) (307+12) 1000 &&
  inside small large (2981-79) (2981+79) 100000 &&
  inside small large (2956-80) (2956+80) 100000 &&
  inside small large (2958-87) (2958+87) 100000 &&
  -- Both atmospheric octants lie in the older broad band. The original
  -- alignment exceeds +2 errors with SK and falls below −3 without SK.
  -- Interchanging the mu and tau rows puts it within 2 errors with SK.
  inside a c 430 575 1000 && inside b c 430 575 1000 &&
  inside a c (470+2*17) (561-3*15) 1000 &&
  inside b c (470+17) (470+2*17) 1000 &&
  inside x denom 22259 22260 1000000 &&
  inside y c 31815 31816 100000 &&
  inside a c 51201 51202 100000 &&
  inside b c 48798 48799 100000 &&
  inside small large 29264 29265 1000000

theorem bothPhases (s : Bool) : pmns s = true := by cases s <;> rfl

#print axioms spectral
#print axioms invariants
#print axioms bothPhases

/-! Strict limits for masses from be38ddf:verified_model/world_model/observations.n
72–77, retaining the tighter DR2 alternatives of cluster4_leptons_neutrinos.n.
Choose the latter archive's sum as the absolute calibration, in micro-eV.
For m₁=0 the squared sum in Gram units is tr + 2√minors. The electron
diagonal gives mβ² in the same units. This cancels the unknown common scale.
-/
def sumMicro : Int := 59005
def betaScale := tr + 2*240
def betaNumerator (s : Bool) := (H s electron electron).w * sumMicro * sumMicro

def limits (s : Bool) : Prop :=
  0 < sumMicro ∧ sumMicro < 120000 ∧ sumMicro < 72000 ∧ sumMicro < 64000 ∧
  53000 < sumMicro ∧ 72000 < (150000 : Int) ∧
  0 < betaScale ∧ 8923*8923*betaScale < betaNumerator s ∧
  betaNumerator s < 8924*8924*betaScale ∧
  betaNumerator s < 450000*450000*betaScale ∧ 450000 < (500000 : Int)


theorem absoluteCalibration (s : Bool) : limits s := by
  cases s <;> unfold limits <;> decide
#print axioms absoluteCalibration

-- Conjugating the cubic phase conjugates the projectors in a common complex slice.
set_option maxHeartbeats 2000000 in
theorem conjugateModes (a b : Flavor) :
    H true a b = conj (H false a b) ∧ K true a b = conj (K false a b) ∧
    (K false a b).x = (K false a b).y ∧ (K false a b).y = (K false a b).z := by
  cases a <;> cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

-- Calibration in milli-eV, as in ToN.Evidence.Cosmos.mp.
def planckMilliEV : Nat := 122089 * 10^26
#print axioms conjugateModes
end Neutrino
end ToE
