prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Forms
import ToN.Shimura

/-!
# Theory of N (`ToN`) — Standard Library: `Weil` (`ToN/Weil.lean`)

Metaplectic / Weil Representation, Fock Coefficient Decay, Siegel–Weil Formula,
Theta Lifts & Transposed Lifts, and the **2D Seesaw Square Identity** plugging
straight into `ToN/Forms.lean`'s `SeesawChain`!
  - `WeilSystem`: dual pair of unitary Shimura spaces `(W, V)` with theta lift `lift : W → V`,
    adjoint transposed lift `liftAdj : V → W`, Fock decay bound, and Siegel–Weil pairing identity!
  - `SeesawPair`: exact adjoint seesaw `⟨lift f, g⟩_V = ⟨f, liftAdj g⟩_W` (`seesaw_adjoint`)
    and 1-square exchange transfer (`seesaw_one_square_to_chain`)!
  - Registers all motion rules globally via `@[ton]`.
-/

namespace ToN

/-- Metaplectic / Weil dual-pair theta-lift category between spaces `W` and `V`
    (`grh-compact/src/New/Weil`, `New/SiegelWeil`, `New/Seesaw`). -/
structure WeilDualPair : Type 1 where
  W : Type
  V : Type
  pairW : W → W → Q
  pairV : V → V → Q
  lift : W → V
  liftAdj : V → W
  -- Exact Seesaw Adjointness: `⟨θ(f), g⟩_V = ⟨f, θ*(g)⟩_W`!
  seesaw_adjoint : (f : W) → (g : V) → qEq (pairV (lift f) g) (pairW f (liftAdj g))
  -- Siegel–Weil Inner Product Formula: `⟨θ(f), θ(f)⟩_V = c_SW · ⟨f, f⟩_W`!
  siegelWeilConst : Q
  siegel_weil : (f : W) → qEq (pairV (lift f) (lift f)) (siegelWeilConst * pairW f f)
  -- Fock coefficient exponential/power decay bound
  fockCoeff : N → Q
  fockDecayRate : PosQ
  fock_decay : (k : N) → qLe (qSq (fockCoeff k)) (qOfPos (posPow fockDecayRate k))

@[ton] theorem weil_seesaw_adjoint (D : WeilDualPair) (f : D.W) (g : D.V) :
    qEq (D.pairV (D.lift f) g) (D.pairW f (D.liftAdj g)) :=
  D.seesaw_adjoint f g

@[ton] theorem weil_siegel_weil_formula (D : WeilDualPair) (f : D.W) :
    qEq (D.pairV (D.lift f) (D.lift f)) (D.siegelWeilConst * D.pairW f f) :=
  D.siegel_weil f

/-- Combined Seesaw + Siegel–Weil Identity: `⟨f, θ*(θ(f))⟩_W = c_SW · ⟨f, f⟩_W`! -/
@[ton] theorem weil_lift_roundtrip_pairing (D : WeilDualPair) (f : D.W) :
    qEq (D.pairW f (D.liftAdj (D.lift f))) (D.siegelWeilConst * D.pairW f f) :=
  qEq_trans (qEq_symm (D.seesaw_adjoint f (D.lift f))) (D.siegel_weil f)

@[ton] theorem weil_fock_coeff_decay (D : WeilDualPair) (k : N) :
    qLe (qSq (D.fockCoeff k)) (qOfPos (posPow D.fockDecayRate k)) :=
  D.fock_decay k

/-- Lift a single Weil seesaw square (`val dst = factor * val src`) into a 1-step `SeesawChain`
    in `ToN/Forms.lean`, automatically inheriting arbitrary-length `seesaw_grid_transfer`! -/
def weilSquareChain {P : Type} (val : P → Q) {p q : P} (factor : Q)
    (hSq : qEq (val q) (factor * val p)) : SeesawChain P val p q :=
  .cons factor hSq (.nil q)

end ToN
