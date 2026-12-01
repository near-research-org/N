import Kernel.Ledger

/-!
# Executable Math Paper in `ToN` (Layers 2 and 3)

The `law` and `claim` declarations below certify two-body motion, quaternion
inequalities, elliptic-curve identities and local and global ledger bounds.
Each diagnostic cell reports the residue or a counterexample for a perturbed claim.
-/

set_option autoImplicit false

namespace ToNDynamicsPaper
open Kernel.Algebra Kernel.Dynamics ToNDSL

/-! ## 1. Weighted Speed-`c` Rays & Exact Mass² = Disagreement (`Kernel/Dynamics.lean` §1) -/

/-- Exact 2-body energy deficit equals pairwise disagreement (`‖s₁‖² = ‖s₂‖² = 1`). -/
law energy_deficit_eq_disagreement (r₁ r₂ : Ray)
    given (‖r₁.s‖² = 1) (‖r₂.s‖² = 1) :
    (r₁.E + r₂.E)² - ‖r₁.mom + r₂.mom‖² = 2 * r₁.E * r₂.E * (1 - ⟨r₁.s, r₂.s⟩)

/-- Exact 2-body energy deficit equals squared direction difference (`‖s₁ - s₂‖²`). -/
law energy_deficit_eq_diff_norm2 (r₁ r₂ : Ray)
    given (‖r₁.s‖² = 1) (‖r₂.s‖² = 1) :
    (r₁.E + r₂.E)² - ‖r₁.mom + r₂.mom‖² = (r₁.E * r₂.E) * ‖r₁.s - r₂.s‖²

/-! ## 2. Smooth `(E, P)`-Conserving Motion (`Kernel/Dynamics.lean` §2) -/

/-- Smooth force is always pure imaginary (`w = 0`). -/
law sForce_pureIm (r₁ r₂ : Ray) (n₁₂ : QuatQ) :
    PureIm (sForce r₁ r₂ n₁₂)

/-- Exact Newton's 3rd law (`F(r₂, r₁, -n) = -F(r₁, r₂, n)`) for any unequal `E₁, E₂`. -/
law sForce_antisymm (r₁ r₂ : Ray) (n : QuatQ) :
    sForce r₂ r₁ (-n) = -(sForce r₁ r₂ n)

/-- Exact pair momentum conservation (`F₁₂ + F₂₁ = 0`). -/
law sForce_conserves_pair_P (r₁ r₂ : Ray) (n : QuatQ) :
    sForce r₁ r₂ n + sForce r₂ r₁ (-n) = 0

/-- Exact pair energy conservation (`Ė₁ + Ė₂ = ⟨F₁₂, s₁⟩ + ⟨F₂₁, s₂⟩ = 0`). -/
law sForce_conserves_pair_E (r₁ r₂ : Ray) (n : QuatQ) :
    ⟨sForce r₁ r₂ n, r₁.s⟩ + ⟨sForce r₂ r₁ (-n), r₂.s⟩ = 0

/-- Nonzero energy exchange witness (gravitational redshift / Compton transfer). -/
law sForce_transfers_energy_witness :
    let r₁ : Ray := ⟨1, ⟨0, 0, 3/5,  4/5⟩⟩
    let r₂ : Ray := ⟨1, ⟨0, 0, 3/5, -4/5⟩⟩
    let n  : QuatQ := ⟨0, 0, 1, 0⟩
    ⟨sForce r₁ r₂ n, r₁.s⟩ = 48 / 125 ∧
    ⟨sForce r₂ r₁ (-n), r₂.s⟩ = -(48 / 125)

/-- Regime 1 — Parallel light (`s₁ = s₂`) is completely inert (`F = 0`). -/
law sForce_agree_zero (E₁ E₂ : Rat) (s n : QuatQ) :
    sForce ⟨E₁, s⟩ ⟨E₂, s⟩ n = 0

/-- Regime 2 — Rest clock (`v = 0`): `s₂ = -s₁`, `n ⊥ s₁` ⇒ `ṡ₁ = F / E = n`. -/
law sForce_rest_clock (E : Rat) (s n : QuatQ)
    given (0 < E) (PureIm s) (PureIm n) (‖s‖² = 1) (⟨n, s⟩ = 0) :
    (1 / E) * sForce ⟨E, s⟩ ⟨E, -s⟩ n = n

/-- Regime 3 — Boosted relativistic Lorentz clock (`ω(v) = ω₀ √(1 - v²)` & `Ė = 0`). -/
law sForce_boosted_lorentz_clock (E v w : Rat)
    given (0 < E) (v² + w² = 1) :
    let r₁ : Ray := ⟨E, ⟨0, 0, v,  w⟩⟩
    let r₂ : Ray := ⟨E, ⟨0, 0, v, -w⟩⟩
    (1 / E) * sForce r₁ r₂ ⟨0, 1, 0, 0⟩ = ⟨0, 1 - v², 0, 0⟩ ∧
    ⟨sForce r₁ r₂ ⟨0, 1, 0, 0⟩, r₁.s⟩ = 0

/-- Regime 4 — Head-on & angled collision flight stays straight (`F = 0`). -/
law sForce_collision_straight (E₁ E₂ v w : Rat) :
    sForce ⟨E₁, ⟨0, w, v, 0⟩⟩ ⟨E₂, ⟨0, -w, v, 0⟩⟩ ⟨0, 1, 0, 0⟩ = 0

/-! ## 3. BSD Elliptic Curve Algebra (`E₁₁ : y² + y = x³ - x²`) -/

/-- Completing the square on `E₁₁ : y² + y = x³ - x²` yields `(2y + 1)² = 4x³ - 4x² + 1`. -/
claim bsd_E11_short_form (x y : Rat)
    given (y² + y = x ^ 3 - x ^ 2) :
    (2 * y + 1)² = 4 * x ^ 3 - 4 * x ^ 2 + 1

/-- Factored Weierstrass identity directly modulo `E₁₁`. -/
claim bsd_E11_factored_diff (x y : Rat)
    given (y² + y = x ^ 3 - x ^ 2) :
    (2 * y + 1)² - (4 * x - 4) * x² = 1

/-! ## 4. Sum-of-squares inequalities -/

/-- The quaternion dot product satisfies the four-dimensional Cauchy–Schwarz bound. -/
law quaternion_cauchy_schwarz (p q : QuatQ) : ⟨p, q⟩² ≤ ‖p‖² * ‖q‖²

/-- The area of a parallelogram is bounded by the product of its side lengths. -/
law pure_imaginary_cross_bound (p q : QuatQ) given (PureIm p) (PureIm q) :
    ‖p ×₃ q‖² ≤ ‖p‖² * ‖q‖²

law mass2_nonneg_2body (r₁ r₂ : Ray)
    given (0 ≤ r₁.E) (0 ≤ r₂.E) (‖r₁.s‖² = 1) (‖r₂.s‖² = 1) :
    ‖r₁.mom + r₂.mom‖² ≤ (r₁.E + r₂.E)²

law mass2_pos_2body (r₁ r₂ : Ray)
    given (0 < r₁.E) (0 < r₂.E) (‖r₁.s‖² = 1) (‖r₂.s‖² = 1) (⟨r₁.s, r₂.s⟩ < 1) :
    0 < (r₁.E + r₂.E)² - ‖r₁.mom + r₂.mom‖²

claim shifted_sum_of_squares (x y : Rat) : 0 < x² + y² + 1

claim valid_ray_components (r : Ray) given (r.Valid) :
    r.E > 0 ∧ PureIm r.s ∧ ‖r.s‖² = 1

claim integer_shift (x y : Int) given (x < y) :
    x + 2 < y + 2 ∧ (x + y)² = x² + 2 * x * y + y²

/-! ## 5. Live `#ton_residue` Discovery Cells (Prints Exact Surviving Physics!) -/

-- Cell 1: What happens if you drop the factor of `2` in the energy deficit law?
#ton_residue (r₁ r₂ : Ray) given (‖r₁.s‖² = 1) (‖r₂.s‖² = 1) :
    (r₁.E + r₂.E)² - ‖r₁.mom + r₂.mom‖² = r₁.E * r₂.E * (1 - ⟨r₁.s, r₂.s⟩)

-- Cell 2: What happens if you forget `+ 1` on `E₁₁`'s short form?
#ton_residue (x y : Rat) given (y² + y = x ^ 3 - x ^ 2) :
    (2 * y + 1)² = 4 * x ^ 3 - 4 * x ^ 2

-- Cell 3: Discover the exact quaternion non-commutativity residue `p * q - q * p`!
#ton_residue (p q : QuatQ) : p * q = q * p

-- Cell 4: The negative pivot gives a rational point where this quadratic is negative.
#ton_residue (x y : Rat) : x² - 3 * x * y + y² ≥ 0

end ToNDynamicsPaper

namespace ToNLedgerPaper

open Kernel.Algebra Kernel.Dynamics Kernel.Ledger Kernel.Operators ToNDSL

/-! ## Round-trip certificates and the clearinghouse -/

/-- The first transaction runs twice. Its gross posting cancels the return posting
on `(𝔷 1)² / (𝔷 θ)²`, leaving only the tax and fees against the remainder. -/
law long_forms_round_trip (A : Account Rat Rat) (𝔷 : Nat → Rat) (θ : Nat)
    (h_main m rem tax fees : Rat)
    given (LedgerBound A (𝔷 θ / 𝔷 1) (h_main - m * rem))
          (LedgerBound A ((𝔷 1)² / (𝔷 θ)²) (2 * (tax + fees - h_main))) :
    m * rem ≤ tax + fees

/-- Each leg is essential in this three-currency exchange. -/
law three_place_round_trip (A : Account Rat Rat) (a b c cost₁ cost₂ cost₃ : Rat)
    given (LedgerBound A (a / b) cost₁) (LedgerBound A (b / c) cost₂)
          (LedgerBound A (c / a) cost₃) :
    -cost₁ ≤ cost₂ + cost₃

/-- A linear fee per step and a linear lower bound on that fee jointly cap squared leverage. -/
law unit_clearinghouse (m logB logN budget x : Rat)
    given (0 ≤ m) (0 < logB) (m * logB ≤ logN)
          (m * logN ≤ budget) (budget ≤ x * logB) :
    m² ≤ x

/-- Adding two log budgets compares the original positive monomials. -/
law monomial_dominance {F : Type} [Kernel.Scalar F] [LogScale F] (a b c : F)
    given (0 < a) (0 < b) (0 < c)
          (2 * LogScale.log a ≤ LogScale.log c)
          (LogScale.log a + LogScale.log b ≤ LogScale.log c) :
    a^3 * b ≤ c^2

/-! ## Spin, the ramified places, and finite projection tables -/

/-- Against the unit Hurwitz spin, the radial square and imaginary torque exhaust the norm. -/
law hurwitz_radial_torque (u : QuatQ) :
    ‖u‖² = ⟨u, hurwitzT⟩² + ‖qIm (u * qConj hurwitzT)‖²

/-- In the frame q, iq, jq, kq, the four squared projections account for
the full norm product, even before division by the frame's squared length. -/
law four_dimensional_projection_table (q u : QuatQ) :
    ⟨u, q⟩² + ⟨u, qI * q⟩² + ⟨u, qJ * q⟩² + ⟨u, qK * q⟩² = ‖q‖² * ‖u‖²

/-- Real anisotropy and the dyadic parity obstruction coexist with
an isotropic vector modulo each odd prime and an integral spin of prime norm. -/
law hamilton_places_and_prime_norm (u : QuatQ) (v : QuatZ) (p : Nat)
    given (Near.qNorm2 v % 8 = 0) (Near.IsPrime p) (p % 2 = 1) :
    (qNorm2 u = 0 ↔ u = qZero) ∧
    (v.w % 2 = 0 ∧ v.x % 2 = 0 ∧ v.y % 2 = 0 ∧ v.z % 2 = 0) ∧
    (∃ x y : Nat, x ≤ p / 2 ∧ y ≤ p / 2 ∧ (1 + x * x + y * y) % p = 0) ∧
    (∃ q : QuatZ, Near.qNorm2 q = (p : Int))

/-- The two ramified places each contribute −1. Including any finite family
of odd primes leaves their product equal to one. -/
law hamilton_place_balance (two : Near.IsPrime 2)
    (places : List {p : Nat // Near.IsPrime p ∧ p % 2 = 1}) :
    hamiltonSymbol .infinity = -1 ∧ hamiltonSymbol (.finite 2 two) = -1 ∧
    hamiltonSymbol .infinity * hamiltonSymbol (.finite 2 two) *
      (places.map (fun p => hamiltonSymbol (.finite p.val p.property.1))).prod = 1

/-- Scaling one orthogonal lattice row multiplies the squared area by the index squared. -/
law indexed_orthogonal_table (a b c d index : Int)
    given (a * c + b * d = 0) :
    ((index * a)² + (index * b)²) * (c² + d²) = index² * (a * d - b * c)²

/-- For a unit-volume frame of any rank, compression leaves the squared mixed volume. -/
law unit_frame_volume {h k : Nat} (w : VecOver Rat h) (u g : Fin k → VecOver Rat h)
    (inv : OpOver Rat k)
    given (opComp (gram w u) inv = opId) (opDet (gram w u) = 1) :
    opDet (compressedGramOp w u g inv) = opDet (crossGram w g u)^2

/-- One weighted summand attains at least the norm of the sum at this place. -/
law large_local_term {I : Type} (v : UltrametricNorm Rat Rat) (is : List I) (c f : I → Rat)
    given (is ≠ []) :
    ∃ i ∈ is, v.norm (listSum (fun j => c j * f j) is) ≤ v.norm (c i * f i)

end ToNLedgerPaper

#print axioms ToNDynamicsPaper.energy_deficit_eq_disagreement
#print axioms ToNDynamicsPaper.energy_deficit_eq_diff_norm2
#print axioms ToNDynamicsPaper.sForce_pureIm
#print axioms ToNDynamicsPaper.sForce_antisymm
#print axioms ToNDynamicsPaper.sForce_conserves_pair_P
#print axioms ToNDynamicsPaper.sForce_conserves_pair_E
#print axioms ToNDynamicsPaper.sForce_transfers_energy_witness
#print axioms ToNDynamicsPaper.sForce_agree_zero
#print axioms ToNDynamicsPaper.sForce_rest_clock
#print axioms ToNDynamicsPaper.sForce_boosted_lorentz_clock
#print axioms ToNDynamicsPaper.sForce_collision_straight
#print axioms ToNDynamicsPaper.bsd_E11_short_form
#print axioms ToNDynamicsPaper.bsd_E11_factored_diff
#print axioms ToNDynamicsPaper.quaternion_cauchy_schwarz
#print axioms ToNDynamicsPaper.pure_imaginary_cross_bound
#print axioms ToNDynamicsPaper.mass2_nonneg_2body
#print axioms ToNDynamicsPaper.mass2_pos_2body
#print axioms ToNDynamicsPaper.shifted_sum_of_squares
#print axioms ToNDynamicsPaper.valid_ray_components
#print axioms ToNDynamicsPaper.integer_shift
#print axioms ToNLedgerPaper.long_forms_round_trip
#print axioms ToNLedgerPaper.three_place_round_trip
#print axioms ToNLedgerPaper.unit_clearinghouse
#print axioms ToNLedgerPaper.monomial_dominance
#print axioms ToNLedgerPaper.hurwitz_radial_torque
#print axioms ToNLedgerPaper.four_dimensional_projection_table
#print axioms ToNLedgerPaper.hamilton_places_and_prime_norm
#print axioms ToNLedgerPaper.hamilton_place_balance
#print axioms ToNLedgerPaper.indexed_orthogonal_table
#print axioms ToNLedgerPaper.unit_frame_volume
#print axioms ToNLedgerPaper.large_local_term
