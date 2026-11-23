# 096 — H¹ on the square with spin (sign) coefficients

Step 5.1b, 5.2 and 5.3 all wait on H¹ for curves on the square (094, 095). Connes–Consani's square
lives over the tropical numbers (max, +), where there is no subtraction; their Čech H¹ picks up
"unwanted contributions from null elements" and is open by their account (arXiv:1805.10501, §1).

## The proposal

Replace the tropical coefficients ℝ_max by the **signed tropical numbers**: a value is a sign
(pos, neg) and a size, and pos + neg of equal size is not forced to vanish or to survive. It may be
either, as in the sign hyperfield S = {−1, 0, +1}, where 1 + (−1) = {−1, 0, +1}. This is the
structure of N's arrows: a pos and a neg arrow balance to nothing (`balanced`, `lib/arrows.n1`), and
the signs are F₁'s degree-2 extension {±1}.

Why this is not arbitrary:
- **Tropical geometry already uses signs to fix cohomology.** Real phase structures (sign data on
  tropical varieties, Viro's patchworking) give a sign cosheaf whose cohomology computes Betti
  numbers of real algebraic varieties (Renaudineau–Shaw).
- **The adele class space carries the sign structure.** Connes–Consani, "The hyperring of adèle
  classes": the adele class space is a hyperring over the Krasner and sign hyperfields.
- **Step 1's motion survives.** Growing by λ acts on signed tropical values as on unsigned ones
  (signs untouched, sizes scaled), so every growth stays a Frobenius.

## Definition (to be tested)

For a cover {U_i} and a sheaf F of signed tropical modules, Čech cochains as usual, with the
coboundary δ(c)_{ij} = c_j − c_i read in the hyperfield: a set of allowed values. A 1-cochain is a
cocycle when 0 lies in every δ(c)_{ijk}; H¹ is cocycles modulo the coboundaries.

## Test 1 (on the curves, where the answer is known)

On each periodic orbit C_p, Connes–Consani prove Dim H⁰(D) − Dim H⁰(−D) = deg D with no genus term
(Thm 6.7), so Serre duality would read H¹(D) = H⁰(−D) (K trivial). The test: compute the signed Čech
H¹(D) on C_p for a two-arc cover and check H¹(D) ≅ H⁰(−D).

- **Passes:** the definition reproduces Riemann–Roch with a genuine H¹ on curves; build it on the square.
- **Fails:** the failure locates what the signs do not fix.

## Test 1, base case: the circle with constant spin coefficients

The circle S¹ covered by two arcs U₁, U₂ with U₁ ∩ U₂ = A ⊔ B. Correct answer:
H¹(S¹; ℤ) = ℤ and H¹(S¹; ℤ/2) = ℤ/2, both nonzero.

**Sign hyperfield coefficients (1 + (−1) = {−1, 0, +1}): H¹ collapses.** A 0-cochain is
(x₁, x₂) ∈ S², a 1-cochain is (a, b) ∈ S² (every one is a cocycle: no triple overlaps). The
coboundary of (x₁, x₂) is every (a, b) with a, b ∈ x₂ − x₁, chosen separately on A and on B
(the operation is pointwise). Take x₁ = x₂ = 1: x₂ − x₁ = 1 + (−1) = {−1, 0, +1}, so every pair (a, b)
is a coboundary. Every class is the zero class: H¹ = 0. **Fails.** This is Connes–Consani's null
problem again: x − x is not 0 but everything.

**Exact spins (N's `balanced`: pos + neg is exactly nothing):** the coefficients are the signed
counts ℤ, a group, and Čech H¹ = ℤ. **Passes.** But the coefficients are then an ordinary ring with
subtraction, and the two lemmas below show what that costs.

## Why: two no-go lemmas, Lean-checked (`SignsNoGo.lean`)

- `idempotent_with_negatives_trivial`: a semiring with x + x = x (tropical) in which every element has
  a negative is {0}. No axioms used.
- `frobenius_two_three_boolean`: a commutative ring where x ↦ x² and x ↦ x³ are both additive has
  x² = x for all x, so every power map is the identity. Axioms: `propext`.

So on the **coefficients**, subtraction (needed for H¹) and a nontrivial Frobenius for every growth
(the tropical gift, step 1) cannot coexist. Fresh build: `N/src/.build/signs-nogo`, both theorems compiled.

## What this leaves

H¹ needs coefficients with exact subtraction: N's exact spins, ℤ. The Frobenius for every growth then
has to act on the **space**, not on the coefficients. That is what step 1's motion already does:
`grow.n1` moves clock states, it does not raise coefficients to powers. The next target is the
square with ℤ (exact-spin) coefficients and growing acting on its points, and the test is whether
its intersection numbers are Weil's pairing.

## Status

Test 1 base case done: hyperfield spins fail (H¹ collapses on the circle); exact spins (ℤ) pass but
cannot also carry the tropical Frobenius (two Lean no-go lemmas). Next: ℤ coefficients with growing
acting on the space. RH is not proved.
