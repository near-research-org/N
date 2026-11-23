import PositiveStacking
import OneSidedFinal
import Periodicity

/-! # N proofs, draft 0

*Verita* are composed from *axiomata* (glyph laws) by N's step rules. Each law
carries its Lean proof, so every verita is true (`Verita.sound`), and its trace
reads as an N proof. Syntax is provisional; this is a draft to grow and clean.

Step kinds:
- `law`: an axiom from the registry (composition, chain and bridge laws);
- `rewrite`: replace equals by equals;
- `climb`: chain induction (true at the blank; survives 𝒩 ⇒ true along the chain);
- `split`: case on a glyph (W contains p, or not);
- `join`, `use`, `every`, `at_`: logical glue;
- `arith`: plain arithmetic bookkeeping, counted separately so we can see how much
  of a proof is N and how much is not. -/

open ArithmeticFunction Finset

namespace N

/-- 𝒩: the next word on the chain. -/
abbrev next (W : ℕ) : ℕ := W + 1

/-- Direction of a word: +1 for even level, −1 for odd (λ). -/
abbrev dir (W : ℕ) : ℤ := liouville W

/-- The fold of W: direction summed over its sub-words. -/
abbrev fold (W : ℕ) : ℤ := ∑ d ∈ W.divisors, dir d

/-- 1 if W is see-through (a square), else 0. -/
abbrev seeThrough (W : ℕ) : ℤ := if IsSquare W then 1 else 0

/-- The folded walk: the fold summed along the chain up to W. -/
abbrev foldedWalk (W : ℕ) : ℤ := ∑ n ∈ Icc 1 W, fold n

/-- The square scale of W: the U with UU ≤ W < (𝒩U)(𝒩U). -/
abbrev squareScale (W : ℕ) : ℤ := Nat.sqrt W

/-! ## Axiomata: the law registry -/

/-- Square scale climbs by one exactly at see-through words (from 041's square count). -/
theorem squareScale_next (W : ℕ) :
    squareScale (next W) = squareScale W + seeThrough (next W) := by
  simp only [squareScale, seeThrough, next]
  have key : ((Icc 1 (W + 1)).filter IsSquare).card =
      ((Icc 1 W).filter IsSquare).card + (if IsSquare (W + 1) then 1 else 0) := by
    rw [card_filter, card_filter, sum_Icc_succ_top (by omega)]
  rw [← card_squares_le, ← card_squares_le, key]
  push_cast
  split_ifs <;> simp

inductive Law : Type
  | fold          -- directions pair off inside every word; only see-through words remain
  | squareNext    -- the square scale climbs exactly at see-through words
  | foldedNext    -- the folded walk climbs by the fold of the next word
  | foldedBlank   -- at the first word the folded walk is 1
  | scaleBlank    -- at the first word the square scale is 1
  | stacking      -- the direction walk is the class walk stacked over see-through words
  | period        -- among any p consecutive words exactly one contains p (ring τp)
  | alternation   -- W contains ◆ exactly when 𝒩W does not
  | realAxis      -- ◆-alternation clears the real axis: ζ(σ) ≠ 0 on (0, 1)
  | positiveStacking -- an upper bound for the class walk passes to the direction walk
  | oneSided      -- Landau: a one-sided walk bound gives RH
  deriving Repr, DecidableEq

def Law.stmt : Law → Prop
  | .fold => ∀ W : ℕ, W ≠ 0 → N.fold W = seeThrough W
  | .squareNext => ∀ W : ℕ, squareScale (next W) = squareScale W + seeThrough (next W)
  | .foldedNext => ∀ W : ℕ, foldedWalk (next W) = foldedWalk W + N.fold (next W)
  | .foldedBlank => foldedWalk 1 = 1
  | .scaleBlank => squareScale 1 = 1
  | .stacking => ∀ N, NoPriors.L N = ∑ u ∈ Ioc 0 (Nat.sqrt N), M (N / (u * u))
  | .period => ∀ p n : ℕ, 0 < p → ((Finset.range p).filter (fun i => p ∣ n + i)).card = 1
  | .alternation => ∀ n : ℕ, 2 ∣ n ↔ ¬ 2 ∣ n + 1
  | .realAxis => ∀ σ : ℝ, 0 < σ → σ < 1 → riemannZeta (σ : ℂ) ≠ 0
  | .positiveStacking => OneSidedClassBound → OneSidedWalkBound
  | .oneSided => OneSidedWalkBound → RiemannHypothesis

theorem Law.proof : ∀ l : Law, l.stmt
  | .fold => fun W hW => by simpa [N.fold, seeThrough] using directions_pair_off W hW
  | .squareNext => squareScale_next
  | .foldedNext => fun W => by simp [foldedWalk, next, sum_Icc_succ_top (by omega : 1 ≤ W + 1)]
  | .foldedBlank => by
      show foldedWalk 1 = 1
      unfold foldedWalk N.fold dir; simp [liouville_apply_one]
  | .scaleBlank => by
      show squareScale 1 = 1
      unfold squareScale
      have h := Nat.sqrt_eq 1
      rw [one_mul] at h
      rw [h]; rfl
  | .stacking => L_stacks
  | .period => fun p n hp => period_law p n hp
  | .alternation => diamond_alternation
  | .realAxis => riemannZeta_real_ne_zero
  | .positiveStacking => oneSided_walk_of_class
  | .oneSided => RH_of_oneSided_walk

def Law.name : Law → String
  | .fold => "fold" | .squareNext => "square-next" | .foldedNext => "folded-next"
  | .foldedBlank => "folded-blank" | .scaleBlank => "scale-blank"
  | .stacking => "stacking" | .period => "period" | .alternation => "◆-alternation"
  | .realAxis => "real-axis" | .positiveStacking => "positive-stacking" | .oneSided => "one-sided (Landau)"

/-! ## Verita: proofs composed from axiomata -/

inductive Verita : Prop → Type 1
  | law (l : Law) : Verita l.stmt
  | rewrite {α : Type} {a b : α} (P : α → Prop) : Verita (a = b) → Verita (P a) → Verita (P b)
  | climb (P : ℕ → Prop) : Verita (P 1) → Verita (∀ n, 1 ≤ n → P n → P (next n)) →
      Verita (∀ n, 1 ≤ n → P n)
  | split (p : ℕ) (P : ℕ → Prop) : Verita (∀ n, p ∣ n → P n) → Verita (∀ n, ¬ p ∣ n → P n) →
      Verita (∀ n, P n)
  | join {P Q : Prop} : Verita P → Verita Q → Verita (P ∧ Q)
  | use {P Q : Prop} : Verita (P → Q) → Verita P → Verita Q
  | every {α : Type} {P : α → Prop} : ((x : α) → Verita (P x)) → Verita (∀ x, P x)
  | at_ {α : Type} {P : α → Prop} (x : α) : Verita (∀ y, P y) → Verita (P x)
  | trans {α : Type} {a b c : α} : Verita (a = b) → Verita (b = c) → Verita (a = c)
  | symm {α : Type} {a b : α} : Verita (a = b) → Verita (b = a)
  | congr {α β : Type} {a b : α} (f : α → β) : Verita (a = b) → Verita (f a = f b)
  | assume {P Q : Prop} : (P → Verita Q) → Verita (P → Q)
  | hyp {P : Prop} (name : String) (h : P) : Verita P
  | arith {P : Prop} (note : String) (h : P) : Verita P
  | hole (name : String) (P : Prop) : Verita P

namespace Verita

/-- What a derivation still assumes: the conjunction of its holes. -/
def Sat : {P : Prop} → Verita P → Prop
  | _, law _ => True
  | _, rewrite _ a b => Sat a ∧ Sat b
  | _, climb _ a b => Sat a ∧ Sat b
  | _, split _ _ a b => Sat a ∧ Sat b
  | _, join a b => Sat a ∧ Sat b
  | _, use a b => Sat a ∧ Sat b
  | _, every f => ∀ x, Sat (f x)
  | _, at_ _ a => Sat a
  | _, trans a b => Sat a ∧ Sat b
  | _, symm a => Sat a
  | _, congr _ a => Sat a
  | _, assume f => ∀ h, Sat (f h)
  | _, hyp _ _ => True
  | _, arith _ _ => True
  | _, hole _ P => P

/-- Every verita is true, given its holes. -/
theorem sound : {P : Prop} → (v : Verita P) → Sat v → P
  | _, law l, _ => l.proof
  | _, rewrite P hab hPa, s => (sound hab s.1) ▸ (sound hPa s.2)
  | _, climb P h1 hs, s => by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact sound h1 s.1
      | succ k hk ih => exact sound hs s.2 k hk ih
  | _, split p P hd hn, s => fun n => by
      by_cases h : p ∣ n
      · exact sound hd s.1 n h
      · exact sound hn s.2 n h
  | _, join a b, s => ⟨sound a s.1, sound b s.2⟩
  | _, use f a, s => sound f s.1 (sound a s.2)
  | _, every f, s => fun x => sound (f x) (s x)
  | _, at_ x a, s => sound a s x
  | _, trans a b, s => (sound a s.1).trans (sound b s.2)
  | _, symm a, s => (sound a s).symm
  | _, congr f a, s => congrArg f (sound a s)
  | _, assume f, s => fun h => sound (f h) (s h)
  | _, hyp _ h, _ => h
  | _, arith _ h, _ => h
  | _, hole _ _, s => s

/-- The proof read back as N steps (outermost first). -/
def trace : {P : Prop} → Verita P → List String
  | _, law l => ["law " ++ l.name]
  | _, rewrite _ a b => "rewrite" :: (trace a ++ trace b)
  | _, climb _ a b => "𝒩 climb" :: (trace a ++ trace b)
  | _, split p _ a b => s!"split on glyph {p}" :: (trace a ++ trace b)
  | _, join a b => trace a ++ trace b
  | _, use a b => trace a ++ trace b
  | _, every _ => ["every (generic step)"]
  | _, at_ _ a => trace a
  | _, trans a b => trace a ++ trace b
  | _, symm a => trace a
  | _, congr _ a => trace a
  | _, assume _ => ["assume (generic step)"]
  | _, hyp name _ => ["hypothesis " ++ name]
  | _, arith note _ => ["arith: " ++ note]
  | _, hole name _ => ["HOLE: " ++ name]

/-- How many steps are N laws and how many are plain arithmetic. -/
def lawCount {P : Prop} (v : Verita P) : ℕ := ((trace v).filter (·.startsWith "law ")).length
def arithCount {P : Prop} (v : Verita P) : ℕ := ((trace v).filter (·.startsWith "arith")).length

end Verita

/-! ## Worked derivation: the folded walk is the square scale -/

/-- One 𝒩 step of the climb, spelled out law by law. -/
def foldedStep (n : ℕ) (ih : foldedWalk n = squareScale n) :
    Verita (foldedWalk (next n) = squareScale (next n)) :=
  .trans (Verita.at_ n (.law .foldedNext))                                   -- climb the folded walk
  (.trans (.congr (· + N.fold (next n)) (.hyp "climb" ih))                     -- use the climb so far
  (.trans (.congr (squareScale n + ·)
      (.use (Verita.at_ (next n) (.law .fold)) (.arith "next ≠ blank" (by simp [next]))))  -- fold law
  (.symm (Verita.at_ n (.law .squareNext)))))                                -- square scale climbs

/-- **Folded walk = square scale**, as an N derivation: climb the chain; at each step
the fold law turns the new word's fold into its see-through indicator, which is
exactly how much the square scale climbs. -/
def foldedWalk_eq_scale : Verita (∀ n, 1 ≤ n → foldedWalk n = squareScale n) :=
  .climb (fun n => foldedWalk n = squareScale n)
    (.trans (.law .foldedBlank) (.symm (.law .scaleBlank)))
    (.every fun n => .assume fun _ => .assume fun ih => foldedStep n ih)

theorem foldedWalk_eq_scale_true : ∀ n, 1 ≤ n → foldedWalk n = squareScale n :=
  foldedWalk_eq_scale.sound (by simp [Verita.Sat, foldedWalk_eq_scale, foldedStep])

/-! ## The kernel, as a derivation with holes -/

/-- **RH from one hole: the kernel**, in its weakest known form (one side, class walk). -/
def kernel : Verita RiemannHypothesis :=
  .use (.law .oneSided)
    (.use (.law .positiveStacking)
      (.hole "KERNEL: the class walk never rises above C·x^(1/2+ε)" OneSidedClassBound))

theorem kernel_reduces : OneSidedClassBound → RiemannHypothesis :=
  fun hC => kernel.sound ⟨trivial, ⟨trivial, hC⟩⟩

#eval (foldedStep 5 (foldedWalk_eq_scale_true 5 (by norm_num))).trace
#eval kernel.trace
#print axioms kernel_reduces

#eval foldedWalk_eq_scale.trace
#print axioms foldedWalk_eq_scale_true

end N
