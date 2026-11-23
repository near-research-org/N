import Unbounded

/-! **125: the flip across home.** Weil's pairing is symmetric under the mirror θf(u) = conj f(−u):
W(θf, θg) = W(g, f). So every curve splits into a mirror-even part s = (f + θf)/2 and a mirror-odd
part a = (f − θf)/2 whose cross terms cancel: W(f) = W(s) + W(a). Positivity splits into the two
sides of the flip. -/

namespace N.Split

open Complex Zeta23 N.Chain N.Reflection
open scoped ComplexConjugate

noncomputable section

/-- **Weil's pairing is symmetric under the flip.** -/
theorem W_mirror (f g : ℝ → ℂ) :
    zetaZeroConfig.W (mirror f) (mirror g) = zetaZeroConfig.W g f := by
  unfold ZeroConfig.W ZeroConfig.Wsummand
  congr 1; funext ρ
  have hf : paperFT (mirror f) = fun z => conj (paperFT f (conj z)) := funext fun z => EF.paperFT_tilde f z
  have hg : paperFT (mirror g) = fun z => conj (paperFT g (conj z)) := funext fun z => EF.paperFT_tilde g z
  rw [hf, hg]
  simp only [Complex.conj_conj]
  ring

lemma contDiff_mirror {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (mirror f) := by
  unfold mirror; exact Complex.conjCLE.contDiff.comp (hf.comp contDiff_neg)

lemma hcs_mirror {f : ℝ → ℂ} (hf : HasCompactSupport f) : HasCompactSupport (mirror f) := by
  unfold mirror; exact (hf.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (by simp)

/-- The mirror-even and mirror-odd parts. -/
def evenPart (f : ℝ → ℂ) : ℝ → ℂ := fun u => (1 / 2 : ℝ) * f u + (1 / 2 : ℝ) * mirror f u
def oddPart (f : ℝ → ℂ) : ℝ → ℂ := fun u => (1 / 2 : ℝ) * f u + (-(1 / 2) : ℝ) * mirror f u

lemma mirror_evenPart (f : ℝ → ℂ) : mirror (evenPart f) = evenPart f := by
  funext u; simp only [mirror, evenPart, map_add, map_mul, Complex.conj_ofReal, neg_neg, Complex.conj_conj]; ring

lemma mirror_oddPart (f : ℝ → ℂ) : mirror (oddPart f) = fun u => (-1 : ℝ) * oddPart f u := by
  funext u; simp only [mirror, oddPart, map_add, map_mul, Complex.conj_ofReal, neg_neg, Complex.conj_conj]
  push_cast; ring

lemma even_add_odd (f : ℝ → ℂ) : evenPart f + oddPart f = f := by
  funext u; simp only [Pi.add_apply, evenPart, oddPart]; push_cast; ring

lemma contDiff_comb {f g : ℝ → ℂ} (a b : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (fun u => (a : ℂ) * f u + (b : ℂ) * g u) :=
  (contDiff_const.mul hf).add (contDiff_const.mul hg)

lemma hcs_comb {f g : ℝ → ℂ} (a b : ℝ) (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun u => (a : ℂ) * f u + (b : ℂ) * g u) :=
  (hcs_smul a hf).add (hcs_smul b hg)

/-- **Positivity splits across the flip:** W(f) = W(even part) + W(odd part). -/
theorem W_even_odd {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    zetaZeroConfig.W f f = zetaZeroConfig.W (evenPart f) (evenPart f) +
      zetaZeroConfig.W (oddPart f) (oddPart f) := by
  have hm := contDiff_mirror hf
  have hmc := hcs_mirror hc
  have hs := contDiff_comb (1 / 2) (1 / 2) hf hm
  have hsc := hcs_comb (1 / 2) (1 / 2) hc hmc
  have ha := contDiff_comb (1 / 2) (-(1 / 2)) hf hm
  have hac := hcs_comb (1 / 2) (-(1 / 2)) hc hmc
  have hsplit := W_split (f₁ := evenPart f) (f₂ := oddPart f) hs ha hsc hac
  rw [even_add_odd] at hsplit
  rw [hsplit]
  -- the cross terms cancel
  have h1 : zetaZeroConfig.W (mirror (evenPart f)) (mirror (oddPart f)) =
      zetaZeroConfig.W (oddPart f) (evenPart f) := W_mirror _ _
  rw [mirror_evenPart, mirror_oddPart, W_smul_right] at h1
  have : zetaZeroConfig.W (evenPart f) (oddPart f) + zetaZeroConfig.W (oddPart f) (evenPart f) = 0 := by
    rw [← h1]; push_cast; ring
  linear_combination this

#print axioms W_even_odd

end
end N.Split

namespace N.Split

open Complex Zeta23 N.Chain N.Reflection
open scoped ComplexConjugate

noncomputable section

/-- The reflection pairing of a curve with its own mirror across home. -/
def X (g : ℝ → ℂ) : ℝ := Wr g (mirror g) + Wr (mirror g) g

lemma Wr_mirror (g : ℝ → ℂ) : Wr (mirror g) (mirror g) = Wr g g := by unfold Wr; rw [W_mirror]

lemma poleFree_lin {f g : ℝ → ℂ} (a b : ℝ) (hf : PoleFree f) (hg : PoleFree g) :
    PoleFree (fun u => (a : ℂ) * f u + (b : ℂ) * g u) := by
  have c1 : Continuous (fun u => (a : ℂ) * f u) := continuous_const.mul hf.1.continuous
  have c2 : Continuous (fun u => (b : ℂ) * g u) := continuous_const.mul hg.1.continuous
  have k1 : HasCompactSupport (fun u => (a : ℂ) * f u) := hcs_smul a hf.2.1
  have k2 : HasCompactSupport (fun u => (b : ℂ) * g u) := hcs_smul b hg.2.1
  refine ⟨contDiff_comb a b hf.1 hg.1, hcs_comb a b hf.2.1 hg.2.1, ?_, ?_⟩
  · rw [paperFT_add' c1 k1 c2 k2, N.HBridge.paperFT_const_mul, N.HBridge.paperFT_const_mul,
      hf.2.2.1, hg.2.2.1]; simp
  · rw [paperFT_add' c1 k1 c2 k2, N.HBridge.paperFT_const_mul, N.HBridge.paperFT_const_mul,
      hf.2.2.2, hg.2.2.2]; simp

lemma tsupport_mirror_subset {f : ℝ → ℂ} {a b : ℝ} (hf : tsupport f ⊆ Set.Icc a b) :
    tsupport (mirror f) ⊆ Set.Icc (-b) (-a) := by
  refine closure_minimal ?_ isClosed_Icc
  intro u hu
  have : -u ∈ tsupport f := subset_tsupport _ (fun h0 => hu (by simp [mirror, h0]))
  have := Set.mem_Icc.mp (hf this)
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

lemma tsupport_lin_subset {f g : ℝ → ℂ} {s : Set ℝ} (a b : ℝ) (hf : tsupport f ⊆ s) (hg : tsupport g ⊆ s)
    (hs : IsClosed s) : tsupport (fun u => (a : ℂ) * f u + (b : ℂ) * g u) ⊆ s := by
  refine closure_minimal ?_ hs
  intro u hu
  by_contra hn
  apply hu
  have h1 : f u = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hf h))
  have h2 : g u = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hg h))
  simp [h1, h2]

/-- A curve plus or minus its mirror: W(g ± θg) = 2W(g) ± X(g). -/
lemma W_plus_mirror {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) (t : ℝ) (ht : t = 1 ∨ t = -1) :
    Wr (fun u => ((1 : ℝ) : ℂ) * g u + (t : ℂ) * mirror g u) (fun u => ((1 : ℝ) : ℂ) * g u + (t : ℂ) * mirror g u) =
      2 * Wr g g + t * X g := by
  have hm := contDiff_mirror hg
  have hmc := hcs_mirror hc
  have e : (fun u => ((1 : ℝ) : ℂ) * g u + (t : ℂ) * mirror g u) =
      (fun u => ((1 : ℝ) : ℂ) * g u) + (fun u => (t : ℂ) * mirror g u) := rfl
  rw [e]
  unfold Wr
  rw [W_split (contDiff_const.mul hg) (contDiff_const.mul hm) (hcs_smul 1 hc) (hcs_smul t hmc)]
  simp only [W_smul_left, W_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  have hW := Wr_mirror g
  unfold Wr at hW
  unfold X Wr
  rcases ht with rfl | rfl <;> nlinarith [hW]

/-- **The step as reflection positivity across home.** Positivity at reach L + δ holds iff every
pole-free curve g in the left window [−(L+δ)/2, (L−δ)/2] has its reflection pairing with its own
mirror bounded by its energy: |W(g, θg) + W(θg, g)| ≤ 2 W(g). -/
theorem posAt_iff_reflection {L δ : ℝ} (hδ : 0 < δ) (hδL : δ < L) :
    PosAt (L + δ) ↔ ∀ g : ℝ → ℂ, PoleFree g → tsupport g ⊆ Set.Icc (-((L + δ) / 2)) ((L - δ) / 2) →
      |X g| ≤ 2 * Wr g g := by
  rw [posAt_iff_W]
  have win : ∀ g : ℝ → ℂ, tsupport g ⊆ Set.Icc (-((L + δ) / 2)) ((L - δ) / 2) → (t : ℝ) →
      tsupport (fun u => ((1 : ℝ) : ℂ) * g u + (t : ℂ) * mirror g u) ⊆ Set.Icc (-((L + δ) / 2)) ((L + δ) / 2) := by
    intro g hg t
    refine tsupport_lin_subset 1 t (hg.trans (Set.Icc_subset_Icc le_rfl (by linarith)))
      ((tsupport_mirror_subset hg).trans (Set.Icc_subset_Icc (by linarith) (by linarith))) isClosed_Icc
  constructor
  · intro h g hg hgs
    have hp := h _ (poleFree_lin 1 1 hg (mirror_poleFree hg)) (win g hgs 1)
    have hm := h _ (poleFree_lin 1 (-1) hg (mirror_poleFree hg)) (win g hgs (-1))
    rw [W_plus_mirror hg.1 hg.2.1 1 (Or.inl rfl)] at hp
    rw [W_plus_mirror hg.1 hg.2.1 (-1) (Or.inr rfl)] at hm
    rw [abs_le]; constructor <;> linarith
  · intro h f hf hfs
    obtain ⟨f₁, f₂, hf₁, hf₂, rfl, s₁, s₂⟩ :=
      split_poleFree hf (W := L + δ) (w := L - δ) (by linarith) (by linarith) hfs
    -- the two left curves
    set gp : ℝ → ℂ := fun u => ((1 / 2 : ℝ) : ℂ) * f₁ u + ((1 / 2 : ℝ) : ℂ) * mirror f₂ u
    set gm : ℝ → ℂ := fun u => ((1 / 2 : ℝ) : ℂ) * f₁ u + ((-(1 / 2) : ℝ) : ℂ) * mirror f₂ u
    have s₂' : tsupport (mirror f₂) ⊆ Set.Icc (-((L + δ) / 2)) ((L - δ) / 2) := by
      refine (tsupport_mirror_subset s₂).trans (Set.Icc_subset_Icc (le_of_eq ?_) (le_of_eq ?_)) <;> ring
    have hgp := poleFree_lin (1 / 2) (1 / 2) hf₁ (mirror_poleFree hf₂)
    have hgm := poleFree_lin (1 / 2) (-(1 / 2)) hf₁ (mirror_poleFree hf₂)
    have sgp := tsupport_lin_subset (1 / 2) (1 / 2) s₁ s₂' isClosed_Icc
    have sgm := tsupport_lin_subset (1 / 2) (-(1 / 2)) s₁ s₂' isClosed_Icc
    have bp := h gp hgp sgp
    have bm := h gm hgm sgm
    -- the even and odd parts are gp + θgp and gm − θgm
    have hev : evenPart (f₁ + f₂) = fun u => ((1 : ℝ) : ℂ) * gp u + ((1 : ℝ) : ℂ) * mirror gp u := by
      funext u; simp only [evenPart, gp, mirror, Pi.add_apply, map_add, map_mul, Complex.conj_ofReal,
        neg_neg, Complex.conj_conj]; push_cast; ring
    have hod : oddPart (f₁ + f₂) = fun u => ((1 : ℝ) : ℂ) * gm u + ((-1 : ℝ) : ℂ) * mirror gm u := by
      funext u; simp only [oddPart, gm, mirror, Pi.add_apply, map_add, map_mul, Complex.conj_ofReal,
        neg_neg, Complex.conj_conj]; push_cast; ring
    have hsum := W_even_odd (f := f₁ + f₂) (hf₁.1.add hf₂.1) (hf₁.2.1.add hf₂.2.1)
    have hw : Wr (f₁ + f₂) (f₁ + f₂) = Wr (evenPart (f₁ + f₂)) (evenPart (f₁ + f₂)) +
        Wr (oddPart (f₁ + f₂)) (oddPart (f₁ + f₂)) := by
      unfold Wr; rw [hsum, Complex.add_re]
    rw [hw, hev, hod, W_plus_mirror hgp.1 hgp.2.1 1 (Or.inl rfl), W_plus_mirror hgm.1 hgm.2.1 (-1) (Or.inr rfl)]
    have := abs_le.mp bp; have := abs_le.mp bm
    linarith

#print axioms posAt_iff_reflection

end
end N.Split
