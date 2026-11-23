import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

namespace Scoreboard.Liu
noncomputable section

def cubic (x : ℝ) : ℝ := 1188*x^3 - 2160*x^2 + 171*x + 190
def denom (x : ℝ) : ℝ := 36*x^2 - 78*x + 25
def kap (x : ℝ) : ℝ := (18*x^2 - 57*x + 20) / (6*denom x)
def boundary (x : ℝ) : ℝ := (18*x+7)/(18*x+9)
def length (x : ℝ) : ℝ := (5-6*x)/(9+18*x)
def low₀ (M l : ℝ) : ℝ := 5/6+M/12-l/6
def lowK (M l : ℝ) : ℝ := 1/3+7*M/12+l/3
def high (x M l : ℝ) : ℝ := 1+x-(1+x)*M/2+x*l
def critical (k x : ℝ) : ℝ :=
  (216*k-18)*x^2-(468*k-57)*x+150*k-20

theorem denom_pos {x : ℝ} (hx : x ∈ Set.Icc (19/50:ℝ) (39/100:ℝ)) :
    0 < denom x := by
  dsimp [denom]
  have := hx.2
  nlinarith [sq_nonneg (x-39/100)]

theorem boundary_den_pos {x : ℝ}
    (hx : x ∈ Set.Icc (19/50:ℝ) (39/100:ℝ)) : 0 < 18*x+9 := by
  have := hx.1
  linarith

theorem dual_identity (x M l : ℝ) (hx : 18*x+9 ≠ 0) :
    ((4+18*x)*low₀ M l+2*lowK M l+3*high x M l)/(18*x+9)
      = boundary x := by
  unfold low₀ lowK high boundary
  field_simp
  ring

theorem dual_lower_bound (x M l B : ℝ)
    (hx : x ∈ Set.Icc (19/50:ℝ) (39/100:ℝ))
    (h₀ : low₀ M l ≤ B) (hK : lowK M l ≤ B) (hH : high x M l ≤ B) :
    boundary x ≤ B := by
  have hd := boundary_den_pos hx
  have hw : 0 ≤ 4+18*x := by have := hx.1; linarith
  have hweighted := mul_le_mul_of_nonneg_left h₀ hw
  rw [← dual_identity x M l (ne_of_gt hd)]
  apply (div_le_iff₀ hd).2
  nlinarith

theorem equal_branches (x : ℝ) (hx : 18*x+9 ≠ 0) :
    low₀ (1-length x) (length x) = boundary x ∧
    lowK (1-length x) (length x) = boundary x ∧
    high x (1-length x) (length x) = boundary x := by
  have h' : 9+18*x ≠ 0 := by simpa [add_comm] using hx
  unfold low₀ lowK high length boundary
  ring_nf at hx h'
  constructor
  · ring_nf
    field_simp [hx,h']
    ring
  constructor <;> ring_nf <;> field_simp [hx,h'] <;> ring

theorem fixed_point_identity (x : ℝ) (hx : 18*x+9 ≠ 0)
    (hd : denom x ≠ 0) :
    kap x-(2*boundary x-1) = -cubic x/(18*(2*x+1)*denom x) := by
  have hx' : 2*x+1 ≠ 0 := by intro h; apply hx; linarith
  have hn : 1+x*2 ≠ 0 := by simpa [add_comm,mul_comm] using hx'
  have hn' : 9+x*18 ≠ 0 := by simpa [add_comm,mul_comm] using hx
  unfold kap boundary cubic
  field_simp [hx,hx',hn,hn',hd]
  unfold denom
  ring_nf
  field_simp [hn]
  ring

theorem critical_iff_kap (k x : ℝ) (hd : denom x ≠ 0) :
    critical k x = 0 ↔ k = kap x := by
  unfold critical kap
  have hd' : 6*denom x ≠ 0 := mul_ne_zero (by norm_num) hd
  rw [eq_div_iff hd']
  unfold denom
  constructor <;> intro h <;> nlinarith [h]

theorem cubic_strictAnti : StrictAntiOn cubic (Set.Icc (19/50:ℝ) (39/100:ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := by have := hx.1; linarith
  have hy0 : 0 ≤ y := by have := hy.1; linarith
  have hx2 := mul_self_le_mul_self hx0 hx.2
  have hy2 := mul_self_le_mul_self hy0 hy.2
  have hxy2 := mul_le_mul hx.2 hy.2 hy0 (by norm_num : (0:ℝ) ≤ 39/100)
  have hfactor : 1188*(y^2+y*x+x^2)-2160*(y+x)+171 < 0 := by
    have := hx.1
    have := hy.1
    nlinarith
  have hprod := mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hfactor
  unfold cubic
  nlinarith [hprod]

theorem isolated_root_exists : ∃ x ∈ Set.Icc (38858/100000:ℝ) (38859/100000:ℝ),
    cubic x = 0 := by
  have hc : ContinuousOn cubic (Set.Icc (38858/100000:ℝ) (38859/100000:ℝ)) := by
    unfold cubic
    fun_prop
  have hL : 0 ≤ cubic (38858/100000) := by norm_num [cubic]
  have hU : cubic (38859/100000) ≤ 0 := by norm_num [cubic]
  have hh := intermediate_value_Icc' (by norm_num : (38858/100000:ℝ) ≤ 38859/100000) hc
  exact hh ⟨hU,hL⟩

def xiInf : ℝ := Classical.choose isolated_root_exists
theorem xiInf_mem_small : xiInf ∈ Set.Icc (38858/100000:ℝ) (38859/100000:ℝ) :=
  (Classical.choose_spec isolated_root_exists).1
theorem cubic_xiInf : cubic xiInf = 0 :=
  (Classical.choose_spec isolated_root_exists).2
theorem xiInf_mem : xiInf ∈ Set.Icc (19/50:ℝ) (39/100:ℝ) := by
  have h := xiInf_mem_small
  constructor <;> linarith [h.1,h.2]

theorem cubic_nonpos_iff (x : ℝ)
    (hx : x ∈ Set.Icc (19/50:ℝ) (39/100:ℝ)) :
    cubic x ≤ 0 ↔ xiInf ≤ x := by
  constructor
  · intro hp
    by_contra hn
    have hs := cubic_strictAnti hx xiInf_mem (lt_of_not_ge hn)
    rw [cubic_xiInf] at hs
    linarith
  · intro h
    rcases eq_or_lt_of_le h with he | hl
    · simpa [← he] using le_of_eq cubic_xiInf
    · have hs := cubic_strictAnti xiInf_mem hx hl
      rw [cubic_xiInf] at hs
      exact le_of_lt hs

theorem root_unique (x : ℝ) (hx : x ∈ Set.Icc (19/50:ℝ) (39/100:ℝ))
    (hp : cubic x = 0) : x = xiInf := by
  exact cubic_strictAnti.injOn hx xiInf_mem (hp.trans cubic_xiInf.symm)

theorem boundary_monotone : MonotoneOn boundary (Set.Icc (19/50:ℝ) (39/100:ℝ)) := by
  intro x hx y hy hxy
  unfold boundary
  apply (div_le_div_iff₀ (boundary_den_pos hx) (boundary_den_pos hy)).2
  nlinarith

theorem kap_strictMono : StrictMonoOn kap (Set.Icc (19/50:ℝ) (39/100:ℝ)) := by
  intro x hx y hy hxy
  have hd₁ : 0 < 6*denom x := mul_pos (by norm_num) (denom_pos hx)
  have hd₂ : 0 < 6*denom y := mul_pos (by norm_num) (denom_pos hy)
  have hx0 : 0 ≤ x := by have := hx.1; linarith
  have hxy0 := mul_le_mul hx.1 hy.1 (by norm_num : (0:ℝ) ≤ 19/50) hx0
  have hfactor : 0 < 24*x*y-10*x-10*y+5 := by
    have := hx.2
    have := hy.2
    nlinarith
  have hp := mul_pos (sub_pos.mpr hxy) hfactor
  unfold kap
  apply (div_lt_div_iff₀ hd₁ hd₂).2
  unfold denom
  nlinarith [hp]

theorem critical_root_exists (k : ℝ) (hk : k ∈ Set.Icc (13/18:ℝ) 1) :
    ∃ x ∈ Set.Icc (19/50:ℝ) (39/100:ℝ), critical k x = 0 := by
  have hL : 0 ≤ critical k (19/50) := by
    have := hk.1
    have := hk.2
    norm_num [critical]
    nlinarith
  have hU : critical k (39/100) ≤ 0 := by
    have := hk.1
    have := hk.2
    norm_num [critical]
    nlinarith
  have hc : ContinuousOn (critical k) (Set.Icc (19/50:ℝ) (39/100:ℝ)) := by
    unfold critical
    fun_prop
  exact intermediate_value_Icc' (by norm_num : (19/50:ℝ) ≤ 39/100) hc ⟨hU,hL⟩

theorem critical_root_unique (k x y : ℝ)
    (hx : x ∈ Set.Icc (19/50:ℝ) (39/100:ℝ))
    (hy : y ∈ Set.Icc (19/50:ℝ) (39/100:ℝ))
    (hqx : critical k x = 0) (hqy : critical k y = 0) : x = y := by
  have hkx := (critical_iff_kap k x (ne_of_gt (denom_pos hx))).1 hqx
  have hky := (critical_iff_kap k y (ne_of_gt (denom_pos hy))).1 hqy
  exact kap_strictMono.injOn hx hy (hkx.symm.trans hky)

theorem root_fixed_point : kap xiInf = 2*boundary xiInf-1 := by
  have hi := fixed_point_identity xiInf (ne_of_gt (boundary_den_pos xiInf_mem))
    (ne_of_gt (denom_pos xiInf_mem))
  rw [cubic_xiInf] at hi
  simp only [neg_zero, zero_div] at hi
  linarith

/-- Actual three affine constraints plus endpoint compatibility force the
limiting lower bound. The root hypothesis is its explicit quadratic equation,
with an independently proved nonempty, unique rational isolating interval. -/
theorem endpoint_compatible_optimality (k x M l B : ℝ)
    (hx : x ∈ Set.Icc (19/50:ℝ) (39/100:ℝ))
    (hroot : critical k x = 0)
    (h₀ : low₀ M l ≤ B) (hK : lowK M l ≤ B) (hH : high x M l ≤ B)
    (hcompat : B ≤ (1+k)/2) : kap xiInf ≤ k ∧ boundary xiInf ≤ B := by
  have hk := (critical_iff_kap k x (ne_of_gt (denom_pos hx))).1 hroot
  have hdual := dual_lower_bound x M l B hx h₀ hK hH
  have hi := fixed_point_identity x (ne_of_gt (boundary_den_pos hx))
    (ne_of_gt (denom_pos hx))
  have hdiff : 0 ≤ kap x-(2*boundary x-1) := by rw [← hk]; linarith
  have hd : 0 < 18*(2*x+1)*denom x := by
    have hlin : 0 < 2*x+1 := by have := hx.1; linarith
    exact mul_pos (mul_pos (by norm_num) hlin) (denom_pos hx)
  have hp : cubic x ≤ 0 := by
    rw [hi] at hdiff
    have hn := (le_div_iff₀ hd).1 hdiff
    linarith
  have hxi := (cubic_nonpos_iff x hx).1 hp
  constructor
  · rw [hk]
    exact kap_strictMono.monotoneOn xiInf_mem hx hxi
  · exact le_trans (boundary_monotone xiInf_mem hx hxi) hdual

theorem endpoint_optimum_attained :
    let x := xiInf
    let l := length x
    let M := 1-l
    let B := boundary x
    low₀ M l = B ∧ lowK M l = B ∧ high x M l = B ∧ B = (1+kap x)/2 := by
  dsimp
  obtain ⟨h₀,hK,hH⟩ := equal_branches xiInf (ne_of_gt (boundary_den_pos xiInf_mem))
  exact ⟨h₀,hK,hH, by linarith [root_fixed_point]⟩

theorem xiInf_decimal_bracket :
    (388583354266034666/10^18 : ℝ) < xiInf ∧
    xiInf < (388583354266034667/10^18 : ℝ) := by
  have hlmem : (388583354266034666/10^18 : ℝ) ∈ Set.Icc (19/50:ℝ) (39/100:ℝ) := by
    constructor <;> norm_num
  have humem : (388583354266034667/10^18 : ℝ) ∈ Set.Icc (19/50:ℝ) (39/100:ℝ) := by
    constructor <;> norm_num
  have hlp : 0 < cubic (388583354266034666/10^18) := by norm_num [cubic]
  have hup : cubic (388583354266034667/10^18) < 0 := by norm_num [cubic]
  constructor
  · by_contra hn
    have hc := (cubic_nonpos_iff _ hlmem).2 (le_of_not_gt hn)
    linarith
  · have he := (cubic_nonpos_iff _ humem).1 (le_of_lt hup)
    apply lt_of_le_of_ne he
    intro heq
    rw [← heq, cubic_xiInf] at hup
    linarith
/-- An exact 18-place rational enclosure of the limiting comparison bound. -/
theorem boundary_decimal_bracket :
    (874957019420098946/10^18 : ℝ) < boundary xiInf ∧
    boundary xiInf < (874957019420098947/10^18 : ℝ) := by
  have hb := xiInf_decimal_bracket
  have hd := boundary_den_pos xiInf_mem
  unfold boundary
  constructor
  · apply (lt_div_iff₀ hd).2
    nlinarith [hb.1]
  · apply (div_lt_iff₀ hd).2
    nlinarith [hb.2]

end
end Scoreboard.Liu

#print axioms Scoreboard.Liu.dual_lower_bound
#print axioms Scoreboard.Liu.equal_branches
#print axioms Scoreboard.Liu.isolated_root_exists
#print axioms Scoreboard.Liu.root_unique
#print axioms Scoreboard.Liu.root_fixed_point
#print axioms Scoreboard.Liu.endpoint_compatible_optimality
#print axioms Scoreboard.Liu.endpoint_optimum_attained
#print axioms Scoreboard.Liu.xiInf_decimal_bracket
#print axioms Scoreboard.Liu.boundary_decimal_bracket
