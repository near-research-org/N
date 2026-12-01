import Kernel.Ledger

/-! Finite Fourier extraction and polynomial avoidance at a non-Archimedean place. -/

set_option autoImplicit false

namespace RH.GRH.Congruence

open Lean.Grind Std Kernel Kernel.Operators Kernel.Ledger

universe u v w t

attribute [local instance] Semiring.natCast Ring.intCast Max.leftLeaningOfLE

variable {K : Type u} {F : Type v} [Field K] [Scalar F]
variable {I : Type w} {T : Type t}

/-- Fourier transform with an explicit finite support and character table. -/
def twistSum (support : List I) (χ : T → I → K) (a : I → K) (θ : T) : K :=
  listSum (fun g => a g * χ θ g) support

private theorem weighted_twistSum (support : List I) (twists : List T)
    (χ : T → I → K) (a : I → K) (w : T → K) :
    listSum (fun θ => w θ * twistSum support χ a θ) twists =
      listSum (fun g => a g * listSum (fun θ => w θ * χ θ g) twists) support := by
  calc
    _ = listSum (fun θ => listSum (fun g => a g * (w θ * χ θ g)) support) twists := by
      apply listSum_congr_on
      intro θ _
      unfold twistSum
      rw [← listSum_scale]
      apply listSum_congr_on
      intros
      grind only
    _ = _ := (listSum_swap _ twists support).trans (listSum_congr_on fun _ _ => listSum_scale ..)

/-- It suffices to supply the dual character row at one point. Orthogonality
at all other points of the support removes those coefficients exactly. -/
theorem norm_coefficient_le_twist (v : UltrametricNorm K F)
    (point : I) (rest : List I) (twists : List T) (χ : T → I → K)
    (a : I → K) (w : T → K) (hne : twists ≠ [])
    (sizeUnit : v.norm (twists.length : K) = 1) (units : ∀ θ ∈ twists, v.norm (w θ) = 1)
    (diag : listSum (fun θ => w θ * χ θ point) twists = (twists.length : K))
    (offDiag : ∀ g ∈ rest, listSum (fun θ => w θ * χ θ g) twists = 0) :
    ∃ θ ∈ twists, v.norm (a point) ≤ v.norm (twistSum (point :: rest) χ a θ) := by
  have tail : listSum (fun g => a g * listSum (fun θ => w θ * χ θ g) twists) rest = 0 :=
    (listSum_congr_on (g := fun _ => (0 : K)) (fun g hg => by rw [offDiag g hg, Semiring.mul_zero])).trans
      (listSum_zero rest)
  have sizeNz : (twists.length : K) ≠ 0 := fun hz => by
    rw [hz, v.norm_zero] at sizeUnit
    exact Field.zero_ne_one sizeUnit
  have inv : listSum (fun θ => w θ * twistSum (point :: rest) χ a θ) twists /
      (twists.length : K) = a point := by
    rw [weighted_twistSum, listSum, diag, tail, Semiring.add_zero, Field.div_eq_mul_inv,
      Semiring.mul_assoc, Field.mul_inv_cancel sizeNz, Semiring.mul_one]
  obtain ⟨θ, hθ, bound⟩ := ultrametric_average_pigeonhole_exists v twists w
    (twistSum (point :: rest) χ a) hne sizeUnit
  rw [inv, v.norm_mul, units θ hθ, Semiring.one_mul] at bound
  exact ⟨θ, hθ, bound⟩

/-- The two characters of the group of order two have rows (1,1) and
(1,-1). At every place over an odd prime their two sums see the first
coefficient without loss, for arbitrary coefficients. -/
theorem two_character_extraction (v : UltrametricNorm K F) (a b : K) (tame : v.norm 2 = 1) :
    v.norm a ≤ v.norm (a+b) ∨ v.norm a ≤ v.norm (a-b) := by
  let χ (θ g : Bool) : K := if θ && g then -1 else 1
  let f (g : Bool) : K := if g then b else a
  obtain ⟨θ, _, bound⟩ := norm_coefficient_le_twist v false [true] [false,true] χ f (fun _ => 1)
    (by decide) (by change v.norm ((2 : Nat) : K) = 1; rw [← Semiring.ofNat_eq_natCast]; exact tame)
    (fun _ _ => v.norm_one) (by simp [χ,listSum,Semiring.natCast_succ,Semiring.natCast_zero]; grind only)
    (by intro g hg; simp only [List.mem_singleton] at hg; subst g; simp [χ,listSum]; grind only)
  cases θ with
  | false => apply Or.inl; simpa [twistSum,listSum,χ,f,Semiring.mul_one,Semiring.add_zero] using bound
  | true =>
    apply Or.inr
    have eq : twistSum [false,true] χ f true = a-b := by
      simp [twistSum,listSum,χ,f,Semiring.mul_one,Semiring.add_zero]; grind only
    simpa only [f, Bool.false_eq_true, ↓reduceIte, eq] using bound

/-- Fourier transform on the cyclic group of order three in the residue
field F₇. The primitive cube root is 2 and the input coefficients are
(1,4,2). The argument indexes the character by its exponent. -/
def cubicFourier7 (e : Nat) : Nat := (1 + 4 * 2^(e%3) + 2 * 2^(2*(e%3))) % 7

/-- One character works for each power separately, but no base character
works for both powers, even though the three twists outnumber the two rows. -/
law cubic_power_obstruction :
    (∃ θ : Fin 3, cubicFourier7 θ.val ≠ 0) ∧
    (∃ θ : Fin 3, cubicFourier7 (2*θ.val) ≠ 0) ∧
    (∀ θ : Fin 3, cubicFourier7 θ.val = 0 ∨ cubicFourier7 (2*θ.val) = 0)

/-- Coefficients in increasing order, evaluated by Horner's rule. -/
def evalPoly : List K → K → K
  | [], _ => 0
  | c::cs, x => c + x * evalPoly cs x

/-- Coefficients of (P(X) - P(a))/(X-a), retaining trailing zeroes. -/
private def divided (a : K) : List K → List K
  | [] | [_] => []
  | _::d::ds => evalPoly (d::ds) a :: divided a (d::ds)

private theorem divided_factor (c : K) (cs : List K) (a x : K) :
    evalPoly (c::cs) x - evalPoly (c::cs) a =
      (x-a)*evalPoly (divided a (c::cs)) x := by
  induction cs generalizing c with
  | nil => simp only [evalPoly,divided,Semiring.mul_zero,Semiring.add_zero]; grind only
  | cons d ds ih =>
    have h := ih d
    change c + x*evalPoly (d::ds) x - (c+a*evalPoly (d::ds) a) =
      (x-a)*(evalPoly (d::ds) a + x*evalPoly (divided a (d::ds)) x)
    grind only

private theorem small_difference (v : UltrametricNorm K F) {x y : K} {B : F}
    (hx : v.norm x < B) (hy : v.norm y < B) : v.norm (x-y) < B := by
  rw [Ring.sub_eq_add_neg]
  have h := v.norm_add_le_max x (-y)
  rw [v.norm_neg] at h
  exact (le_max.mp h).elim (fun z => lt_of_le_of_lt z hx) (fun z => lt_of_le_of_lt z hy)

private theorem coefficients_small (v : UltrametricNorm K F) (a : K) (B : F)
    (integral : v.norm a ≤ 1) (cs : List K) (value : v.norm (evalPoly cs a) < B)
    (quot : ∀ c ∈ divided a cs, v.norm c < B) : ∀ c ∈ cs, v.norm c < B := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    cases cs with
    | nil => simpa only [List.mem_singleton, forall_eq, evalPoly, Semiring.mul_zero,Semiring.add_zero] using value
    | cons d ds =>
      have hd := quot _ (List.mem_cons_self ..)
      have smallMul : v.norm (a * evalPoly (d::ds) a) < B := by
        rw [v.norm_mul]
        exact lt_of_le_of_lt (by simpa only [Semiring.one_mul] using
          OrderedRing.mul_le_mul_of_nonneg_right integral (v.norm_nonneg (evalPoly (d::ds) a))) hd
      have hc := small_difference v value smallMul
      rw [show evalPoly (c::d::ds) a - a*evalPoly (d::ds) a = c by change c + _ - _ = c; grind only] at hc
      intro k hk
      rcases List.mem_cons.mp hk with rfl | h
      · exact hc
      · exact ih hd (fun z hz => quot z (List.mem_cons_of_mem _ hz)) _ h

/-- On a grid in the valuation ring with distinct residue classes, a
polynomial of degree at most d with a coefficient of norm at least B
has at most d grid points with value of norm strictly below B. -/
theorem small_value_count (v : UltrametricNorm K F) (cs grid : List K) (B : F)
    (integral : ∀ x ∈ grid, v.norm x ≤ 1)
    (separated : grid.Pairwise fun a x => v.norm (x-a) = 1)
    (large : ∃ c ∈ cs, B ≤ v.norm c)
    (small : ∀ x ∈ grid, v.norm (evalPoly cs x) < B) : grid.length < cs.length := by
  have divided_length (a c : K) (cs : List K) : (divided a (c::cs)).length = cs.length := by
    induction cs generalizing c with
    | nil => rfl
    | cons d ds ih => simp only [divided,List.length_cons,ih]
  induction grid generalizing cs with
  | nil =>
    obtain ⟨_,hc,_⟩ := large
    exact List.length_pos_of_mem hc
  | cons a grid ih =>
    have ha := integral a (List.mem_cons_self ..)
    have hs := small a (List.mem_cons_self ..)
    have pair := List.pairwise_cons.mp separated
    have qlarge : ∃ c ∈ divided a cs, B ≤ v.norm c := by
      apply Classical.byContradiction
      intro hn
      have all := coefficients_small v a B ha cs hs (fun c h => Std.not_le.mp fun ge => hn ⟨c,h,ge⟩)
      obtain ⟨c,hc,bc⟩ := large
      exact (not_lt_of_ge bc) (all c hc)
    obtain ⟨c,cs,rfl⟩ := List.exists_cons_of_ne_nil (show cs ≠ [] by
      intro e; rw [e] at large; simp at large)
    have size := ih (divided a (c::cs)) (fun x hx => integral x (List.mem_cons_of_mem _ hx))
      pair.2 qlarge (by
        intro x hx
        have h := small_difference v (small x (List.mem_cons_of_mem _ hx)) hs
        rwa [divided_factor,v.norm_mul,pair.1 x hx,Semiring.one_mul] at h)
    simpa only [List.length_cons,divided_length,Nat.succ_lt_succ_iff] using
      (show (a::grid).length < (divided a (c::cs)).length+1 from Nat.succ_lt_succ size)

/-- Ultrametric interpolation bound at arbitrary threshold, including
B = ℓ⁻ᵇ. The length of the coefficient list is a degree bound plus one. -/
theorem exists_large_evaluation (v : UltrametricNorm K F) (cs grid : List K) (B : F)
    (integral : ∀ x ∈ grid, v.norm x ≤ 1)
    (separated : grid.Pairwise fun a x => v.norm (x-a) = 1)
    (large : ∃ c ∈ cs, B ≤ v.norm c) (size : cs.length ≤ grid.length) :
    ∃ x ∈ grid, B ≤ v.norm (evalPoly cs x) := by
  apply Classical.byContradiction
  intro hn
  exact (Nat.not_lt_of_ge size) (small_value_count v cs grid B integral separated large
    (fun x hx => Std.not_le.mp fun ge => hn ⟨x,hx,ge⟩))

private theorem geometric_difference (r : K) (n : Nat) :
    (r-1) * listSum (fun t => r^t) (List.range n) = r^n-1 := by
  induction n with
  | zero => simp only [List.range_zero,listSum,Semiring.mul_zero,Semiring.pow_zero]; grind only
  | succ n ih =>
    rw [List.range_succ,listSum_append,listSum,listSum,Semiring.add_zero,Semiring.pow_succ]
    grind only

private theorem powers_commute (z : K) (i j : Nat) : (z^i)^j = (z^j)^i := by
  have power (k l : Nat) : (z^k)^l = z^(k*l) := by
    induction l with
    | zero => simp only [Nat.mul_zero,Semiring.pow_zero]
    | succ l ih => rw [Semiring.pow_succ,ih,Nat.mul_succ,Semiring.pow_add]
  rw [power,power,Nat.mul_comm]

/-- Cyclic orthogonality follows from the geometric series. The generator has
period n and every tested off-diagonal frequency is nontrivial. -/
theorem cyclic_twist_extraction (v : UltrametricNorm K F) (n : Nat) (z : K)
    (rest : List Nat) (a : Nat → K) (hn : 0 < n) (tame : v.norm (n : K) = 1)
    (period : z^n = 1) (different : ∀ g ∈ rest, z^g ≠ 1) :
    ∃ t ∈ List.range n, v.norm (a 0) ≤
      v.norm (twistSum (0::rest) (fun t g => (z^g)^t) a t) := by
  apply norm_coefficient_le_twist v 0 rest (List.range n) _ a (fun _ => 1)
  · intro h; have len := congrArg List.length h; simp at len; omega
  · simpa only [List.length_range] using tame
  · exact fun _ _ => v.norm_one
  · simp only [Semiring.pow_zero,Semiring.one_pow,listSum_const,Semiring.mul_one]
  · intro g hg
    simp only [Semiring.one_mul]
    have diff := geometric_difference (z^g) n
    rw [powers_commute z g n,period,Semiring.one_pow] at diff
    apply (Field.of_mul_eq_zero (show (z^g-1)*listSum (fun t => (z^g)^t) (List.range n) = 0 by
      rw [diff]; grind only)).resolve_left
    intro eq
    exact different g hg (by grind only)

/-- The two even characters on (ℤ/5ℤ)ˣ/{±1} applied to the cleared
Bernoulli B₂ values. At any odd rational prime at least one sum is a
local unit. Clearing 150 replaces B₂(1/5), B₂(2/5) by 1, -11. -/
theorem bernoulli_mod_five_unit {p : Nat} (hp : Near.IsPrime p) (odd : 2 < p) :
    let B₂ (x : Rat) := x*x-x+1/6
    let a := 150 * B₂ (1/5)
    let b := 150 * B₂ (2/5)
    primeNorm p (a+b) = 1 ∨ primeNorm p (a-b) = 1 := by
  let v := Kernel.Ledger.padicNorm p hp
  have tame : v.norm 2 = 1 := by
    change primeNorm p ((2 : Int) : Rat) = 1
    rw [primeNorm_intCast (by decide),padicValInt,padicValNat_of_not_dvd]
    · simp [Field.inv_one]
    · intro h; have := Nat.le_of_dvd (by decide : 0 < (2:Int).natAbs) h; change p ≤ 2 at this; omega
  have h := two_character_extraction v (1 : Rat) (-11) tame
  have unit {q : Rat} (z : Int) (hz : q = (z : Rat)) (large : v.norm 1 ≤ v.norm q) :
      primeNorm p q = 1 := by
    rw [v.norm_one] at large
    exact Rat.le_antisymm (hz ▸ v.norm_int_le_one z) large
  dsimp only
  rw [show (150 : Rat)*((1/5)*(1/5)-1/5+1/6) = 1 by decide +kernel,
    show (150 : Rat)*((2/5)*(2/5)-2/5+1/6) = -11 by decide +kernel]
  exact h.elim (fun z => Or.inl (unit (-10) (by decide +kernel) z)) (fun z => Or.inr (unit 12 (by decide +kernel) z))

/-- Even integral, pairwise distinct grid points are insufficient without
distinct residues. At the 3-adic place, X has unit slope but both 0 and
3 are small. -/
theorem colliding_residue_grid :
    ∀ x ∈ ([0,3] : List Rat), primeNorm 3 (evalPoly [0,1] x) < 1 := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · rw [show evalPoly ([0,1] : List Rat) 0 = 0 by decide +kernel,primeNorm_zero]; decide +kernel
  · rw [show evalPoly ([0,1] : List Rat) 3 = ((3:Int):Rat) by decide +kernel, primeNorm_intCast (by decide +kernel)]
    rw [show padicValInt 3 3 = 1 from by
      unfold padicValInt; change padicValNat 3 (3*1) = 1
      rw [padicValNat_mul_self (by decide +kernel) (by decide +kernel),padicValNat_one]]
    decide +kernel

/-- One parameter meets every threshold when the grid exceeds the sum of
the row degrees. Rows may stand for different powers or eigenforms,
provided their dependence on the same parameter has these polynomials. -/
theorem simultaneous_large_evaluations (v : UltrametricNorm K F) (rows : List I)
    (coeff : I → List K) (B : I → F) (grid : List K)
    (integral : ∀ x ∈ grid, v.norm x ≤ 1)
    (separated : grid.Pairwise fun a x => v.norm (x-a) = 1)
    (large : ∀ j ∈ rows, ∃ c ∈ coeff j, B j ≤ v.norm c)
    (size : listSum (fun j => (coeff j).length-1) rows < grid.length) :
    ∃ x ∈ grid, ∀ j ∈ rows, B j ≤ v.norm (evalPoly (coeff j) x) := by
  classical
  let bad (j : I) := grid.filter (fun x => decide (v.norm (evalPoly (coeff j) x) < B j))
  have cap (j : I) (hj : j ∈ rows) : (bad j).length ≤ (coeff j).length-1 := by
    have mem (x : K) (hx : x ∈ bad j) := List.mem_filter.mp hx
    have h := small_value_count v (coeff j) (bad j) (B j) (fun x hx => integral x (mem x hx).1)
      (separated.filter _) (large j hj) (fun x hx => of_decide_eq_true (mem x hx).2)
    omega
  have total (js : List I) (sub : js ⊆ rows) :
      (js.flatMap bad).length ≤ listSum (fun j => (coeff j).length-1) js := by
    induction js with
    | nil => exact Nat.le_refl _
    | cons j js ih =>
      simp only [List.flatMap_cons,List.length_append,listSum]
      exact Nat.add_le_add (cap j (sub (List.mem_cons_self ..))) (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
  apply Classical.byContradiction
  intro no
  have cover : grid ⊆ rows.flatMap bad := by
    intro x hx
    apply Classical.byContradiction
    intro out
    exact no ⟨x,hx,fun j hj => Std.not_lt.mp (fun fail => out (List.mem_flatMap.mpr
      ⟨j,hj,List.mem_filter.mpr ⟨hx,decide_eq_true fail⟩⟩))⟩
  have nodup : grid.Nodup := separated.imp (fun {x y} h eq => by
    subst y; have zero : x-x = 0 := by grind only
    rw [zero,v.norm_zero] at h
    exact Field.zero_ne_one h)
  exact Nat.not_le_of_lt size (Nat.le_trans (nodup.length_le_of_subset cover) (total rows (fun _ h => h)))

section MatrixPencil

variable {A : Type u} [Field A]

private def addCoeffs : List A → List A → List A
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys => (x+y)::addCoeffs xs ys

private theorem eval_addCoeffs (xs ys : List A) (x : A) :
    evalPoly (addCoeffs xs ys) x = evalPoly xs x + evalPoly ys x := by
  induction xs generalizing ys with
  | nil => simp [addCoeffs,evalPoly,AddCommMonoid.zero_add]
  | cons c cs ih =>
    cases ys with
    | nil => simp [addCoeffs,evalPoly,Semiring.add_zero]
    | cons d ds => simp only [addCoeffs,evalPoly,ih]; grind only

private theorem width_addCoeffs (xs ys : List A) (n : Nat) (hx : xs.length ≤ n) (hy : ys.length ≤ n) :
    (addCoeffs xs ys).length ≤ n := by
  induction xs generalizing ys n with
  | nil => exact hy
  | cons c cs ih =>
    cases ys with
    | nil => exact hx
    | cons d ds =>
      have h := ih ds (n-1) (by simp at hx; omega) (by simp at hy; omega)
      simp only [addCoeffs,List.length_cons] at *
      omega

private theorem eval_scale (a x : A) (cs : List A) :
    evalPoly (cs.map (a*·)) x = a*evalPoly cs x := by
  induction cs with
  | nil => simp [evalPoly,Semiring.mul_zero]
  | cons c cs ih => simp only [List.map_cons,evalPoly,ih]; grind only

/-- Multiply a coefficient list by a linear pencil entry a+bX. -/
private def affineTimes (a b : A) (cs : List A) : List A :=
  addCoeffs (cs.map (a*·)) (0 :: cs.map (b*·))

private def pencilCofactor (a b : I → A) (payload : List I → List A) : List I → List A
  | [] => []
  | i::is => addCoeffs (affineTimes (a i) (b i) (payload is))
      ((pencilCofactor a b (fun s => payload (i::s)) is).map ((-1 : A)*·))

private theorem eval_pencilCofactor (a b : I → A) (p : List I → List A) (is : List I) (x : A) :
    evalPoly (pencilCofactor a b p is) x = cofactor (fun i => a i + x*b i) (fun s => evalPoly (p s) x) is := by
  have eval_affineTimes (a b x : A) (cs : List A) :
      evalPoly (affineTimes a b cs) x = (a+x*b)*evalPoly cs x := by
    simp only [affineTimes,eval_addCoeffs,evalPoly,eval_scale]
    grind only
  induction is generalizing p with
  | nil => rfl
  | cons i is ih =>
    simp only [pencilCofactor,cofactor,eval_addCoeffs,eval_affineTimes,eval_scale,ih]
    grind only

private theorem width_pencilCofactor (a b : I → A) (p : List I → List A) (is : List I) (n : Nat)
    (bound : ∀ s, (p s).length ≤ n) : (pencilCofactor a b p is).length ≤ n+1 := by
  induction is generalizing p with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    apply width_addCoeffs
    · apply width_addCoeffs
      · simp only [List.length_map]; have := bound is; omega
      · simp only [List.length_cons,List.length_map]; exact Nat.succ_le_succ (bound is)
    · simpa only [List.length_map] using ih (fun s => p (i::s)) (fun s => bound (i::s))

private def pencilMinor (a b : I → T → A) : List T → List I → List A
  | [], is => if is.isEmpty then [1] else []
  | t::ts, is => pencilCofactor (a · t) (b · t) (pencilMinor a b ts) is

private theorem eval_pencilMinor (a b : I → T → A) (ts : List T) (is : List I) (x : A) :
    evalPoly (pencilMinor a b ts is) x = minor (fun i t => a i t+x*b i t) ts is := by
  induction ts generalizing is with
  | nil => cases is <;> simp [pencilMinor,minor,evalPoly,Semiring.mul_zero,Semiring.add_zero]
  | cons t ts ih =>
    simp only [pencilMinor,eval_pencilCofactor,minor]
    exact congrArg (fun payload => cofactor (fun i => a i t+x*b i t) payload is) (funext ih)

private theorem width_pencilMinor (a b : I → T → A) (ts : List T) (is : List I) :
    (pencilMinor a b ts is).length ≤ ts.length+1 := by
  induction ts generalizing is with
  | nil => cases is <;> simp [pencilMinor]
  | cons t ts ih => exact width_pencilCofactor _ _ _ _ _ ih

/-- Coefficients computed by signed Laplace expansion of det(A+XB).
All coefficients, including cancellations in the residue field, participate
in the local primitivity hypothesis. -/
def detPencil {n : Nat} (a b : OpOver A n) : List A :=
  pencilMinor a b (List.finRange n) (List.finRange n)

@[ton_fold] theorem eval_detPencil {n : Nat} (a b : OpOver A n) (x : A) :
    evalPoly (detPencil a b) x = opDet (fun i j => a i j + x*b i j) :=
  eval_pencilMinor ..

theorem degree_detPencil {n : Nat} (a b : OpOver A n) : (detPencil a b).length ≤ n+1 := by
  simpa only [detPencil,List.length_finRange] using width_pencilMinor a b (List.finRange n) (List.finRange n)

/-- One grid parameter works for arbitrarily many affine determinant pencils
of different ranks once the residue grid exceeds their sum of ranks. -/
theorem simultaneous_pencil_determinants (v : UltrametricNorm A F) (rows : List I)
    (rank : I → Nat) (a b : (i : I) → OpOver A (rank i)) (B : I → F) (grid : List A)
    (integral : ∀ x ∈ grid, v.norm x ≤ 1)
    (separated : grid.Pairwise fun a x => v.norm (x-a) = 1)
    (large : ∀ j ∈ rows, ∃ c ∈ detPencil (a j) (b j), B j ≤ v.norm c)
    (size : listSum rank rows < grid.length) :
    ∃ x ∈ grid, ∀ j ∈ rows, B j ≤ v.norm (opDet (fun s t => a j s t+x*b j s t)) := by
  have degrees (js : List I) :
      listSum (fun j => (detPencil (a j) (b j)).length-1) js ≤ listSum rank js := by
    induction js with
    | nil => exact Nat.le_refl _
    | cons i js ih =>
      exact Nat.add_le_add (by change (detPencil (a i) (b i)).length-1 ≤ rank i; have := degree_detPencil (a i) (b i); omega) ih
  simpa only [eval_detPencil] using simultaneous_large_evaluations v rows (fun j => detPencil (a j) (b j))
    B grid integral separated large (Nat.lt_of_le_of_lt (degrees rows) size)

/-- Coefficients of a polynomial after substituting X^(k+1). -/
def substitutePower (k : Nat) : List A → List A
  | [] => []
  | [c] => [c]
  | c::d::ds => c :: (List.replicate k 0 ++ substitutePower k (d::ds))

private theorem eval_zero_run (k : Nat) (cs : List A) (x : A) :
    evalPoly (List.replicate k 0 ++ cs) x = x^k * evalPoly cs x := by
  induction k with
  | zero => simp [Semiring.pow_zero,Semiring.one_mul]
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,evalPoly,AddCommMonoid.zero_add,ih,Semiring.pow_succ]
    grind only

/-- Substitution preserves the original coefficients and multiplies the degree bound
by the exponent. -/
theorem substitution_data (k : Nat) (c : A) (cs : List A) :
    (∀ x, evalPoly (substitutePower k (c::cs)) x = evalPoly (c::cs) (x^(k+1))) ∧
    ((substitutePower k (c::cs)).length = 1 + (k+1)*cs.length) ∧
    (∀ a ∈ c::cs, a ∈ substitutePower k (c::cs)) := by
  induction cs generalizing c with
  | nil => simp [substitutePower,evalPoly,Semiring.mul_zero,Semiring.add_zero]
  | cons d ds ih =>
    obtain ⟨ev,len,mem⟩ := ih d
    refine ⟨fun x => ?_, ?_, ?_⟩
    · change c+x*evalPoly (List.replicate k 0 ++ substitutePower k (d::ds)) x =
        c+x^(k+1)*evalPoly (d::ds) (x^(k+1))
      rw [eval_zero_run,ev,Semiring.pow_succ x k]; grind only
    · simp only [substitutePower,List.length_cons,List.length_append,List.length_replicate,len,Nat.mul_succ]
      omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem _ h))

/-- For row j, substitute X^(power j + 1) into its matrix pencil. A
single parameter controls all determinants and their ordinary direct Gram
determinants if the grid exceeds the sum of rank times exponent. -/
theorem simultaneous_power_gram (v : UltrametricNorm A F) (rows : List I)
    (rank power : I → Nat) (a b : (j : I) → OpOver A (rank j)) (B : I → F) (grid : List A)
    (integral : ∀ x ∈ grid, v.norm x ≤ 1)
    (separated : grid.Pairwise fun a x => v.norm (x-a) = 1)
    (large : ∀ j ∈ rows, ∃ c ∈ detPencil (a j) (b j), B j ≤ v.norm c)
    (nonneg : ∀ j ∈ rows, 0 ≤ B j)
    (size : listSum (fun j => (power j+1)*rank j) rows < grid.length) :
    ∃ x ∈ grid, ∀ j ∈ rows,
      let u : OpOver A (rank j) := fun s t => a j s t + x^(power j+1)*b j s t
      B j ≤ v.norm (opDet u) ∧ B j^2 ≤ v.norm (opDet (opComp (opTranspose u) u)) := by
  let p (j : I) := detPencil (a j) (b j)
  let q (j : I) := substitutePower (power j) (p j)
  have info (j : I) (hj : j ∈ rows) :
      (∀ x, evalPoly (q j) x = evalPoly (p j) (x^(power j+1))) ∧
      (q j).length-1 ≤ (power j+1)*rank j ∧ (∃ c ∈ q j, B j ≤ v.norm c) := by
    obtain ⟨z,hz,hi⟩ := large j hj
    change z ∈ p j at hz
    have len := degree_detPencil (a j) (b j)
    change (p j).length ≤ rank j + 1 at len
    unfold q
    cases he : p j with
    | nil => simp only [he,List.not_mem_nil] at hz
    | cons c cs =>
      rw [he] at hz len
      simp only [List.length_cons] at len
      obtain ⟨ev,deg,mem⟩ := substitution_data (power j) c cs
      exact ⟨ev,by rw [deg,Nat.add_comm,Nat.add_sub_cancel]; exact Nat.mul_le_mul_left _ (by omega),
        z,mem z hz,hi⟩
  have costs (js : List I) (sub : js ⊆ rows) :
      listSum (fun j => (q j).length-1) js ≤ listSum (fun j => (power j+1)*rank j) js := by
    induction js with
    | nil => exact Nat.le_refl _
    | cons j js ih =>
      exact Nat.add_le_add (info j (sub (List.mem_cons_self ..))).2.1 (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
  obtain ⟨x,hx,good⟩ := simultaneous_large_evaluations v rows q B grid integral separated
    (fun j hj => (info j hj).2.2) (Nat.lt_of_le_of_lt (costs rows (fun _ h => h)) size)
  refine ⟨x,hx,fun j hj => ?_⟩
  have h := good j hj
  rw [(info j hj).1 x,eval_detPencil] at h
  refine ⟨h,?_⟩
  rw [opDet_comp,opDet_transpose,v.norm_mul,Semiring.pow_two]
  exact le_trans (OrderedRing.mul_le_mul_of_nonneg_right h (nonneg j hj))
    (OrderedRing.mul_le_mul_of_nonneg_left h (v.norm_nonneg _))

end MatrixPencil

end RH.GRH.Congruence
