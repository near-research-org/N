import grh.Scales
import grh.RealComplex
import Kernel.Ledger.Hurwitz

/-! Behrend's construction in the exponent group of a cyclic subgroup. The modulus q
is the order of the image of its generator. The additive offset represents the coset. -/
namespace RH.GRH.Behrend

/-- A word of n digits, least significant digit first. -/
def Word : Nat → Type
  | 0 => Unit
  | n+1 => Nat × Word n

def encode (b : Nat) : (n : Nat) → Word n → Nat
  | 0, _ => 0
  | n+1, (x,xs) => x+b*encode b n xs

def decode (b : Nat) : (n : Nat) → Nat → Word n
  | 0, _ => ()
  | n+1, t => (t%b, decode b n (t/b))

def inBox (b : Nat) : (n : Nat) → Word n → Prop
  | 0, _ => True
  | n+1, (x,xs) => x<b ∧ inBox b n xs

def radius : (n : Nat) → Word n → Nat
  | 0, _ => 0
  | n+1, (x,xs) => x*x + radius n xs

private theorem decode_box {b : Nat} (hb : 0<b) (n t : Nat) : inBox b n (decode b n t) := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih => exact ⟨Nat.mod_lt _ hb, ih _⟩

private theorem encode_decode {b : Nat} (_hb : 0<b) (n t : Nat) (ht : t < b^n) :
    encode b n (decode b n t) = t := by
  induction n generalizing t with
  | zero => simp at ht; exact (Nat.eq_zero_of_le_zero (by omega : t ≤ 0)).symm
  | succ n ih =>
    have e := Nat.div_lt_of_lt_mul (show t < b*b^n by simpa [Nat.pow_succ, Nat.mul_comm] using ht)
    change t%b + b * encode b n (decode b n (t/b)) = t
    rw [ih _ e, Nat.mod_add_div]

private theorem encode_lt {b : Nat} (_hb : 0<b) {n : Nat} (x : Word n) (hx : inBox b n x) :
    encode b n x < b^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    obtain ⟨x,xs⟩ := x
    obtain ⟨h,hs⟩ := hx
    have e := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (ih xs hs))
    change x+b*encode b n xs < _
    rw [Nat.pow_succ]; rw [Nat.mul_succ] at e; rw [Nat.mul_comm (b^n) b]; omega

private theorem encode_inj {b : Nat} (hb : 0 < b) {n : Nat} {x y : Word n}
    (hx : inBox b n x) (hy : inBox b n y) (e : encode b n x = encode b n y) : x = y := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    obtain ⟨x,xs⟩ := x
    obtain ⟨y,ys⟩ := y
    obtain ⟨h,hs⟩ := hx
    obtain ⟨k,ks⟩ := hy
    change x+b*encode b n xs = y+b*encode b n ys at e
    have xy := congrArg (· % b) e
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt k] at xy
    subst y
    have eq := Nat.mul_left_cancel (n:=b) hb (Nat.add_left_cancel e)
    rw [ih hs ks eq]

private theorem radius_lt {M : Nat} {n : Nat} (hn : 0<n) (x : Word n) (hx : inBox M n x) :
    radius n x < n*M^2 := by
  have aux : ∀ k (v : Word k), inBox M k v → radius k v ≤ k*M^2 ∧
      (0<k → radius k v < k*M^2) := by
    intro k
    induction k with
    | zero => intro v _; cases v; simp [radius]
    | succ k ih =>
      rintro ⟨z,zs⟩ ⟨hz,hzs⟩
      have h := (ih zs hzs).1
      have strict : z*z < M*M := Nat.mul_self_lt_mul_self hz
      change z*z+radius k zs ≤ _ ∧ _
      rw [Nat.succ_mul, Nat.pow_two] at *
      exact ⟨by omega,fun _ => by change z*z+radius k zs < _; omega⟩
  exact (aux n x hx).2 hn

/-- Mix digit vectors before base encoding. -/
def mix (a b : Nat) : (n : Nat) → Word n → Word n → Word n
  | 0, _, _ => ()
  | n+1, (x,xs), (y,ys) => (a*x+b*y,mix a b n xs ys)

private theorem encode_mix (B a b : Nat) {n : Nat} (x y : Word n) :
    encode B n (mix a b n x y) = a*encode B n x + b*encode B n y := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    obtain ⟨x,xs⟩ := x; obtain ⟨y,ys⟩ := y
    simp only [mix, encode, ih]; grind only

private theorem mix_box {M a b : Nat} (ha : 0<a) {n : Nat} {x y : Word n}
    (hx : inBox M n x) (hy : inBox M n y) : inBox ((a+b)*M) n (mix a b n x y) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨x,xs⟩ := x; obtain ⟨y,ys⟩ := y
    obtain ⟨h,hs⟩ := hx; obtain ⟨k,ks⟩ := hy
    refine ⟨?_, ih hs ks⟩
    rw [Nat.add_mul]
    exact Nat.add_lt_add_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left h ha) (Nat.mul_le_mul_left _ (Nat.le_of_lt k))

private theorem box_mono {M B n : Nat} {x : Word n} (h : M ≤ B)
    (hx : inBox M n x) : inBox B n x := by
  induction n with
  | zero => trivial
  | succ n ih => obtain ⟨x,xs⟩ := x; exact ⟨Nat.lt_of_lt_of_le hx.1 h, ih hx.2⟩

private theorem convex_digit {a b u v w : Nat} (ha : 0<a) (hb : 0<b)
    (h : (a+b)*v = a*u+b*w) :
    (a+b)*(v*v) ≤ a*(u*u)+b*(w*w) ∧
    ((a+b)*(v*v) = a*(u*u)+b*(w*w) → v = u) := by
  have sep : ∃ d, (w=u+d ∨ u=w+d) := by
    rcases Nat.le_total u w with le | le
    · obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le le; exact ⟨d,.inl e⟩
    · obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le le; exact ⟨d,.inr e⟩
  obtain ⟨d,hd⟩ := sep
  have id : (a+b)*(a*(u*u)+b*(w*w)) = (a+b)*((a+b)*(v*v)) + a*b*d*d := by
    have sq := congrArg (fun z : Nat => z*z) h
    rcases hd with e | e <;> subst_vars <;> grind only
  have mono := Nat.le_of_mul_le_mul_left (by omega :
    (a+b)*((a+b)*(v*v)) ≤ (a+b)*(a*(u*u)+b*(w*w))) (by omega)
  refine ⟨mono,fun eq => ?_⟩
  rw [← eq] at id
  have zero : a*b*d*d=0 := by omega
  simp only [Nat.mul_eq_zero] at zero
  have dz : d=0 := by omega
  have same : w=u := by omega
  rw [same, ← Nat.add_mul] at h
  exact Nat.mul_left_cancel (by omega) h

/-- Strict convexity of the squared radius, in an integral form with no divisions.
Equality in the weighted inequality forces the two endpoints to coincide. -/
private theorem convex {a b : Nat} (ha : 0<a) (hb : 0<b) {n : Nat} (u v w : Word n)
    (e : mix (a+b) 0 n v v = mix a b n u w) :
    (a+b)*radius n v ≤ a*radius n u + b*radius n w ∧
    ((a+b)*radius n v = a*radius n u + b*radius n w → v = u) := by
  induction n with
  | zero => cases v; cases u; exact ⟨Nat.le_refl 0, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,us⟩ := u; obtain ⟨v,vs⟩ := v; obtain ⟨w,ws⟩ := w
    obtain ⟨hd,ht⟩ := Prod.mk.inj e
    change (a+b)*v+0*v = a*u+b*w at hd
    simp only [Nat.zero_mul, Nat.add_zero] at hd
    obtain ⟨tail,rigid⟩ := ih us vs ws ht
    obtain ⟨head,flat⟩ := convex_digit ha hb hd
    simp only [radius, Nat.mul_add]
    exact ⟨by omega, fun he => by rw [flat (by omega), rigid (by omega)]⟩

/-- Counting bounded radii gives one sphere of the required density. -/
private theorem large_fiber {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (hB : 0<B) (h : ∀ x ∈ xs, f x < B) :
    ∃ k < B, xs.length ≤ B * (xs.filter fun x => f x == k).length := by
  induction B generalizing xs with
  | zero => omega
  | succ B ih =>
    let ys := xs.filter fun x => !(f x == B)
    let zs := xs.filter fun x => f x == B
    have total : ys.length + zs.length = xs.length := by
      have perm := List.filter_append_perm (fun x => f x == B) xs
      exact (Nat.add_comm _ _).trans (by simpa [ys,zs] using perm.length_eq)
    by_cases small : xs.length ≤ (B+1)*zs.length
    · exact ⟨B,by omega,small⟩
    · have positive : 0 < B := by
        apply Classical.byContradiction; intro hn
        have eq : B=0 := by omega
        have same : zs = xs := List.filter_eq_self.mpr (fun x hx => by have := h x hx; simp; omega)
        rw [same,eq] at small; simp at small
      obtain ⟨k,hk,hk'⟩ := ih ys positive (fun x hx => by
        obtain ⟨hm,hne⟩ := List.mem_filter.mp hx; have := h x hm; simp at hne; omega)
      have keep : ys.filter (fun x => f x == k) = xs.filter (fun x => f x == k) := by
        dsimp [ys]; rw [List.filter_filter]
        apply List.filter_congr
        intro x _; by_cases ee : f x = k <;> simp [ee, Nat.ne_of_lt hk]
      rw [keep] at hk'
      have shrunk : B*zs.length < ys.length := by rw [Nat.succ_mul] at small; omega
      have zle : zs.length ≤ (xs.filter fun x => f x == k).length := by
        apply Classical.byContradiction; intro hn; have := Nat.mul_le_mul_left B (Nat.le_of_lt (by omega : (xs.filter fun x => f x == k).length < zs.length)); omega
      exact ⟨k,by omega,by rw [Nat.succ_mul]; omega⟩

private theorem add_cancel_mod {q : Nat} (hq : 0 < q) {x y t : Nat}
    (e : (x+t)%q = (y+t)%q) : x%q = y%q := by
  let k := q-t%q
  have m := Nat.mod_lt t hq
  have decomp := Nat.mod_add_div t q
  have period : t+k = q*(t/q+1) := by dsimp [k]; rw [Nat.mul_succ]; omega
  have eq := congrArg (fun z => (z+k)%q) e
  simpa only [Nat.mod_add_mod,Nat.add_assoc,period,Nat.add_mul_mod_self_left] using eq

/-- For all positive a,b with a+b ≤ L the same finite subset of the cyclic coset
avoids (a+b)v = au+bw modulo q, unless v=u. The count is in cross-multiplied
form and the output list has no repetitions, even after translation modulo q. -/
theorem exists_three_term_free (n M L q offset : Nat) (hn : 0<n) (hM : 0<M) (hL : 0<L)
    (room : (L*M)^n ≤ q) : ∃ T : List Nat, T.Nodup ∧ M^n ≤ (n*M^2)*T.length ∧
    (∀ t ∈ T, ∃ e < (L*M)^n, t = (e+offset)%q) ∧
    ∀ a b, 0<a → 0<b → a+b ≤ L → ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T,
      ((a+b)*v)%q = (a*u+b*w)%q → v = u := by
  let B := L*M
  have hB := Nat.mul_pos hL hM
  have hq := Nat.lt_of_lt_of_le (Nat.pow_pos hB) room
  let digits := decode M n
  let points := List.range (M^n)
  let value := fun t => encode B n (digits t)
  let embed := fun t => (value t + offset)%q
  have bound (t : Nat) : inBox B n (digits t) :=
    box_mono (by dsimp [B]; simpa only [Nat.one_mul] using Nat.mul_le_mul_right M hL)
      (decode_box hM n t)
  have ltq (t : Nat) := Nat.lt_of_lt_of_le (encode_lt hB _ (bound t)) room
  obtain ⟨k,_,dense⟩ := large_fiber points (fun t => radius n (digits t)) (n*M^2)
    (Nat.mul_pos hn (Nat.pow_pos hM)) (fun t _ => radius_lt hn _ (decode_box hM n t))
  let S := points.filter fun t => radius n (digits t) == k
  have nodup : S.Nodup := List.nodup_range.filter _
  refine ⟨S.map embed, List.pairwise_map.mpr (nodup.imp_of_mem ?_), ?_, ?_, ?_⟩
  · intro x y hx hy hxy h
    have eq := add_cancel_mod hq h
    rw [Nat.mod_eq_of_lt (ltq x), Nat.mod_eq_of_lt (ltq y)] at eq
    have ed := encode_inj hB (bound x) (bound y) eq
    have extract := congrArg (encode M n) ed
    exact hxy ((encode_decode hM n x (List.mem_range.mp (List.mem_filter.mp hx).1)).symm.trans
      (extract.trans (encode_decode hM n y (List.mem_range.mp (List.mem_filter.mp hy).1))))
  · simpa [S,points] using dense
  · intro t ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨value j,encode_lt hB _ (bound j),rfl⟩
  · intro a b ha hb hl _ hu _ hv _ hw eq
    obtain ⟨u,member_u,rfl⟩ := List.mem_map.mp hu
    obtain ⟨v,member_v,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,member_w,rfl⟩ := List.mem_map.mp hw
    have prem (t : Nat) : inBox M n (digits t) := decode_box hM n t
    have mono := Nat.mul_le_mul_right M hl
    have ou := box_mono mono (mix_box ha (prem u) (prem w))
    have ov := mix_box (b:=0) (Nat.add_pos_left ha b) (prem v) (prem v)
    simp only [Nat.add_zero] at ov
    have ov' := box_mono mono ov
    have uv : (((a+b)*value v)+((a+b)*offset))%q =
        ((a*value u+b*value w)+((a+b)*offset))%q := by
      change ((a+b)*((value v+offset)%q))%q = (a*((value u+offset)%q)+b*((value w+offset)%q))%q at eq
      rw [Nat.mul_mod_mod, ← Nat.add_mod_mod, ← Nat.mod_add_mod, Nat.mul_mod_mod,
        Nat.mul_mod_mod,Nat.mod_add_mod,Nat.add_mod_mod] at eq
      simpa only [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using eq
    have clean := add_cancel_mod hq uv
    have lm : encode B n (mix (a+b) 0 n (digits v) (digits v)) = (a+b)*value v := by
      simp [encode_mix,value]
    have rm := encode_mix B a b (digits u) (digits w)
    change _ = a*value u+b*value w at rm
    rw [← lm,← rm,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (encode_lt hB _ ov') room),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (encode_lt hB _ ou) room)] at clean
    have rigid := (convex ha hb _ _ _ (encode_inj hB ov' ou clean)).2
    have rad {t : Nat} (ht : t ∈ S) : radius n (digits t)=k := by
      exact beq_iff_eq.mp (List.mem_filter.mp ht).2
    have same := rigid (by rw [rad member_u, rad member_v, rad member_w,Nat.add_mul])
    exact congrArg (fun d => (encode B n d + offset)%q) same
end RH.GRH.Behrend

namespace RH.GRH

/-- Pigeonhole on h ideal classes. The relation may be instantiated by principality
of I·J using equality of the class of I and the inverse class of J. -/
theorem exists_mul_principal {I J : Type} {h : Nat}
    (left : Fin (h+1) → I) (right : Fin (h+1) → J)
    (classOf : I → Fin h) (inverseClassOf : J → Fin h) (principal : I → J → Prop)
    (criterion : ∀ i j, principal i j ↔ classOf i = inverseClassOf j)
    (paired : ∀ i, principal (left i) (right i)) :
    ∃ i j, i ≠ j ∧ principal (left i) (right j) := by
  obtain ⟨i,j,hij,same⟩ := Kernel.Ledger.fin_pigeonhole (fun t => classOf (left t))
  exact ⟨i,j,hij,(criterion ..).mpr (same.trans ((criterion ..).mp (paired j)))⟩

#print axioms Behrend.exists_three_term_free
#print axioms exists_mul_principal
end RH.GRH

namespace RH.GRH.ScaleData
open Lean.Grind Std

/-- Round a real target up to a positive power of B. Adjacent powers differ
by exactly the multiplicative factor allowed in the scale windows. -/
theorem exists_power_window {B : Nat} (hB : 2≤B) {x : Real} (hx : 1≤x) :
    ∃ e : Nat, x ≤ ((B^(e+1) : Nat) : Real) ∧ ((B^(e+1) : Nat) : Real) ≤ (B:Real)*x := by
  obtain ⟨k,hk⟩ := Real.exists_nat_gt x
  have hk' : k ≤ B^k := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hB k)
  have hcast : (k:Real) ≤ ((B^k:Nat):Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr hk')
  have next : (B^k : Nat) ≤ B^(k+1) := by
    rw [Nat.pow_succ]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left (B^k) (by omega : 1≤B)
  have hn : ((B^k:Nat):Real) ≤ ((B^(k+1):Nat):Real) :=
    (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr next)
  obtain ⟨e,he,first⟩ := Real.least_nat (P:=fun e => x ≤ ((B^(e+1):Nat):Real))
    ⟨k,le_trans (le_of_lt hk) (le_trans hcast hn)⟩
  refine ⟨e,he,?_⟩
  have base : ((B^e:Nat):Real) ≤ x := by
    cases e with
    | zero => simpa only [Nat.pow_zero,Semiring.natCast_one] using hx
    | succ e =>
      by_cases h : x ≤ ((B^(e+1):Nat):Real)
      · have := first e h; omega
      · grind only
  have pos : 0≤(B:Real) := (Real.ofRat_le_ofRat _ _).mpr Rat.natCast_nonneg
  rw [Nat.pow_succ,Semiring.natCast_mul]
  have := OrderedRing.mul_le_mul_of_nonneg_right base pos; grind only

/-- Realize the m/r windows and power conditions of ScaleData.Admissible in a
single updated record. Prime windows and place arithmetic are separate fields. -/
theorem realize_power_scales {P : Parameters} (D : ScaleData Real P)
    (hm : 1 ≤ D.ops.exp (D.logX/2)) (hr : 1 ≤ D.ops.exp (5*D.logX)) :
    ∃ D' : ScaleData Real P, D'.logX = D.logX ∧ D'.ops = D.ops ∧
      (D'.ops.exp (D'.logX/2) ≤ D'.m ∧ (D'.m:Real) ≤ 2*D'.ops.exp (D'.logX/2)) ∧
      (D'.ops.exp (5*D'.logX) ≤ D'.r ∧ (D'.r:Real) ≤ 3*D'.ops.exp (5*D'.logX)) ∧
      (∃ e, D'.m=2^(e+1) ∧ D'.s=(e+1)*22) ∧ ∃ e, D'.r=3^(e+1) := by
  obtain ⟨i,hi⟩ := exists_power_window (B:=2) (by decide) hm
  obtain ⟨j,hj⟩ := exists_power_window (B:=3) (by decide) hr
  exact ⟨{D with m:=2^(i+1),r:=3^(j+1),s:=(i+1)*22},rfl,rfl,hi,hj,⟨i,rfl,rfl⟩,⟨j,rfl⟩⟩

#print axioms realize_power_scales
end RH.GRH.ScaleData
