import grh.Arithmetic
import Kernel.Ledger.Hurwitz

/-! A finite split neighbor model and a computed norm-five quaternion
correspondence on four level-three lines. -/

set_option autoImplicit false

namespace RH.Grand.Brandt

open Kernel Kernel.Ledger Kernel.Operators Lean.Grind Std RH.GRH

/-- Finite doubled-coordinate box. The parity and norm conditions select
a shell in the definite Hurwitz order. -/
def boxPoint {B : Nat} (w x y z : Fin (2*B+1)) : QuatZ :=
  ⟨(w.val : Int)-B, (x.val : Int)-B, (y.val : Int)-B, (z.val : Int)-B⟩

structure ShellPoint (B n : Nat) where
  w : Fin (2*B+1)
  x : Fin (2*B+1)
  y : Fin (2*B+1)
  z : Fin (2*B+1)
  parity : IsHurwitz (boxPoint w x y z)
  norm : Near.qNorm2 (boxPoint w x y z) = 4*(n : Int)

/-- Every prime norm is represented by a Hurwitz point inside an explicit
finite box. The proof embeds the integral four-square solution by doubling. -/
theorem prime_shell_nonempty (p : Nat) (hp : Near.IsPrime p) : Nonempty (ShellPoint (2*p) p) := by
  obtain ⟨q, hq⟩ := lagrange_prime_from_collapse p hp
  change q.w*q.w+q.x*q.x+q.y*q.y+q.z*q.z = (p : Int) at hq
  have hw := OrderedRing.sq_nonneg (a := q.w)
  have hx := OrderedRing.sq_nonneg (a := q.x)
  have hy := OrderedRing.sq_nonneg (a := q.y)
  have hz := OrderedRing.sq_nonneg (a := q.z)
  have coord (t : Int) (ht : t*t ≤ (p : Int)) : -(p : Int) ≤ t ∧ t ≤ (p : Int) := by
    have a : 0 ≤ (t-1)*t := by
      by_cases h : t ≤ 0
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) h
      · exact Int.mul_nonneg (by omega) (by omega)
    have b : 0 ≤ (t+1)*t := by
      by_cases h : 0 ≤ t
      · exact Int.mul_nonneg (by omega) h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    grind only
  let index (t : Int) (ht : t*t ≤ (p : Int)) : Fin (2*(2*p)+1) :=
    ⟨(2*t+2*p).toNat, by have := coord t ht; omega⟩
  have restore (t : Int) (ht : t*t ≤ (p : Int)) :
      (((index t ht).val : Nat) : Int) - (2*p : Nat) = 2*t := by
    dsimp [index]
    have := coord t ht
    omega
  let w := index q.w (by grind only)
  let x := index q.x (by grind only)
  let y := index q.y (by grind only)
  let z := index q.z (by grind only)
  have eq : boxPoint w x y z = Near.qScale 2 q := by
    simp only [boxPoint, Near.qScale, w, x, y, z, restore]
  refine ⟨⟨w, x, y, z, ?_, ?_⟩⟩
  · rw [eq]; simp [IsHurwitz, Near.qScale, Int.mul_emod_right]
  · rw [eq]; simp only [Near.qNorm2, Near.qDot, Near.qScale]; grind only

/-- Split local lines are slopes (1,t) and the vertical line (0,1). -/
abbrev SplitLine (p : Nat) := Option (Fin p)

def lines (p : Nat) : List (SplitLine p) := none :: (List.finRange p).map some

@[ton_fold] theorem lines_degree (p : Nat) : (lines p).length = p+1 := by simp [lines]

@[ton_law] theorem distinct_lines (p : Nat) : (lines p).Nodup := by
  apply List.nodup_cons.mpr
  exact ⟨by simp, List.pairwise_map.mpr ((List.nodup_finRange p).imp (fun h e => h (Option.some.inj e)))⟩

def onLine {p : Nat} (l : SplitLine p) (a b : Nat) : Prop :=
  match l with
  | none => a % p = 0
  | some t => b % p = (t.val*a) % p

/-- The normalized slopes partition the nonzero residue vectors, so the
split local degree counts lines and does not double-count representatives. -/
theorem unique_split_line {p : Nat} (hp : Near.IsPrime p) (a b : Fin p)
    (v : a.val ≠ 0 ∨ b.val ≠ 0) :
    ∃ l : SplitLine p, onLine l a.val b.val ∧ ∀ k, onLine k a.val b.val → k = l := by
  have pp : 0 < p := by have := hp.1; omega
  by_cases za : a.val = 0
  · refine ⟨none, by simp [onLine, za], ?_⟩
    intro k hk
    cases k with
    | none => rfl
    | some t =>
      simp [onLine, za, Nat.mod_eq_of_lt b.isLt] at hk
      exact False.elim ((v.resolve_left (fun h => h za)) hk)
  · have cop : a.val.Coprime p := by
      rcases hp.2 (a.val.gcd p) (Nat.gcd_dvd_right ..) with one | g
      · exact one
      · have d := Nat.gcd_dvd_left a.val p
        rw [g] at d
        have := Nat.le_of_dvd (by omega) d
        have := a.isLt
        omega
    obtain ⟨s, inv⟩ := exists_modular_inverse cop
    let t : Fin p := ⟨(s*b.val)%p, Nat.mod_lt _ pp⟩
    have cancel (n : Nat) : (a.val*s*n)%p = n%p := by
      rw [← Nat.mod_mul_mod, inv, Nat.mod_mul_mod, Nat.one_mul]
    refine ⟨some t, ?_, ?_⟩
    · change b.val % p = ((s*b.val)%p*a.val)%p
      rw [Nat.mod_mul_mod, show s*b.val*a.val=a.val*s*b.val by ac_rfl, cancel]
    · intro k hk
      cases k with
      | none =>
        change a.val % p = 0 at hk
        exact False.elim (za ((Nat.mod_eq_of_lt a.isLt).symm.trans hk))
      | some k =>
        change b.val % p = (k.val*a.val)%p at hk
        apply congrArg some
        apply Fin.ext
        change k.val = (s*b.val)%p
        rw [← Nat.mul_mod_mod, hk, Nat.mul_mod_mod, show s*(k.val*a.val)=a.val*s*k.val by ac_rfl,
          cancel, Nat.mod_eq_of_lt k.isLt]

/-- A finite quotient of the split p-neighbor correspondence. Its
transition table may identify target classes, with multiplicity retained. -/
def neighborSum {p : Nat} {V : Type} (step : V → SplitLine p → V)
    (f : V → Rat) (v : V) : Rat := listSum (fun l => f (step v l)) (lines p)

@[ton_law] theorem hecke_constant {p : Nat} {V : Type} (step : V → SplitLine p → V)
    (c : Rat) (v : V) : neighborSum step (fun _ => c) v = ((p+1 : Nat) : Rat)*c := by
  simp only [neighborSum, listSum_const, lines_degree]

/-- Six integral representatives of norm five, paired by conjugation. -/
def fiveSpin : Fin 6 → QuatZ
  | 0 => ⟨1,2,0,0⟩
  | 1 => ⟨1,-2,0,0⟩
  | 2 => ⟨1,0,2,0⟩
  | 3 => ⟨1,0,-2,0⟩
  | 4 => ⟨1,0,0,2⟩
  | _ => ⟨1,0,0,-2⟩

law fiveSpin_norm : ∀ i : Fin 6, Near.qNorm2 (fiveSpin i) = 5

/-- At 5 use I=diag(2,−2), J=[[0,1],[-1,0]]. Test whether the
matrix of q kills the normalized generator of the line. -/
def killsAtFive (q : QuatZ) (l : SplitLine 5) : Bool :=
  let a : Int := if l.isSome then 1 else 0
  let b : Int := l.elim 1 (fun t => (t.val : Int))
  ((q.w+2*q.x)*a+(q.y+2*q.z)*b)%5 == 0 &&
    ((-q.y+2*q.z)*a+(q.w-2*q.x)*b)%5 == 0

private instance (P : SplitLine 5 → Prop) [DecidablePred P] : Decidable (∀ l, P l) :=
  decidable_of_iff (P none ∧ ∀ t : Fin 5, P (some t)) ⟨fun h l => by cases l <;> grind, fun h => ⟨h none, fun t => h (some t)⟩⟩

private instance (P : SplitLine 5 → Prop) [DecidablePred P] : Decidable (∃ l, P l) :=
  decidable_of_iff (P none ∨ ∃ t : Fin 5, P (some t)) ⟨fun h => h.elim (fun hn => ⟨none, hn⟩)
    (fun ⟨t,ht⟩ => ⟨some t, ht⟩), fun ⟨l,h⟩ => by cases l with
    | none => exact Or.inl h
    | some t => exact Or.inr ⟨t,h⟩⟩

/-- At their norm prime these six spin matrices kill six distinct lines
and exhaust P¹(F₅). This tests their local Hecke labels independently of
the computation of their action at the auxiliary prime 3. -/
law five_split_bijection :
    (∀ i : Fin 6, ∃ l : SplitLine 5, killsAtFive (fiveSpin i) l ∧
      ∀ l', killsAtFive (fiveSpin i) l' → l'=l) ∧
    (∀ l : SplitLine 5, ∃ i : Fin 6, killsAtFive (fiveSpin i) l ∧
      ∀ j, killsAtFive (fiveSpin j) l → j=i)

/-- At 3 use I=[[0,1],[-1,0]], J=[[1,1],[1,-1]] and K=IJ.
Apply a quaternion to a normalized representative of a level-three line. -/
def levelThreeAction (q : QuatZ) (v : Fin 4) : Fin 4 :=
  let a : Int := if v.val = 3 then 0 else 1
  let b : Int := if v.val = 3 then 1 else (v.val : Int)
  let x := ((q.w+q.y+q.z)*a + (q.x+q.y-q.z)*b)%3
  let y := ((-q.x+q.y-q.z)*a + (q.w-q.y-q.z)*b)%3
  if x = 0 then 3 else ⟨((x*y)%3).toNat, by omega⟩

def edgeCount (v w : Fin 4) : Nat :=
  ((List.finRange 6).filter fun i => levelThreeAction (fiveSpin i) v == w).length

/-- The six right-neighbor terms yield a symmetric doubled complete graph. -/
law five_multiplicity : ∀ v w : Fin 4, edgeCount v w = if v = w then 0 else 2

/-- Matrix of the explicit six rotations of the four level-three lines. -/
def T5 : Op 4 := fun v w => (edgeCount v w : Rat)

theorem five_action (f : Vec 4) (i : Fin 4) :
    opMulVec T5 f i = 2*finSum f-2*f i := by
  have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases cases4 with e | e | e | e <;> subst i <;>
    simp +decide [T5, opMulVec, finSum, five_multiplicity] <;> grind only

theorem five_selfAdjoint : IsSelfAdjoint (constVec 1) T5 := by
  intro u v
  simp only [wDot, constVec, five_action, finSum]
  grind only

/-- The constant line has eigenvalue six. Every zero-sum vector has
eigenvalue minus two, whose square is at most four times five. -/
theorem five_spectrum (f : Vec 4) :
    IsEigenvec T5 6 (constVec 1) ∧
    (finSum f = 0 → IsEigenvec T5 (-2) f) ∧ (-2 : Rat)^2 ≤ 4*5 := by
  refine ⟨?_, ?_, by grind only⟩
  · funext i
    rw [five_action]
    change 2*(1+(1+(1+(1+0))))-2*1=6*1
    grind only
  · intro hz
    funext i
    rw [five_action, hz]
    change 2*0-2*f i=(-2)*f i
    grind only

/-- The split nonconstant spectrum is real even after complexification.
The coefficient formula is the scalar extension of five_action. -/
law five_complex_eigenvalue {v : Fin 4 → Complex} {eigenvalue : Complex}
    (nonzero : ∃ i, v i ≠ 0)
    (eig : ∀ i, 2*(v 0+v 1+v 2+v 3)-2*v i=eigenvalue*v i) :
    eigenvalue = 6 ∨ eigenvalue = -2

/-- Weighted good-prime trace error with caller-specified main term. The
weights may incorporate log p and the smoothing kernel. -/
def primeError (ps : List Nat) (trace weight : Nat → Rat) (main : Rat) : Rat :=
  listSum (fun p => trace p*weight p) ps-main

/-- The local input is prime-by-prime divisibility of the same nonzero
integral jet. Pairwise coprimality then gives a global archimedean bound. -/
theorem jet_prime_product_le (ps : List Nat) (hd : ps.Nodup) {J : Nat} (hJ : 0 < J)
    (charge : Nat → Nat) (primes : ∀ p ∈ ps, Near.IsPrime p)
    (jets : ∀ p ∈ ps, p^(charge p) ∣ J) :
    (ps.map (fun p => p^(charge p))).prod ≤ J := by
  induction ps generalizing J with
  | nil => simp; omega
  | cons p ps ih =>
    have pp := primes p (by simp)
    obtain ⟨q, hq⟩ := jets p (by simp)
    have qp : 0 < q := by by_cases z : q=0 <;> simp_all <;> omega
    have tail (r : Nat) (hr : r ∈ ps) : r^(charge r) ∣ q := by
      have rg := primes r (by simp [hr])
      have ne : r ≠ p := fun eq => (List.nodup_cons.mp hd).1 (eq ▸ hr)
      have cp : r.Coprime p := by
        rcases rg.2 (r.gcd p) (Nat.gcd_dvd_left ..) with one | same
        · exact one
        · have dr := Nat.gcd_dvd_right r p
          rw [same] at dr
          exact False.elim ((pp.2 r dr).elim (fun one => by have := rg.1; omega) ne)
      apply ((cp.pow_left (charge r)).pow_right (charge p)).dvd_of_dvd_mul_left
      simpa [← hq] using jets r (by simp [hr])
    have h := ih (List.nodup_cons.mp hd).2 qp (fun r hr => primes r (by simp [hr])) tail
    simpa only [List.map_cons, List.prod_cons, hq] using Nat.mul_le_mul_left (p^charge p) h

/-- For a quadratic clearing cost per determinant row the number of
affordable twist powers is exactly bounded by m² ≤ x. -/
theorem clearinghouse {m x rows : Nat} (pos : 0 < rows) :
    rows*(m*m) ≤ rows*x ↔ m*m ≤ x := Nat.mul_le_mul_left_iff pos

/-- Convert forward jet and reverse period estimates, at the same account
on the same two nonzero determinant quantities, into a signed trace bound. -/
law gl2_star_of_ledger {K : Type} [Field K] (A : Account K Rat)
    (ps : List Nat) (a weight : Nat → Rat) (main : Rat) {x y : K}
    {d n m h L b x99 δ log1pb2 budget : Rat}
    (hd : 0 < d) (hb : 0 < b) (hx : 0 ≤ x99)
    (dims : n ≤ d) (big : (1-4/b^2)*d ≤ n)
    (crude : -(h-m*primeError ps a weight main+L) ≤ b^2*x99)
    (index : δ ≤ 5*d*log1pb2*budget) (scale : d*b ≤ d*L)
    (jet : LedgerBound A (x/y) (n*(h-m*primeError ps a weight main+L)+2*δ+d*b))
    (period : LedgerBound A (y^2/x^2) (2*d*(2*L-h))) :
    m*primeError ps a weight main ≤ 4*L+4*x99+10*log1pb2*budget

end RH.Grand.Brandt
