import Kernel.Ledger

/-! Frobenius for rings of prime characteristic, including nonreduced rings. -/
set_option autoImplicit false
namespace RH.GRH.RamifiedFrames
open Lean.Grind Kernel.Operators Kernel.Ledger
attribute [local instance] Semiring.natCast

variable {B : Type} [CommRing B]

private def acc (f : Nat → B) : Nat → B
  | 0 => 0
  | n+1 => acc f n + f n

private theorem acc_front (f : Nat → B) (n : Nat) :
    acc f (n+1) = f 0+acc (fun i => f (i+1)) n := by
  induction n with
  | zero => simp only [acc]; grind only
  | succ n ih => rw [acc,ih]; simp only [acc]; grind only

private theorem acc_scale (f : Nat → B) (z : B) (n : Nat) :
    acc (fun i => f i*z) n=acc f n*z := by
  induction n with
  | zero => change 0=0*z; grind only
  | succ n ih => simp only [acc,ih]; grind only

private def term (x y : B) (n i : Nat) := (choose n i:B)*x^i*y^(n-i)

private theorem term_succ (x y : B) {n i : Nat} (hi : i≤n) :
    term x y (n+1) (i+1) = term x y n i*x + term x y n (i+1)*y := by
  by_cases e : i=n
  · subst i; simp only [term,choose,choose_eq_zero_of_lt (Nat.lt_succ_self n),
      Semiring.natCast_zero,Semiring.zero_mul,Semiring.add_zero,Nat.sub_self,Semiring.pow_zero,
      Semiring.mul_one,Semiring.pow_succ]
    grind only
  · have exp : n+1-(i+1)=n-i := by omega
    have exp' : n-i=(n-(i+1))+1 := by omega
    simp only [term,choose,Semiring.natCast_add,exp,exp',Semiring.pow_succ]
    grind only

private theorem binomial_expansion (x y : B) (n : Nat) :
    acc (term x y n) (n+1)=(x+y)^n := by
  have acc_split (a b : Nat → B) (n : Nat) :
      acc (fun i => a i+b i) n = acc a n+acc b n := by
    induction n with
    | zero => change 0=0+0; grind only
    | succ n ih => simp only [acc,ih]; grind only
  have acc_congr (f g : Nat → B) (n : Nat) (h : ∀ i, i<n → f i=g i) :
      acc f n=acc g n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [acc,acc,ih (fun i hi => h i (by omega)),h n (by omega)]
  induction n with
  | zero => simp only [acc,term,choose,Semiring.pow_zero,Nat.sub_self,Semiring.natCast_one]; grind only
  | succ n ih =>
    rw [acc_front]
    have mid := acc_congr (fun i => term x y (n+1) (i+1))
      (fun i => term x y n i*x+term x y n (i+1)*y) (n+1) (fun i hi => term_succ x y (by omega))
    rw [mid,acc_split,acc_scale,acc_scale]
    have endZero : term x y n (n+1)=0 := by simp only [term,choose_eq_zero_of_lt (Nat.lt_succ_self n),
      Semiring.natCast_zero,Semiring.zero_mul]
    have shift : acc (fun i => term x y n (i+1)) (n+1)=acc (fun i => term x y n (i+1)) n := by
      rw [acc,endZero,Semiring.add_zero]
    rw [shift]
    have front := acc_front (term x y n) n
    have endTerm : term x y (n+1) 0 = term x y n 0*y := by
      simp only [term,choose,Nat.sub_zero,Semiring.natCast_one,Semiring.pow_zero,Semiring.pow_succ]
      grind only
    rw [endTerm,Semiring.pow_succ]
    grind only

theorem frobenius_prime_add {p : Nat} [IsCharP B p] (hp : Near.IsPrime p) (x y : B) :
    (x+y)^p=x^p+y^p := by
  have acc_zero_of (f : Nat → B) (n : Nat) (h : ∀ i, i<n → f i=0) : acc f n=0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [acc,ih (fun i hi => h i (by omega)),h n (by omega),Semiring.add_zero]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p≠0 by have := hp.1; omega)
  rw [←binomial_expansion,acc,acc_front]
  have zeros : acc (fun i => term x y (k+1) (i+1)) k=0 := by
    apply acc_zero_of
    intro i hi
    have carry := prime_dvd_choose_of_carry (a:=i+1) (b:=k-i) hp (by omega) (by omega) (by omega)
    rw [show i+1+(k-i)=k+1 by omega] at carry
    have vanish := (IsCharP.natCast_eq_zero_iff (α:=B) (k+1) (choose (k+1) (i+1))).mpr (Nat.mod_eq_zero_of_dvd carry)
    simp only [term,vanish,Semiring.zero_mul]
  rw [zeros]
  simp only [term,choose_self,show choose (k+1) 0=1 by rw [choose],Semiring.natCast_one,
    Nat.sub_zero,Nat.sub_self,Semiring.pow_zero,Semiring.one_mul,Semiring.mul_one,Semiring.add_zero]
  grind only

theorem frobenius_add {p : Nat} [IsCharP B p] (hp : Near.IsPrime p) (e : Nat) (x y : B) :
    (x+y)^(p^e)=x^(p^e)+y^(p^e) := by
  have powered_product (x : B) (a b : Nat) : x^(a*b)=(x^a)^b := by
    induction b with
    | zero => rw [Nat.mul_zero,Semiring.pow_zero,Semiring.pow_zero]
    | succ b ih => rw [Nat.mul_succ,Semiring.pow_add,ih,Semiring.pow_succ]
  induction e with
  | zero => simp only [Nat.pow_zero,Semiring.pow_one]
  | succ e ih => simp only [Nat.pow_succ,powered_product,ih,frobenius_prime_add hp]

theorem frobenius_listSum {I : Type} {p : Nat} [IsCharP B p] (hp : Near.IsPrime p)
    (e : Nat) (f : I → B) (xs : List I) :
    (listSum f xs)^(p^e)=listSum (fun i => (f i)^(p^e)) xs := by
  induction xs with
  | nil =>
    change (0:B)^(p^e)=0
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by have := hp.1; omega) : 0<p^e))
    rw [hn,Semiring.pow_succ,Semiring.mul_zero]
  | cons _ _ ih => rw [listSum,listSum,frobenius_add hp,ih]

/-- A linear relation among chosen residue roots kills the tilted pairing.
The ring map can have any kernel and its codomain can have nilpotents. -/
theorem root_linear_test {A I : Type} [CommRing A] {p : Nat} [IsCharP B p]
    (hp : Near.IsPrime p) (e : Nat) (g : A → B) (gz : g 0=0) (go : g 1=1)
    (ga : ∀ a b, g (a+b)=g a+g b) (gm : ∀ a b, g (a*b)=g a*g b)
    (xs : List I) (source target : I → A) (roots : I → B)
    (lift : ∀ i ∈ xs, roots i^(p^e)=g (target i))
    (test : listSum (fun i => g (source i)*roots i) xs=0) :
    g (listSum (fun i => source i^(p^e)*target i) xs)=0 := by
  have gp (x : A) (d : Nat) : g (x^d)=(g x)^d := by
    induction d with
    | zero => rw [Semiring.pow_zero,Semiring.pow_zero,go]
    | succ d ih => rw [Semiring.pow_succ,Semiring.pow_succ,gm,ih]
  have transfer := frobenius_listSum hp e (fun i => g (source i)*roots i) xs
  rw [←listSum_hom g gz ga]
  change listSum (fun i => g (source i^(p^e)*target i)) xs=0
  rw [listSum_congr_on (f:=fun i => g (source i^(p^e)*target i))
    (g:=fun i => (g (source i)*roots i)^(p^e)) (fun i hi => by rw [gm,gp,CommSemiring.mul_pow,lift i hi]),
    ←transfer,test]
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by have := hp.1; omega) : 0<p^e))
  rw [eq,Semiring.pow_succ,Semiring.mul_zero]

end RH.GRH.RamifiedFrames
