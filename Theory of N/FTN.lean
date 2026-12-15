prelude
import N
import «06 - Axiomatization of Physics»

/-! # The Fundamental Theorem of 𝒩

The four pillars at stage eight are irreducibility, decomposition, the
finite and infinite phases, and the vertical frontier. The last includes
diagonal escape and strict reflection.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
set_option genCtorIdx false
set_option bootstrap.genMatcherCode false

/-! ## Constructive arithmetic and proof by reflection -/

noncomputable section
universe u v w

namespace FTN_V2_Four_Pillars


def Not0 : Type 0 -> Type 0 :=
  fun P => P -> N1.Empty

def one_nat : Nat :=
  1

def two_nat : Nat :=
  Nat.succ FTN_V2_Four_Pillars.one_nat

-- 1. Constructive arithmetic laws on `Nat` (built purely on `nat_ind`):
def add : Nat -> Nat -> Nat :=
  fun a b =>
    N1.nat_ind (fun (_ : Nat) => Nat) a b (fun (nk : Nat) (ih : (fun (_ : Nat) => Nat) nk) => Nat.succ ih)

def mul : Nat -> Nat -> Nat :=
  fun a b =>
    N1.nat_ind (fun (_ : Nat) => Nat) a 0
        (fun (nk : Nat) (ih : (fun (_ : Nat) => Nat) nk) => FTN_V2_Four_Pillars.add b ih)

-- [PROVED | CertMLTT | U(0)] add_zero_r
def add_zero_r : (a : Nat) -> N1.Eq Nat (FTN_V2_Four_Pillars.add a 0) a :=
  fun a =>
    N1.nat_ind (fun (x : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.add x 0) x) a
        (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.add 0 0))
        (fun (x : Nat)
          (ih : (fun (x1 : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.add x1 0) x1) x) => N1.eq_ind Nat
          (FTN_V2_Four_Pillars.add x 0)
          (fun (y : Nat) (_ : N1.Eq Nat (FTN_V2_Four_Pillars.add x 0) y) => N1.Eq Nat
            (Nat.succ (FTN_V2_Four_Pillars.add x 0)) (Nat.succ y))
          (@N1.Eq.refl Nat (Nat.succ (FTN_V2_Four_Pillars.add x 0))) x ih)

def add_zero_r_staged := N1.atStage 8 add_zero_r

-- [PROVED | CertMLTT | U(0)] add_succ_r
def add_succ_r :
    (a : Nat) ->
    (b : Nat) ->
    N1.Eq Nat (FTN_V2_Four_Pillars.add a (Nat.succ b)) (Nat.succ (FTN_V2_Four_Pillars.add a b)) :=
  fun a b =>
    N1.nat_ind
        (fun (x : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.add x (Nat.succ b))
          (Nat.succ (FTN_V2_Four_Pillars.add x b))) a
        (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.add 0 (Nat.succ b)))
        (fun (x : Nat)
          (ih :
            (fun (x1 : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.add x1 (Nat.succ b))
              (Nat.succ (FTN_V2_Four_Pillars.add x1 b))) x) => N1.eq_ind Nat
          (FTN_V2_Four_Pillars.add x (Nat.succ b))
          (fun (y : Nat) (_ : N1.Eq Nat (FTN_V2_Four_Pillars.add x (Nat.succ b)) y) => N1.Eq Nat
            (Nat.succ (FTN_V2_Four_Pillars.add x (Nat.succ b))) (Nat.succ y))
          (@N1.Eq.refl Nat (Nat.succ (FTN_V2_Four_Pillars.add x (Nat.succ b))))
          (Nat.succ (FTN_V2_Four_Pillars.add x b)) ih)

def add_succ_r_staged := N1.atStage 8 add_succ_r

-- [PROVED | CertMLTT | U(0)] add_assoc
def add_assoc :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    N1.Eq Nat (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add a b) c)
        (FTN_V2_Four_Pillars.add a (FTN_V2_Four_Pillars.add b c)) :=
  fun a b c =>
    N1.nat_ind
        (fun (x : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add x b) c)
          (FTN_V2_Four_Pillars.add x (FTN_V2_Four_Pillars.add b c))) a
        (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add 0 b) c))
        (fun (x : Nat)
          (ih :
            (fun (x1 : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add x1 b) c)
              (FTN_V2_Four_Pillars.add x1 (FTN_V2_Four_Pillars.add b c))) x) => N1.eq_ind Nat
          (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add x b) c)
          (fun (y : Nat)
            (_ : N1.Eq Nat (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add x b) c) y) => N1.Eq Nat
            (Nat.succ (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add x b) c)) (Nat.succ y))
          (@N1.Eq.refl Nat (Nat.succ (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add x b) c)))
          (FTN_V2_Four_Pillars.add x (FTN_V2_Four_Pillars.add b c)) ih)

def add_assoc_staged := N1.atStage 8 add_assoc

-- [PROVED | CertMLTT | U(0)] mul_one_l
def mul_one_l : (n : Nat) -> N1.Eq Nat (FTN_V2_Four_Pillars.mul FTN_V2_Four_Pillars.one_nat n) n :=
  fun n => FTN_V2_Four_Pillars.add_zero_r n

def mul_one_l_staged := N1.atStage 8 mul_one_l

-- [PROVED | CertMLTT | U(0)] mul_one_r
def mul_one_r : (n : Nat) -> N1.Eq Nat (FTN_V2_Four_Pillars.mul n FTN_V2_Four_Pillars.one_nat) n :=
  fun n =>
    N1.nat_ind (fun (x : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul x FTN_V2_Four_Pillars.one_nat) x) n
        (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.mul 0 FTN_V2_Four_Pillars.one_nat))
        (fun (x : Nat)
          (ih : (fun (x1 : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul x1 FTN_V2_Four_Pillars.one_nat) x1) x) =>
          N1.eq_ind Nat (FTN_V2_Four_Pillars.mul x FTN_V2_Four_Pillars.one_nat)
          (fun (y : Nat) (_ : N1.Eq Nat (FTN_V2_Four_Pillars.mul x FTN_V2_Four_Pillars.one_nat) y) => N1.Eq Nat
            (Nat.succ (FTN_V2_Four_Pillars.mul x FTN_V2_Four_Pillars.one_nat)) (Nat.succ y))
          (@N1.Eq.refl Nat (Nat.succ (FTN_V2_Four_Pillars.mul x FTN_V2_Four_Pillars.one_nat))) x ih)

def mul_one_r_staged := N1.atStage 8 mul_one_r

-- [PROVED | CertMLTT | U(0)] mul_dist_l
def mul_dist_l :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    N1.Eq Nat (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add a b) c)
        (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul a c) (FTN_V2_Four_Pillars.mul b c)) :=
  fun a b c =>
    N1.nat_ind
        (fun (x : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add x b) c)
          (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul x c) (FTN_V2_Four_Pillars.mul b c))) a
        (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add 0 b) c))
        (fun (x : Nat)
          (ih :
            (fun (x1 : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add x1 b) c)
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul x1 c) (FTN_V2_Four_Pillars.mul b c))) x) => let
          step1 :=
          (N1.eq_ind Nat (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add x b) c)
            (fun (y : Nat)
              (_ : N1.Eq Nat (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add x b) c) y) => N1.Eq Nat
              (FTN_V2_Four_Pillars.add c (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add x b) c))
              (FTN_V2_Four_Pillars.add c y))
            (@N1.Eq.refl Nat
              (FTN_V2_Four_Pillars.add c (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add x b) c)))
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul x c) (FTN_V2_Four_Pillars.mul b c)) ih); let
          step2 :=
          (N1.eq_ind Nat
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add c (FTN_V2_Four_Pillars.mul x c))
              (FTN_V2_Four_Pillars.mul b c))
            (fun (y : Nat)
              (_ : N1.Eq Nat
                (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add c (FTN_V2_Four_Pillars.mul x c))
                  (FTN_V2_Four_Pillars.mul b c)) y) => N1.Eq Nat y
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add c (FTN_V2_Four_Pillars.mul x c))
                (FTN_V2_Four_Pillars.mul b c)))
            (@N1.Eq.refl Nat
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add c (FTN_V2_Four_Pillars.mul x c))
                (FTN_V2_Four_Pillars.mul b c)))
            (FTN_V2_Four_Pillars.add c
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul x c) (FTN_V2_Four_Pillars.mul b c)))
            (FTN_V2_Four_Pillars.add_assoc c (FTN_V2_Four_Pillars.mul x c) (FTN_V2_Four_Pillars.mul b c)));
          N1.eq_ind Nat
          (FTN_V2_Four_Pillars.add c
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul x c) (FTN_V2_Four_Pillars.mul b c)))
          (fun (y : Nat)
            (_ : N1.Eq Nat
              (FTN_V2_Four_Pillars.add c
                (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul x c) (FTN_V2_Four_Pillars.mul b c))) y) =>
            N1.Eq Nat (FTN_V2_Four_Pillars.add c (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add x b) c)) y)
          step1
          (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add c (FTN_V2_Four_Pillars.mul x c))
            (FTN_V2_Four_Pillars.mul b c)) step2)

def mul_dist_l_staged := N1.atStage 8 mul_dist_l

-- [PROVED | CertMLTT | U(0)] mul_assoc
def mul_assoc :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    N1.Eq Nat (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul a b) c)
        (FTN_V2_Four_Pillars.mul a (FTN_V2_Four_Pillars.mul b c)) :=
  fun a b c =>
    N1.nat_ind
        (fun (x : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul x b) c)
          (FTN_V2_Four_Pillars.mul x (FTN_V2_Four_Pillars.mul b c))) a
        (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul 0 b) c))
        (fun (x : Nat)
          (ih :
            (fun (x1 : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul x1 b) c)
              (FTN_V2_Four_Pillars.mul x1 (FTN_V2_Four_Pillars.mul b c))) x) => let step1 :=
          (FTN_V2_Four_Pillars.mul_dist_l b (FTN_V2_Four_Pillars.mul x b) c); N1.eq_ind Nat
          (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul x b) c)
          (fun (y : Nat)
            (_ : N1.Eq Nat (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul x b) c) y) => N1.Eq Nat
            (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add b (FTN_V2_Four_Pillars.mul x b)) c)
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul b c) y)) step1
          (FTN_V2_Four_Pillars.mul x (FTN_V2_Four_Pillars.mul b c)) ih)

def mul_assoc_staged := N1.atStage 8 mul_assoc

-- 2. Constructive Divisibility & Primality:
def Divides : Nat -> Nat -> Type 0 :=
  fun d n => N1.Sig Nat (fun (q : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul q d) n)

-- [PROVED | CertMLTT | U(0)] div_refl
def div_refl : (n : Nat) -> FTN_V2_Four_Pillars.Divides n n :=
  fun n => ⟨FTN_V2_Four_Pillars.one_nat, FTN_V2_Four_Pillars.mul_one_l n⟩

def div_refl_staged := N1.atStage 8 div_refl

-- [PROVED | CertMLTT | U(0)] div_one
def div_one : (n : Nat) -> FTN_V2_Four_Pillars.Divides FTN_V2_Four_Pillars.one_nat n :=
  fun n => ⟨n, FTN_V2_Four_Pillars.mul_one_r n⟩

def div_one_staged := N1.atStage 8 div_one

-- [PROVED | CertMLTT | U(0)] div_zero
def div_zero : (d : Nat) -> FTN_V2_Four_Pillars.Divides d 0 :=
  fun d => ⟨0, @N1.Eq.refl Nat (FTN_V2_Four_Pillars.mul 0 d)⟩

def div_zero_staged := N1.atStage 8 div_zero

-- [PROVED | CertMLTT | U(0)] div_trans
def div_trans :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    FTN_V2_Four_Pillars.Divides a b ->
    FTN_V2_Four_Pillars.Divides b c ->
    FTN_V2_Four_Pillars.Divides a c :=
  fun a b c hab hbc =>
    let q1 := (N1.fst hab);
    let e1 := (N1.snd hab);
    let q2 := (N1.fst hbc);
    let e2 := (N1.snd hbc);
    let step1 :=
        (N1.eq_ind Nat (FTN_V2_Four_Pillars.mul q1 a)
          (fun (y : Nat) (_ : N1.Eq Nat (FTN_V2_Four_Pillars.mul q1 a) y) => N1.Eq Nat
            (FTN_V2_Four_Pillars.mul q2 (FTN_V2_Four_Pillars.mul q1 a)) (FTN_V2_Four_Pillars.mul q2 y))
          (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.mul q2 (FTN_V2_Four_Pillars.mul q1 a))) b e1);
    let step2 :=
        (N1.eq_ind Nat (FTN_V2_Four_Pillars.mul q2 b)
          (fun (z : Nat) (_ : N1.Eq Nat (FTN_V2_Four_Pillars.mul q2 b) z) => N1.Eq Nat
            (FTN_V2_Four_Pillars.mul q2 (FTN_V2_Four_Pillars.mul q1 a)) z) step1 c e2);
    ⟨FTN_V2_Four_Pillars.mul q2 q1,
      N1.eq_ind Nat (FTN_V2_Four_Pillars.mul q2 (FTN_V2_Four_Pillars.mul q1 a))
          (fun (y : Nat)
            (_ : N1.Eq Nat (FTN_V2_Four_Pillars.mul q2 (FTN_V2_Four_Pillars.mul q1 a)) y) => N1.Eq Nat
            (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul q2 q1) a) y)
          (FTN_V2_Four_Pillars.mul_assoc q2 q1 a) c step2⟩

def div_trans_staged := N1.atStage 8 div_trans

def LeNat_nt : Nat -> Nat -> Type 0 :=
  fun m n => N1.Sig Nat (fun (k : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.add k m) n)

def GtOne : Nat -> Type 0 :=
  fun n => FTN_V2_Four_Pillars.LeNat_nt FTN_V2_Four_Pillars.two_nat n

def IsPrime : Nat -> Type 0 :=
  fun p =>
    N1.Pair (FTN_V2_Four_Pillars.GtOne p)
        ((d : Nat) -> FTN_V2_Four_Pillars.Divides d p -> N1.Sum (N1.Eq Nat d FTN_V2_Four_Pillars.one_nat)
          (N1.Eq Nat d p))

-- 4. In FINITE arithmetic (`Nat`), `1 + n != n` for ALL `n : Nat` (no absorption!):
def is_zero : Nat -> Type 0 :=
  fun n =>
    N1.nat_ind (fun (_ : Nat) => Type 0) n N1.Unit
        (fun (nk : Nat) (_ : (fun (_ : Nat) => Type 0) nk) => N1.Empty)

def pred_nat : Nat -> Nat :=
  fun n => N1.nat_ind (fun (_ : Nat) => Nat) n 0 (fun (k : Nat) (_ : (fun (_ : Nat) => Nat) k) => k)

-- [PROVED | CertMLTT | U(0)] succ_inj_sym
def succ_inj_sym : (a : Nat) -> (b : Nat) -> N1.Eq Nat (Nat.succ a) (Nat.succ b) -> N1.Eq Nat a b :=
  fun a b h =>
    N1.eq_ind Nat (Nat.succ a)
        (fun (y : Nat) (_ : N1.Eq Nat (Nat.succ a) y) => N1.Eq Nat a (FTN_V2_Four_Pillars.pred_nat y))
        (@N1.Eq.refl Nat a) (Nat.succ b) h

def succ_inj_sym_staged := N1.atStage 8 succ_inj_sym

-- [PROVED | CertMLTT | U(0)] finite_no_self_succ
def finite_no_self_succ : (n : Nat) -> FTN_V2_Four_Pillars.Not.{0} (N1.Eq Nat (Nat.succ n) n) :=
  fun n =>
    N1.nat_ind (fun (k : Nat) => FTN_V2_Four_Pillars.Not.{0} (N1.Eq Nat (Nat.succ k) k)) n
        (fun (h0 : N1.Eq Nat 1 0) => N1.eq_ind Nat 0
          (fun (y : Nat) (_ : N1.Eq Nat 0 y) => FTN_V2_Four_Pillars.is_zero y) N1.Unit.tt 1
          (N1.eq_ind Nat 1 (fun (z : Nat) (_ : N1.Eq Nat 1 z) => N1.Eq Nat z 1) (@N1.Eq.refl Nat 1) 0 h0))
        (fun (k : Nat) (ih : (fun (k1 : Nat) => FTN_V2_Four_Pillars.Not.{0} (N1.Eq Nat (Nat.succ k1) k1)) k)
          (hsk : N1.Eq Nat (Nat.succ (Nat.succ k)) (Nat.succ k)) => ih
          (FTN_V2_Four_Pillars.succ_inj_sym (Nat.succ k) k hsk))

def finite_no_self_succ_staged := N1.atStage 8 finite_no_self_succ

def E : Nat -> Nat -> Type 0 :=
  fun a b => N1.Eq Nat a b

def sym : (a : Nat) -> (b : Nat) -> FTN_V2_Four_Pillars.E a b -> FTN_V2_Four_Pillars.E b a :=
  fun a b h =>
    N1.eq_ind Nat a (fun (x : Nat) (_ : N1.Eq Nat a x) => FTN_V2_Four_Pillars.E x a) (@N1.Eq.refl Nat a) b h

def trans :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    FTN_V2_Four_Pillars.E a b ->
    FTN_V2_Four_Pillars.E b c ->
    FTN_V2_Four_Pillars.E a c :=
  fun a b c h k =>
    N1.eq_ind Nat b (fun (x : Nat) (_ : N1.Eq Nat b x) => FTN_V2_Four_Pillars.E a x) h c k

def cong :
    (f : Nat -> Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    FTN_V2_Four_Pillars.E a b ->
    FTN_V2_Four_Pillars.E (f a) (f b) :=
  fun f a b h =>
    N1.eq_ind Nat a (fun (x : Nat) (_ : N1.Eq Nat a x) => FTN_V2_Four_Pillars.E (f a) (f x))
        (@N1.Eq.refl Nat (f a)) b h

def zero_ne_succ : (n : Nat) -> FTN_V2_Four_Pillars.E 0 (Nat.succ n) -> N1.Empty :=
  fun n h =>
    N1.eq_ind Nat 0 (fun (x : Nat) (_ : N1.Eq Nat 0 x) => FTN_V2_Four_Pillars.is_zero x) N1.Unit.tt
        (Nat.succ n) h

-- [PROVED | CertMLTT | U(0)] add_cancel_l
def add_cancel_l :
    (c : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add c a) (FTN_V2_Four_Pillars.add c b) ->
    FTN_V2_Four_Pillars.E a b :=
  fun c a b =>
    N1.nat_ind
        (fun (k : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add k a)
          (FTN_V2_Four_Pillars.add k b) -> FTN_V2_Four_Pillars.E a b) c
        (fun (h : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add 0 a) (FTN_V2_Four_Pillars.add 0 b)) => h)
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add k1 a)
              (FTN_V2_Four_Pillars.add k1 b) -> FTN_V2_Four_Pillars.E a b) k)
          (h : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add (Nat.succ k) a)
            (FTN_V2_Four_Pillars.add (Nat.succ k) b)) => ih
          (FTN_V2_Four_Pillars.succ_inj_sym (FTN_V2_Four_Pillars.add k a) (FTN_V2_Four_Pillars.add k b) h))

def add_cancel_l_staged := N1.atStage 8 add_cancel_l

-- [PROVED | CertMLTT | U(0)] add_comm
def add_comm :
    (a : Nat) ->
    (b : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add a b) (FTN_V2_Four_Pillars.add b a) :=
  fun a b =>
    N1.nat_ind
        (fun (k : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add k b) (FTN_V2_Four_Pillars.add b k)) a
        (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.add b 0) b (FTN_V2_Four_Pillars.add_zero_r b))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add k1 b)
              (FTN_V2_Four_Pillars.add b k1)) k) => FTN_V2_Four_Pillars.trans
          (Nat.succ (FTN_V2_Four_Pillars.add k b)) (Nat.succ (FTN_V2_Four_Pillars.add b k))
          (FTN_V2_Four_Pillars.add b (Nat.succ k))
          (FTN_V2_Four_Pillars.cong (fun (x : Nat) => Nat.succ x) (FTN_V2_Four_Pillars.add k b)
            (FTN_V2_Four_Pillars.add b k) ih)
          (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.add b (Nat.succ k))
            (Nat.succ (FTN_V2_Four_Pillars.add b k)) (FTN_V2_Four_Pillars.add_succ_r b k)))

def add_comm_staged := N1.atStage 8 add_comm

-- [PROVED | CertMLTT | U(0)] prime_non_degeneracy
def prime_non_degeneracy :
    (p : Nat) ->
    FTN_V2_Four_Pillars.IsPrime p ->
    N1.Pair (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E p 0))
        (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E p FTN_V2_Four_Pillars.one_nat)) :=
  fun p prime =>
    let k := (N1.fst (N1.fst prime));
    let h :=
        (FTN_V2_Four_Pillars.trans p (FTN_V2_Four_Pillars.add k FTN_V2_Four_Pillars.two_nat)
          (Nat.succ (Nat.succ k))
          (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.add k FTN_V2_Four_Pillars.two_nat) p
            (N1.snd (N1.fst prime))) (FTN_V2_Four_Pillars.add_comm k FTN_V2_Four_Pillars.two_nat));
    ⟨fun e =>
        FTN_V2_Four_Pillars.zero_ne_succ (Nat.succ k)
            (FTN_V2_Four_Pillars.trans 0 p (Nat.succ (Nat.succ k)) (FTN_V2_Four_Pillars.sym p 0 e) h),
      fun e =>
        FTN_V2_Four_Pillars.zero_ne_succ k
            (FTN_V2_Four_Pillars.succ_inj_sym 0 (Nat.succ k)
              (FTN_V2_Four_Pillars.trans FTN_V2_Four_Pillars.one_nat p (Nat.succ (Nat.succ k))
                (FTN_V2_Four_Pillars.sym p FTN_V2_Four_Pillars.one_nat e) h))⟩

def prime_non_degeneracy_staged := N1.atStage 8 prime_non_degeneracy

-- [PROVED | CertMLTT | U(0)] mul_zero_r
def mul_zero_r : (a : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul a 0) 0 :=
  fun a =>
    N1.nat_ind (fun (k : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul k 0) 0) a
        (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.mul 0 0))
        (fun (nk : Nat)
          (ih : (fun (k : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul k 0) 0) nk) => ih)

def mul_zero_r_staged := N1.atStage 8 mul_zero_r

-- [PROVED | CertMLTT | U(0)] add_swap
def add_swap :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add a (FTN_V2_Four_Pillars.add b c))
        (FTN_V2_Four_Pillars.add b (FTN_V2_Four_Pillars.add a c)) :=
  fun a b c =>
    FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add a (FTN_V2_Four_Pillars.add b c))
        (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add a b) c)
        (FTN_V2_Four_Pillars.add b (FTN_V2_Four_Pillars.add a c))
        (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add a b) c)
          (FTN_V2_Four_Pillars.add a (FTN_V2_Four_Pillars.add b c)) (FTN_V2_Four_Pillars.add_assoc a b c))
        (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add a b) c)
          (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add b a) c)
          (FTN_V2_Four_Pillars.add b (FTN_V2_Four_Pillars.add a c))
          (FTN_V2_Four_Pillars.cong (fun (x : Nat) => FTN_V2_Four_Pillars.add x c)
            (FTN_V2_Four_Pillars.add a b) (FTN_V2_Four_Pillars.add b a) (FTN_V2_Four_Pillars.add_comm a b))
          (FTN_V2_Four_Pillars.add_assoc b a c))

def add_swap_staged := N1.atStage 8 add_swap

-- [PROVED | CertMLTT | U(0)] mul_succ_r
def mul_succ_r :
    (a : Nat) ->
    (b : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul a (Nat.succ b))
        (FTN_V2_Four_Pillars.add a (FTN_V2_Four_Pillars.mul a b)) :=
  fun a b =>
    N1.nat_ind
        (fun (k : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul k (Nat.succ b))
          (FTN_V2_Four_Pillars.add k (FTN_V2_Four_Pillars.mul k b))) a
        (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.mul 0 (Nat.succ b)))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul k1 (Nat.succ b))
              (FTN_V2_Four_Pillars.add k1 (FTN_V2_Four_Pillars.mul k1 b))) k) => FTN_V2_Four_Pillars.cong
          (fun (t : Nat) => Nat.succ t) (FTN_V2_Four_Pillars.add b (FTN_V2_Four_Pillars.mul k (Nat.succ b)))
          (FTN_V2_Four_Pillars.add k (FTN_V2_Four_Pillars.add b (FTN_V2_Four_Pillars.mul k b)))
          (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add b (FTN_V2_Four_Pillars.mul k (Nat.succ b)))
            (FTN_V2_Four_Pillars.add b (FTN_V2_Four_Pillars.add k (FTN_V2_Four_Pillars.mul k b)))
            (FTN_V2_Four_Pillars.add k (FTN_V2_Four_Pillars.add b (FTN_V2_Four_Pillars.mul k b)))
            (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.add b t)
              (FTN_V2_Four_Pillars.mul k (Nat.succ b))
              (FTN_V2_Four_Pillars.add k (FTN_V2_Four_Pillars.mul k b)) ih)
            (FTN_V2_Four_Pillars.add_swap b k (FTN_V2_Four_Pillars.mul k b))))

def mul_succ_r_staged := N1.atStage 8 mul_succ_r

-- [PROVED | CertMLTT | U(0)] mul_comm
def mul_comm :
    (a : Nat) ->
    (b : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul a b) (FTN_V2_Four_Pillars.mul b a) :=
  fun a b =>
    N1.nat_ind
        (fun (k : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul k b) (FTN_V2_Four_Pillars.mul b k)) a
        (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.mul b 0) 0 (FTN_V2_Four_Pillars.mul_zero_r b))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul k1 b)
              (FTN_V2_Four_Pillars.mul b k1)) k) => FTN_V2_Four_Pillars.trans
          (FTN_V2_Four_Pillars.add b (FTN_V2_Four_Pillars.mul k b))
          (FTN_V2_Four_Pillars.add b (FTN_V2_Four_Pillars.mul b k)) (FTN_V2_Four_Pillars.mul b (Nat.succ k))
          (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.add b t)
            (FTN_V2_Four_Pillars.mul k b) (FTN_V2_Four_Pillars.mul b k) ih)
          (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.mul b (Nat.succ k))
            (FTN_V2_Four_Pillars.add b (FTN_V2_Four_Pillars.mul b k)) (FTN_V2_Four_Pillars.mul_succ_r b k)))

def mul_comm_staged := N1.atStage 8 mul_comm

-- [PROVED | CertMLTT | U(0)] mul_cancel_r_pos
-- Cancel a strictly positive multiplier by stripping a copy from each successor.
def mul_cancel_r_pos :
    (c : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul a (Nat.succ c)) (FTN_V2_Four_Pillars.mul b (Nat.succ c)) ->
    FTN_V2_Four_Pillars.E a b :=
  fun c a =>
    N1.nat_ind
        (fun (k : Nat) => (b : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul k (Nat.succ c))
          (FTN_V2_Four_Pillars.mul b (Nat.succ c)) -> FTN_V2_Four_Pillars.E k b) a
        (fun (b : Nat) => N1.nat_ind
          (fun (j : Nat) => FTN_V2_Four_Pillars.E 0
            (FTN_V2_Four_Pillars.mul j (Nat.succ c)) -> FTN_V2_Four_Pillars.E 0 j) b
          (fun (_ : FTN_V2_Four_Pillars.E 0 (FTN_V2_Four_Pillars.mul 0 (Nat.succ c))) => @N1.Eq.refl Nat 0)
          (fun (j : Nat)
            (_ :
              (fun (j1 : Nat) => FTN_V2_Four_Pillars.E 0
                (FTN_V2_Four_Pillars.mul j1 (Nat.succ c)) -> FTN_V2_Four_Pillars.E 0 j1) j)
            (h : FTN_V2_Four_Pillars.E 0 (FTN_V2_Four_Pillars.mul (Nat.succ j) (Nat.succ c))) => N1.empty_elim
            (FTN_V2_Four_Pillars.E 0 (Nat.succ j))
            (FTN_V2_Four_Pillars.zero_ne_succ
              (FTN_V2_Four_Pillars.add c (FTN_V2_Four_Pillars.mul j (Nat.succ c))) h)))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => (b : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul k1 (Nat.succ c))
              (FTN_V2_Four_Pillars.mul b (Nat.succ c)) -> FTN_V2_Four_Pillars.E k1 b) k)
          (b : Nat) => N1.nat_ind
          (fun (j : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (Nat.succ k) (Nat.succ c))
            (FTN_V2_Four_Pillars.mul j (Nat.succ c)) -> FTN_V2_Four_Pillars.E (Nat.succ k) j) b
          (fun
            (h : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (Nat.succ k) (Nat.succ c))
              (FTN_V2_Four_Pillars.mul 0 (Nat.succ c))) => N1.empty_elim (FTN_V2_Four_Pillars.E (Nat.succ k) 0)
            (FTN_V2_Four_Pillars.zero_ne_succ
              (FTN_V2_Four_Pillars.add c (FTN_V2_Four_Pillars.mul k (Nat.succ c)))
              (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.mul (Nat.succ k) (Nat.succ c)) 0 h)))
          (fun (j : Nat)
            (_ :
              (fun (j1 : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (Nat.succ k) (Nat.succ c))
                (FTN_V2_Four_Pillars.mul j1 (Nat.succ c)) -> FTN_V2_Four_Pillars.E (Nat.succ k) j1) j)
            (h : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (Nat.succ k) (Nat.succ c))
              (FTN_V2_Four_Pillars.mul (Nat.succ j) (Nat.succ c))) => FTN_V2_Four_Pillars.cong
            (fun (x : Nat) => Nat.succ x) k j
            (ih j
              (FTN_V2_Four_Pillars.add_cancel_l (Nat.succ c) (FTN_V2_Four_Pillars.mul k (Nat.succ c))
                (FTN_V2_Four_Pillars.mul j (Nat.succ c)) h))))

def mul_cancel_r_pos_staged := N1.atStage 8 mul_cancel_r_pos

-- [PROVED | CertMLTT | U(0)] mul_cancel_l
def mul_cancel_l :
    (c : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (Nat.succ c) a) (FTN_V2_Four_Pillars.mul (Nat.succ c) b) ->
    FTN_V2_Four_Pillars.E a b :=
  fun c a b h =>
    FTN_V2_Four_Pillars.mul_cancel_r_pos c a b
        (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul a (Nat.succ c))
          (FTN_V2_Four_Pillars.mul (Nat.succ c) a) (FTN_V2_Four_Pillars.mul b (Nat.succ c))
          (FTN_V2_Four_Pillars.mul_comm a (Nat.succ c))
          (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul (Nat.succ c) a)
            (FTN_V2_Four_Pillars.mul (Nat.succ c) b) (FTN_V2_Four_Pillars.mul b (Nat.succ c)) h
            (FTN_V2_Four_Pillars.mul_comm (Nat.succ c) b)))

def mul_cancel_l_staged := N1.atStage 8 mul_cancel_l

def CayleyAdd : Nat -> Nat -> Nat :=
  FTN_V2_Four_Pillars.add

def CayleyMul : Nat -> Nat -> Nat :=
  FTN_V2_Four_Pillars.mul

-- [PROVED | CertMLTT | U(0)] cayley_add_reflect
def cayley_add_reflect :
    (a : Nat) ->
    (b : Nat) ->
    ((x : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.CayleyAdd a x)
          (FTN_V2_Four_Pillars.CayleyAdd b x)) ->
    FTN_V2_Four_Pillars.E a b :=
  fun a b h =>
    FTN_V2_Four_Pillars.trans a (FTN_V2_Four_Pillars.add a 0) b
        (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.add a 0) a (FTN_V2_Four_Pillars.add_zero_r a))
        (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add a 0) (FTN_V2_Four_Pillars.add b 0) b (h 0)
          (FTN_V2_Four_Pillars.add_zero_r b))

def cayley_add_reflect_staged := N1.atStage 8 cayley_add_reflect

-- [PROVED | CertMLTT | U(0)] cayley_mul_reflect
def cayley_mul_reflect :
    (a : Nat) ->
    (b : Nat) ->
    ((x : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.CayleyMul a x)
          (FTN_V2_Four_Pillars.CayleyMul b x)) ->
    FTN_V2_Four_Pillars.E a b :=
  fun a b h =>
    FTN_V2_Four_Pillars.trans a (FTN_V2_Four_Pillars.mul a FTN_V2_Four_Pillars.one_nat) b
        (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.mul a FTN_V2_Four_Pillars.one_nat) a
          (FTN_V2_Four_Pillars.mul_one_r a))
        (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul a FTN_V2_Four_Pillars.one_nat)
          (FTN_V2_Four_Pillars.mul b FTN_V2_Four_Pillars.one_nat) b (h FTN_V2_Four_Pillars.one_nat)
          (FTN_V2_Four_Pillars.mul_one_r b))

def cayley_mul_reflect_staged := N1.atStage 8 cayley_mul_reflect

def Division : Nat -> Nat -> Type 0 :=
  fun a d =>
    N1.Sig Nat
        (fun (q : Nat) => N1.Sig Nat
          (fun (r : Nat) => N1.Sig Nat
            (fun (gap : Nat) => N1.Pair
              (FTN_V2_Four_Pillars.E a (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q (Nat.succ d)) r))
              (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add r gap) d))))

-- [PROVED | CertMLTT | U(0)] division_step
-- Increment the remainder until the gap reaches zero, then increment the quotient.
def division_step :
    (a : Nat) ->
    (d : Nat) ->
    (q : Nat) ->
    (r : Nat) ->
    (gap : Nat) ->
    FTN_V2_Four_Pillars.E a (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q (Nat.succ d)) r) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add r gap) d ->
    FTN_V2_Four_Pillars.Division (Nat.succ a) d :=
  fun a d q r gap h =>
    let m := (FTN_V2_Four_Pillars.mul q (Nat.succ d));
    N1.nat_ind
        (fun (k : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add r k) d -> FTN_V2_Four_Pillars.Division
          (Nat.succ a) d) gap
        (fun (bound : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add r 0) d) => let rd :=
          (FTN_V2_Four_Pillars.trans r (FTN_V2_Four_Pillars.add r 0) d
            (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.add r 0) r (FTN_V2_Four_Pillars.add_zero_r r))
            bound); let ar :=
          (FTN_V2_Four_Pillars.trans a (FTN_V2_Four_Pillars.add m r) (FTN_V2_Four_Pillars.add d m) h
            (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add m r) (FTN_V2_Four_Pillars.add r m)
              (FTN_V2_Four_Pillars.add d m) (FTN_V2_Four_Pillars.add_comm m r)
              (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.add t m) r d rd))); @N1.Sig.mk
          Nat
          (fun (q1 : Nat) => N1.Sig Nat
            (fun (r1 : Nat) => N1.Sig Nat
              (fun (gap1 : Nat) => N1.Pair
                (FTN_V2_Four_Pillars.E (Nat.succ a)
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q1 (Nat.succ d)) r1))
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add r1 gap1) d)))) (Nat.succ q)
          (@N1.Sig.mk Nat
            (fun (r1 : Nat) => N1.Sig Nat
              (fun (gap1 : Nat) => N1.Pair
                (FTN_V2_Four_Pillars.E (Nat.succ a)
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (Nat.succ q) (Nat.succ d)) r1))
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add r1 gap1) d))) 0
            (@N1.Sig.mk Nat
              (fun (gap1 : Nat) => N1.Pair
                (FTN_V2_Four_Pillars.E (Nat.succ a)
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (Nat.succ q) (Nat.succ d)) 0))
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add 0 gap1) d)) d
              (@N1.Sig.mk
                (FTN_V2_Four_Pillars.E (Nat.succ a)
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (Nat.succ q) (Nat.succ d)) 0))
                (fun
                  (_ : FTN_V2_Four_Pillars.E (Nat.succ a)
                    (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (Nat.succ q) (Nat.succ d)) 0)) =>
                  FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add 0 d) d)
                (FTN_V2_Four_Pillars.trans (Nat.succ a) (FTN_V2_Four_Pillars.mul (Nat.succ q) (Nat.succ d))
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (Nat.succ q) (Nat.succ d)) 0)
                  (FTN_V2_Four_Pillars.cong (fun (t : Nat) => Nat.succ t) a (FTN_V2_Four_Pillars.add d m) ar)
                  (FTN_V2_Four_Pillars.sym
                    (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (Nat.succ q) (Nat.succ d)) 0)
                    (FTN_V2_Four_Pillars.mul (Nat.succ q) (Nat.succ d))
                    (FTN_V2_Four_Pillars.add_zero_r (FTN_V2_Four_Pillars.mul (Nat.succ q) (Nat.succ d)))))
                (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.add 0 d))))))
        (fun (k : Nat)
          (_ :
            (fun (k1 : Nat) => FTN_V2_Four_Pillars.E
              (FTN_V2_Four_Pillars.add r k1) d -> FTN_V2_Four_Pillars.Division (Nat.succ a) d) k)
          (bound : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add r (Nat.succ k)) d) => @N1.Sig.mk Nat
          (fun (q1 : Nat) => N1.Sig Nat
            (fun (r1 : Nat) => N1.Sig Nat
              (fun (gap1 : Nat) => N1.Pair
                (FTN_V2_Four_Pillars.E (Nat.succ a)
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q1 (Nat.succ d)) r1))
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add r1 gap1) d)))) q
          (@N1.Sig.mk Nat
            (fun (r1 : Nat) => N1.Sig Nat
              (fun (gap1 : Nat) => N1.Pair
                (FTN_V2_Four_Pillars.E (Nat.succ a)
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q (Nat.succ d)) r1))
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add r1 gap1) d))) (Nat.succ r)
            (@N1.Sig.mk Nat
              (fun (gap1 : Nat) => N1.Pair
                (FTN_V2_Four_Pillars.E (Nat.succ a)
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q (Nat.succ d)) (Nat.succ r)))
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add (Nat.succ r) gap1) d)) k
              (@N1.Sig.mk
                (FTN_V2_Four_Pillars.E (Nat.succ a)
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q (Nat.succ d)) (Nat.succ r)))
                (fun
                  (_ : FTN_V2_Four_Pillars.E (Nat.succ a)
                    (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q (Nat.succ d)) (Nat.succ r))) =>
                  FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add (Nat.succ r) k) d)
                (FTN_V2_Four_Pillars.trans (Nat.succ a) (Nat.succ (FTN_V2_Four_Pillars.add m r))
                  (FTN_V2_Four_Pillars.add m (Nat.succ r))
                  (FTN_V2_Four_Pillars.cong (fun (t : Nat) => Nat.succ t) a (FTN_V2_Four_Pillars.add m r) h)
                  (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.add m (Nat.succ r))
                    (Nat.succ (FTN_V2_Four_Pillars.add m r)) (FTN_V2_Four_Pillars.add_succ_r m r)))
                (FTN_V2_Four_Pillars.trans (Nat.succ (FTN_V2_Four_Pillars.add r k))
                  (FTN_V2_Four_Pillars.add r (Nat.succ k)) d
                  (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.add r (Nat.succ k))
                    (Nat.succ (FTN_V2_Four_Pillars.add r k)) (FTN_V2_Four_Pillars.add_succ_r r k)) bound)))))

def division_step_staged := N1.atStage 8 division_step

-- [PROVED | CertMLTT | U(0)] euclid_div
def euclid_div : (a : Nat) -> (d : Nat) -> FTN_V2_Four_Pillars.Division a d :=
  fun a d =>
    N1.nat_ind (fun (k : Nat) => FTN_V2_Four_Pillars.Division k d) a
        (@N1.Sig.mk Nat
          (fun (q : Nat) => N1.Sig Nat
            (fun (r : Nat) => N1.Sig Nat
              (fun (gap : Nat) => N1.Pair
                (FTN_V2_Four_Pillars.E 0 (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q (Nat.succ d)) r))
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add r gap) d)))) 0
          (@N1.Sig.mk Nat
            (fun (r : Nat) => N1.Sig Nat
              (fun (gap : Nat) => N1.Pair
                (FTN_V2_Four_Pillars.E 0 (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul 0 (Nat.succ d)) r))
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add r gap) d))) 0
            (@N1.Sig.mk Nat
              (fun (gap : Nat) => N1.Pair
                (FTN_V2_Four_Pillars.E 0 (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul 0 (Nat.succ d)) 0))
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add 0 gap) d)) d
              (@N1.Sig.mk
                (FTN_V2_Four_Pillars.E 0 (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul 0 (Nat.succ d)) 0))
                (fun
                  (_ : FTN_V2_Four_Pillars.E 0
                    (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul 0 (Nat.succ d)) 0)) =>
                  FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add 0 d) d) (@N1.Eq.refl Nat 0)
                (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.add 0 d))))))
        (fun (k : Nat)
          (ih : (fun (k1 : Nat) => FTN_V2_Four_Pillars.Division k1 d) k) => FTN_V2_Four_Pillars.division_step k
          d (N1.fst ih) (N1.fst (N1.snd ih)) (N1.fst (N1.snd (N1.snd ih)))
          (N1.fst (N1.snd (N1.snd (N1.snd ih)))) (N1.snd (N1.snd (N1.snd (N1.snd ih)))))

def euclid_div_staged := N1.atStage 8 euclid_div

-- LE(i,n) exhibits a gap g with g + i = n. LT exhibits a positive gap.
def LE : Nat -> Nat -> Type 0 :=
  FTN_V2_Four_Pillars.LeNat_nt

def LT : Nat -> Nat -> Type 0 :=
  fun i n =>
    N1.Sig Nat (fun (g : Nat) => FTN_V2_Four_Pillars.E (Nat.succ (FTN_V2_Four_Pillars.add g i)) n)

def Dec : Type 0 -> Type 0 :=
  fun P => N1.Sum P (FTN_V2_Four_Pillars.Not0 P)

def split_le :
    (i : Nat) ->
    (n : Nat) ->
    FTN_V2_Four_Pillars.LE i n ->
    N1.Sum (FTN_V2_Four_Pillars.E i n) (FTN_V2_Four_Pillars.LT i n) :=
  fun i n h =>
    (N1.nat_ind
          (fun (k : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add k i) n -> N1.Sum
            (FTN_V2_Four_Pillars.E i n) (FTN_V2_Four_Pillars.LT i n)) (N1.fst h)
          (fun (e : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add 0 i) n) => @N1.Sum.inl
            (FTN_V2_Four_Pillars.E i n) (FTN_V2_Four_Pillars.LT i n) e)
          (fun (k : Nat)
            (_ :
              (fun (k1 : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add k1 i) n -> N1.Sum
                (FTN_V2_Four_Pillars.E i n) (FTN_V2_Four_Pillars.LT i n)) k)
            (e : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add (Nat.succ k) i) n) => @N1.Sum.inr
            (FTN_V2_Four_Pillars.E i n) (FTN_V2_Four_Pillars.LT i n)
            (@N1.Sig.mk Nat
              (fun (g : Nat) => FTN_V2_Four_Pillars.E (Nat.succ (FTN_V2_Four_Pillars.add g i)) n) k e)))
        (N1.snd h)

def lt_succ_le : (i : Nat) -> (n : Nat) -> FTN_V2_Four_Pillars.LT i
    (Nat.succ n) -> FTN_V2_Four_Pillars.LE i n :=
  fun i n h =>
    ⟨N1.fst h, FTN_V2_Four_Pillars.succ_inj_sym (FTN_V2_Four_Pillars.add (N1.fst h) i) n (N1.snd h)⟩

def le_step : (i : Nat) -> (n : Nat) -> FTN_V2_Four_Pillars.LE i n -> FTN_V2_Four_Pillars.LE i (Nat.succ n) :=
  fun i n h =>
    ⟨Nat.succ (N1.fst h),
      FTN_V2_Four_Pillars.cong (fun (t : Nat) => Nat.succ t) (FTN_V2_Four_Pillars.add (N1.fst h) i) n
          (N1.snd h)⟩

def le_refl : (i : Nat) -> FTN_V2_Four_Pillars.LE i i :=
  fun i => ⟨0, @N1.Eq.refl Nat (FTN_V2_Four_Pillars.add 0 i)⟩

def lt_zero : (i : Nat) -> FTN_V2_Four_Pillars.LT i 0 -> N1.Empty :=
  fun i h =>
    FTN_V2_Four_Pillars.zero_ne_succ (FTN_V2_Four_Pillars.add (N1.fst h) i)
        (FTN_V2_Four_Pillars.sym (Nat.succ (FTN_V2_Four_Pillars.add (N1.fst h) i)) 0 (N1.snd h))

-- build(n) can query previously built values at every strictly smaller argument.
def strong_ind :
    (P : Nat -> Type 0) ->
    ((n : Nat) -> ((i : Nat) -> FTN_V2_Four_Pillars.LT i n -> P i) -> P n) ->
    (n : Nat) ->
    P n :=
  fun P build n =>
    let table :=
        (N1.nat_ind (fun (k : Nat) => (i : Nat) -> FTN_V2_Four_Pillars.LT i k -> P i) (Nat.succ n)
          (fun (i : Nat) (h : FTN_V2_Four_Pillars.LT i 0) => N1.empty_elim (P i)
            (FTN_V2_Four_Pillars.lt_zero i h))
          (fun (k : Nat) (ih : (fun (k1 : Nat) => (i : Nat) -> FTN_V2_Four_Pillars.LT i k1 -> P i) k) (i : Nat)
            (h : FTN_V2_Four_Pillars.LT i (Nat.succ k)) => @N1.sum_ind (FTN_V2_Four_Pillars.E i k)
            (FTN_V2_Four_Pillars.LT i k)
            (fun (_ : N1.Sum (FTN_V2_Four_Pillars.E i k) (FTN_V2_Four_Pillars.LT i k)) => P i)
            (FTN_V2_Four_Pillars.split_le i k (FTN_V2_Four_Pillars.lt_succ_le i k h))
            (fun (e : FTN_V2_Four_Pillars.E i k) => N1.eq_ind Nat k (fun (t : Nat) (_ : N1.Eq Nat k t) => P t)
              (build k ih) i (FTN_V2_Four_Pillars.sym i k e))
            (fun (l : FTN_V2_Four_Pillars.LT i k) => ih i l)));
    table n
        (@N1.Sig.mk Nat
          (fun (g : Nat) => FTN_V2_Four_Pillars.E (Nat.succ (FTN_V2_Four_Pillars.add g n)) (Nat.succ n)) 0
          (@N1.Eq.refl Nat (Nat.succ (FTN_V2_Four_Pillars.add 0 n))))

def Least : (Nat -> Type 0) -> Nat -> Type 0 :=
  fun P n =>
    N1.Sig Nat
        (fun (i : Nat) => N1.Pair (FTN_V2_Four_Pillars.LE i n)
          (N1.Pair (P i) ((j : Nat) -> FTN_V2_Four_Pillars.LT j i -> FTN_V2_Four_Pillars.Not0 (P j))))

def Missing : (Nat -> Type 0) -> Nat -> Type 0 :=
  fun P n => (i : Nat) -> FTN_V2_Four_Pillars.LE i n -> FTN_V2_Four_Pillars.Not0 (P i)

def Scan : (Nat -> Type 0) -> Nat -> Type 0 :=
  fun P n => N1.Sum (FTN_V2_Four_Pillars.Least P n) (FTN_V2_Four_Pillars.Missing P n)

-- [PROVED | CertMLTT | U(1)] bounded_minimum
def bounded_minimum :
    (P : Nat -> Type 0) ->
    ((i : Nat) -> FTN_V2_Four_Pillars.Dec (P i)) ->
    (n : Nat) ->
    FTN_V2_Four_Pillars.Scan P n :=
  fun P dec n =>
    N1.nat_ind (fun (k : Nat) => FTN_V2_Four_Pillars.Scan P k) n
        (@N1.sum_ind (P 0) (FTN_V2_Four_Pillars.Not0 (P 0))
          (fun (_ : N1.Sum (P 0) (FTN_V2_Four_Pillars.Not0 (P 0))) => FTN_V2_Four_Pillars.Scan P 0) (dec 0)
          (fun (hit : P 0) => @N1.Sum.inl (FTN_V2_Four_Pillars.Least P 0) (FTN_V2_Four_Pillars.Missing P 0)
            (@N1.Sig.mk Nat
              (fun (i : Nat) => N1.Pair (FTN_V2_Four_Pillars.LE i 0)
                (N1.Pair (P i) ((j : Nat) -> FTN_V2_Four_Pillars.LT j i -> FTN_V2_Four_Pillars.Not0 (P j)))) 0
              (@N1.Sig.mk (FTN_V2_Four_Pillars.LE 0 0)
                (fun (_ : FTN_V2_Four_Pillars.LE 0 0) => N1.Pair (P 0)
                  ((j : Nat) -> FTN_V2_Four_Pillars.LT j 0 -> FTN_V2_Four_Pillars.Not0 (P j)))
                (FTN_V2_Four_Pillars.le_refl 0)
                (@N1.Sig.mk (P 0)
                  (fun (_ : P 0) => (j : Nat) -> FTN_V2_Four_Pillars.LT j 0 -> FTN_V2_Four_Pillars.Not0 (P j))
                  hit
                  (fun (j : Nat) (l : FTN_V2_Four_Pillars.LT j 0)
                    (_ : P j) => FTN_V2_Four_Pillars.lt_zero j l)))))
          (fun (miss : FTN_V2_Four_Pillars.Not0 (P 0)) => @N1.Sum.inr (FTN_V2_Four_Pillars.Least P 0)
            (FTN_V2_Four_Pillars.Missing P 0)
            (fun (i : Nat) (h : FTN_V2_Four_Pillars.LE i 0) (p : P i) => @N1.sum_ind
              (FTN_V2_Four_Pillars.E i 0) (FTN_V2_Four_Pillars.LT i 0)
              (fun (_ : N1.Sum (FTN_V2_Four_Pillars.E i 0) (FTN_V2_Four_Pillars.LT i 0)) => N1.Empty)
              (FTN_V2_Four_Pillars.split_le i 0 h)
              (fun (e : FTN_V2_Four_Pillars.E i 0) => miss
                (N1.eq_ind Nat i (fun (t : Nat) (_ : N1.Eq Nat i t) => P t) p 0 e))
              (fun (l : FTN_V2_Four_Pillars.LT i 0) => FTN_V2_Four_Pillars.lt_zero i l))))
        (fun (k : Nat) (ih : (fun (k1 : Nat) => FTN_V2_Four_Pillars.Scan P k1) k) => @N1.sum_ind
          (FTN_V2_Four_Pillars.Least P k) (FTN_V2_Four_Pillars.Missing P k)
          (fun
            (_ : N1.Sum (FTN_V2_Four_Pillars.Least P k) (FTN_V2_Four_Pillars.Missing P k)) =>
            FTN_V2_Four_Pillars.Scan P (Nat.succ k)) ih
          (fun (hit : FTN_V2_Four_Pillars.Least P k) => @N1.Sum.inl (FTN_V2_Four_Pillars.Least P (Nat.succ k))
            (FTN_V2_Four_Pillars.Missing P (Nat.succ k))
            (@N1.Sig.mk Nat
              (fun (i : Nat) => N1.Pair (FTN_V2_Four_Pillars.LE i (Nat.succ k))
                (N1.Pair (P i) ((j : Nat) -> FTN_V2_Four_Pillars.LT j i -> FTN_V2_Four_Pillars.Not0 (P j))))
              (N1.fst hit)
              (@N1.Sig.mk (FTN_V2_Four_Pillars.LE (N1.fst hit) (Nat.succ k))
                (fun (_ : FTN_V2_Four_Pillars.LE (N1.fst hit) (Nat.succ k)) => N1.Pair (P (N1.fst hit))
                  ((j : Nat) -> FTN_V2_Four_Pillars.LT j (N1.fst hit) -> FTN_V2_Four_Pillars.Not0 (P j)))
                (FTN_V2_Four_Pillars.le_step (N1.fst hit) k (N1.fst (N1.snd hit))) (N1.snd (N1.snd hit)))))
          (fun (miss : FTN_V2_Four_Pillars.Missing P k) => @N1.sum_ind (P (Nat.succ k))
            (FTN_V2_Four_Pillars.Not0 (P (Nat.succ k)))
            (fun
              (_ : N1.Sum (P (Nat.succ k)) (FTN_V2_Four_Pillars.Not0 (P (Nat.succ k)))) =>
              FTN_V2_Four_Pillars.Scan P (Nat.succ k)) (dec (Nat.succ k))
            (fun (p : P (Nat.succ k)) => @N1.Sum.inl (FTN_V2_Four_Pillars.Least P (Nat.succ k))
              (FTN_V2_Four_Pillars.Missing P (Nat.succ k))
              (@N1.Sig.mk Nat
                (fun (i : Nat) => N1.Pair (FTN_V2_Four_Pillars.LE i (Nat.succ k))
                  (N1.Pair (P i) ((j : Nat) -> FTN_V2_Four_Pillars.LT j i -> FTN_V2_Four_Pillars.Not0 (P j))))
                (Nat.succ k)
                (@N1.Sig.mk (FTN_V2_Four_Pillars.LE (Nat.succ k) (Nat.succ k))
                  (fun (_ : FTN_V2_Four_Pillars.LE (Nat.succ k) (Nat.succ k)) => N1.Pair (P (Nat.succ k))
                    ((j : Nat) -> FTN_V2_Four_Pillars.LT j (Nat.succ k) -> FTN_V2_Four_Pillars.Not0 (P j)))
                  (FTN_V2_Four_Pillars.le_refl (Nat.succ k))
                  (@N1.Sig.mk (P (Nat.succ k))
                    (fun (_ : P (Nat.succ k)) => (j : Nat) -> FTN_V2_Four_Pillars.LT j
                      (Nat.succ k) -> FTN_V2_Four_Pillars.Not0 (P j)) p
                    (fun (i : Nat) (l : FTN_V2_Four_Pillars.LT i (Nat.succ k)) => miss i
                      (FTN_V2_Four_Pillars.lt_succ_le i k l))))))
            (fun (np : FTN_V2_Four_Pillars.Not0 (P (Nat.succ k))) => @N1.Sum.inr
              (FTN_V2_Four_Pillars.Least P (Nat.succ k)) (FTN_V2_Four_Pillars.Missing P (Nat.succ k))
              (fun (i : Nat) (h : FTN_V2_Four_Pillars.LE i (Nat.succ k)) (p : P i) => @N1.sum_ind
                (FTN_V2_Four_Pillars.E i (Nat.succ k)) (FTN_V2_Four_Pillars.LT i (Nat.succ k))
                (fun
                  (_ : N1.Sum (FTN_V2_Four_Pillars.E i (Nat.succ k)) (FTN_V2_Four_Pillars.LT i (Nat.succ k)))
                  => N1.Empty) (FTN_V2_Four_Pillars.split_le i (Nat.succ k) h)
                (fun (e : FTN_V2_Four_Pillars.E i (Nat.succ k)) => np
                  (N1.eq_ind Nat i (fun (t : Nat) (_ : N1.Eq Nat i t) => P t) p (Nat.succ k) e))
                (fun (l : FTN_V2_Four_Pillars.LT i (Nat.succ k)) => miss i
                  (FTN_V2_Four_Pillars.lt_succ_le i k l) p)))))

def bounded_minimum_staged := N1.atStage 8 bounded_minimum

-- [PROVED | CertMLTT | U(0)] nat_dec
def nat_dec : (a : Nat) -> (b : Nat) -> FTN_V2_Four_Pillars.Dec (FTN_V2_Four_Pillars.E a b) :=
  fun a =>
    N1.nat_ind (fun (k : Nat) => (b : Nat) -> FTN_V2_Four_Pillars.Dec (FTN_V2_Four_Pillars.E k b)) a
        (fun (b : Nat) => N1.nat_ind (fun (j : Nat) => FTN_V2_Four_Pillars.Dec (FTN_V2_Four_Pillars.E 0 j)) b
          (@N1.Sum.inl (FTN_V2_Four_Pillars.E 0 0) (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E 0 0))
            (@N1.Eq.refl Nat 0))
          (fun (j : Nat)
            (_ : (fun (j1 : Nat) => FTN_V2_Four_Pillars.Dec (FTN_V2_Four_Pillars.E 0 j1)) j) => @N1.Sum.inr
            (FTN_V2_Four_Pillars.E 0 (Nat.succ j))
            (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E 0 (Nat.succ j)))
            (FTN_V2_Four_Pillars.zero_ne_succ j)))
        (fun (k : Nat)
          (ih : (fun (k1 : Nat) => (b : Nat) -> FTN_V2_Four_Pillars.Dec (FTN_V2_Four_Pillars.E k1 b)) k)
          (b : Nat) => N1.nat_ind
          (fun (j : Nat) => FTN_V2_Four_Pillars.Dec (FTN_V2_Four_Pillars.E (Nat.succ k) j)) b
          (@N1.Sum.inr (FTN_V2_Four_Pillars.E (Nat.succ k) 0)
            (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E (Nat.succ k) 0))
            (fun (e : FTN_V2_Four_Pillars.E (Nat.succ k) 0) => FTN_V2_Four_Pillars.zero_ne_succ k
              (FTN_V2_Four_Pillars.sym (Nat.succ k) 0 e)))
          (fun (j : Nat)
            (_ : (fun (j1 : Nat) => FTN_V2_Four_Pillars.Dec (FTN_V2_Four_Pillars.E (Nat.succ k) j1)) j) =>
            @N1.sum_ind (FTN_V2_Four_Pillars.E k j) (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E k j))
            (fun
              (_ : N1.Sum (FTN_V2_Four_Pillars.E k j) (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E k j)))
              => FTN_V2_Four_Pillars.Dec (FTN_V2_Four_Pillars.E (Nat.succ k) (Nat.succ j))) (ih j)
            (fun (e : FTN_V2_Four_Pillars.E k j) => @N1.Sum.inl
              (FTN_V2_Four_Pillars.E (Nat.succ k) (Nat.succ j))
              (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E (Nat.succ k) (Nat.succ j)))
              (FTN_V2_Four_Pillars.cong (fun (t : Nat) => Nat.succ t) k j e))
            (fun (ne : FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E k j)) => @N1.Sum.inr
              (FTN_V2_Four_Pillars.E (Nat.succ k) (Nat.succ j))
              (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E (Nat.succ k) (Nat.succ j)))
              (fun (e : FTN_V2_Four_Pillars.E (Nat.succ k) (Nat.succ j)) => ne
                (FTN_V2_Four_Pillars.succ_inj_sym k j e)))))

def nat_dec_staged := N1.atStage 8 nat_dec

def quotient_bound :
    (d : Nat) ->
    (n : Nat) ->
    (q : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q (Nat.succ d)) n ->
    FTN_V2_Four_Pillars.LE q n :=
  fun d n q h =>
    ⟨FTN_V2_Four_Pillars.mul q d,
      FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q d) q)
          (FTN_V2_Four_Pillars.add q (FTN_V2_Four_Pillars.mul q d)) n
          (FTN_V2_Four_Pillars.add_comm (FTN_V2_Four_Pillars.mul q d) q)
          (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add q (FTN_V2_Four_Pillars.mul q d))
            (FTN_V2_Four_Pillars.mul q (Nat.succ d)) n
            (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.mul q (Nat.succ d))
              (FTN_V2_Four_Pillars.add q (FTN_V2_Four_Pillars.mul q d)) (FTN_V2_Four_Pillars.mul_succ_r q d))
            h)⟩

-- [PROVED | CertMLTT | U(0)] dec_divides
def dec_divides : (d : Nat) -> (n : Nat) -> FTN_V2_Four_Pillars.Dec (FTN_V2_Four_Pillars.Divides d n) :=
  fun d n =>
    N1.nat_ind (fun (k : Nat) => FTN_V2_Four_Pillars.Dec (FTN_V2_Four_Pillars.Divides k n)) d
        (@N1.sum_ind (FTN_V2_Four_Pillars.E 0 n) (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E 0 n))
          (fun
            (_ : N1.Sum (FTN_V2_Four_Pillars.E 0 n) (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E 0 n))) =>
            FTN_V2_Four_Pillars.Dec (FTN_V2_Four_Pillars.Divides 0 n)) (FTN_V2_Four_Pillars.nat_dec 0 n)
          (fun (e : FTN_V2_Four_Pillars.E 0 n) => @N1.Sum.inl (FTN_V2_Four_Pillars.Divides 0 n)
            (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.Divides 0 n))
            (@N1.Sig.mk Nat (fun (q : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul q 0) n) 0 e))
          (fun (ne : FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E 0 n)) => @N1.Sum.inr
            (FTN_V2_Four_Pillars.Divides 0 n) (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.Divides 0 n))
            (fun (h : FTN_V2_Four_Pillars.Divides 0 n) => ne
              (FTN_V2_Four_Pillars.trans 0 (FTN_V2_Four_Pillars.mul (N1.fst h) 0) n
                (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.mul (N1.fst h) 0) 0
                  (FTN_V2_Four_Pillars.mul_zero_r (N1.fst h))) (N1.snd h)))))
        (fun (k : Nat)
          (_ : (fun (k1 : Nat) => FTN_V2_Four_Pillars.Dec (FTN_V2_Four_Pillars.Divides k1 n)) k) => @N1.sum_ind
          (FTN_V2_Four_Pillars.Least
            (fun (q : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q (Nat.succ k)) n) n)
          (FTN_V2_Four_Pillars.Missing
            (fun (q : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q (Nat.succ k)) n) n)
          (fun
            (_ : N1.Sum
              (FTN_V2_Four_Pillars.Least
                (fun (q : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q (Nat.succ k)) n) n)
              (FTN_V2_Four_Pillars.Missing
                (fun (q : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q (Nat.succ k)) n) n)) =>
            FTN_V2_Four_Pillars.Dec (FTN_V2_Four_Pillars.Divides (Nat.succ k) n))
          (FTN_V2_Four_Pillars.bounded_minimum
            (fun (q : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q (Nat.succ k)) n)
            (fun (q : Nat) => FTN_V2_Four_Pillars.nat_dec (FTN_V2_Four_Pillars.mul q (Nat.succ k)) n) n)
          (fun
            (hit : FTN_V2_Four_Pillars.Least
              (fun (q : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q (Nat.succ k)) n) n) =>
            @N1.Sum.inl (FTN_V2_Four_Pillars.Divides (Nat.succ k) n)
            (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.Divides (Nat.succ k) n))
            (@N1.Sig.mk Nat (fun (q : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul q (Nat.succ k)) n)
              (N1.fst hit) (N1.fst (N1.snd (N1.snd hit)))))
          (fun
            (miss : FTN_V2_Four_Pillars.Missing
              (fun (q : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q (Nat.succ k)) n) n) =>
            @N1.Sum.inr (FTN_V2_Four_Pillars.Divides (Nat.succ k) n)
            (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.Divides (Nat.succ k) n))
            (fun (h : FTN_V2_Four_Pillars.Divides (Nat.succ k) n) => miss (N1.fst h)
              (FTN_V2_Four_Pillars.quotient_bound k n (N1.fst h) (N1.snd h)) (N1.snd h))))

def dec_divides_staged := N1.atStage 8 dec_divides

def two_more : Nat -> Nat :=
  fun k => Nat.succ (Nat.succ k)

def divisor_bound :
    (d : Nat) ->
    (k : Nat) ->
    FTN_V2_Four_Pillars.Divides d (Nat.succ k) ->
    FTN_V2_Four_Pillars.LE d (Nat.succ k) :=
  fun d k h =>
    (N1.nat_ind
          (fun (q : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q d)
            (Nat.succ k) -> FTN_V2_Four_Pillars.LE d (Nat.succ k)) (N1.fst h)
          (fun (e : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul 0 d) (Nat.succ k)) => N1.empty_elim
            (FTN_V2_Four_Pillars.LE d (Nat.succ k)) (FTN_V2_Four_Pillars.zero_ne_succ k e))
          (fun (q : Nat)
            (_ :
              (fun (q1 : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q1 d)
                (Nat.succ k) -> FTN_V2_Four_Pillars.LE d (Nat.succ k)) q)
            (e : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (Nat.succ q) d) (Nat.succ k)) => @N1.Sig.mk Nat
            (fun (k1 : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.add k1 d) (Nat.succ k))
            (FTN_V2_Four_Pillars.mul q d)
            (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q d) d)
              (FTN_V2_Four_Pillars.add d (FTN_V2_Four_Pillars.mul q d)) (Nat.succ k)
              (FTN_V2_Four_Pillars.add_comm (FTN_V2_Four_Pillars.mul q d) d) e))) (N1.snd h)

def lt_unshift :
    (i : Nat) ->
    (j : Nat) ->
    FTN_V2_Four_Pillars.LT (Nat.succ i) (Nat.succ j) ->
    FTN_V2_Four_Pillars.LT i j :=
  fun i j h =>
    let g := (N1.fst h);
    ⟨g,
      FTN_V2_Four_Pillars.trans (Nat.succ (FTN_V2_Four_Pillars.add g i))
          (FTN_V2_Four_Pillars.add g (Nat.succ i)) j
          (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.add g (Nat.succ i))
            (Nat.succ (FTN_V2_Four_Pillars.add g i)) (FTN_V2_Four_Pillars.add_succ_r g i))
          (FTN_V2_Four_Pillars.succ_inj_sym (FTN_V2_Four_Pillars.add g (Nat.succ i)) j (N1.snd h))⟩

-- The least divisor among 2, 3, ..., n must be prime. A proper nonunit
-- divisor of it would divide n by transitivity and would occur earlier.
def least_prime :
    (k : Nat) ->
    (i : Nat) ->
    FTN_V2_Four_Pillars.Divides (FTN_V2_Four_Pillars.two_more i) (FTN_V2_Four_Pillars.two_more k) ->
    ((j : Nat) -> FTN_V2_Four_Pillars.LT j i -> FTN_V2_Four_Pillars.Not0
          (FTN_V2_Four_Pillars.Divides (FTN_V2_Four_Pillars.two_more j) (FTN_V2_Four_Pillars.two_more k))) ->
    FTN_V2_Four_Pillars.IsPrime (FTN_V2_Four_Pillars.two_more i) :=
  fun k i hit earlier =>
    let p := (FTN_V2_Four_Pillars.two_more i);
    ⟨⟨i, FTN_V2_Four_Pillars.add_comm i FTN_V2_Four_Pillars.two_nat⟩,
      fun d =>
        N1.nat_ind
            (fun (t : Nat) => FTN_V2_Four_Pillars.Divides t p -> N1.Sum
              (FTN_V2_Four_Pillars.E t FTN_V2_Four_Pillars.one_nat) (FTN_V2_Four_Pillars.E t p)) d
            (fun (h : FTN_V2_Four_Pillars.Divides 0 p) => N1.empty_elim
              (N1.Sum (FTN_V2_Four_Pillars.E 0 FTN_V2_Four_Pillars.one_nat) (FTN_V2_Four_Pillars.E 0 p))
              (FTN_V2_Four_Pillars.zero_ne_succ (Nat.succ i)
                (FTN_V2_Four_Pillars.trans 0 (FTN_V2_Four_Pillars.mul (N1.fst h) 0) p
                  (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.mul (N1.fst h) 0) 0
                    (FTN_V2_Four_Pillars.mul_zero_r (N1.fst h))) (N1.snd h))))
            (fun (t : Nat)
              (_ :
                (fun (t1 : Nat) => FTN_V2_Four_Pillars.Divides t1 p -> N1.Sum
                  (FTN_V2_Four_Pillars.E t1 FTN_V2_Four_Pillars.one_nat) (FTN_V2_Four_Pillars.E t1 p)) t) =>
              N1.nat_ind
              (fun (j : Nat) => FTN_V2_Four_Pillars.Divides (Nat.succ j) p -> N1.Sum
                (FTN_V2_Four_Pillars.E (Nat.succ j) FTN_V2_Four_Pillars.one_nat)
                (FTN_V2_Four_Pillars.E (Nat.succ j) p)) t
              (fun (_ : FTN_V2_Four_Pillars.Divides 1 p) => @N1.Sum.inl
                (FTN_V2_Four_Pillars.E 1 FTN_V2_Four_Pillars.one_nat) (FTN_V2_Four_Pillars.E 1 p)
                (@N1.Eq.refl Nat 1))
              (fun (j : Nat)
                (_ :
                  (fun (j1 : Nat) => FTN_V2_Four_Pillars.Divides (Nat.succ j1) p -> N1.Sum
                    (FTN_V2_Four_Pillars.E (Nat.succ j1) FTN_V2_Four_Pillars.one_nat)
                    (FTN_V2_Four_Pillars.E (Nat.succ j1) p)) j)
                (h : FTN_V2_Four_Pillars.Divides (Nat.succ (Nat.succ j)) p) => @N1.sum_ind
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.two_more j) p)
                (FTN_V2_Four_Pillars.LT (FTN_V2_Four_Pillars.two_more j) p)
                (fun
                  (_ : N1.Sum (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.two_more j) p)
                    (FTN_V2_Four_Pillars.LT (FTN_V2_Four_Pillars.two_more j) p)) => N1.Sum
                  (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.two_more j) FTN_V2_Four_Pillars.one_nat)
                  (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.two_more j) p))
                (FTN_V2_Four_Pillars.split_le (FTN_V2_Four_Pillars.two_more j) p
                  (FTN_V2_Four_Pillars.divisor_bound (FTN_V2_Four_Pillars.two_more j) (Nat.succ i) h))
                (fun (eq : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.two_more j) p) => @N1.Sum.inr
                  (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.two_more j) FTN_V2_Four_Pillars.one_nat)
                  (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.two_more j) p) eq)
                (fun (smaller : FTN_V2_Four_Pillars.LT (FTN_V2_Four_Pillars.two_more j) p) => N1.empty_elim
                  ((fun
                      (_ : N1.Sum (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.two_more j) p)
                        (FTN_V2_Four_Pillars.LT (FTN_V2_Four_Pillars.two_more j) p)) => N1.Sum
                      (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.two_more j) FTN_V2_Four_Pillars.one_nat)
                      (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.two_more j) p))
                    (@N1.Sum.inr (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.two_more j) p)
                      (FTN_V2_Four_Pillars.LT (FTN_V2_Four_Pillars.two_more j) p) smaller))
                  (earlier j
                    (FTN_V2_Four_Pillars.lt_unshift j i
                      (FTN_V2_Four_Pillars.lt_unshift (Nat.succ j) (Nat.succ i) smaller))
                    (FTN_V2_Four_Pillars.div_trans (FTN_V2_Four_Pillars.two_more j) p
                      (FTN_V2_Four_Pillars.two_more k) h hit)))))⟩

-- [PROVED | CertMLTT | U(0)] exists_prime_divisor
def exists_prime_divisor :
    (k : Nat) ->
    N1.Sig Nat
        (fun (p : Nat) => N1.Pair (FTN_V2_Four_Pillars.IsPrime p)
          (FTN_V2_Four_Pillars.Divides p (FTN_V2_Four_Pillars.two_more k))) :=
  fun k =>
    let n := (FTN_V2_Four_Pillars.two_more k);
    @N1.sum_ind
        (FTN_V2_Four_Pillars.Least
          (fun (i : Nat) => FTN_V2_Four_Pillars.Divides (FTN_V2_Four_Pillars.two_more i) n) k)
        (FTN_V2_Four_Pillars.Missing
          (fun (i : Nat) => FTN_V2_Four_Pillars.Divides (FTN_V2_Four_Pillars.two_more i) n) k)
        (fun
          (_ : N1.Sum
            (FTN_V2_Four_Pillars.Least
              (fun (i : Nat) => FTN_V2_Four_Pillars.Divides (FTN_V2_Four_Pillars.two_more i) n) k)
            (FTN_V2_Four_Pillars.Missing
              (fun (i : Nat) => FTN_V2_Four_Pillars.Divides (FTN_V2_Four_Pillars.two_more i) n) k)) => N1.Sig
          Nat (fun (p : Nat) => N1.Pair (FTN_V2_Four_Pillars.IsPrime p) (FTN_V2_Four_Pillars.Divides p n)))
        (FTN_V2_Four_Pillars.bounded_minimum
          (fun (i : Nat) => FTN_V2_Four_Pillars.Divides (FTN_V2_Four_Pillars.two_more i) n)
          (fun (i : Nat) => FTN_V2_Four_Pillars.dec_divides (FTN_V2_Four_Pillars.two_more i) n) k)
        (fun
          (hit : FTN_V2_Four_Pillars.Least
            (fun (i : Nat) => FTN_V2_Four_Pillars.Divides (FTN_V2_Four_Pillars.two_more i) n) k) => let i :=
          (N1.fst hit); let cert := (N1.snd (N1.snd hit)); @N1.Sig.mk Nat
          (fun (p : Nat) => N1.Pair (FTN_V2_Four_Pillars.IsPrime p) (FTN_V2_Four_Pillars.Divides p n))
          (FTN_V2_Four_Pillars.two_more i)
          (@N1.Sig.mk (FTN_V2_Four_Pillars.IsPrime (FTN_V2_Four_Pillars.two_more i))
            (fun
              (_ : FTN_V2_Four_Pillars.IsPrime (FTN_V2_Four_Pillars.two_more i)) => FTN_V2_Four_Pillars.Divides
              (FTN_V2_Four_Pillars.two_more i) n)
            (FTN_V2_Four_Pillars.least_prime k i (N1.fst cert) (N1.snd cert)) (N1.fst cert)))
        (fun
          (miss : FTN_V2_Four_Pillars.Missing
            (fun (i : Nat) => FTN_V2_Four_Pillars.Divides (FTN_V2_Four_Pillars.two_more i) n) k) =>
          N1.empty_elim
          ((fun
              (_ : N1.Sum
                (FTN_V2_Four_Pillars.Least
                  (fun (i : Nat) => FTN_V2_Four_Pillars.Divides (FTN_V2_Four_Pillars.two_more i) n) k)
                (FTN_V2_Four_Pillars.Missing
                  (fun (i : Nat) => FTN_V2_Four_Pillars.Divides (FTN_V2_Four_Pillars.two_more i) n) k)) =>
              N1.Sig Nat
              (fun (p : Nat) => N1.Pair (FTN_V2_Four_Pillars.IsPrime p) (FTN_V2_Four_Pillars.Divides p n)))
            (@N1.Sum.inr
              (FTN_V2_Four_Pillars.Least
                (fun (i : Nat) => FTN_V2_Four_Pillars.Divides (FTN_V2_Four_Pillars.two_more i) n) k)
              (FTN_V2_Four_Pillars.Missing
                (fun (i : Nat) => FTN_V2_Four_Pillars.Divides (FTN_V2_Four_Pillars.two_more i) n) k) miss))
          (miss k (FTN_V2_Four_Pillars.le_refl k) (FTN_V2_Four_Pillars.div_refl n)))

def exists_prime_divisor_staged := N1.atStage 8 exists_prime_divisor

-- A length-indexed sequence is built by adjoining a head to a shorter tail.
def Vec : Nat -> Type 0 :=
  fun n =>
    N1.nat_ind (fun (_ : Nat) => Type 0) n N1.Unit
        (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)

def partial_prod : (n : Nat) -> FTN_V2_Four_Pillars.Vec n -> Nat :=
  fun n =>
    N1.nat_ind (fun (k : Nat) => FTN_V2_Four_Pillars.Vec k -> Nat) n
        (fun (_ : FTN_V2_Four_Pillars.Vec 0) => FTN_V2_Four_Pillars.one_nat)
        (fun (k : Nat) (prod : (fun (k1 : Nat) => FTN_V2_Four_Pillars.Vec k1 -> Nat) k)
          (v : FTN_V2_Four_Pillars.Vec (Nat.succ k)) => FTN_V2_Four_Pillars.mul (prod (N1.snd v)) (N1.fst v))

def AllPrime : (n : Nat) -> FTN_V2_Four_Pillars.Vec n -> Type 0 :=
  fun n =>
    N1.nat_ind (fun (k : Nat) => FTN_V2_Four_Pillars.Vec k -> Type 0) n
        (fun (_ : FTN_V2_Four_Pillars.Vec 0) => N1.Unit)
        (fun (k : Nat) (all : (fun (k1 : Nat) => FTN_V2_Four_Pillars.Vec k1 -> Type 0) k)
          (v : FTN_V2_Four_Pillars.Vec (Nat.succ k)) => N1.Pair (FTN_V2_Four_Pillars.IsPrime (N1.fst v))
          (all (N1.snd v)))

def Factorization : Nat -> Type 0 :=
  fun n =>
    N1.Sig Nat
        (fun (l : Nat) => N1.Sig (FTN_V2_Four_Pillars.Vec l)
          (fun (v : FTN_V2_Four_Pillars.Vec l) => N1.Pair (FTN_V2_Four_Pillars.AllPrime l v)
            (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod l v) n)))

def nonzero : Nat -> Type 0 :=
  fun n => FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E n 0)

def gt_shape :
    (p : Nat) ->
    FTN_V2_Four_Pillars.GtOne p ->
    N1.Sig Nat (fun (w : Nat) => FTN_V2_Four_Pillars.E p (FTN_V2_Four_Pillars.two_more w)) :=
  fun p h =>
    let w := (N1.fst h);
    ⟨w,
      FTN_V2_Four_Pillars.trans p (FTN_V2_Four_Pillars.add w FTN_V2_Four_Pillars.two_nat)
          (FTN_V2_Four_Pillars.two_more w)
          (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.add w FTN_V2_Four_Pillars.two_nat) p (N1.snd h))
          (FTN_V2_Four_Pillars.add_comm w FTN_V2_Four_Pillars.two_nat)⟩

def quotient_strict :
    (u : Nat) ->
    (w : Nat) ->
    (n : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (Nat.succ u) (FTN_V2_Four_Pillars.two_more w)) n ->
    FTN_V2_Four_Pillars.LT (Nat.succ u) n :=
  fun u w n h =>
    let q := (Nat.succ u);
    let m := (FTN_V2_Four_Pillars.mul q (Nat.succ w));
    ⟨FTN_V2_Four_Pillars.add w (FTN_V2_Four_Pillars.mul u (Nat.succ w)),
      FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add m q) (FTN_V2_Four_Pillars.add q m) n
          (FTN_V2_Four_Pillars.add_comm m q)
          (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add q m)
            (FTN_V2_Four_Pillars.mul q (FTN_V2_Four_Pillars.two_more w)) n
            (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.mul q (FTN_V2_Four_Pillars.two_more w))
              (FTN_V2_Four_Pillars.add q m) (FTN_V2_Four_Pillars.mul_succ_r q (Nat.succ w))) h)⟩

def reduce_factor :
    (n : Nat) ->
    (p : Nat) ->
    (q : Nat) ->
    FTN_V2_Four_Pillars.IsPrime p ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q p) (FTN_V2_Four_Pillars.two_more n) ->
    ((i : Nat) -> FTN_V2_Four_Pillars.LT i
          (FTN_V2_Four_Pillars.two_more n) -> FTN_V2_Four_Pillars.nonzero i ->
          FTN_V2_Four_Pillars.Factorization i) ->
    FTN_V2_Four_Pillars.Factorization (FTN_V2_Four_Pillars.two_more n) :=
  fun n p q prime =>
    let N := (FTN_V2_Four_Pillars.two_more n);
    N1.nat_ind
        (fun (t : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul t p) N ->
          ((i : Nat) -> FTN_V2_Four_Pillars.LT i N -> FTN_V2_Four_Pillars.nonzero i ->
            FTN_V2_Four_Pillars.Factorization i) -> FTN_V2_Four_Pillars.Factorization N) q
        (fun (h : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul 0 p) N)
          (_ :
            (i : Nat) -> FTN_V2_Four_Pillars.LT i N -> FTN_V2_Four_Pillars.nonzero i ->
            FTN_V2_Four_Pillars.Factorization i) => N1.empty_elim (FTN_V2_Four_Pillars.Factorization N)
          (FTN_V2_Four_Pillars.zero_ne_succ (Nat.succ n) h))
        (fun (u : Nat)
          (_ :
            (fun (t : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul t p) N ->
              ((i : Nat) -> FTN_V2_Four_Pillars.LT i N -> FTN_V2_Four_Pillars.nonzero i ->
                FTN_V2_Four_Pillars.Factorization i) -> FTN_V2_Four_Pillars.Factorization N) u)
          (h : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (Nat.succ u) p) N)
          (smaller :
            (i : Nat) -> FTN_V2_Four_Pillars.LT i N -> FTN_V2_Four_Pillars.nonzero i ->
            FTN_V2_Four_Pillars.Factorization i) => let q1 := (Nat.succ u); let shape :=
          (FTN_V2_Four_Pillars.gt_shape p (N1.fst prime)); let w := (N1.fst shape); let small :=
          (FTN_V2_Four_Pillars.quotient_strict u w N
            (N1.eq_ind Nat p
              (fun (t : Nat) (_ : N1.Eq Nat p t) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q1 t) N) h
              (FTN_V2_Four_Pillars.two_more w) (N1.snd shape))); let f :=
          (smaller q1 small
            (fun (e : FTN_V2_Four_Pillars.E q1 0) => FTN_V2_Four_Pillars.zero_ne_succ u
              (FTN_V2_Four_Pillars.sym q1 0 e))); let l := (N1.fst f); let v :=
          (N1.fst (N1.snd f)); let cert := (N1.snd (N1.snd f)); @N1.Sig.mk Nat
          (fun (l1 : Nat) => N1.Sig (FTN_V2_Four_Pillars.Vec l1)
            (fun (v1 : FTN_V2_Four_Pillars.Vec l1) => N1.Pair (FTN_V2_Four_Pillars.AllPrime l1 v1)
              (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod l1 v1) N))) (Nat.succ l)
          (@N1.Sig.mk (FTN_V2_Four_Pillars.Vec (Nat.succ l))
            (fun (v1 : FTN_V2_Four_Pillars.Vec (Nat.succ l)) => N1.Pair
              (FTN_V2_Four_Pillars.AllPrime (Nat.succ l) v1)
              (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod (Nat.succ l) v1) N))
            (@N1.Sig.mk Nat
              (fun (_ : Nat) => N1.nat_ind (fun (_ : Nat) => Type 0) l N1.Unit
                (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)) p v)
            (@N1.Sig.mk
              (FTN_V2_Four_Pillars.AllPrime (Nat.succ l)
                (@N1.Sig.mk Nat
                  (fun (_ : Nat) => N1.nat_ind (fun (_ : Nat) => Type 0) l N1.Unit
                    (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)) p v))
              (fun
                (_ : FTN_V2_Four_Pillars.AllPrime (Nat.succ l)
                  (@N1.Sig.mk Nat
                    (fun (_ : Nat) => N1.nat_ind (fun (_ : Nat) => Type 0) l N1.Unit
                      (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)) p v)) =>
                FTN_V2_Four_Pillars.E
                (FTN_V2_Four_Pillars.partial_prod (Nat.succ l)
                  (@N1.Sig.mk Nat
                    (fun (_ : Nat) => N1.nat_ind (fun (_ : Nat) => Type 0) l N1.Unit
                      (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)) p v)) N)
              (@N1.Sig.mk
                (FTN_V2_Four_Pillars.IsPrime
                  (N1.fst
                    (@N1.Sig.mk Nat
                      (fun (_ : Nat) => N1.nat_ind (fun (_ : Nat) => Type 0) l N1.Unit
                        (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)) p v)))
                (fun
                  (_ : FTN_V2_Four_Pillars.IsPrime
                    (N1.fst
                      (@N1.Sig.mk Nat
                        (fun (_ : Nat) => N1.nat_ind (fun (_ : Nat) => Type 0) l N1.Unit
                          (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)) p v))) =>
                  (N1.nat_ind (fun (k : Nat) => FTN_V2_Four_Pillars.Vec k -> Type 0) l
                    (fun (_ : FTN_V2_Four_Pillars.Vec 0) => N1.Unit)
                    (fun (k : Nat) (all : (fun (k1 : Nat) => FTN_V2_Four_Pillars.Vec k1 -> Type 0) k)
                      (v1 : FTN_V2_Four_Pillars.Vec (Nat.succ k)) => N1.Pair
                      (FTN_V2_Four_Pillars.IsPrime (N1.fst v1)) (all (N1.snd v1))))
                  (N1.snd
                    (@N1.Sig.mk Nat
                      (fun (_ : Nat) => N1.nat_ind (fun (_ : Nat) => Type 0) l N1.Unit
                        (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)) p v))) prime
                (N1.fst cert))
              (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.partial_prod l v) p)
                (FTN_V2_Four_Pillars.mul q1 p) N
                (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.mul t p)
                  (FTN_V2_Four_Pillars.partial_prod l v) q1 (N1.snd cert)) h))))

-- [PROVED | CertMLTT | U(0)] factor_nonzero
def factor_nonzero : (n : Nat) -> FTN_V2_Four_Pillars.nonzero n -> FTN_V2_Four_Pillars.Factorization n :=
  FTN_V2_Four_Pillars.strong_ind
      (fun (n : Nat) => FTN_V2_Four_Pillars.nonzero n -> FTN_V2_Four_Pillars.Factorization n)
      (fun (n : Nat) => N1.nat_ind
        (fun (t : Nat) =>
          ((i : Nat) -> FTN_V2_Four_Pillars.LT i t -> FTN_V2_Four_Pillars.nonzero i ->
            FTN_V2_Four_Pillars.Factorization i) -> FTN_V2_Four_Pillars.nonzero t ->
          FTN_V2_Four_Pillars.Factorization t) n
        (fun
          (_ :
            (i : Nat) -> FTN_V2_Four_Pillars.LT i 0 -> FTN_V2_Four_Pillars.nonzero i ->
            FTN_V2_Four_Pillars.Factorization i) (nz : FTN_V2_Four_Pillars.nonzero 0) => N1.empty_elim
          (FTN_V2_Four_Pillars.Factorization 0) (nz (@N1.Eq.refl Nat 0)))
        (fun (k : Nat)
          (_ :
            (fun (t : Nat) =>
              ((i : Nat) -> FTN_V2_Four_Pillars.LT i t -> FTN_V2_Four_Pillars.nonzero i ->
                FTN_V2_Four_Pillars.Factorization i) -> FTN_V2_Four_Pillars.nonzero t ->
              FTN_V2_Four_Pillars.Factorization t) k) => N1.nat_ind
          (fun (j : Nat) =>
            ((i : Nat) -> FTN_V2_Four_Pillars.LT i
              (Nat.succ j) -> FTN_V2_Four_Pillars.nonzero i -> FTN_V2_Four_Pillars.Factorization i) ->
            FTN_V2_Four_Pillars.nonzero (Nat.succ j) -> FTN_V2_Four_Pillars.Factorization (Nat.succ j)) k
          (fun
            (_ :
              (i : Nat) -> FTN_V2_Four_Pillars.LT i 1 -> FTN_V2_Four_Pillars.nonzero i ->
              FTN_V2_Four_Pillars.Factorization i) (_ : FTN_V2_Four_Pillars.nonzero 1) => @N1.Sig.mk Nat
            (fun (l : Nat) => N1.Sig (FTN_V2_Four_Pillars.Vec l)
              (fun (v : FTN_V2_Four_Pillars.Vec l) => N1.Pair (FTN_V2_Four_Pillars.AllPrime l v)
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod l v) 1))) 0
            (@N1.Sig.mk (FTN_V2_Four_Pillars.Vec 0)
              (fun (v : FTN_V2_Four_Pillars.Vec 0) => N1.Pair (FTN_V2_Four_Pillars.AllPrime 0 v)
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod 0 v) 1)) N1.Unit.tt
              (@N1.Sig.mk (FTN_V2_Four_Pillars.AllPrime 0 N1.Unit.tt)
                (fun (_ : FTN_V2_Four_Pillars.AllPrime 0 N1.Unit.tt) => FTN_V2_Four_Pillars.E
                  (FTN_V2_Four_Pillars.partial_prod 0 N1.Unit.tt) 1) N1.Unit.tt
                (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.partial_prod 0 N1.Unit.tt)))))
          (fun (j : Nat)
            (_ :
              (fun (j1 : Nat) =>
                ((i : Nat) -> FTN_V2_Four_Pillars.LT i
                  (Nat.succ j1) -> FTN_V2_Four_Pillars.nonzero i -> FTN_V2_Four_Pillars.Factorization i) ->
                FTN_V2_Four_Pillars.nonzero (Nat.succ j1) -> FTN_V2_Four_Pillars.Factorization (Nat.succ j1))
              j)
            (smaller : (i : Nat) -> FTN_V2_Four_Pillars.LT i
              (Nat.succ (Nat.succ j)) -> FTN_V2_Four_Pillars.nonzero i -> FTN_V2_Four_Pillars.Factorization i)
            (_ : FTN_V2_Four_Pillars.nonzero (Nat.succ (Nat.succ j))) => let pd :=
            (FTN_V2_Four_Pillars.exists_prime_divisor j); let divides :=
            (N1.snd (N1.snd pd)); FTN_V2_Four_Pillars.reduce_factor j (N1.fst pd) (N1.fst divides)
            (N1.fst (N1.snd pd)) (N1.snd divides) smaller)))

def factor_nonzero_staged := N1.atStage 8 factor_nonzero

-- [PROVED | CertMLTT | U(0)] fta_existence
def fta_existence : (k : Nat) -> FTN_V2_Four_Pillars.Factorization (Nat.succ k) :=
  fun k =>
    FTN_V2_Four_Pillars.factor_nonzero (Nat.succ k)
        (fun (e : FTN_V2_Four_Pillars.E (Nat.succ k) 0) => FTN_V2_Four_Pillars.zero_ne_succ k
          (FTN_V2_Four_Pillars.sym (Nat.succ k) 0 e))

def fta_existence_staged := N1.atStage 8 fta_existence

-- Subtract equal blocks of d from both sides of q*d = v*d + g.
def sum_zero_right :
    (x : Nat) ->
    (g : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add x g) 0 ->
    FTN_V2_Four_Pillars.E g 0 :=
  fun x g =>
    N1.nat_ind
        (fun (k : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add k g) 0 -> FTN_V2_Four_Pillars.E g 0) x
        (fun (h : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add 0 g) 0) => h)
        (fun (k : Nat)
          (_ :
            (fun (k1 : Nat) => FTN_V2_Four_Pillars.E
              (FTN_V2_Four_Pillars.add k1 g) 0 -> FTN_V2_Four_Pillars.E g 0) k)
          (h : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add (Nat.succ k) g) 0) => N1.empty_elim
          (FTN_V2_Four_Pillars.E g 0)
          (FTN_V2_Four_Pillars.zero_ne_succ (FTN_V2_Four_Pillars.add k g)
            (FTN_V2_Four_Pillars.sym (Nat.succ (FTN_V2_Four_Pillars.add k g)) 0 h)))

def cancel_blocks :
    (d : Nat) ->
    (g : Nat) ->
    (v : Nat) ->
    (q : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q d)
        (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul v d) g) ->
    FTN_V2_Four_Pillars.Divides d g :=
  fun d g v =>
    N1.nat_ind
        (fun (j : Nat) => (q : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q d)
          (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul j d) g) -> FTN_V2_Four_Pillars.Divides d g) v
        (fun (q : Nat)
          (h : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q d)
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul 0 d) g)) => @N1.Sig.mk Nat
          (fun (q1 : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul q1 d) g) q h)
        (fun (j : Nat)
          (ih :
            (fun (j1 : Nat) => (q : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul q d)
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul j1 d) g) -> FTN_V2_Four_Pillars.Divides d g) j)
          (q : Nat) => N1.nat_ind
          (fun (k : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul k d)
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (Nat.succ j) d) g) -> FTN_V2_Four_Pillars.Divides
            d g) q
          (fun
            (h : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul 0 d)
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (Nat.succ j) d) g)) => let gz :=
            (FTN_V2_Four_Pillars.sum_zero_right (FTN_V2_Four_Pillars.mul (Nat.succ j) d) g
              (FTN_V2_Four_Pillars.sym 0
                (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (Nat.succ j) d) g) h)); @N1.Sig.mk Nat
            (fun (q1 : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul q1 d) g) 0 (FTN_V2_Four_Pillars.sym g 0 gz))
          (fun (k : Nat)
            (_ :
              (fun (k1 : Nat) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul k1 d)
                (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (Nat.succ j) d) g) ->
                FTN_V2_Four_Pillars.Divides d g) k)
            (h : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (Nat.succ k) d)
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (Nat.succ j) d) g)) => ih k
            (FTN_V2_Four_Pillars.add_cancel_l d (FTN_V2_Four_Pillars.mul k d)
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul j d) g)
              (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul (Nat.succ k) d)
                (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (Nat.succ j) d) g)
                (FTN_V2_Four_Pillars.add d (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul j d) g)) h
                (FTN_V2_Four_Pillars.add_assoc d (FTN_V2_Four_Pillars.mul j d) g)))))

def div_difference :
    (d : Nat) ->
    (x : Nat) ->
    (y : Nat) ->
    (g : Nat) ->
    FTN_V2_Four_Pillars.Divides d x ->
    FTN_V2_Four_Pillars.Divides d y ->
    FTN_V2_Four_Pillars.E x (FTN_V2_Four_Pillars.add y g) ->
    FTN_V2_Four_Pillars.Divides d g :=
  fun d x y g dx dy h =>
    let q := (N1.fst dx);
    let v := (N1.fst dy);
    FTN_V2_Four_Pillars.cancel_blocks d g v q
        (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul q d) x
          (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul v d) g) (N1.snd dx)
          (FTN_V2_Four_Pillars.trans x (FTN_V2_Four_Pillars.add y g)
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul v d) g) h
            (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.add t g) y
              (FTN_V2_Four_Pillars.mul v d)
              (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.mul v d) y (N1.snd dy)))))

def div_sum :
    (d : Nat) ->
    (x : Nat) ->
    (y : Nat) ->
    FTN_V2_Four_Pillars.Divides d x ->
    FTN_V2_Four_Pillars.Divides d y ->
    FTN_V2_Four_Pillars.Divides d (FTN_V2_Four_Pillars.add x y) :=
  fun d x y dx dy =>
    let q := (N1.fst dx);
    let v := (N1.fst dy);
    ⟨FTN_V2_Four_Pillars.add q v,
      FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add q v) d)
          (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q d) (FTN_V2_Four_Pillars.mul v d))
          (FTN_V2_Four_Pillars.add x y) (FTN_V2_Four_Pillars.mul_dist_l q v d)
          (FTN_V2_Four_Pillars.trans
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q d) (FTN_V2_Four_Pillars.mul v d))
            (FTN_V2_Four_Pillars.add x (FTN_V2_Four_Pillars.mul v d)) (FTN_V2_Four_Pillars.add x y)
            (FTN_V2_Four_Pillars.cong
              (fun (t : Nat) => FTN_V2_Four_Pillars.add t (FTN_V2_Four_Pillars.mul v d))
              (FTN_V2_Four_Pillars.mul q d) x (N1.snd dx))
            (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.add x t)
              (FTN_V2_Four_Pillars.mul v d) y (N1.snd dy)))⟩

def div_scale :
    (d : Nat) ->
    (x : Nat) ->
    (c : Nat) ->
    FTN_V2_Four_Pillars.Divides d x ->
    FTN_V2_Four_Pillars.Divides d (FTN_V2_Four_Pillars.mul c x) :=
  fun d x c h =>
    FTN_V2_Four_Pillars.div_trans d x (FTN_V2_Four_Pillars.mul c x) h
        (@N1.Sig.mk Nat
          (fun (q : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul q x) (FTN_V2_Four_Pillars.mul c x)) c
          (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.mul c x)))

def div_rewrite :
    (d : Nat) ->
    (x : Nat) ->
    (y : Nat) ->
    FTN_V2_Four_Pillars.E x y ->
    FTN_V2_Four_Pillars.Divides d x ->
    FTN_V2_Four_Pillars.Divides d y :=
  fun d x y e h =>
    ⟨N1.fst h, FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul (N1.fst h) d) x y (N1.snd h) e⟩

-- [PROVED | CertMLTT | U(0)] mul_dist_r
def mul_dist_r :
    (c : Nat) ->
    (x : Nat) ->
    (y : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul c (FTN_V2_Four_Pillars.add x y))
        (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul c x) (FTN_V2_Four_Pillars.mul c y)) :=
  fun c x y =>
    FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul c (FTN_V2_Four_Pillars.add x y))
        (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add x y) c)
        (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul c x) (FTN_V2_Four_Pillars.mul c y))
        (FTN_V2_Four_Pillars.mul_comm c (FTN_V2_Four_Pillars.add x y))
        (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add x y) c)
          (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul x c) (FTN_V2_Four_Pillars.mul y c))
          (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul c x) (FTN_V2_Four_Pillars.mul c y))
          (FTN_V2_Four_Pillars.mul_dist_l x y c)
          (FTN_V2_Four_Pillars.trans
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul x c) (FTN_V2_Four_Pillars.mul y c))
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul c x) (FTN_V2_Four_Pillars.mul y c))
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul c x) (FTN_V2_Four_Pillars.mul c y))
            (FTN_V2_Four_Pillars.cong
              (fun (t : Nat) => FTN_V2_Four_Pillars.add t (FTN_V2_Four_Pillars.mul y c))
              (FTN_V2_Four_Pillars.mul x c) (FTN_V2_Four_Pillars.mul c x) (FTN_V2_Four_Pillars.mul_comm x c))
            (FTN_V2_Four_Pillars.cong
              (fun (t : Nat) => FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul c x) t)
              (FTN_V2_Four_Pillars.mul y c) (FTN_V2_Four_Pillars.mul c y) (FTN_V2_Four_Pillars.mul_comm y c))))

def mul_dist_r_staged := N1.atStage 8 mul_dist_r

def Bezout : Nat -> Nat -> Nat -> Type 0 :=
  fun a b g =>
    N1.Sig Nat
        (fun (u : Nat) => N1.Sig Nat
          (fun (v : Nat) => N1.Sum
            (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul u a)
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul v b) g))
            (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul v b)
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul u a) g))))

def Common : Nat -> Nat -> Nat -> Type 0 :=
  fun a b g => N1.Pair (FTN_V2_Four_Pillars.Divides g a) (FTN_V2_Four_Pillars.Divides g b)

def Greatest : Nat -> Nat -> Nat -> Type 0 :=
  fun a b g => (d : Nat) -> FTN_V2_Four_Pillars.Common a b d -> FTN_V2_Four_Pillars.Divides d g

def GCD : Nat -> Nat -> Type 0 :=
  fun a b =>
    N1.Sig Nat
        (fun (g : Nat) => N1.Pair (FTN_V2_Four_Pillars.Common a b g)
          (N1.Pair (FTN_V2_Four_Pillars.Greatest a b g) (FTN_V2_Four_Pillars.Bezout a b g)))

def greatest_from_bezout :
    (a : Nat) ->
    (b : Nat) ->
    (g : Nat) ->
    FTN_V2_Four_Pillars.Bezout a b g ->
    FTN_V2_Four_Pillars.Greatest a b g :=
  fun a b g bez d h =>
    let u := (N1.fst bez);
    let v := (N1.fst (N1.snd bez));
    let x := (FTN_V2_Four_Pillars.mul u a);
    let y := (FTN_V2_Four_Pillars.mul v b);
    let dx := (FTN_V2_Four_Pillars.div_scale d a u (N1.fst h));
    let dy := (FTN_V2_Four_Pillars.div_scale d b v (N1.snd h));
    @N1.sum_ind
        (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst bez) a)
          (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) b) g))
        (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) b)
          (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (N1.fst bez) a) g))
        (fun
          (_ : N1.Sum
            (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst bez) a)
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) b) g))
            (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) b)
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (N1.fst bez) a) g))) =>
          FTN_V2_Four_Pillars.Divides d g) (N1.snd (N1.snd bez))
        (fun
          (e : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst bez) a)
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) b) g)) =>
          FTN_V2_Four_Pillars.div_difference d x y g dx dy e)
        (fun
          (e : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) b)
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (N1.fst bez) a) g)) =>
          FTN_V2_Four_Pillars.div_difference d y x g dy dx e)

-- If X = c+x and Y = c+y, then x = y+g gives X = Y+g.
def translate_difference :
    (c : Nat) ->
    (x : Nat) ->
    (y : Nat) ->
    (X : Nat) ->
    (Y : Nat) ->
    (g : Nat) ->
    FTN_V2_Four_Pillars.E X (FTN_V2_Four_Pillars.add c x) ->
    FTN_V2_Four_Pillars.E Y (FTN_V2_Four_Pillars.add c y) ->
    FTN_V2_Four_Pillars.E x (FTN_V2_Four_Pillars.add y g) ->
    FTN_V2_Four_Pillars.E X (FTN_V2_Four_Pillars.add Y g) :=
  fun c x y X Y g hx hy h =>
    FTN_V2_Four_Pillars.trans X (FTN_V2_Four_Pillars.add c x) (FTN_V2_Four_Pillars.add Y g) hx
        (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add c x)
          (FTN_V2_Four_Pillars.add c (FTN_V2_Four_Pillars.add y g)) (FTN_V2_Four_Pillars.add Y g)
          (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.add c t) x
            (FTN_V2_Four_Pillars.add y g) h)
          (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add c (FTN_V2_Four_Pillars.add y g))
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add c y) g) (FTN_V2_Four_Pillars.add Y g)
            (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.add c y) g)
              (FTN_V2_Four_Pillars.add c (FTN_V2_Four_Pillars.add y g)) (FTN_V2_Four_Pillars.add_assoc c y g))
            (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.add t g)
              (FTN_V2_Four_Pillars.add c y) Y (FTN_V2_Four_Pillars.sym Y (FTN_V2_Four_Pillars.add c y) hy))))

def bezout_lift :
    (a : Nat) ->
    (b : Nat) ->
    (q : Nat) ->
    (r : Nat) ->
    (g : Nat) ->
    FTN_V2_Four_Pillars.E a (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q b) r) ->
    FTN_V2_Four_Pillars.Bezout b r g ->
    FTN_V2_Four_Pillars.Bezout a b g :=
  fun a b q r g h bez =>
    let u := (N1.fst bez);
    let v := (N1.fst (N1.snd bez));
    let coef := (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul v q) u);
    let c := (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul v q) b);
    let x := (FTN_V2_Four_Pillars.mul u b);
    let y := (FTN_V2_Four_Pillars.mul v r);
    let X := (FTN_V2_Four_Pillars.mul coef b);
    let Y := (FTN_V2_Four_Pillars.mul v a);
    let hx := (FTN_V2_Four_Pillars.mul_dist_l (FTN_V2_Four_Pillars.mul v q) u b);
    let hy :=
        (FTN_V2_Four_Pillars.trans Y
          (FTN_V2_Four_Pillars.mul v (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q b) r))
          (FTN_V2_Four_Pillars.add c y)
          (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.mul v t) a
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q b) r) h)
          (FTN_V2_Four_Pillars.trans
            (FTN_V2_Four_Pillars.mul v (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q b) r))
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul v (FTN_V2_Four_Pillars.mul q b)) y)
            (FTN_V2_Four_Pillars.add c y) (FTN_V2_Four_Pillars.mul_dist_r v (FTN_V2_Four_Pillars.mul q b) r)
            (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.add t y)
              (FTN_V2_Four_Pillars.mul v (FTN_V2_Four_Pillars.mul q b)) c
              (FTN_V2_Four_Pillars.sym c (FTN_V2_Four_Pillars.mul v (FTN_V2_Four_Pillars.mul q b))
                (FTN_V2_Four_Pillars.mul_assoc v q b)))));
    ⟨v,
      ⟨coef,
        @N1.sum_ind
            (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst bez) b)
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) r) g))
            (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) r)
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (N1.fst bez) b) g))
            (fun
              (_ : N1.Sum
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst bez) b)
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) r) g))
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) r)
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (N1.fst bez) b) g))) => N1.Sum
              (FTN_V2_Four_Pillars.E Y (FTN_V2_Four_Pillars.add X g))
              (FTN_V2_Four_Pillars.E X (FTN_V2_Four_Pillars.add Y g))) (N1.snd (N1.snd bez))
            (fun
              (e : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst bez) b)
                (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) r) g)) => @N1.Sum.inr
              (FTN_V2_Four_Pillars.E Y (FTN_V2_Four_Pillars.add X g))
              (FTN_V2_Four_Pillars.E X (FTN_V2_Four_Pillars.add Y g))
              (FTN_V2_Four_Pillars.translate_difference c x y X Y g hx hy e))
            (fun
              (e : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) r)
                (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (N1.fst bez) b) g)) => @N1.Sum.inl
              (FTN_V2_Four_Pillars.E Y (FTN_V2_Four_Pillars.add X g))
              (FTN_V2_Four_Pillars.E X (FTN_V2_Four_Pillars.add Y g))
              (FTN_V2_Four_Pillars.translate_difference c y x Y X g hy hx e))⟩⟩

def gcd_step :
    (a : Nat) ->
    (d : Nat) ->
    ((r : Nat) -> FTN_V2_Four_Pillars.LT r (Nat.succ d) -> (t : Nat) -> FTN_V2_Four_Pillars.GCD t r) ->
    FTN_V2_Four_Pillars.GCD a (Nat.succ d) :=
  fun a d v_rec =>
    let b := (Nat.succ d);
    let div := (FTN_V2_Four_Pillars.euclid_div a d);
    let q := (N1.fst div);
    let r := (N1.fst (N1.snd div));
    let gap := (N1.fst (N1.snd (N1.snd div)));
    let h := (N1.fst (N1.snd (N1.snd (N1.snd div))));
    let bound := (N1.snd (N1.snd (N1.snd (N1.snd div))));
    let l :=
        (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add gap r) (FTN_V2_Four_Pillars.add r gap) d
          (FTN_V2_Four_Pillars.add_comm gap r) bound);
    let sub :=
        (v_rec r
          (@N1.Sig.mk Nat
            (fun (g : Nat) => FTN_V2_Four_Pillars.E (Nat.succ (FTN_V2_Four_Pillars.add g r)) (Nat.succ d)) gap
            (FTN_V2_Four_Pillars.cong (fun (t : Nat) => Nat.succ t) (FTN_V2_Four_Pillars.add gap r) d l)) b);
    let g := (N1.fst sub);
    let common := (N1.fst (N1.snd sub));
    let gb := (N1.fst common);
    let gr := (N1.snd common);
    let bez := (FTN_V2_Four_Pillars.bezout_lift a b q r g h (N1.snd (N1.snd (N1.snd sub))));
    ⟨g,
      ⟨⟨FTN_V2_Four_Pillars.div_rewrite g (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q b) r) a
          (FTN_V2_Four_Pillars.sym a (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul q b) r) h)
          (FTN_V2_Four_Pillars.div_sum g (FTN_V2_Four_Pillars.mul q b) r
            (FTN_V2_Four_Pillars.div_scale g b q gb) gr),
          gb⟩,
        ⟨FTN_V2_Four_Pillars.greatest_from_bezout a b g bez, bez⟩⟩⟩

-- [PROVED | CertMLTT | U(0)] euclid_gcd_bezout
def euclid_gcd_bezout : (a : Nat) -> (b : Nat) -> FTN_V2_Four_Pillars.GCD a b :=
  fun a b =>
    FTN_V2_Four_Pillars.strong_ind (fun (k : Nat) => (t : Nat) -> FTN_V2_Four_Pillars.GCD t k)
        (fun (k : Nat) => N1.nat_ind
          (fun (j : Nat) =>
            ((i : Nat) -> FTN_V2_Four_Pillars.LT i j -> (t : Nat) -> FTN_V2_Four_Pillars.GCD t i) ->
            (t : Nat) -> FTN_V2_Four_Pillars.GCD t j) k
          (fun (_ : (i : Nat) -> FTN_V2_Four_Pillars.LT i 0 -> (t : Nat) -> FTN_V2_Four_Pillars.GCD t i)
            (t : Nat) => @N1.Sig.mk Nat
            (fun (g : Nat) => N1.Pair (FTN_V2_Four_Pillars.Common t 0 g)
              (N1.Pair (FTN_V2_Four_Pillars.Greatest t 0 g) (FTN_V2_Four_Pillars.Bezout t 0 g))) t
            (@N1.Sig.mk (FTN_V2_Four_Pillars.Common t 0 t)
              (fun (_ : FTN_V2_Four_Pillars.Common t 0 t) => N1.Pair (FTN_V2_Four_Pillars.Greatest t 0 t)
                (FTN_V2_Four_Pillars.Bezout t 0 t))
              (@N1.Sig.mk (FTN_V2_Four_Pillars.Divides t t)
                (fun (_ : FTN_V2_Four_Pillars.Divides t t) => FTN_V2_Four_Pillars.Divides t 0)
                (FTN_V2_Four_Pillars.div_refl t) (FTN_V2_Four_Pillars.div_zero t))
              (@N1.Sig.mk (FTN_V2_Four_Pillars.Greatest t 0 t)
                (fun (_ : FTN_V2_Four_Pillars.Greatest t 0 t) => FTN_V2_Four_Pillars.Bezout t 0 t)
                (fun (d : Nat) (common : FTN_V2_Four_Pillars.Common t 0 d) => N1.fst common)
                (@N1.Sig.mk Nat
                  (fun (u : Nat) => N1.Sig Nat
                    (fun (v : Nat) => N1.Sum
                      (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul u t)
                        (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul v 0) t))
                      (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul v 0)
                        (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul u t) t))))
                  FTN_V2_Four_Pillars.one_nat
                  (@N1.Sig.mk Nat
                    (fun (v : Nat) => N1.Sum
                      (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul FTN_V2_Four_Pillars.one_nat t)
                        (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul v 0) t))
                      (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul v 0)
                        (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul FTN_V2_Four_Pillars.one_nat t) t))) 0
                    (@N1.Sum.inl
                      (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul FTN_V2_Four_Pillars.one_nat t)
                        (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul 0 0) t))
                      (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul 0 0)
                        (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul FTN_V2_Four_Pillars.one_nat t) t))
                      (FTN_V2_Four_Pillars.mul_one_l t)))))))
          (fun (j : Nat)
            (_ :
              (fun (j1 : Nat) =>
                ((i : Nat) -> FTN_V2_Four_Pillars.LT i j1 -> (t : Nat) -> FTN_V2_Four_Pillars.GCD t i) ->
                (t : Nat) -> FTN_V2_Four_Pillars.GCD t j1) j)
            (v_rec : (i : Nat) -> FTN_V2_Four_Pillars.LT i (Nat.succ j) ->
              (t : Nat) -> FTN_V2_Four_Pillars.GCD t i) (t : Nat) => FTN_V2_Four_Pillars.gcd_step t j v_rec)) b
        a

def euclid_gcd_bezout_staged := N1.atStage 8 euclid_gcd_bezout

def scaled_difference :
    (x : Nat) ->
    (y : Nat) ->
    (g : Nat) ->
    (b : Nat) ->
    FTN_V2_Four_Pillars.E x (FTN_V2_Four_Pillars.add y g) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul x b)
        (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul y b) (FTN_V2_Four_Pillars.mul g b)) :=
  fun x y g b h =>
    FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul x b)
        (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add y g) b)
        (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul y b) (FTN_V2_Four_Pillars.mul g b))
        (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.mul t b) x
          (FTN_V2_Four_Pillars.add y g) h) (FTN_V2_Four_Pillars.mul_dist_l y g b)

def product_swap :
    (u : Nat) ->
    (p : Nat) ->
    (b : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul u p) b)
        (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul u b) p) :=
  fun u p b =>
    FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul u p) b)
        (FTN_V2_Four_Pillars.mul u (FTN_V2_Four_Pillars.mul p b))
        (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul u b) p) (FTN_V2_Four_Pillars.mul_assoc u p b)
        (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul u (FTN_V2_Four_Pillars.mul p b))
          (FTN_V2_Four_Pillars.mul u (FTN_V2_Four_Pillars.mul b p))
          (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul u b) p)
          (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.mul u t)
            (FTN_V2_Four_Pillars.mul p b) (FTN_V2_Four_Pillars.mul b p) (FTN_V2_Four_Pillars.mul_comm p b))
          (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul u b) p)
            (FTN_V2_Four_Pillars.mul u (FTN_V2_Four_Pillars.mul b p)) (FTN_V2_Four_Pillars.mul_assoc u b p)))

def coprime_product :
    (p : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    FTN_V2_Four_Pillars.Bezout p a FTN_V2_Four_Pillars.one_nat ->
    FTN_V2_Four_Pillars.Divides p (FTN_V2_Four_Pillars.mul a b) ->
    FTN_V2_Four_Pillars.Divides p b :=
  fun p a b bez hab =>
    let u := (N1.fst bez);
    let v := (N1.fst (N1.snd bez));
    let x := (FTN_V2_Four_Pillars.mul u p);
    let y := (FTN_V2_Four_Pillars.mul v a);
    let X := (FTN_V2_Four_Pillars.mul x b);
    let Y := (FTN_V2_Four_Pillars.mul y b);
    let B := (FTN_V2_Four_Pillars.mul FTN_V2_Four_Pillars.one_nat b);
    let dx :=
        (FTN_V2_Four_Pillars.div_rewrite p (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul u b) p) X
          (FTN_V2_Four_Pillars.sym X (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul u b) p)
            (FTN_V2_Four_Pillars.product_swap u p b))
          (@N1.Sig.mk Nat
            (fun (q : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul q p)
              (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul u b) p)) (FTN_V2_Four_Pillars.mul u b)
            (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul u b) p))));
    let dy :=
        (FTN_V2_Four_Pillars.div_rewrite p (FTN_V2_Four_Pillars.mul v (FTN_V2_Four_Pillars.mul a b)) Y
          (FTN_V2_Four_Pillars.sym Y (FTN_V2_Four_Pillars.mul v (FTN_V2_Four_Pillars.mul a b))
            (FTN_V2_Four_Pillars.mul_assoc v a b))
          (FTN_V2_Four_Pillars.div_scale p (FTN_V2_Four_Pillars.mul a b) v hab));
    FTN_V2_Four_Pillars.div_rewrite p B b (FTN_V2_Four_Pillars.mul_one_l b)
        (@N1.sum_ind
          (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst bez) p)
            (FTN_V2_Four_Pillars.add
              (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) a) FTN_V2_Four_Pillars.one_nat))
          (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) a)
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (N1.fst bez) p) FTN_V2_Four_Pillars.one_nat))
          (fun
            (_ : N1.Sum
              (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst bez) p)
                (FTN_V2_Four_Pillars.add
                  (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) a) FTN_V2_Four_Pillars.one_nat))
              (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) a)
                (FTN_V2_Four_Pillars.add
                  (FTN_V2_Four_Pillars.mul (N1.fst bez) p) FTN_V2_Four_Pillars.one_nat))) =>
            FTN_V2_Four_Pillars.Divides p B) (N1.snd (N1.snd bez))
          (fun
            (e : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst bez) p)
              (FTN_V2_Four_Pillars.add
                (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) a) FTN_V2_Four_Pillars.one_nat)) =>
            FTN_V2_Four_Pillars.div_difference p X Y B dx dy
            (FTN_V2_Four_Pillars.scaled_difference x y FTN_V2_Four_Pillars.one_nat b e))
          (fun
            (e : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (N1.fst (N1.snd bez)) a)
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (N1.fst bez) p) FTN_V2_Four_Pillars.one_nat))
            => FTN_V2_Four_Pillars.div_difference p Y X B dy dx
            (FTN_V2_Four_Pillars.scaled_difference y x FTN_V2_Four_Pillars.one_nat b e)))

def split_gcd :
    (p : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    FTN_V2_Four_Pillars.IsPrime p ->
    FTN_V2_Four_Pillars.Divides p (FTN_V2_Four_Pillars.mul a b) ->
    FTN_V2_Four_Pillars.GCD p a ->
    N1.Sum (FTN_V2_Four_Pillars.Divides p a) (FTN_V2_Four_Pillars.Divides p b) :=
  fun p a b prime hab gcd =>
    let g := (N1.fst gcd);
    let common := (N1.fst (N1.snd gcd));
    let bez := (N1.snd (N1.snd (N1.snd gcd)));
    @N1.sum_ind (N1.Eq Nat g FTN_V2_Four_Pillars.one_nat) (N1.Eq Nat g p)
        (fun (_ : N1.Sum (N1.Eq Nat g FTN_V2_Four_Pillars.one_nat) (N1.Eq Nat g p)) => N1.Sum
          (FTN_V2_Four_Pillars.Divides p a) (FTN_V2_Four_Pillars.Divides p b))
        ((N1.snd prime) g (N1.fst common))
        (fun (e : N1.Eq Nat g FTN_V2_Four_Pillars.one_nat) => @N1.Sum.inr (FTN_V2_Four_Pillars.Divides p a)
          (FTN_V2_Four_Pillars.Divides p b)
          (FTN_V2_Four_Pillars.coprime_product p a b
            (N1.eq_ind Nat g
              (fun (t : Nat) (_ : N1.Eq Nat g t) => FTN_V2_Four_Pillars.Bezout p a t) bez
              FTN_V2_Four_Pillars.one_nat e) hab))
        (fun (e : N1.Eq Nat g p) => @N1.Sum.inl (FTN_V2_Four_Pillars.Divides p a)
          (FTN_V2_Four_Pillars.Divides p b)
          (N1.eq_ind Nat g (fun (t : Nat) (_ : N1.Eq Nat g t) => FTN_V2_Four_Pillars.Divides t a)
            (N1.snd common) p e))

-- [PROVED | CertMLTT | U(0)] euclid_lemma
def euclid_lemma :
    (p : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    FTN_V2_Four_Pillars.IsPrime p ->
    FTN_V2_Four_Pillars.Divides p (FTN_V2_Four_Pillars.mul a b) ->
    N1.Sum (FTN_V2_Four_Pillars.Divides p a) (FTN_V2_Four_Pillars.Divides p b) :=
  fun p a b prime h =>
    FTN_V2_Four_Pillars.split_gcd p a b prime h (FTN_V2_Four_Pillars.euclid_gcd_bezout p a)

def euclid_lemma_staged := N1.atStage 8 euclid_lemma

def indicator : Nat -> Nat -> Nat :=
  fun t p =>
    @N1.sum_ind (FTN_V2_Four_Pillars.E t p) (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E t p))
        (fun
          (_ : N1.Sum (FTN_V2_Four_Pillars.E t p) (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E t p))) =>
          Nat) (FTN_V2_Four_Pillars.nat_dec t p)
        (fun (xl : FTN_V2_Four_Pillars.E t p) => FTN_V2_Four_Pillars.one_nat)
        (fun (xr : FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E t p)) => 0)

def count : (t : Nat) -> (l : Nat) -> FTN_V2_Four_Pillars.Vec l -> Nat :=
  fun t l =>
    N1.nat_ind (fun (k : Nat) => FTN_V2_Four_Pillars.Vec k -> Nat) l (fun (_ : FTN_V2_Four_Pillars.Vec 0) => 0)
        (fun (k : Nat) (tail : (fun (k1 : Nat) => FTN_V2_Four_Pillars.Vec k1 -> Nat) k)
          (v : FTN_V2_Four_Pillars.Vec (Nat.succ k)) => FTN_V2_Four_Pillars.add
          (FTN_V2_Four_Pillars.indicator t (N1.fst v)) (tail (N1.snd v)))

def prime_not_div_one :
    (p : Nat) ->
    FTN_V2_Four_Pillars.IsPrime p ->
    FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.Divides p FTN_V2_Four_Pillars.one_nat) :=
  fun p prime h =>
    let shape := (FTN_V2_Four_Pillars.gt_shape p (N1.fst prime));
    let i := (N1.fst shape);
    let le := (FTN_V2_Four_Pillars.divisor_bound p 0 h);
    let g := (N1.fst le);
    let e :=
        (N1.eq_ind Nat p
          (fun (t : Nat) (_ : N1.Eq Nat p t) => FTN_V2_Four_Pillars.E
            (FTN_V2_Four_Pillars.add g t) FTN_V2_Four_Pillars.one_nat) (N1.snd le)
          (FTN_V2_Four_Pillars.two_more i) (N1.snd shape));
    let h1 :=
        (FTN_V2_Four_Pillars.trans (Nat.succ (FTN_V2_Four_Pillars.add g (Nat.succ i)))
          (FTN_V2_Four_Pillars.add g (FTN_V2_Four_Pillars.two_more i)) FTN_V2_Four_Pillars.one_nat
          (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.add g (FTN_V2_Four_Pillars.two_more i))
            (Nat.succ (FTN_V2_Four_Pillars.add g (Nat.succ i)))
            (FTN_V2_Four_Pillars.add_succ_r g (Nat.succ i))) e);
    let h2 :=
        (FTN_V2_Four_Pillars.trans (Nat.succ (FTN_V2_Four_Pillars.add g i))
          (FTN_V2_Four_Pillars.add g (Nat.succ i)) 0
          (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.add g (Nat.succ i))
            (Nat.succ (FTN_V2_Four_Pillars.add g i)) (FTN_V2_Four_Pillars.add_succ_r g i))
          (FTN_V2_Four_Pillars.succ_inj_sym (FTN_V2_Four_Pillars.add g (Nat.succ i)) 0 h1));
    FTN_V2_Four_Pillars.zero_ne_succ (FTN_V2_Four_Pillars.add g i)
        (FTN_V2_Four_Pillars.sym (Nat.succ (FTN_V2_Four_Pillars.add g i)) 0 h2)

-- Removing one occurrence preserves primality, divides the product by p,
-- and subtracts exactly one from the multiplicity of p.
def Removed : (p : Nat) -> (l : Nat) -> FTN_V2_Four_Pillars.Vec l -> Type 0 :=
  fun p l v =>
    N1.Sig Nat
        (fun (k : Nat) => N1.Sig (FTN_V2_Four_Pillars.Vec k)
          (fun (w : FTN_V2_Four_Pillars.Vec k) => N1.Pair (FTN_V2_Four_Pillars.AllPrime k w)
            (N1.Pair
              (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod l v)
                (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.partial_prod k w) p))
              ((t : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.count t l v)
                (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.indicator t p)
                  (FTN_V2_Four_Pillars.count t k w))))))

def remove_head :
    (p : Nat) ->
    (l : Nat) ->
    (v : FTN_V2_Four_Pillars.Vec (Nat.succ l)) ->
    FTN_V2_Four_Pillars.E p (N1.fst v) ->
    FTN_V2_Four_Pillars.AllPrime l (N1.snd v) ->
    FTN_V2_Four_Pillars.Removed p (Nat.succ l) v :=
  fun p l v e primes =>
    N1.eq_ind Nat (N1.fst v)
        (fun (t : Nat) (_ : N1.Eq Nat (N1.fst v) t) => FTN_V2_Four_Pillars.Removed t (Nat.succ l) v)
        (@N1.Sig.mk Nat
          (fun (k : Nat) => N1.Sig (FTN_V2_Four_Pillars.Vec k)
            (fun (w : FTN_V2_Four_Pillars.Vec k) => N1.Pair (FTN_V2_Four_Pillars.AllPrime k w)
              (N1.Pair
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod (Nat.succ l) v)
                  (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.partial_prod k w) (N1.fst v)))
                ((t : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.count t (Nat.succ l) v)
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.indicator t (N1.fst v))
                    (FTN_V2_Four_Pillars.count t k w)))))) l
          (@N1.Sig.mk (FTN_V2_Four_Pillars.Vec l)
            (fun (w : FTN_V2_Four_Pillars.Vec l) => N1.Pair (FTN_V2_Four_Pillars.AllPrime l w)
              (N1.Pair
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod (Nat.succ l) v)
                  (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.partial_prod l w) (N1.fst v)))
                ((t : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.count t (Nat.succ l) v)
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.indicator t (N1.fst v))
                    (FTN_V2_Four_Pillars.count t l w))))) (N1.snd v)
            (@N1.Sig.mk (FTN_V2_Four_Pillars.AllPrime l (N1.snd v))
              (fun (_ : FTN_V2_Four_Pillars.AllPrime l (N1.snd v)) => N1.Pair
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod (Nat.succ l) v)
                  (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.partial_prod l (N1.snd v)) (N1.fst v)))
                ((t : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.count t (Nat.succ l) v)
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.indicator t (N1.fst v))
                    (FTN_V2_Four_Pillars.count t l (N1.snd v))))) primes
              (@N1.Sig.mk
                (FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod (Nat.succ l) v)
                  (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.partial_prod l (N1.snd v)) (N1.fst v)))
                (fun
                  (_ : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod (Nat.succ l) v)
                    (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.partial_prod l (N1.snd v)) (N1.fst v))) =>
                  (t : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.count t (Nat.succ l) v)
                  (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.indicator t (N1.fst v))
                    (FTN_V2_Four_Pillars.count t l (N1.snd v))))
                (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.partial_prod (Nat.succ l) v))
                (fun (t : Nat) => @N1.Eq.refl Nat (FTN_V2_Four_Pillars.count t (Nat.succ l) v)))))) p
        (FTN_V2_Four_Pillars.sym p (N1.fst v) e)

def remove_tail :
    (p : Nat) ->
    (l : Nat) ->
    (v : FTN_V2_Four_Pillars.Vec (Nat.succ l)) ->
    FTN_V2_Four_Pillars.IsPrime (N1.fst v) ->
    FTN_V2_Four_Pillars.Removed p l (N1.snd v) ->
    FTN_V2_Four_Pillars.Removed p (Nat.succ l) v :=
  fun p l v prime removed =>
    let h := (N1.fst v);
    let k := (N1.fst removed);
    let w := (N1.fst (N1.snd removed));
    let cert := (N1.snd (N1.snd removed));
    let prod := (FTN_V2_Four_Pillars.partial_prod k w);
    let old := (FTN_V2_Four_Pillars.partial_prod l (N1.snd v));
    ⟨Nat.succ k,
      ⟨⟨h, w⟩,
        ⟨⟨prime, N1.fst cert⟩,
          ⟨FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul old h)
              (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul prod p) h)
              (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul prod h) p)
              (FTN_V2_Four_Pillars.cong (fun (x : Nat) => FTN_V2_Four_Pillars.mul x h) old
                (FTN_V2_Four_Pillars.mul prod p) (N1.fst (N1.snd cert)))
              (FTN_V2_Four_Pillars.product_swap prod p h),
            fun t =>
              let H := (FTN_V2_Four_Pillars.indicator t h);
              let P := (FTN_V2_Four_Pillars.indicator t p);
              let c := (FTN_V2_Four_Pillars.count t k w);
              FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add H (FTN_V2_Four_Pillars.count t l (N1.snd v)))
                  (FTN_V2_Four_Pillars.add H (FTN_V2_Four_Pillars.add P c))
                  (FTN_V2_Four_Pillars.add P (FTN_V2_Four_Pillars.add H c))
                  (FTN_V2_Four_Pillars.cong (fun (x : Nat) => FTN_V2_Four_Pillars.add H x)
                    (FTN_V2_Four_Pillars.count t l (N1.snd v)) (FTN_V2_Four_Pillars.add P c)
                    ((N1.snd (N1.snd cert)) t)) (FTN_V2_Four_Pillars.add_swap H P c)⟩⟩⟩⟩

-- [PROVED | CertMLTT | U(0)] remove_prime
def remove_prime :
    (p : Nat) ->
    (l : Nat) ->
    (v : FTN_V2_Four_Pillars.Vec l) ->
    FTN_V2_Four_Pillars.IsPrime p ->
    FTN_V2_Four_Pillars.AllPrime l v ->
    FTN_V2_Four_Pillars.Divides p (FTN_V2_Four_Pillars.partial_prod l v) ->
    FTN_V2_Four_Pillars.Removed p l v :=
  fun p l =>
    N1.nat_ind
        (fun (k : Nat) =>
          (v : FTN_V2_Four_Pillars.Vec k) -> FTN_V2_Four_Pillars.IsPrime p -> FTN_V2_Four_Pillars.AllPrime k v
          -> FTN_V2_Four_Pillars.Divides p
          (FTN_V2_Four_Pillars.partial_prod k v) -> FTN_V2_Four_Pillars.Removed p k v) l
        (fun (v : FTN_V2_Four_Pillars.Vec 0) (prime : FTN_V2_Four_Pillars.IsPrime p)
          (_ : FTN_V2_Four_Pillars.AllPrime 0 v)
          (h : FTN_V2_Four_Pillars.Divides p (FTN_V2_Four_Pillars.partial_prod 0 v)) => N1.empty_elim
          (FTN_V2_Four_Pillars.Removed p 0 v) (FTN_V2_Four_Pillars.prime_not_div_one p prime h))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) =>
              (v : FTN_V2_Four_Pillars.Vec k1) -> FTN_V2_Four_Pillars.IsPrime p -> FTN_V2_Four_Pillars.AllPrime
              k1 v -> FTN_V2_Four_Pillars.Divides p
              (FTN_V2_Four_Pillars.partial_prod k1 v) -> FTN_V2_Four_Pillars.Removed p k1 v) k)
          (v : FTN_V2_Four_Pillars.Vec (Nat.succ k)) (prime : FTN_V2_Four_Pillars.IsPrime p)
          (all : FTN_V2_Four_Pillars.AllPrime (Nat.succ k) v)
          (h : FTN_V2_Four_Pillars.Divides p (FTN_V2_Four_Pillars.partial_prod (Nat.succ k) v)) => let head :=
          (N1.fst v); let tail := (N1.snd v); @N1.sum_ind
          (FTN_V2_Four_Pillars.Divides p (FTN_V2_Four_Pillars.partial_prod k tail))
          (FTN_V2_Four_Pillars.Divides p head)
          (fun
            (_ : N1.Sum (FTN_V2_Four_Pillars.Divides p (FTN_V2_Four_Pillars.partial_prod k tail))
              (FTN_V2_Four_Pillars.Divides p head)) => FTN_V2_Four_Pillars.Removed p (Nat.succ k) v)
          (FTN_V2_Four_Pillars.euclid_lemma p (FTN_V2_Four_Pillars.partial_prod k tail) head prime h)
          (fun
            (dt : FTN_V2_Four_Pillars.Divides p (FTN_V2_Four_Pillars.partial_prod k tail)) =>
            FTN_V2_Four_Pillars.remove_tail p k v (N1.fst all) (ih tail prime (N1.snd all) dt))
          (fun (dh : FTN_V2_Four_Pillars.Divides p head) => @N1.sum_ind
            (N1.Eq Nat p FTN_V2_Four_Pillars.one_nat) (N1.Eq Nat p (N1.fst v))
            (fun
              (_ : N1.Sum (N1.Eq Nat p FTN_V2_Four_Pillars.one_nat) (N1.Eq Nat p (N1.fst v))) =>
              FTN_V2_Four_Pillars.Removed p (Nat.succ k) v) ((N1.snd (N1.fst all)) p dh)
            (fun (e : N1.Eq Nat p FTN_V2_Four_Pillars.one_nat) => N1.empty_elim
              ((fun
                  (_ : N1.Sum (N1.Eq Nat p FTN_V2_Four_Pillars.one_nat) (N1.Eq Nat p (N1.fst v))) =>
                  FTN_V2_Four_Pillars.Removed p (Nat.succ k) v)
                (@N1.Sum.inl (N1.Eq Nat p FTN_V2_Four_Pillars.one_nat) (N1.Eq Nat p (N1.fst v)) e))
              ((N1.snd (FTN_V2_Four_Pillars.prime_non_degeneracy p prime)) e))
            (fun (e : N1.Eq Nat p (N1.fst v)) => FTN_V2_Four_Pillars.remove_head p k v e (N1.snd all))))

def remove_prime_staged := N1.atStage 8 remove_prime

def SameMultiset : (l : Nat) -> FTN_V2_Four_Pillars.Vec l -> (m : Nat) -> FTN_V2_Four_Pillars.Vec m -> Type 0 :=
  fun l v m w =>
    (t : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.count t l v) (FTN_V2_Four_Pillars.count t m w)

def prime_cancel :
    (p : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    FTN_V2_Four_Pillars.IsPrime p ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul a p) (FTN_V2_Four_Pillars.mul b p) ->
    FTN_V2_Four_Pillars.E a b :=
  fun p a b prime h =>
    let shape := (FTN_V2_Four_Pillars.gt_shape p (N1.fst prime));
    let i := (N1.fst shape);
    FTN_V2_Four_Pillars.mul_cancel_r_pos (Nat.succ i) a b
        (N1.eq_ind Nat p
          (fun (t : Nat) (_ : N1.Eq Nat p t) => FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul a t)
            (FTN_V2_Four_Pillars.mul b t)) h (FTN_V2_Four_Pillars.two_more i) (N1.snd shape))

def match_removed :
    (l : Nat) ->
    (v : FTN_V2_Four_Pillars.Vec (Nat.succ l)) ->
    (m : Nat) ->
    (w : FTN_V2_Four_Pillars.Vec m) ->
    FTN_V2_Four_Pillars.AllPrime (Nat.succ l) v ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod (Nat.succ l) v)
        (FTN_V2_Four_Pillars.partial_prod m w) ->
    ((k : Nat) -> (z : FTN_V2_Four_Pillars.Vec k) -> FTN_V2_Four_Pillars.AllPrime k z -> FTN_V2_Four_Pillars.E
          (FTN_V2_Four_Pillars.partial_prod l (N1.snd v))
          (FTN_V2_Four_Pillars.partial_prod k z) -> FTN_V2_Four_Pillars.SameMultiset l (N1.snd v) k z) ->
    FTN_V2_Four_Pillars.Removed (N1.fst v) m w ->
    FTN_V2_Four_Pillars.SameMultiset (Nat.succ l) v m w :=
  fun l v m w all h ih removed =>
    let p := (N1.fst v);
    let tail := (N1.snd v);
    let k := (N1.fst removed);
    let z := (N1.fst (N1.snd removed));
    let cert := (N1.snd (N1.snd removed));
    let x := (FTN_V2_Four_Pillars.partial_prod l tail);
    let y := (FTN_V2_Four_Pillars.partial_prod k z);
    let eq :=
        (FTN_V2_Four_Pillars.prime_cancel p x y (N1.fst all)
          (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul x p) (FTN_V2_Four_Pillars.partial_prod m w)
            (FTN_V2_Four_Pillars.mul y p) h (N1.fst (N1.snd cert))));
    let counts := (ih k z (N1.fst cert) eq);
    fun t =>
      let i := (FTN_V2_Four_Pillars.indicator t p);
      FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add i (FTN_V2_Four_Pillars.count t l tail))
          (FTN_V2_Four_Pillars.add i (FTN_V2_Four_Pillars.count t k z)) (FTN_V2_Four_Pillars.count t m w)
          (FTN_V2_Four_Pillars.cong (fun (x1 : Nat) => FTN_V2_Four_Pillars.add i x1)
            (FTN_V2_Four_Pillars.count t l tail) (FTN_V2_Four_Pillars.count t k z) (counts t))
          (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.count t m w)
            (FTN_V2_Four_Pillars.add i (FTN_V2_Four_Pillars.count t k z)) ((N1.snd (N1.snd cert)) t))

-- [PROVED | CertMLTT | U(0)] fta_uniqueness
def fta_uniqueness :
    (l : Nat) ->
    (v : FTN_V2_Four_Pillars.Vec l) ->
    (m : Nat) ->
    (w : FTN_V2_Four_Pillars.Vec m) ->
    FTN_V2_Four_Pillars.AllPrime l v ->
    FTN_V2_Four_Pillars.AllPrime m w ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod l v) (FTN_V2_Four_Pillars.partial_prod m w) ->
    FTN_V2_Four_Pillars.SameMultiset l v m w :=
  fun l =>
    N1.nat_ind
        (fun (k : Nat) => (v : FTN_V2_Four_Pillars.Vec k) -> (m : Nat) ->
          (w : FTN_V2_Four_Pillars.Vec m) -> FTN_V2_Four_Pillars.AllPrime k v -> FTN_V2_Four_Pillars.AllPrime m
          w -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod k v)
          (FTN_V2_Four_Pillars.partial_prod m w) -> FTN_V2_Four_Pillars.SameMultiset k v m w) l
        (fun (v : FTN_V2_Four_Pillars.Vec 0) (m : Nat) => N1.nat_ind
          (fun (j : Nat) =>
            (w : FTN_V2_Four_Pillars.Vec j) -> FTN_V2_Four_Pillars.AllPrime 0 v -> FTN_V2_Four_Pillars.AllPrime
            j w -> FTN_V2_Four_Pillars.E FTN_V2_Four_Pillars.one_nat
            (FTN_V2_Four_Pillars.partial_prod j w) -> FTN_V2_Four_Pillars.SameMultiset 0 v j w) m
          (fun (w : FTN_V2_Four_Pillars.Vec 0) (_ : FTN_V2_Four_Pillars.AllPrime 0 v)
            (_ : FTN_V2_Four_Pillars.AllPrime 0 w)
            (_ : FTN_V2_Four_Pillars.E FTN_V2_Four_Pillars.one_nat (FTN_V2_Four_Pillars.partial_prod 0 w))
            (t : Nat) => @N1.Eq.refl Nat (FTN_V2_Four_Pillars.count t 0 v))
          (fun (j : Nat)
            (_ :
              (fun (j1 : Nat) =>
                (w : FTN_V2_Four_Pillars.Vec j1) -> FTN_V2_Four_Pillars.AllPrime 0 v ->
                FTN_V2_Four_Pillars.AllPrime j1 w -> FTN_V2_Four_Pillars.E FTN_V2_Four_Pillars.one_nat
                (FTN_V2_Four_Pillars.partial_prod j1 w) -> FTN_V2_Four_Pillars.SameMultiset 0 v j1 w) j)
            (w : FTN_V2_Four_Pillars.Vec (Nat.succ j)) (_ : FTN_V2_Four_Pillars.AllPrime 0 v)
            (all : FTN_V2_Four_Pillars.AllPrime (Nat.succ j) w)
            (h : FTN_V2_Four_Pillars.E FTN_V2_Four_Pillars.one_nat
              (FTN_V2_Four_Pillars.partial_prod (Nat.succ j) w)) => N1.empty_elim
            (FTN_V2_Four_Pillars.SameMultiset 0 v (Nat.succ j) w)
            (FTN_V2_Four_Pillars.prime_not_div_one (N1.fst w) (N1.fst all)
              (@N1.Sig.mk Nat
                (fun (q : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul q (N1.fst w)) FTN_V2_Four_Pillars.one_nat)
                (FTN_V2_Four_Pillars.partial_prod j (N1.snd w))
                (FTN_V2_Four_Pillars.sym FTN_V2_Four_Pillars.one_nat
                  (FTN_V2_Four_Pillars.partial_prod (Nat.succ j) w) h)))))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => (v : FTN_V2_Four_Pillars.Vec k1) -> (m : Nat) ->
              (w : FTN_V2_Four_Pillars.Vec m) -> FTN_V2_Four_Pillars.AllPrime k1 v ->
              FTN_V2_Four_Pillars.AllPrime m w -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod k1 v)
              (FTN_V2_Four_Pillars.partial_prod m w) -> FTN_V2_Four_Pillars.SameMultiset k1 v m w) k)
          (v : FTN_V2_Four_Pillars.Vec (Nat.succ k)) (m : Nat) (w : FTN_V2_Four_Pillars.Vec m)
          (all : FTN_V2_Four_Pillars.AllPrime (Nat.succ k) v) (av : FTN_V2_Four_Pillars.AllPrime m w)
          (h : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod (Nat.succ k) v)
            (FTN_V2_Four_Pillars.partial_prod m w)) => FTN_V2_Four_Pillars.match_removed k v m w all h
          (fun (j : Nat) (z : FTN_V2_Four_Pillars.Vec j) (az : FTN_V2_Four_Pillars.AllPrime j z)
            (e : FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.partial_prod k (N1.snd v))
              (FTN_V2_Four_Pillars.partial_prod j z)) => ih (N1.snd v) j z (N1.snd all) az e)
          (FTN_V2_Four_Pillars.remove_prime (N1.fst v) m w (N1.fst all) av
            (@N1.Sig.mk Nat
              (fun (q : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.mul q (N1.fst v))
                (FTN_V2_Four_Pillars.partial_prod m w)) (FTN_V2_Four_Pillars.partial_prod k (N1.snd v)) h)))

def fta_uniqueness_staged := N1.atStage 8 fta_uniqueness

-- Canonical polynomial syntax. A polynomial is an ordered list of monomials.
-- A monomial is an ordered list of variable indices. Repetition records
-- coefficients in the outer list and exponents in the inner list.
def Seq : Type 0 -> Nat -> Type 0 :=
  fun A n =>
    N1.nat_ind (fun (_ : Nat) => Type 0) n N1.Unit
        (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair A V)

def v_List : Type 0 -> Type 0 :=
  fun A => N1.Sig Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq A n)

def nil : (A : Type 0) -> FTN_V2_Four_Pillars.v_List A :=
  fun A => ⟨0, N1.Unit.tt⟩

def cons : (A : Type 0) -> A -> FTN_V2_Four_Pillars.v_List A -> FTN_V2_Four_Pillars.v_List A :=
  fun A x s => ⟨Nat.succ (N1.fst s), ⟨x, N1.snd s⟩⟩

def list_rec :
    (A : Type 0) ->
    (B : Type 0) ->
    B ->
    (A -> FTN_V2_Four_Pillars.v_List A -> B -> B) ->
    FTN_V2_Four_Pillars.v_List A ->
    B :=
  fun A B z step s =>
    (N1.nat_ind (fun (n : Nat) => FTN_V2_Four_Pillars.Seq A n -> B) (N1.fst s)
          (fun (_ : FTN_V2_Four_Pillars.Seq A 0) => z)
          (fun (k : Nat) (ih : (fun (n : Nat) => FTN_V2_Four_Pillars.Seq A n -> B) k)
            (v : FTN_V2_Four_Pillars.Seq A (Nat.succ k)) => step (N1.fst v)
            (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq A n) k (N1.snd v)) (ih (N1.snd v))))
        (N1.snd s)

def list_proof :
    (A : Type 0) ->
    (P : FTN_V2_Four_Pillars.v_List A -> Type 0) ->
    ((u : N1.Unit) -> P (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq A n) 0 u)) ->
    ((k : Nat) -> (v : FTN_V2_Four_Pillars.Seq A (Nat.succ k)) -> P
          (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq A n) k (N1.snd v)) -> P
          (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq A n) (Nat.succ k) v)) ->
    (n : Nat) ->
    (v : FTN_V2_Four_Pillars.Seq A n) ->
    P (@N1.Sig.mk Nat (fun (n1 : Nat) => FTN_V2_Four_Pillars.Seq A n1) n v) :=
  fun A P base step n =>
    N1.nat_ind
        (fun (k : Nat) => (v : FTN_V2_Four_Pillars.Seq A k) -> P
          (@N1.Sig.mk Nat (fun (n1 : Nat) => FTN_V2_Four_Pillars.Seq A n1) k v)) n base
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => (v : FTN_V2_Four_Pillars.Seq A k1) -> P
              (@N1.Sig.mk Nat (fun (n1 : Nat) => FTN_V2_Four_Pillars.Seq A n1) k1 v)) k)
          (v : FTN_V2_Four_Pillars.Seq A (Nat.succ k)) => step k v (ih (N1.snd v)))

def nat_le_bool : Nat -> Nat -> N1.Bool :=
  fun a =>
    N1.nat_ind (fun (_ : Nat) => Nat -> N1.Bool) a (fun (_ : Nat) => N1.Bool.btrue)
        (fun (nk : Nat) (ih : (fun (_ : Nat) => Nat -> N1.Bool) nk) (b : Nat) => N1.nat_ind
          (fun (_ : Nat) => N1.Bool) b N1.Bool.bfalse
          (fun (j : Nat) (_ : (fun (_ : Nat) => N1.Bool) j) => ih j))

def Mono : Type 0 :=
  FTN_V2_Four_Pillars.v_List Nat

def Poly : Type 0 :=
  FTN_V2_Four_Pillars.v_List FTN_V2_Four_Pillars.Mono

def mono_le_bool : FTN_V2_Four_Pillars.Mono -> FTN_V2_Four_Pillars.Mono -> N1.Bool :=
  FTN_V2_Four_Pillars.list_rec Nat (FTN_V2_Four_Pillars.Mono -> N1.Bool)
      (fun (_ : FTN_V2_Four_Pillars.Mono) => N1.Bool.btrue)
      (fun (a : Nat) (_ : FTN_V2_Four_Pillars.v_List Nat) (compare : FTN_V2_Four_Pillars.Mono -> N1.Bool)
        (s : FTN_V2_Four_Pillars.Mono) =>
        (N1.nat_ind (fun (k : Nat) => FTN_V2_Four_Pillars.Seq Nat k -> N1.Bool) (N1.fst s)
          (fun (_ : FTN_V2_Four_Pillars.Seq Nat 0) => N1.Bool.bfalse)
          (fun (k : Nat) (_ : (fun (k1 : Nat) => FTN_V2_Four_Pillars.Seq Nat k1 -> N1.Bool) k)
            (v : FTN_V2_Four_Pillars.Seq Nat (Nat.succ k)) => let b := (N1.fst v); N1.bool_ind
            (fun (_ : N1.Bool) => N1.Bool) (FTN_V2_Four_Pillars.nat_le_bool a b)
            (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) (FTN_V2_Four_Pillars.nat_le_bool b a)
              (compare (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq Nat n) k (N1.snd v)))
              N1.Bool.btrue) N1.Bool.bfalse)) (N1.snd s))

def insert :
    (A : Type 0) ->
    (A -> A -> N1.Bool) ->
    A ->
    FTN_V2_Four_Pillars.v_List A ->
    FTN_V2_Four_Pillars.v_List A :=
  fun A le x =>
    FTN_V2_Four_Pillars.list_rec A (FTN_V2_Four_Pillars.v_List A)
        (FTN_V2_Four_Pillars.cons A x (FTN_V2_Four_Pillars.nil A))
        (fun (y : A) (ys : FTN_V2_Four_Pillars.v_List A) (ih : FTN_V2_Four_Pillars.v_List A) => N1.bool_ind
          (fun (_ : N1.Bool) => FTN_V2_Four_Pillars.v_List A) (le x y)
          (FTN_V2_Four_Pillars.cons A x (FTN_V2_Four_Pillars.cons A y ys)) (FTN_V2_Four_Pillars.cons A y ih))

def fold_values : (A : Type 0) -> Nat -> (Nat -> Nat -> Nat) ->
    (A -> Nat) -> FTN_V2_Four_Pillars.v_List A -> Nat :=
  fun A unit op value =>
    FTN_V2_Four_Pillars.list_rec A Nat unit
        (fun (x : A) (_ : FTN_V2_Four_Pillars.v_List A) (ih : Nat) => op (value x) ih)

def SwapLaw : (Nat -> Nat -> Nat) -> Type 0 :=
  fun op =>
    (x : Nat) -> (y : Nat) -> (z : Nat) -> FTN_V2_Four_Pillars.E (op x (op y z)) (op y (op x z))

def insert_sound :
    (A : Type 0) ->
    (le : A -> A -> N1.Bool) ->
    (unit : Nat) ->
    (op : Nat -> Nat -> Nat) ->
    (value : A -> Nat) ->
    FTN_V2_Four_Pillars.SwapLaw op ->
    (x : A) ->
    (s : FTN_V2_Four_Pillars.v_List A) ->
    FTN_V2_Four_Pillars.E
        (FTN_V2_Four_Pillars.fold_values A unit op value (FTN_V2_Four_Pillars.insert A le x s))
        (op (value x) (FTN_V2_Four_Pillars.fold_values A unit op value s)) :=
  fun A le unit op value swap x s =>
    let ev := (FTN_V2_Four_Pillars.fold_values A unit op value);
    FTN_V2_Four_Pillars.list_proof A
        (fun (z : FTN_V2_Four_Pillars.v_List A) => FTN_V2_Four_Pillars.E
          (ev (FTN_V2_Four_Pillars.insert A le x z)) (op (value x) (ev z)))
        (fun (u : N1.Unit) => @N1.Eq.refl Nat
          (ev
            (FTN_V2_Four_Pillars.insert A le x
              (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq A n) 0 u))))
        (fun (k : Nat) (v : FTN_V2_Four_Pillars.Seq A (Nat.succ k))
          (ih :
            (fun (z : FTN_V2_Four_Pillars.v_List A) => FTN_V2_Four_Pillars.E
              (ev (FTN_V2_Four_Pillars.insert A le x z)) (op (value x) (ev z)))
            (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq A n) k (N1.snd v))) => let y :=
          (N1.fst v); let ys : (FTN_V2_Four_Pillars.v_List A) :=
          (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq A n) k (N1.snd v)); let ins :=
          (FTN_V2_Four_Pillars.insert A le x ys); N1.bool_ind
          (fun (b : N1.Bool) => FTN_V2_Four_Pillars.E
            (ev
              (N1.bool_ind (fun (_ : N1.Bool) => FTN_V2_Four_Pillars.v_List A) b
                (FTN_V2_Four_Pillars.cons A x (FTN_V2_Four_Pillars.cons A y ys))
                (FTN_V2_Four_Pillars.cons A y ins))) (op (value x) (op (value y) (ev ys)))) (le x y)
          (@N1.Eq.refl Nat
            (ev
              (N1.bool_ind (fun (_ : N1.Bool) => FTN_V2_Four_Pillars.v_List A) N1.Bool.btrue
                (FTN_V2_Four_Pillars.cons A x (FTN_V2_Four_Pillars.cons A y ys))
                (FTN_V2_Four_Pillars.cons A y ins))))
          (FTN_V2_Four_Pillars.trans (op (value y) (ev ins)) (op (value y) (op (value x) (ev ys)))
            (op (value x) (op (value y) (ev ys)))
            (FTN_V2_Four_Pillars.cong (fun (t : Nat) => op (value y) t) (ev ins) (op (value x) (ev ys)) ih)
            (swap (value y) (value x) (ev ys)))) (N1.fst s) (N1.snd s)

def merge :
    (A : Type 0) ->
    (A -> A -> N1.Bool) ->
    FTN_V2_Four_Pillars.v_List A ->
    FTN_V2_Four_Pillars.v_List A ->
    FTN_V2_Four_Pillars.v_List A :=
  fun A le xs ys =>
    FTN_V2_Four_Pillars.list_rec A (FTN_V2_Four_Pillars.v_List A) ys
        (fun (x : A) (_ : FTN_V2_Four_Pillars.v_List A)
          (ih : FTN_V2_Four_Pillars.v_List A) => FTN_V2_Four_Pillars.insert A le x ih) xs

def AssocLaw : (Nat -> Nat -> Nat) -> Type 0 :=
  fun op =>
    (x : Nat) -> (y : Nat) -> (z : Nat) -> FTN_V2_Four_Pillars.E (op (op x y) z) (op x (op y z))

def merge_sound :
    (A : Type 0) ->
    (le : A -> A -> N1.Bool) ->
    (unit : Nat) ->
    (op : Nat -> Nat -> Nat) ->
    (value : A -> Nat) ->
    ((y : Nat) -> FTN_V2_Four_Pillars.E (op unit y) y) ->
    FTN_V2_Four_Pillars.AssocLaw op ->
    FTN_V2_Four_Pillars.SwapLaw op ->
    (xs : FTN_V2_Four_Pillars.v_List A) ->
    (ys : FTN_V2_Four_Pillars.v_List A) ->
    FTN_V2_Four_Pillars.E
        (FTN_V2_Four_Pillars.fold_values A unit op value (FTN_V2_Four_Pillars.merge A le xs ys))
        (op (FTN_V2_Four_Pillars.fold_values A unit op value xs)
          (FTN_V2_Four_Pillars.fold_values A unit op value ys)) :=
  fun A le unit op value left_id assoc swap xs ys =>
    let ev := (FTN_V2_Four_Pillars.fold_values A unit op value);
    FTN_V2_Four_Pillars.list_proof A
        (fun (z : FTN_V2_Four_Pillars.v_List A) => FTN_V2_Four_Pillars.E
          (ev (FTN_V2_Four_Pillars.merge A le z ys)) (op (ev z) (ev ys)))
        (fun (u : N1.Unit) => FTN_V2_Four_Pillars.sym (op unit (ev ys)) (ev ys) (left_id (ev ys)))
        (fun (k : Nat) (v : FTN_V2_Four_Pillars.Seq A (Nat.succ k))
          (ih :
            (fun (z : FTN_V2_Four_Pillars.v_List A) => FTN_V2_Four_Pillars.E
              (ev (FTN_V2_Four_Pillars.merge A le z ys)) (op (ev z) (ev ys)))
            (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq A n) k (N1.snd v))) => let x :=
          (N1.fst v); let tail : (FTN_V2_Four_Pillars.v_List A) :=
          (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq A n) k (N1.snd v)); let merged :=
          (FTN_V2_Four_Pillars.merge A le tail ys); let a := (value x); let b := (ev tail); let c :=
          (ev ys); FTN_V2_Four_Pillars.trans (ev (FTN_V2_Four_Pillars.insert A le x merged)) (op a (ev merged))
          (op (op a b) c) (FTN_V2_Four_Pillars.insert_sound A le unit op value swap x merged)
          (FTN_V2_Four_Pillars.trans (op a (ev merged)) (op a (op b c)) (op (op a b) c)
            (FTN_V2_Four_Pillars.cong (fun (t : Nat) => op a t) (ev merged) (op b c) ih)
            (FTN_V2_Four_Pillars.sym (op (op a b) c) (op a (op b c)) (assoc a b c)))) (N1.fst xs) (N1.snd xs)

def mul_swap : FTN_V2_Four_Pillars.SwapLaw FTN_V2_Four_Pillars.mul :=
  fun x y z =>
    FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul x (FTN_V2_Four_Pillars.mul y z))
        (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul x y) z)
        (FTN_V2_Four_Pillars.mul y (FTN_V2_Four_Pillars.mul x z))
        (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul x y) z)
          (FTN_V2_Four_Pillars.mul x (FTN_V2_Four_Pillars.mul y z)) (FTN_V2_Four_Pillars.mul_assoc x y z))
        (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul x y) z)
          (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mul y x) z)
          (FTN_V2_Four_Pillars.mul y (FTN_V2_Four_Pillars.mul x z))
          (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.mul t z)
            (FTN_V2_Four_Pillars.mul x y) (FTN_V2_Four_Pillars.mul y x) (FTN_V2_Four_Pillars.mul_comm x y))
          (FTN_V2_Four_Pillars.mul_assoc y x z))

def mono_eval : (Nat -> Nat) -> FTN_V2_Four_Pillars.Mono -> Nat :=
  fun rho =>
    FTN_V2_Four_Pillars.fold_values Nat FTN_V2_Four_Pillars.one_nat FTN_V2_Four_Pillars.mul rho

def poly_eval : (Nat -> Nat) -> FTN_V2_Four_Pillars.Poly -> Nat :=
  fun rho =>
    FTN_V2_Four_Pillars.fold_values FTN_V2_Four_Pillars.Mono 0 FTN_V2_Four_Pillars.add
        (FTN_V2_Four_Pillars.mono_eval rho)

def mono_mul : FTN_V2_Four_Pillars.Mono -> FTN_V2_Four_Pillars.Mono -> FTN_V2_Four_Pillars.Mono :=
  FTN_V2_Four_Pillars.merge Nat FTN_V2_Four_Pillars.nat_le_bool

def poly_add : FTN_V2_Four_Pillars.Poly -> FTN_V2_Four_Pillars.Poly -> FTN_V2_Four_Pillars.Poly :=
  FTN_V2_Four_Pillars.merge FTN_V2_Four_Pillars.Mono FTN_V2_Four_Pillars.mono_le_bool

def mono_mul_sound :
    (rho : Nat -> Nat) ->
    (x : FTN_V2_Four_Pillars.Mono) ->
    (y : FTN_V2_Four_Pillars.Mono) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mono_eval rho (FTN_V2_Four_Pillars.mono_mul x y))
        (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mono_eval rho x) (FTN_V2_Four_Pillars.mono_eval rho y)) :=
  fun rho =>
    FTN_V2_Four_Pillars.merge_sound Nat FTN_V2_Four_Pillars.nat_le_bool FTN_V2_Four_Pillars.one_nat
        FTN_V2_Four_Pillars.mul rho FTN_V2_Four_Pillars.mul_one_l FTN_V2_Four_Pillars.mul_assoc
        FTN_V2_Four_Pillars.mul_swap

def add_left_id : (n : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add 0 n) n :=
  fun n => @N1.Eq.refl Nat (FTN_V2_Four_Pillars.add 0 n)

def add_associative : FTN_V2_Four_Pillars.AssocLaw FTN_V2_Four_Pillars.add :=
  FTN_V2_Four_Pillars.add_assoc

def add_swappable : FTN_V2_Four_Pillars.SwapLaw FTN_V2_Four_Pillars.add :=
  FTN_V2_Four_Pillars.add_swap

def poly_add_sound :
    (rho : Nat -> Nat) ->
    (x : FTN_V2_Four_Pillars.Poly) ->
    (y : FTN_V2_Four_Pillars.Poly) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.poly_eval rho (FTN_V2_Four_Pillars.poly_add x y))
        (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.poly_eval rho x) (FTN_V2_Four_Pillars.poly_eval rho y)) :=
  fun rho x y =>
    FTN_V2_Four_Pillars.merge_sound FTN_V2_Four_Pillars.Mono FTN_V2_Four_Pillars.mono_le_bool 0
        FTN_V2_Four_Pillars.add
        (FTN_V2_Four_Pillars.mono_eval rho) FTN_V2_Four_Pillars.add_left_id FTN_V2_Four_Pillars.add_associative
        FTN_V2_Four_Pillars.add_swappable x y

def times_mono : FTN_V2_Four_Pillars.Mono -> FTN_V2_Four_Pillars.Poly -> FTN_V2_Four_Pillars.Poly :=
  fun m =>
    FTN_V2_Four_Pillars.list_rec FTN_V2_Four_Pillars.Mono FTN_V2_Four_Pillars.Poly
        (FTN_V2_Four_Pillars.nil FTN_V2_Four_Pillars.Mono)
        (fun (x : FTN_V2_Four_Pillars.Mono) (_ : FTN_V2_Four_Pillars.v_List FTN_V2_Four_Pillars.Mono)
          (acc : FTN_V2_Four_Pillars.Poly) => FTN_V2_Four_Pillars.insert FTN_V2_Four_Pillars.Mono
          FTN_V2_Four_Pillars.mono_le_bool (FTN_V2_Four_Pillars.mono_mul m x) acc)

def poly_mul : FTN_V2_Four_Pillars.Poly -> FTN_V2_Four_Pillars.Poly -> FTN_V2_Four_Pillars.Poly :=
  fun p q =>
    FTN_V2_Four_Pillars.list_rec FTN_V2_Four_Pillars.Mono FTN_V2_Four_Pillars.Poly
        (FTN_V2_Four_Pillars.nil FTN_V2_Four_Pillars.Mono)
        (fun (m : FTN_V2_Four_Pillars.Mono) (_ : FTN_V2_Four_Pillars.v_List FTN_V2_Four_Pillars.Mono)
          (acc : FTN_V2_Four_Pillars.Poly) => FTN_V2_Four_Pillars.poly_add
          (FTN_V2_Four_Pillars.times_mono m q) acc) p

def times_mono_sound :
    (rho : Nat -> Nat) ->
    (m : FTN_V2_Four_Pillars.Mono) ->
    (q : FTN_V2_Four_Pillars.Poly) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.poly_eval rho (FTN_V2_Four_Pillars.times_mono m q))
        (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.mono_eval rho m) (FTN_V2_Four_Pillars.poly_eval rho q)) :=
  fun rho m q =>
    let ev := (FTN_V2_Four_Pillars.poly_eval rho);
    let val := (FTN_V2_Four_Pillars.mono_eval rho);
    let a := (val m);
    FTN_V2_Four_Pillars.list_proof FTN_V2_Four_Pillars.Mono
        (fun (z : FTN_V2_Four_Pillars.v_List FTN_V2_Four_Pillars.Mono) => FTN_V2_Four_Pillars.E
          (ev (FTN_V2_Four_Pillars.times_mono m z)) (FTN_V2_Four_Pillars.mul a (ev z)))
        (fun (u : N1.Unit) => FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.mul a 0) 0
          (FTN_V2_Four_Pillars.mul_zero_r a))
        (fun (k : Nat) (v : FTN_V2_Four_Pillars.Seq FTN_V2_Four_Pillars.Mono (Nat.succ k))
          (ih :
            (fun (z : FTN_V2_Four_Pillars.v_List FTN_V2_Four_Pillars.Mono) => FTN_V2_Four_Pillars.E
              (ev (FTN_V2_Four_Pillars.times_mono m z)) (FTN_V2_Four_Pillars.mul a (ev z)))
            (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq FTN_V2_Four_Pillars.Mono n) k
              (N1.snd v))) => let x := (N1.fst v); let tail : (FTN_V2_Four_Pillars.Poly) :=
          (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq FTN_V2_Four_Pillars.Mono n) k (N1.snd v));
          let acc := (FTN_V2_Four_Pillars.times_mono m tail); let prod :=
          (FTN_V2_Four_Pillars.mono_mul m x); let b := (val x); let c := (ev tail); FTN_V2_Four_Pillars.trans
          (ev (FTN_V2_Four_Pillars.insert FTN_V2_Four_Pillars.Mono FTN_V2_Four_Pillars.mono_le_bool prod acc))
          (FTN_V2_Four_Pillars.add (val prod) (ev acc))
          (FTN_V2_Four_Pillars.mul a (FTN_V2_Four_Pillars.add b c))
          (FTN_V2_Four_Pillars.insert_sound FTN_V2_Four_Pillars.Mono FTN_V2_Four_Pillars.mono_le_bool 0
            FTN_V2_Four_Pillars.add val FTN_V2_Four_Pillars.add_swap prod acc)
          (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add (val prod) (ev acc))
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul a b) (ev acc))
            (FTN_V2_Four_Pillars.mul a (FTN_V2_Four_Pillars.add b c))
            (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.add t (ev acc)) (val prod)
              (FTN_V2_Four_Pillars.mul a b) (FTN_V2_Four_Pillars.mono_mul_sound rho m x))
            (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul a b) (ev acc))
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul a b) (FTN_V2_Four_Pillars.mul a c))
              (FTN_V2_Four_Pillars.mul a (FTN_V2_Four_Pillars.add b c))
              (FTN_V2_Four_Pillars.cong
                (fun (t : Nat) => FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul a b) t) (ev acc)
                (FTN_V2_Four_Pillars.mul a c) ih)
              (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.mul a (FTN_V2_Four_Pillars.add b c))
                (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul a b) (FTN_V2_Four_Pillars.mul a c))
                (FTN_V2_Four_Pillars.mul_dist_r a b c))))) (N1.fst q) (N1.snd q)

def poly_mul_sound :
    (rho : Nat -> Nat) ->
    (p : FTN_V2_Four_Pillars.Poly) ->
    (q : FTN_V2_Four_Pillars.Poly) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.poly_eval rho (FTN_V2_Four_Pillars.poly_mul p q))
        (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.poly_eval rho p) (FTN_V2_Four_Pillars.poly_eval rho q)) :=
  fun rho p q =>
    let ev := (FTN_V2_Four_Pillars.poly_eval rho);
    let val := (FTN_V2_Four_Pillars.mono_eval rho);
    let c := (ev q);
    FTN_V2_Four_Pillars.list_proof FTN_V2_Four_Pillars.Mono
        (fun (z : FTN_V2_Four_Pillars.v_List FTN_V2_Four_Pillars.Mono) => FTN_V2_Four_Pillars.E
          (ev (FTN_V2_Four_Pillars.poly_mul z q)) (FTN_V2_Four_Pillars.mul (ev z) c))
        (fun (u : N1.Unit) => @N1.Eq.refl Nat
          (ev
            (FTN_V2_Four_Pillars.poly_mul
              (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq FTN_V2_Four_Pillars.Mono n) 0 u) q)))
        (fun (k : Nat) (v : FTN_V2_Four_Pillars.Seq FTN_V2_Four_Pillars.Mono (Nat.succ k))
          (ih :
            (fun (z : FTN_V2_Four_Pillars.v_List FTN_V2_Four_Pillars.Mono) => FTN_V2_Four_Pillars.E
              (ev (FTN_V2_Four_Pillars.poly_mul z q)) (FTN_V2_Four_Pillars.mul (ev z) c))
            (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq FTN_V2_Four_Pillars.Mono n) k
              (N1.snd v))) => let m := (N1.fst v); let tail : (FTN_V2_Four_Pillars.Poly) :=
          (@N1.Sig.mk Nat (fun (n : Nat) => FTN_V2_Four_Pillars.Seq FTN_V2_Four_Pillars.Mono n) k (N1.snd v));
          let acc := (FTN_V2_Four_Pillars.poly_mul tail q); let row :=
          (FTN_V2_Four_Pillars.times_mono m q); let a := (val m); let b := (ev tail); FTN_V2_Four_Pillars.trans
          (ev (FTN_V2_Four_Pillars.poly_add row acc)) (FTN_V2_Four_Pillars.add (ev row) (ev acc))
          (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add a b) c)
          (FTN_V2_Four_Pillars.poly_add_sound rho row acc)
          (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add (ev row) (ev acc))
            (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul a c) (ev acc))
            (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add a b) c)
            (FTN_V2_Four_Pillars.cong (fun (t : Nat) => FTN_V2_Four_Pillars.add t (ev acc)) (ev row)
              (FTN_V2_Four_Pillars.mul a c) (FTN_V2_Four_Pillars.times_mono_sound rho m q))
            (FTN_V2_Four_Pillars.trans (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul a c) (ev acc))
              (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul a c) (FTN_V2_Four_Pillars.mul b c))
              (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add a b) c)
              (FTN_V2_Four_Pillars.cong
                (fun (t : Nat) => FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul a c) t) (ev acc)
                (FTN_V2_Four_Pillars.mul b c) ih)
              (FTN_V2_Four_Pillars.sym (FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.add a b) c)
                (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul a c) (FTN_V2_Four_Pillars.mul b c))
                (FTN_V2_Four_Pillars.mul_dist_l a b c))))) (N1.fst p) (N1.snd p)

-- A depth bound gives structural recursion for every finite expression.
-- Atoms are 0, 1, or an arbitrary variable. Internal nodes are sums or products.
def Atom : Type 0 :=
  N1.Sum N1.Bool Nat

def Binary : Type 0 -> Type 0 :=
  fun A => N1.Sum (N1.Pair A A) (N1.Pair A A)

def Expr : Nat -> Type 0 :=
  fun n =>
    N1.nat_ind (fun (_ : Nat) => Type 0) n FTN_V2_Four_Pillars.Atom
        (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
          (FTN_V2_Four_Pillars.Binary A))

def expr_fold :
    (C : Type 0) ->
    (FTN_V2_Four_Pillars.Atom -> C) ->
    (C -> C -> C) ->
    (C -> C -> C) ->
    (n : Nat) ->
    FTN_V2_Four_Pillars.Expr n ->
    C :=
  fun C atom plus times n =>
    N1.nat_ind (fun (k : Nat) => FTN_V2_Four_Pillars.Expr k -> C) n atom
        (fun (k : Nat) (v_rec : (fun (k1 : Nat) => FTN_V2_Four_Pillars.Expr k1 -> C) k)
          (e : FTN_V2_Four_Pillars.Expr (Nat.succ k)) => @N1.sum_ind FTN_V2_Four_Pillars.Atom
          (FTN_V2_Four_Pillars.Binary
            (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
              (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                (FTN_V2_Four_Pillars.Binary A))))
          (fun
            (_ : N1.Sum FTN_V2_Four_Pillars.Atom
              (FTN_V2_Four_Pillars.Binary
                (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                    (FTN_V2_Four_Pillars.Binary A))))) => C) e atom
          (fun
            (op : FTN_V2_Four_Pillars.Binary
              (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                  (FTN_V2_Four_Pillars.Binary A)))) => @N1.sum_ind
            (N1.Pair
              (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                  (FTN_V2_Four_Pillars.Binary A)))
              (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                  (FTN_V2_Four_Pillars.Binary A))))
            (N1.Pair
              (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                  (FTN_V2_Four_Pillars.Binary A)))
              (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                  (FTN_V2_Four_Pillars.Binary A))))
            (fun
              (_ : N1.Sum
                (N1.Pair
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                      (FTN_V2_Four_Pillars.Binary A)))
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                      (FTN_V2_Four_Pillars.Binary A))))
                (N1.Pair
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                      (FTN_V2_Four_Pillars.Binary A)))
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                      (FTN_V2_Four_Pillars.Binary A))))) => C) op
            (fun
              (p : N1.Pair
                (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                    (FTN_V2_Four_Pillars.Binary A)))
                (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                    (FTN_V2_Four_Pillars.Binary A)))) => plus (v_rec (N1.fst p)) (v_rec (N1.snd p)))
            (fun
              (p : N1.Pair
                (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                    (FTN_V2_Four_Pillars.Binary A)))
                (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                    (FTN_V2_Four_Pillars.Binary A)))) => times (v_rec (N1.fst p)) (v_rec (N1.snd p)))))

def atom_eval : (Nat -> Nat) -> FTN_V2_Four_Pillars.Atom -> Nat :=
  fun rho z =>
    @N1.sum_ind N1.Bool Nat (fun (_ : N1.Sum N1.Bool Nat) => Nat) z
        (fun (b : N1.Bool) => N1.bool_ind (fun (_ : N1.Bool) => Nat) b FTN_V2_Four_Pillars.one_nat 0) rho

def eval : (rho : Nat -> Nat) -> (n : Nat) -> FTN_V2_Four_Pillars.Expr n -> Nat :=
  fun rho =>
    FTN_V2_Four_Pillars.expr_fold Nat
        (FTN_V2_Four_Pillars.atom_eval rho) FTN_V2_Four_Pillars.add FTN_V2_Four_Pillars.mul

def atom_norm : FTN_V2_Four_Pillars.Atom -> FTN_V2_Four_Pillars.Poly :=
  fun z =>
    @N1.sum_ind N1.Bool Nat (fun (_ : N1.Sum N1.Bool Nat) => FTN_V2_Four_Pillars.Poly) z
        (fun (b : N1.Bool) => N1.bool_ind (fun (_ : N1.Bool) => FTN_V2_Four_Pillars.Poly) b
          (FTN_V2_Four_Pillars.cons FTN_V2_Four_Pillars.Mono (FTN_V2_Four_Pillars.nil Nat)
            (FTN_V2_Four_Pillars.nil FTN_V2_Four_Pillars.Mono))
          (FTN_V2_Four_Pillars.nil FTN_V2_Four_Pillars.Mono))
        (fun (i : Nat) => FTN_V2_Four_Pillars.cons FTN_V2_Four_Pillars.Mono
          (FTN_V2_Four_Pillars.cons Nat i (FTN_V2_Four_Pillars.nil Nat))
          (FTN_V2_Four_Pillars.nil FTN_V2_Four_Pillars.Mono))

def norm : (n : Nat) -> FTN_V2_Four_Pillars.Expr n -> FTN_V2_Four_Pillars.Poly :=
  FTN_V2_Four_Pillars.expr_fold FTN_V2_Four_Pillars.Poly FTN_V2_Four_Pillars.atom_norm
      FTN_V2_Four_Pillars.poly_add FTN_V2_Four_Pillars.poly_mul

def atom_sound :
    (rho : Nat -> Nat) ->
    (z : FTN_V2_Four_Pillars.Atom) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.poly_eval rho (FTN_V2_Four_Pillars.atom_norm z))
        (FTN_V2_Four_Pillars.atom_eval rho z) :=
  fun rho z =>
    @N1.sum_ind N1.Bool Nat
        (fun (t : N1.Sum N1.Bool Nat) => FTN_V2_Four_Pillars.E
          (FTN_V2_Four_Pillars.poly_eval rho (FTN_V2_Four_Pillars.atom_norm t))
          (FTN_V2_Four_Pillars.atom_eval rho t)) z
        (fun (b : N1.Bool) => N1.bool_ind
          (fun (t : N1.Bool) => FTN_V2_Four_Pillars.E
            (FTN_V2_Four_Pillars.poly_eval rho (FTN_V2_Four_Pillars.atom_norm (@N1.Sum.inl N1.Bool Nat t)))
            (FTN_V2_Four_Pillars.atom_eval rho (@N1.Sum.inl N1.Bool Nat t))) b
          (@N1.Eq.refl Nat
            (FTN_V2_Four_Pillars.poly_eval rho
              (FTN_V2_Four_Pillars.atom_norm (@N1.Sum.inl N1.Bool Nat N1.Bool.btrue))))
          (@N1.Eq.refl Nat
            (FTN_V2_Four_Pillars.poly_eval rho
              (FTN_V2_Four_Pillars.atom_norm (@N1.Sum.inl N1.Bool Nat N1.Bool.bfalse)))))
        (fun (i : Nat) => FTN_V2_Four_Pillars.trans
          (FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.mul (rho i) FTN_V2_Four_Pillars.one_nat) 0)
          (FTN_V2_Four_Pillars.mul (rho i) FTN_V2_Four_Pillars.one_nat) (rho i)
          (FTN_V2_Four_Pillars.add_zero_r (FTN_V2_Four_Pillars.mul (rho i) FTN_V2_Four_Pillars.one_nat))
          (FTN_V2_Four_Pillars.mul_one_r (rho i)))

def binary_sound :
    (rho : Nat -> Nat) ->
    (op : FTN_V2_Four_Pillars.Poly -> FTN_V2_Four_Pillars.Poly -> FTN_V2_Four_Pillars.Poly) ->
    (f : Nat -> Nat -> Nat) ->
    ((p : FTN_V2_Four_Pillars.Poly) -> (q : FTN_V2_Four_Pillars.Poly) -> FTN_V2_Four_Pillars.E
          (FTN_V2_Four_Pillars.poly_eval rho (op p q))
          (f (FTN_V2_Four_Pillars.poly_eval rho p) (FTN_V2_Four_Pillars.poly_eval rho q))) ->
    (p : FTN_V2_Four_Pillars.Poly) ->
    (q : FTN_V2_Four_Pillars.Poly) ->
    (x : Nat) ->
    (y : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.poly_eval rho p) x ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.poly_eval rho q) y ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.poly_eval rho (op p q)) (f x y) :=
  fun rho op f sound p q x y h k =>
    let ev := (FTN_V2_Four_Pillars.poly_eval rho);
    FTN_V2_Four_Pillars.trans (ev (op p q)) (f (ev p) (ev q)) (f x y) (sound p q)
        (FTN_V2_Four_Pillars.trans (f (ev p) (ev q)) (f x (ev q)) (f x y)
          (FTN_V2_Four_Pillars.cong (fun (t : Nat) => f t (ev q)) (ev p) x h)
          (FTN_V2_Four_Pillars.cong (fun (t : Nat) => f x t) (ev q) y k))

-- [PROVED | CertMLTT | U(0)] norm_sound
def norm_sound :
    (rho : Nat -> Nat) ->
    (n : Nat) ->
    (e : FTN_V2_Four_Pillars.Expr n) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.poly_eval rho (FTN_V2_Four_Pillars.norm n e))
        (FTN_V2_Four_Pillars.eval rho n e) :=
  fun rho n =>
    let ev := (FTN_V2_Four_Pillars.poly_eval rho);
    N1.nat_ind
        (fun (k : Nat) => (e : FTN_V2_Four_Pillars.Expr k) -> FTN_V2_Four_Pillars.E
          (ev (FTN_V2_Four_Pillars.norm k e)) (FTN_V2_Four_Pillars.eval rho k e)) n
        (FTN_V2_Four_Pillars.atom_sound rho)
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => (e : FTN_V2_Four_Pillars.Expr k1) -> FTN_V2_Four_Pillars.E
              (ev (FTN_V2_Four_Pillars.norm k1 e)) (FTN_V2_Four_Pillars.eval rho k1 e)) k)
          (e : FTN_V2_Four_Pillars.Expr (Nat.succ k)) => @N1.sum_ind FTN_V2_Four_Pillars.Atom
          (FTN_V2_Four_Pillars.Binary
            (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
              (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                (FTN_V2_Four_Pillars.Binary A))))
          (fun
            (x : N1.Sum FTN_V2_Four_Pillars.Atom
              (FTN_V2_Four_Pillars.Binary
                (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                    (FTN_V2_Four_Pillars.Binary A))))) => FTN_V2_Four_Pillars.E
            (ev (FTN_V2_Four_Pillars.norm (Nat.succ k) x)) (FTN_V2_Four_Pillars.eval rho (Nat.succ k) x)) e
          (FTN_V2_Four_Pillars.atom_sound rho)
          (fun
            (op : FTN_V2_Four_Pillars.Binary
              (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                  (FTN_V2_Four_Pillars.Binary A)))) => @N1.sum_ind
            (N1.Pair
              (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                  (FTN_V2_Four_Pillars.Binary A)))
              (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                  (FTN_V2_Four_Pillars.Binary A))))
            (N1.Pair
              (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                  (FTN_V2_Four_Pillars.Binary A)))
              (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                  (FTN_V2_Four_Pillars.Binary A))))
            (fun
              (s : N1.Sum
                (N1.Pair
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                      (FTN_V2_Four_Pillars.Binary A)))
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                      (FTN_V2_Four_Pillars.Binary A))))
                (N1.Pair
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                      (FTN_V2_Four_Pillars.Binary A)))
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                      (FTN_V2_Four_Pillars.Binary A))))) => FTN_V2_Four_Pillars.E
              (ev
                (FTN_V2_Four_Pillars.norm (Nat.succ k)
                  (@N1.Sum.inr FTN_V2_Four_Pillars.Atom
                    (FTN_V2_Four_Pillars.Binary
                      (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                        (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                          (FTN_V2_Four_Pillars.Binary A)))) s)))
              (FTN_V2_Four_Pillars.eval rho (Nat.succ k)
                (@N1.Sum.inr FTN_V2_Four_Pillars.Atom
                  (FTN_V2_Four_Pillars.Binary
                    (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                      (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                        (FTN_V2_Four_Pillars.Binary A)))) s))) op
            (fun
              (p : N1.Pair
                (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                    (FTN_V2_Four_Pillars.Binary A)))
                (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                    (FTN_V2_Four_Pillars.Binary A)))) => FTN_V2_Four_Pillars.binary_sound rho
              FTN_V2_Four_Pillars.poly_add FTN_V2_Four_Pillars.add (FTN_V2_Four_Pillars.poly_add_sound rho)
              (FTN_V2_Four_Pillars.norm k (N1.fst p)) (FTN_V2_Four_Pillars.norm k (N1.snd p))
              (FTN_V2_Four_Pillars.eval rho k (N1.fst p)) (FTN_V2_Four_Pillars.eval rho k (N1.snd p))
              (ih (N1.fst p)) (ih (N1.snd p)))
            (fun
              (p : N1.Pair
                (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                    (FTN_V2_Four_Pillars.Binary A)))
                (N1.nat_ind (fun (_ : Nat) => Type 0) k FTN_V2_Four_Pillars.Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum FTN_V2_Four_Pillars.Atom
                    (FTN_V2_Four_Pillars.Binary A)))) => FTN_V2_Four_Pillars.binary_sound rho
              FTN_V2_Four_Pillars.poly_mul FTN_V2_Four_Pillars.mul (FTN_V2_Four_Pillars.poly_mul_sound rho)
              (FTN_V2_Four_Pillars.norm k (N1.fst p)) (FTN_V2_Four_Pillars.norm k (N1.snd p))
              (FTN_V2_Four_Pillars.eval rho k (N1.fst p)) (FTN_V2_Four_Pillars.eval rho k (N1.snd p))
              (ih (N1.fst p)) (ih (N1.snd p)))))

def norm_sound_staged := N1.atStage 8 norm_sound

-- [PROVED | CertMLTT | U(0)] semiring_reflection
def semiring_reflection :
    (i : Nat) ->
    (j : Nat) ->
    (e : FTN_V2_Four_Pillars.Expr i) ->
    (f : FTN_V2_Four_Pillars.Expr j) ->
    N1.Eq FTN_V2_Four_Pillars.Poly (FTN_V2_Four_Pillars.norm i e) (FTN_V2_Four_Pillars.norm j f) ->
    (rho : Nat -> Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.eval rho i e) (FTN_V2_Four_Pillars.eval rho j f) :=
  fun i j e f h rho =>
    let x := (FTN_V2_Four_Pillars.eval rho i e);
    let y := (FTN_V2_Four_Pillars.eval rho j f);
    let ev := (FTN_V2_Four_Pillars.poly_eval rho);
    FTN_V2_Four_Pillars.trans x (ev (FTN_V2_Four_Pillars.norm i e)) y
        (FTN_V2_Four_Pillars.sym (ev (FTN_V2_Four_Pillars.norm i e)) x
          (FTN_V2_Four_Pillars.norm_sound rho i e))
        (FTN_V2_Four_Pillars.trans (ev (FTN_V2_Four_Pillars.norm i e)) (ev (FTN_V2_Four_Pillars.norm j f)) y
          (N1.eq_ind FTN_V2_Four_Pillars.Poly (FTN_V2_Four_Pillars.norm i e)
            (fun (t : FTN_V2_Four_Pillars.Poly)
              (_ : N1.Eq FTN_V2_Four_Pillars.Poly (FTN_V2_Four_Pillars.norm i e) t) => FTN_V2_Four_Pillars.E
              (ev (FTN_V2_Four_Pillars.norm i e)) (ev t)) (@N1.Eq.refl Nat (ev (FTN_V2_Four_Pillars.norm i e)))
            (FTN_V2_Four_Pillars.norm j f) h) (FTN_V2_Four_Pillars.norm_sound rho j f))

def semiring_reflection_staged := N1.atStage 8 semiring_reflection

-- [PROVED | CertMLTT | U(0)] cayley_add_comp
def cayley_add_comp :
    (a : Nat) ->
    (b : Nat) ->
    (x : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.CayleyAdd (FTN_V2_Four_Pillars.add a b) x)
        (FTN_V2_Four_Pillars.CayleyAdd a (FTN_V2_Four_Pillars.CayleyAdd b x)) :=
  FTN_V2_Four_Pillars.add_assoc

def cayley_add_comp_staged := N1.atStage 8 cayley_add_comp

-- [PROVED | CertMLTT | U(0)] cayley_mul_comp
def cayley_mul_comp :
    (a : Nat) ->
    (b : Nat) ->
    (x : Nat) ->
    FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.CayleyMul (FTN_V2_Four_Pillars.mul a b) x)
        (FTN_V2_Four_Pillars.CayleyMul a (FTN_V2_Four_Pillars.CayleyMul b x)) :=
  FTN_V2_Four_Pillars.mul_assoc

def cayley_mul_comp_staged := N1.atStage 8 cayley_mul_comp

def PrimeArithmetic : Type 0 :=
  N1.Pair
      ((c : Nat) -> (a : Nat) -> (b : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add c a)
        (FTN_V2_Four_Pillars.add c b) -> FTN_V2_Four_Pillars.E a b)
      (N1.Pair
        ((c : Nat) -> (a : Nat) -> (b : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.mul (Nat.succ c) a)
          (FTN_V2_Four_Pillars.mul (Nat.succ c) b) -> FTN_V2_Four_Pillars.E a b)
        (N1.Pair ((a : Nat) -> (d : Nat) -> FTN_V2_Four_Pillars.Division a d)
          (N1.Pair ((d : Nat) -> (n : Nat) -> FTN_V2_Four_Pillars.Dec (FTN_V2_Four_Pillars.Divides d n))
            (N1.Pair
              ((k : Nat) -> N1.Sig Nat
                (fun (p : Nat) => N1.Pair (FTN_V2_Four_Pillars.IsPrime p)
                  (FTN_V2_Four_Pillars.Divides p (FTN_V2_Four_Pillars.two_more k))))
              (N1.Pair ((a : Nat) -> (b : Nat) -> FTN_V2_Four_Pillars.GCD a b)
                (N1.Pair
                  ((p : Nat) -> (a : Nat) ->
                    (b : Nat) -> FTN_V2_Four_Pillars.IsPrime p -> FTN_V2_Four_Pillars.Divides p
                    (FTN_V2_Four_Pillars.mul a b) -> N1.Sum (FTN_V2_Four_Pillars.Divides p a)
                    (FTN_V2_Four_Pillars.Divides p b))
                  (N1.Pair ((k : Nat) -> FTN_V2_Four_Pillars.Factorization (Nat.succ k))
                    ((l : Nat) -> (v : FTN_V2_Four_Pillars.Vec l) -> (m : Nat) ->
                      (w : FTN_V2_Four_Pillars.Vec m) -> FTN_V2_Four_Pillars.AllPrime l v ->
                      FTN_V2_Four_Pillars.AllPrime m w -> FTN_V2_Four_Pillars.E
                      (FTN_V2_Four_Pillars.partial_prod l v)
                      (FTN_V2_Four_Pillars.partial_prod m w) -> FTN_V2_Four_Pillars.SameMultiset l v m w))))))))

-- [PROVED | CertMLTT | U(0)] PrimeArithmetic_witness
def PrimeArithmetic_witness : FTN_V2_Four_Pillars.PrimeArithmetic :=
  ⟨FTN_V2_Four_Pillars.add_cancel_l,
    ⟨FTN_V2_Four_Pillars.mul_cancel_l,
      ⟨FTN_V2_Four_Pillars.euclid_div,
        ⟨FTN_V2_Four_Pillars.dec_divides,
          ⟨FTN_V2_Four_Pillars.exists_prime_divisor,
            ⟨FTN_V2_Four_Pillars.euclid_gcd_bezout,
              ⟨FTN_V2_Four_Pillars.euclid_lemma,
                ⟨FTN_V2_Four_Pillars.fta_existence, FTN_V2_Four_Pillars.fta_uniqueness⟩⟩⟩⟩⟩⟩⟩⟩

def PrimeArithmetic_witness_staged := N1.atStage 8 PrimeArithmetic_witness

def PolynomialReflection : Type 0 :=
  N1.Pair
      ((a : Nat) -> (b : Nat) -> (x : Nat) -> FTN_V2_Four_Pillars.E
        (FTN_V2_Four_Pillars.CayleyAdd (FTN_V2_Four_Pillars.add a b) x)
        (FTN_V2_Four_Pillars.CayleyAdd a (FTN_V2_Four_Pillars.CayleyAdd b x)))
      (N1.Pair
        ((a : Nat) -> (b : Nat) -> (x : Nat) -> FTN_V2_Four_Pillars.E
          (FTN_V2_Four_Pillars.CayleyMul (FTN_V2_Four_Pillars.mul a b) x)
          (FTN_V2_Four_Pillars.CayleyMul a (FTN_V2_Four_Pillars.CayleyMul b x)))
        (N1.Pair
          ((a : Nat) -> (b : Nat) ->
            ((x : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.CayleyAdd a x)
              (FTN_V2_Four_Pillars.CayleyAdd b x)) -> FTN_V2_Four_Pillars.E a b)
          (N1.Pair
            ((a : Nat) -> (b : Nat) ->
              ((x : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.CayleyMul a x)
                (FTN_V2_Four_Pillars.CayleyMul b x)) -> FTN_V2_Four_Pillars.E a b)
            (N1.Pair
              ((rho : Nat -> Nat) -> (n : Nat) -> (e : FTN_V2_Four_Pillars.Expr n) -> FTN_V2_Four_Pillars.E
                (FTN_V2_Four_Pillars.poly_eval rho (FTN_V2_Four_Pillars.norm n e))
                (FTN_V2_Four_Pillars.eval rho n e))
              ((i : Nat) -> (j : Nat) -> (e : FTN_V2_Four_Pillars.Expr i) ->
                (f : FTN_V2_Four_Pillars.Expr j) -> N1.Eq FTN_V2_Four_Pillars.Poly
                (FTN_V2_Four_Pillars.norm i e) (FTN_V2_Four_Pillars.norm j f) ->
                (rho : Nat -> Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.eval rho i e)
                (FTN_V2_Four_Pillars.eval rho j f))))))

-- [PROVED | CertMLTT | U(0)] PolynomialReflection_witness
def PolynomialReflection_witness : FTN_V2_Four_Pillars.PolynomialReflection :=
  ⟨FTN_V2_Four_Pillars.cayley_add_comp,
    ⟨FTN_V2_Four_Pillars.cayley_mul_comp,
      ⟨FTN_V2_Four_Pillars.cayley_add_reflect,
        ⟨FTN_V2_Four_Pillars.cayley_mul_reflect,
          ⟨FTN_V2_Four_Pillars.norm_sound, FTN_V2_Four_Pillars.semiring_reflection⟩⟩⟩⟩⟩

def PolynomialReflection_witness_staged := N1.atStage 8 PolynomialReflection_witness

end FTN_V2_Four_Pillars

end

noncomputable section
universe u v w

namespace FTN_V2_Four_Pillars

-- Constructive bijection / cardinal isomorphism `Iso.{u}(A, B)` across ALL universes `u`:
def Iso.{nu_u} : Type nu_u -> Type nu_u -> Type nu_u :=
  fun A B =>
    N1.Sig (A -> B)
        (fun (to : A -> B) => N1.Sig (B -> A)
          (fun (v_from : B -> A) => N1.Pair ((a : A) -> N1.Eq A (v_from (to a)) a)
            ((b : B) -> N1.Eq B (to (v_from b)) b)))

-- 5. In INFINITE N-theory cardinal arithmetic (`NOmega = Nat`),
--    `1 + NOmega ~= NOmega` (Hilbert's Hotel — EXACT constructive bijection!):
def hh_to : N1.Sum N1.Unit Nat -> Nat :=
  fun s =>
    @N1.sum_ind N1.Unit Nat (fun (_ : N1.Sum N1.Unit Nat) => Nat) s (fun (xl : N1.Unit) => 0)
        (fun (n : Nat) => Nat.succ n)

def hh_from : Nat -> N1.Sum N1.Unit Nat :=
  fun n =>
    N1.nat_ind (fun (_ : Nat) => N1.Sum N1.Unit Nat) n (@N1.Sum.inl N1.Unit Nat N1.Unit.tt)
        (fun (k : Nat) (_ : (fun (_ : Nat) => N1.Sum N1.Unit Nat) k) => @N1.Sum.inr N1.Unit Nat k)

-- [PROVED | CertMLTT | U(0)] hilbert_hotel_iso
def hilbert_hotel_iso : FTN_V2_Four_Pillars.Iso.{0} (N1.Sum N1.Unit Nat) Nat :=
  ⟨FTN_V2_Four_Pillars.hh_to,
    ⟨FTN_V2_Four_Pillars.hh_from,
      ⟨fun s =>
          @N1.sum_ind N1.Unit Nat
              (fun (x : N1.Sum N1.Unit Nat) => N1.Eq (N1.Sum N1.Unit Nat)
                (FTN_V2_Four_Pillars.hh_from (FTN_V2_Four_Pillars.hh_to x)) x) s
              (fun (u : N1.Unit) => N1.unit_ind
                (fun (w : N1.Unit) => N1.Eq (N1.Sum N1.Unit Nat) (@N1.Sum.inl N1.Unit Nat N1.Unit.tt)
                  (@N1.Sum.inl N1.Unit Nat w)) u
                (@N1.Eq.refl (N1.Sum N1.Unit Nat) (@N1.Sum.inl N1.Unit Nat N1.Unit.tt)))
              (fun (n : Nat) => @N1.Eq.refl (N1.Sum N1.Unit Nat)
                (FTN_V2_Four_Pillars.hh_from (FTN_V2_Four_Pillars.hh_to (@N1.Sum.inr N1.Unit Nat n)))),
        fun n =>
          N1.nat_ind
              (fun (k : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.hh_to (FTN_V2_Four_Pillars.hh_from k)) k) n
              (@N1.Eq.refl Nat (FTN_V2_Four_Pillars.hh_to (FTN_V2_Four_Pillars.hh_from 0)))
              (fun (k : Nat)
                (_ :
                  (fun (k1 : Nat) => N1.Eq Nat (FTN_V2_Four_Pillars.hh_to (FTN_V2_Four_Pillars.hh_from k1)) k1)
                  k) => @N1.Eq.refl Nat
                (FTN_V2_Four_Pillars.hh_to (FTN_V2_Four_Pillars.hh_from (Nat.succ k))))⟩⟩⟩

def hilbert_hotel_iso_staged := N1.atStage 8 hilbert_hotel_iso

-- [PROVED | CertMLTT | U(1)] disprove_cardinal_cancellation
def disprove_cardinal_cancellation :
    FTN_V2_Four_Pillars.Not.{1}
        ((X : Type 0) -> FTN_V2_Four_Pillars.Not.{0} (FTN_V2_Four_Pillars.Iso.{0} (N1.Sum N1.Unit X) X)) :=
  fun cancel_all => cancel_all Nat FTN_V2_Four_Pillars.hilbert_hotel_iso

def disprove_cardinal_cancellation_staged := N1.atStage 8 disprove_cardinal_cancellation

end FTN_V2_Four_Pillars

#print axioms FTN_V2_Four_Pillars.hilbert_hotel_iso
#print axioms FTN_V2_Four_Pillars.disprove_cardinal_cancellation

/-! ## Theory `FTN_V2_NTheory_Core` (Stage 6) -/

-- --- STAGE 6 (ALL UNIVERSES `u`): 6-Primitive Polarized Chu & Stage-Modal Algebra ---
namespace FTN_V2_NTheory_Core

-- [PROVED | CertReflected] ftn1_root from FTN_Synthesis.ftn_theorem (Stage 4 -> Stage 6)
def ftn1_root_staged : N1.Staged 6
    (N1.Pair FTN_Synthesis.CompassPinch_U0
      (N1.Pair
        ((P : Type 0) -> FTN_Synthesis.Not (FTN_Synthesis.Not (N1.Sum P (FTN_Synthesis.Not P))))
        FTN_Synthesis.RussianDollStack_U4)) :=
  N1.Staged.reflect (N1.NatLe.step 5 5 (N1.NatLe.refl 5)) FTN_Synthesis.ftn_theorem_staged

def ftn1_root : N1.Pair FTN_Synthesis.CompassPinch_U0
    (N1.Pair
      ((P : Type 0) -> FTN_Synthesis.Not (FTN_Synthesis.Not (N1.Sum P (FTN_Synthesis.Not P))))
      FTN_Synthesis.RussianDollStack_U4) :=
  N1.Staged.proof ftn1_root_staged

-- [PROVED | CertReflected] hq_compass from FTN_V2_HQ_Spine.ftn2_compass_sos (Stage 5 -> Stage 6)
def hq_compass_staged : N1.Staged 6 (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_compass_sos_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_compass_sos_staged.proof))

def hq_compass : N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_compass_sos_staged.prop :=
  N1.Staged.proof hq_compass_staged

-- [PROVED | CertReflected] hq_s4 from FTN_V2_HQ_Spine.ftn2_s4_refolds (Stage 5 -> Stage 6)
def hq_s4_staged : N1.Staged 6 (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_s4_refolds_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_s4_refolds_staged.proof))

def hq_s4 : N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_s4_refolds_staged.prop :=
  N1.Staged.proof hq_s4_staged

-- [PROVED | CertReflected] hq_laver from FTN_V2_HQ_Spine.ftn2_laver_self_dist (Stage 5 -> Stage 6)
def hq_laver_staged : N1.Staged 6 (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_laver_self_dist_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_laver_self_dist_staged.proof))

def hq_laver : N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_laver_self_dist_staged.prop :=
  N1.Staged.proof hq_laver_staged

-- [PROVED | CertReflected] hq_hopf from FTN_V2_HQ_Spine.ftn2_hopf_s1_fiber (Stage 5 -> Stage 6)
def hq_hopf_staged : N1.Staged 6 (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_hopf_s1_fiber_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_hopf_s1_fiber_staged.proof))

def hq_hopf : N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_hopf_s1_fiber_staged.prop :=
  N1.Staged.proof hq_hopf_staged

-- [PROVED | CertReflected] hq_sink from FTN_V2_HQ_Spine.ftn2_lyap_sink_sos (Stage 5 -> Stage 6)
def hq_sink_staged : N1.Staged 6 (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_lyap_sink_sos_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_lyap_sink_sos_staged.proof))

def hq_sink : N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_lyap_sink_sos_staged.prop :=
  N1.Staged.proof hq_sink_staged

-- Stage-6 Unified Core Record (FTN1 `ftn_theorem` + 4D HQ Spine + `𝒩_U.{0}`):
def HQ_V2_Bundle : Type 0 :=
  N1.Pair (N1.PropLift.{0} FTN_Hurwitz_4D_Spine.k4_1plus3_prime_above_9_4_staged.prop)
      (N1.Pair (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_compass_sos_staged.prop)
        (N1.Pair (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_s4_refolds_staged.prop)
          (N1.Pair (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_laver_self_dist_staged.prop)
            (N1.Pair (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_hopf_s1_fiber_staged.prop)
              (N1.PropLift.{0} FTN_V2_HQ_Spine.ftn2_lyap_sink_sos_staged.prop)))))

-- [PROVED | CertMLTT | U(2)] ftn_v2_stage6_core
def ftn_v2_stage6_core :
    N1.Pair (N1.PropWitness.{_, 0} FTN_Synthesis.ftn_theorem)
        (N1.Pair FTN_V2_NTheory_Core.HQ_V2_Bundle FTN_V2_NTheory_Core._u240_u157_u146_u169.{1}) :=
  ⟨@N1.PropWitness.witness.{_, 0} _ FTN_Synthesis.ftn_theorem,
    ⟨⟨N1.PropLift.mk FTN_Hurwitz_4D_Spine.k4_1plus3_prime_above_9_4_staged.proof,
        ⟨N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_compass_sos_staged.proof,
          ⟨N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_s4_refolds_staged.proof,
            ⟨N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_laver_self_dist_staged.proof,
              ⟨N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_hopf_s1_fiber_staged.proof,
                N1.PropLift.mk FTN_V2_HQ_Spine.ftn2_lyap_sink_sos_staged.proof⟩⟩⟩⟩⟩,
      FTN_V2_NTheory_Core._u240_u157_u146_u169_U.{0}⟩⟩

def ftn_v2_stage6_core_staged := N1.atStage 6 ftn_v2_stage6_core

-- [PARADOX PROBE BLOCKED] 𝒩_girard_all_u : Type mismatch: inferred type is not convertible/subtype of expected type

-- [PARADOX PROBE BLOCKED] 𝒩_cannot_drop : Type mismatch: inferred type is not convertible/subtype of expected type

-- [LOB ARROW-OF-TIME GUARD BLOCKED] 𝒩_lob_stage6 : stage 6 cannot reflect stage 6 (requires s < t)

end FTN_V2_NTheory_Core

/-! ## Theory `FTN_V2_Synthesis` (Stage 7) -/

-- --- STAGE 7: Culminating Synthesis (`ftn_v2_theorem`) ---
namespace FTN_V2_Synthesis

-- [PROVED | CertReflected] ref_stage6 from FTN_V2_NTheory_Core.ftn_v2_stage6_core (Stage 6 -> Stage 7)
def ref_stage6_staged : N1.Staged 7
    (N1.Pair (N1.PropWitness.{_, 0} FTN_Synthesis.ftn_theorem)
      (N1.Pair FTN_V2_NTheory_Core.HQ_V2_Bundle FTN_V2_NTheory_Core._u240_u157_u146_u169.{1})) :=
  N1.Staged.reflect (N1.NatLe.refl 7) FTN_V2_NTheory_Core.ftn_v2_stage6_core_staged

def ref_stage6 : N1.Pair (N1.PropWitness.{_, 0} FTN_Synthesis.ftn_theorem)
    (N1.Pair FTN_V2_NTheory_Core.HQ_V2_Bundle FTN_V2_NTheory_Core._u240_u157_u146_u169.{1}) :=
  N1.Staged.proof ref_stage6_staged

-- [PROVED | CertMLTT | U(0)] ftn_v2_consistent
def ftn_v2_consistent :
    FTN_V2_NTheory_Core.Not.{0}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164 FTN_V2_NTheory_Core._u240_u157_u146_u1690) :=
  fun m => (N1.fst m) N1.Unit.tt

def ftn_v2_consistent_staged := N1.atStage 7 ftn_v2_consistent

-- [PROVED | CertMLTT | U(0)] ftn_v2_explosion
def ftn_v2_explosion :
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0} FTN_V2_NTheory_Core._u240_u157_u146_u1690
        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164 :=
  ⟨fun e =>
      N1.empty_elim
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{0}
            FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164) e,
    ⟨fun e =>
        N1.empty_elim
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
              FTN_V2_NTheory_Core._u240_u157_u146_u1690) e,
      fun e r =>
        N1.empty_elim
            (N1.Eq N1.Empty
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{0}
                FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                ((fun
                    (e1 : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u1690) => N1.empty_elim
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164) e1) e) r)
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{0}
                FTN_V2_NTheory_Core._u240_u157_u146_u1690 e
                ((fun
                    (e1 : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164) => N1.empty_elim
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u1690) e1) r))) e⟩⟩

def ftn_v2_explosion_staged := N1.atStage 7 ftn_v2_explosion

-- [PROVED | CertMLTT | U(0)] ftn_v2_theorem
def ftn_v2_theorem :
    N1.Pair (N1.PropWitness.{_, 0} FTN_V2_NTheory_Core.ftn_v2_stage6_core)
        (N1.Pair
          (FTN_V2_NTheory_Core.Not.{0}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
              FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
              FTN_V2_NTheory_Core._u240_u157_u146_u1690))
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
            FTN_V2_NTheory_Core._u240_u157_u146_u1690 FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
        :=
  ⟨@N1.PropWitness.witness.{_, 0} _ FTN_V2_NTheory_Core.ftn_v2_stage6_core,
    ⟨FTN_V2_Synthesis.ftn_v2_consistent, FTN_V2_Synthesis.ftn_v2_explosion⟩⟩

def ftn_v2_theorem_staged := N1.atStage 7 ftn_v2_theorem

-- [PARADOX PROBE BLOCKED] ftn_v2_girard_blocked : Type mismatch: inferred type is not convertible/subtype of expected type

-- [LOB ARROW-OF-TIME GUARD BLOCKED] ftn_v2_lob_blocked : stage 7 cannot reflect stage 7 (requires s < t)

end FTN_V2_Synthesis

/-! ## Theory `FTN_V2_Four_Pillars` (Stage 8) -/

namespace FTN_V2_Four_Pillars

-- [PROVED | CertReflected] irreducible from FTN_V2_NTheory_Core.𝒩_generators_irreducible (Stage 6 -> Stage 8)
def irreducible_staged : N1.Staged 8
    (N1.Pair
      (FTN_V2_NTheory_Core.Not.{0}
        (FTN_V2_NTheory_Core.IsEmptyObj.{0} FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
      (N1.Pair
        (FTN_V2_NTheory_Core.Not.{0}
          (FTN_V2_NTheory_Core.IsPosOnly.{0} FTN_V2_NTheory_Core._u240_u157_u146_u1690))
        (N1.Pair
          (FTN_V2_NTheory_Core.Not.{0}
            (FTN_V2_NTheory_Core.IsSubSing.{0}
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
          (N1.Pair
            (N1.Pair
              (FTN_V2_NTheory_Core.Not.{0}
                (N1.Eq (N1.Sum N1.Unit N1.Unit)
                  ((N1.fst FTN_V2_NTheory_Core._u240_u157_u146_u169swap2)
                    (@N1.Sum.inl
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) N1.Unit.tt))
                  (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
              (N1.Eq (N1.Sum N1.Unit N1.Unit)
                ((N1.fst
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u136_u152.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                      FTN_V2_NTheory_Core._u240_u157_u146_u169swap2
                      FTN_V2_NTheory_Core._u240_u157_u146_u169swap2))
                  (@N1.Sum.inl
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) N1.Unit.tt))
                (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
            (N1.Pair
              (FTN_V2_NTheory_Core.Not.{1}
                (FTN_V2_NTheory_Core.IsSubSing.{1}
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{0}
                    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
              ((s : Nat) -> N1.Pair
                (FTN_V2_NTheory_Core.Not.{0}
                  (FTN_V2_NTheory_Core.IsEmptyObj.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s
                      (Nat.succ s) FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
                (FTN_V2_NTheory_Core.Not.{0}
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s
                      (Nat.succ s) FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s s
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))))))))) :=
  N1.Staged.reflect
      (N1.NatLe.step 7 7 (N1.NatLe.refl 7))
      FTN_V2_NTheory_Core._u240_u157_u146_u169_generators_irreducible_staged

def irreducible : N1.Pair
    (FTN_V2_NTheory_Core.Not.{0}
      (FTN_V2_NTheory_Core.IsEmptyObj.{0} FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
    (N1.Pair
      (FTN_V2_NTheory_Core.Not.{0}
        (FTN_V2_NTheory_Core.IsPosOnly.{0} FTN_V2_NTheory_Core._u240_u157_u146_u1690))
      (N1.Pair
        (FTN_V2_NTheory_Core.Not.{0}
          (FTN_V2_NTheory_Core.IsSubSing.{0}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
              FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
              FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
        (N1.Pair
          (N1.Pair
            (FTN_V2_NTheory_Core.Not.{0}
              (N1.Eq (N1.Sum N1.Unit N1.Unit)
                ((N1.fst FTN_V2_NTheory_Core._u240_u157_u146_u169swap2)
                  (@N1.Sum.inl
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) N1.Unit.tt))
                (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
            (N1.Eq (N1.Sum N1.Unit N1.Unit)
              ((N1.fst
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u136_u152.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                    FTN_V2_NTheory_Core._u240_u157_u146_u169swap2
                    FTN_V2_NTheory_Core._u240_u157_u146_u169swap2))
                (@N1.Sum.inl
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) N1.Unit.tt))
              (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
          (N1.Pair
            (FTN_V2_NTheory_Core.Not.{1}
              (FTN_V2_NTheory_Core.IsSubSing.{1}
                (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{0}
                  FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
            ((s : Nat) -> N1.Pair
              (FTN_V2_NTheory_Core.Not.{0}
                (FTN_V2_NTheory_Core.IsEmptyObj.{0}
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s
                    (Nat.succ s) FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
              (FTN_V2_NTheory_Core.Not.{0}
                (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s
                    (Nat.succ s) FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s s
                    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))))))) :=
  N1.Staged.proof irreducible_staged

-- [PROVED | CertReflected] closure from FTN_V2_Synthesis.ftn_v2_theorem (Stage 7 -> Stage 8)
def closure_staged : N1.Staged 8
    (N1.Pair (N1.PropWitness.{_, 0} FTN_V2_NTheory_Core.ftn_v2_stage6_core)
      (N1.Pair
        (FTN_V2_NTheory_Core.Not.{0}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
            FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164 FTN_V2_NTheory_Core._u240_u157_u146_u1690))
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0} FTN_V2_NTheory_Core._u240_u157_u146_u1690
          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))) :=
  N1.Staged.reflect (N1.NatLe.refl 8) FTN_V2_Synthesis.ftn_v2_theorem_staged

def closure : N1.Pair (N1.PropWitness.{_, 0} FTN_V2_NTheory_Core.ftn_v2_stage6_core)
    (N1.Pair
      (FTN_V2_NTheory_Core.Not.{0}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164 FTN_V2_NTheory_Core._u240_u157_u146_u1690))
      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0} FTN_V2_NTheory_Core._u240_u157_u146_u1690
        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) :=
  N1.Staged.proof closure_staged

-- [PROVED | CertReflected] elevator from FTN_V2_NTheory_Core.𝒩↑_commutes_dual (Stage 6 -> Stage 8)
def elevator_staged.{nu_u} : N1.Staged 8
    ((X : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) -> N1.Pair
      (N1.Eq (Type (max 1 (nu_u + 1)))
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{max 1 (nu_u + 1)}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} X)))
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{max 1 (nu_u + 1)}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{max 1 (nu_u + 1)}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u} X))))
      (N1.Eq (Type (max 1 (nu_u + 1)))
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{max 1 (nu_u + 1)}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} X)))
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{max 1 (nu_u + 1)}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{max 1 (nu_u + 1)}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u} X))))) :=
  N1.Staged.reflect
      (N1.NatLe.step 7 7 (N1.NatLe.refl 7))
      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145_commutes_dual_staged.{nu_u}

def elevator.{nu_u} : (X : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) -> N1.Pair
    (N1.Eq (Type (max 1 (nu_u + 1)))
      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{max 1 (nu_u + 1)}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} X)))
      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{max 1 (nu_u + 1)}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{max 1 (nu_u + 1)}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u} X))))
    (N1.Eq (Type (max 1 (nu_u + 1)))
      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{max 1 (nu_u + 1)}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} X)))
      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{max 1 (nu_u + 1)}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{max 1 (nu_u + 1)}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u} X)))) :=
  N1.Staged.proof elevator_staged.{nu_u}

-- [PROVED | CertReflected] pi01 from FTN_V2_NTheory_Core.unrefutable_u0_proves_pi01 (Stage 6 -> Stage 8)
def pi01_staged.{nu_u} : N1.Staged 8
    ((check : Nat -> N1.Bool) -> (Prov0_Neg : Type nu_u) ->
      (N1.Sig Nat (fun (n : Nat) => N1.Eq N1.Bool (check n) N1.Bool.bfalse) -> Prov0_Neg) ->
      FTN_V2_NTheory_Core.Not.{nu_u} Prov0_Neg -> (n : Nat) -> N1.Eq N1.Bool (check n) N1.Bool.btrue) :=
  N1.Staged.reflect
      (N1.NatLe.step 7 7 (N1.NatLe.refl 7)) FTN_V2_NTheory_Core.unrefutable_u0_proves_pi01_staged.{nu_u}

def pi01.{nu_u} : (check : Nat -> N1.Bool) -> (Prov0_Neg : Type nu_u) ->
    (N1.Sig Nat (fun (n : Nat) => N1.Eq N1.Bool (check n) N1.Bool.bfalse) -> Prov0_Neg) ->
    FTN_V2_NTheory_Core.Not.{nu_u} Prov0_Neg -> (n : Nat) -> N1.Eq N1.Bool (check n) N1.Bool.btrue :=
  N1.Staged.proof pi01_staged.{nu_u}

-- [PROVED | CertMLTT | U(0)] scaffold_witnesses
def scaffold_witnesses :
    N1.Pair (N1.PropWitness.{_, 0} FTN_V2_NTheory_Core._u240_u157_u146_u169_generators_irreducible)
        (N1.Pair (N1.PropWitness.{_, 0} FTN_V2_Synthesis.ftn_v2_theorem)
          (N1.Pair
            (N1.PropWitness.{_, 0} FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145_commutes_dual)
            (N1.PropWitness.{_, 0} FTN_V2_NTheory_Core.unrefutable_u0_proves_pi01))) :=
  ⟨@N1.PropWitness.witness.{_, 0} _ FTN_V2_NTheory_Core._u240_u157_u146_u169_generators_irreducible,
    ⟨@N1.PropWitness.witness.{_, 0} _ FTN_V2_Synthesis.ftn_v2_theorem,
      ⟨@N1.PropWitness.witness.{_, 0} _ FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145_commutes_dual,
        @N1.PropWitness.witness.{_, 0} _ FTN_V2_NTheory_Core.unrefutable_u0_proves_pi01⟩⟩⟩

def scaffold_witnesses_staged := N1.atStage 8 scaffold_witnesses
-- The positive and negative carriers of the scaffold elevator both carry a universe tag.
def Polar.{nu_u} : Type (max 1 (nu_u + 1)) :=
  N1.Sig (Type nu_u) (fun (P : Type nu_u) => N1.Sig (Type nu_u) (fun (N : Type nu_u) => P -> N -> N1.Empty))

def Lift.{nu_u} : FTN_V2_Four_Pillars.Polar.{nu_u} -> FTN_V2_Four_Pillars.Polar.{max 1 (nu_u + 1)} :=
  fun X =>
    ⟨N1.Pair (Type nu_u) (N1.fst X),
      ⟨N1.Pair (Type nu_u) (N1.fst (N1.snd X)),
        fun p r => (N1.snd (N1.snd X)) (N1.snd p) (N1.snd r)⟩⟩

-- [PROVED | CertMLTT | U(u + 1)] downward_refutation_collapse
def downward_refutation_collapse.{nu_u} :
    (X : FTN_V2_Four_Pillars.Polar.{nu_u}) ->
    FTN_V2_Four_Pillars.Not.{max 1 (nu_u + 1)} (N1.fst (N1.snd (FTN_V2_Four_Pillars.Lift.{nu_u} X))) ->
    FTN_V2_Four_Pillars.Not.{nu_u} (N1.fst (N1.snd X)) :=
  fun X deny r =>
    deny (@N1.Sig.mk (Type nu_u) (fun (_ : Type nu_u) => N1.fst (N1.snd X)) (N1.fst X) r)

def downward_refutation_collapse_staged.{nu_u} := N1.atStage 8 downward_refutation_collapse.{nu_u}

-- [PROVED | CertMLTT | U(u)] downward_pi01_collapse
def downward_pi01_collapse.{nu_u} :
    (b : N1.Bool) ->
    FTN_V2_Four_Pillars.Not.{nu_u}
        (FTN_V2_Four_Pillars.Not.{nu_u} (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool b N1.Bool.btrue))) ->
    N1.Eq N1.Bool b N1.Bool.btrue :=
  fun b nn_eq =>
    (N1.bool_ind
          (fun (x : N1.Bool) => FTN_V2_Four_Pillars.Not.{nu_u}
            (FTN_V2_Four_Pillars.Not.{nu_u} (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool x N1.Bool.btrue))) -> N1.Eq
            N1.Bool x N1.Bool.btrue) b
          (fun
            (_ : FTN_V2_Four_Pillars.Not.{nu_u}
              (FTN_V2_Four_Pillars.Not.{nu_u}
                (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool N1.Bool.btrue N1.Bool.btrue)))) => @N1.Eq.refl N1.Bool
            N1.Bool.btrue)
          (fun
            (nn_ft : FTN_V2_Four_Pillars.Not.{nu_u}
              (FTN_V2_Four_Pillars.Not.{nu_u}
                (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool N1.Bool.bfalse N1.Bool.btrue)))) => N1.empty_elim
            (N1.Eq N1.Bool N1.Bool.bfalse N1.Bool.btrue)
            (nn_ft
              (fun
                (h : @N1.ULift.{0, nu_u} (N1.Eq N1.Bool N1.Bool.bfalse N1.Bool.btrue)) => N1.eq_ind N1.Bool
                N1.Bool.bfalse
                (fun (y : N1.Bool) (_ : N1.Eq N1.Bool N1.Bool.bfalse y) => N1.bool_ind
                  (fun (_ : N1.Bool) => Type 0) y N1.Empty N1.Unit) N1.Unit.tt N1.Bool.btrue
                (N1.ULift.rec (motive := fun _ => _) (fun value => value) h))))) nn_eq

def downward_pi01_collapse_staged.{nu_u} := N1.atStage 8 downward_pi01_collapse.{nu_u}

def bnot_sym : N1.Bool -> N1.Bool :=
  fun b => N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) b N1.Bool.bfalse N1.Bool.btrue

-- [PROVED | CertMLTT | U(0)] bnot_sym_no_fix
def bnot_sym_no_fix : (b : N1.Bool) -> N1.Eq N1.Bool b (FTN_V2_Four_Pillars.bnot_sym b) -> N1.Empty :=
  fun b h =>
    (N1.bool_ind (fun (x : N1.Bool) => N1.Eq N1.Bool x (FTN_V2_Four_Pillars.bnot_sym x) -> N1.Empty) b
          (fun
            (ht : N1.Eq N1.Bool N1.Bool.btrue (FTN_V2_Four_Pillars.bnot_sym N1.Bool.btrue)) => N1.eq_ind
            N1.Bool N1.Bool.btrue
            (fun (y : N1.Bool) (_ : N1.Eq N1.Bool N1.Bool.btrue y) => N1.bool_ind
              (fun (_ : N1.Bool) => Type 0) y N1.Unit N1.Empty) N1.Unit.tt N1.Bool.bfalse ht)
          (fun
            (hf : N1.Eq N1.Bool N1.Bool.bfalse (FTN_V2_Four_Pillars.bnot_sym N1.Bool.bfalse)) => N1.eq_ind
            N1.Bool N1.Bool.bfalse
            (fun (y : N1.Bool) (_ : N1.Eq N1.Bool N1.Bool.bfalse y) => N1.bool_ind
              (fun (_ : N1.Bool) => Type 0) y N1.Empty N1.Unit) N1.Unit.tt N1.Bool.btrue hf)) h

def bnot_sym_no_fix_staged := N1.atStage 8 bnot_sym_no_fix

-- [PROVED | CertMLTT | U(u + 1)] asymmetry_cantor_escape
def asymmetry_cantor_escape.{nu_u} :
    (A : Type nu_u) ->
    (f : A -> A -> N1.Bool) ->
    FTN_V2_Four_Pillars.Not.{nu_u}
        ((g : A -> N1.Bool) -> N1.Sig A (fun (a : A) => (x : A) -> N1.Eq N1.Bool (f a x) (g x))) :=
  fun A f surj =>
    let diag : (A -> N1.Bool) := ((fun (x : A) => FTN_V2_Four_Pillars.bnot_sym (f x x)));
    let hit := (surj diag);
    let a := (N1.fst hit);
    FTN_V2_Four_Pillars.bnot_sym_no_fix (f a a) ((N1.snd hit) a)

def asymmetry_cantor_escape_staged.{nu_u} := N1.atStage 8 asymmetry_cantor_escape.{nu_u}

def Truth.{nu_u} : FTN_V2_Four_Pillars.Polar.{nu_u} :=
  ⟨@N1.ULift.{0, nu_u} N1.Unit,
    ⟨@N1.ULift.{0, nu_u} N1.Empty,
      fun (_ : @N1.ULift.{0, nu_u} N1.Unit) e =>
        N1.ULift.rec (motive := fun _ => _) (fun value => value) e⟩⟩

def ZeroObj.{nu_u} : FTN_V2_Four_Pillars.Polar.{nu_u} :=
  ⟨@N1.ULift.{0, nu_u} N1.Empty,
    ⟨@N1.ULift.{0, nu_u} N1.Unit,
      fun e (_ : @N1.ULift.{0, nu_u} N1.Unit) =>
        N1.ULift.rec (motive := fun _ => _) (fun value => value) e⟩⟩

def Morphism.{nu_u} : FTN_V2_Four_Pillars.Polar.{nu_u} -> FTN_V2_Four_Pillars.Polar.{nu_u} -> Type nu_u :=
  fun X Y =>
    N1.Sig (N1.fst X -> N1.fst Y)
        (fun (f : N1.fst X -> N1.fst Y) => N1.Sig (N1.fst (N1.snd Y) -> N1.fst (N1.snd X))
          (fun (b : N1.fst (N1.snd Y) -> N1.fst (N1.snd X)) => (p : N1.fst X) ->
            (r : N1.fst (N1.snd Y)) -> N1.Eq N1.Empty ((N1.snd (N1.snd Y)) (f p) r)
            ((N1.snd (N1.snd X)) p (b r))))

def Closure.{nu_u} : Type nu_u :=
  N1.Pair
      (FTN_V2_Four_Pillars.Not.{nu_u}
        (FTN_V2_Four_Pillars.Morphism.{nu_u} FTN_V2_Four_Pillars.Truth.{nu_u}
          FTN_V2_Four_Pillars.ZeroObj.{nu_u}))
      (FTN_V2_Four_Pillars.Morphism.{nu_u} FTN_V2_Four_Pillars.ZeroObj.{nu_u} FTN_V2_Four_Pillars.Truth.{nu_u})

-- [PROVED | CertMLTT | U(u)] all_universe_closure
def all_universe_closure.{nu_u} : FTN_V2_Four_Pillars.Closure.{nu_u} :=
  ⟨fun m =>
      N1.ULift.rec (motive := fun _ => _) (fun value => value) ((N1.fst m) (N1.ULift.up N1.Unit.tt)),
    ⟨fun e =>
        N1.empty_elim (N1.fst FTN_V2_Four_Pillars.Truth.{nu_u})
            (N1.ULift.rec (motive := fun _ => _) (fun value => value) e),
      ⟨fun e =>
          N1.empty_elim (N1.fst (N1.snd FTN_V2_Four_Pillars.ZeroObj.{nu_u}))
              (N1.ULift.rec (motive := fun _ => _) (fun value => value) e),
        fun e r =>
          N1.empty_elim
              (N1.Eq N1.Empty
                ((N1.snd (N1.snd FTN_V2_Four_Pillars.Truth.{nu_u}))
                  ((fun (e1 : N1.fst FTN_V2_Four_Pillars.ZeroObj.{nu_u}) => N1.empty_elim
                      (N1.fst FTN_V2_Four_Pillars.Truth.{nu_u})
                      (N1.ULift.rec (motive := fun _ => _) (fun value => value) e1)) e) r)
                ((N1.snd (N1.snd FTN_V2_Four_Pillars.ZeroObj.{nu_u})) e
                  ((fun (e1 : N1.fst (N1.snd FTN_V2_Four_Pillars.Truth.{nu_u})) => N1.empty_elim
                      (N1.fst (N1.snd FTN_V2_Four_Pillars.ZeroObj.{nu_u}))
                      (N1.ULift.rec (motive := fun _ => _) (fun value => value) e1)) r)))
              (N1.ULift.rec (motive := fun _ => _) (fun value => value) e)⟩⟩⟩

def all_universe_closure_staged.{nu_u} := N1.atStage 8 all_universe_closure.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] zero_ne_truth
def zero_ne_truth.{nu_u} :
    N1.Eq FTN_V2_Four_Pillars.Polar.{nu_u} FTN_V2_Four_Pillars.ZeroObj.{nu_u} FTN_V2_Four_Pillars.Truth.{nu_u}
        ->
    N1.Empty :=
  fun h =>
    (N1.eq_ind FTN_V2_Four_Pillars.Polar.{nu_u} FTN_V2_Four_Pillars.ZeroObj.{nu_u}
          (fun (X : FTN_V2_Four_Pillars.Polar.{nu_u})
            (_ : N1.Eq FTN_V2_Four_Pillars.Polar.{nu_u} FTN_V2_Four_Pillars.ZeroObj.{nu_u} X) => N1.fst X ->
            N1.Empty)
          (fun (e : N1.fst FTN_V2_Four_Pillars.ZeroObj.{nu_u}) => N1.ULift.rec (motive := fun _ => _)
            (fun value => value) e) FTN_V2_Four_Pillars.Truth.{nu_u} h) (N1.ULift.up N1.Unit.tt)

def zero_ne_truth_staged.{nu_u} := N1.atStage 8 zero_ne_truth.{nu_u}

def LiftMap.{nu_u} : Type (max 1 (nu_u + 1)) :=
  (X : FTN_V2_Four_Pillars.Polar.{nu_u}) -> N1.Pair (N1.fst X -> N1.fst (FTN_V2_Four_Pillars.Lift.{nu_u} X))
      (N1.fst (N1.snd X) -> N1.fst (N1.snd (FTN_V2_Four_Pillars.Lift.{nu_u} X)))

-- [PROVED | CertMLTT | U(u + 1)] lift_witnesses
def lift_witnesses.{nu_u} : FTN_V2_Four_Pillars.LiftMap.{nu_u} :=
  fun X => ⟨fun p => ⟨N1.fst X, p⟩, fun r => ⟨N1.fst X, r⟩⟩

def lift_witnesses_staged.{nu_u} := N1.atStage 8 lift_witnesses.{nu_u}

def Collapse.{nu_u} : Type (max 1 (nu_u + 1)) :=
  @N1.ULift.{nu_u, max 1 (nu_u + 1)}
      ((check : Nat -> N1.Bool) -> FTN_V2_Four_Pillars.Not.{nu_u}
        (FTN_V2_Four_Pillars.Not.{nu_u}
          (@N1.ULift.{0, nu_u} ((n : Nat) -> N1.Eq N1.Bool (check n) N1.Bool.btrue))) ->
        (n : Nat) -> N1.Eq N1.Bool (check n) N1.Bool.btrue)

-- [PROVED | CertMLTT | U(u + 1)] pi01_collapse
def pi01_collapse.{nu_u} : FTN_V2_Four_Pillars.Collapse.{nu_u} :=
  N1.ULift.up (fun check h n =>
    FTN_V2_Four_Pillars.downward_pi01_collapse.{nu_u} (check n)
        (fun
          (deny : FTN_V2_Four_Pillars.Not.{nu_u} (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool (check n) N1.Bool.btrue)))
          => h
          (fun (all : @N1.ULift.{0, nu_u} ((n1 : Nat) -> N1.Eq N1.Bool (check n1) N1.Bool.btrue)) => deny
            (N1.ULift.up ((N1.ULift.rec (motive := fun _ => _) (fun value => value) all) n)))))

def pi01_collapse_staged.{nu_u} := N1.atStage 8 pi01_collapse.{nu_u}

-- [PROVED | CertMLTT | U(0)] strict_stage_irreflexive
def strict_stage_irreflexive : (s : Nat) -> FTN_V2_Four_Pillars.LT s s -> N1.Empty :=
  fun s =>
    N1.nat_ind (fun (n : Nat) => FTN_V2_Four_Pillars.LT n n -> N1.Empty) s (FTN_V2_Four_Pillars.lt_zero 0)
        (fun (n : Nat) (ih : (fun (n1 : Nat) => FTN_V2_Four_Pillars.LT n1 n1 -> N1.Empty) n)
          (h : FTN_V2_Four_Pillars.LT (Nat.succ n) (Nat.succ n)) => ih (FTN_V2_Four_Pillars.lt_unshift n n h))

def strict_stage_irreflexive_staged := N1.atStage 8 strict_stage_irreflexive

def Irreducibility : Type 0 :=
  N1.Pair (N1.PropWitness.{_, 0} FTN_V2_NTheory_Core._u240_u157_u146_u169_generators_irreducible)
      (N1.Pair ((s : Nat) -> FTN_V2_Four_Pillars.LT s s -> N1.Empty)
        ((p : Nat) -> FTN_V2_Four_Pillars.IsPrime p -> N1.Pair
          (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E p 0))
          (FTN_V2_Four_Pillars.Not0 (FTN_V2_Four_Pillars.E p FTN_V2_Four_Pillars.one_nat))))

-- [PROVED | CertMLTT | U(0)] Irreducibility_witness
def Irreducibility_witness : FTN_V2_Four_Pillars.Irreducibility :=
  ⟨@N1.PropWitness.witness.{_, 0} _ FTN_V2_NTheory_Core._u240_u157_u146_u169_generators_irreducible,
    ⟨FTN_V2_Four_Pillars.strict_stage_irreflexive, FTN_V2_Four_Pillars.prime_non_degeneracy⟩⟩

def Irreducibility_witness_staged := N1.atStage 8 Irreducibility_witness

def Decomposition.{nu_u} : Type (max 1 (nu_u + 1)) :=
  N1.Pair FTN_V2_Four_Pillars.PrimeArithmetic
      (N1.Pair FTN_V2_Four_Pillars.PolynomialReflection
        (N1.Pair (N1.PropWitness.{_, 0} FTN_V2_Synthesis.ftn_v2_theorem)
          (N1.Pair
            (N1.Eq FTN_V2_Four_Pillars.Polar.{nu_u} FTN_V2_Four_Pillars.ZeroObj.{nu_u}
              FTN_V2_Four_Pillars.Truth.{nu_u} -> N1.Empty) FTN_V2_Four_Pillars.Closure.{nu_u})))

-- [PROVED | CertMLTT | U(u + 1)] Decomposition_witness
def Decomposition_witness.{nu_u} : FTN_V2_Four_Pillars.Decomposition.{nu_u} :=
  ⟨FTN_V2_Four_Pillars.PrimeArithmetic_witness,
    ⟨FTN_V2_Four_Pillars.PolynomialReflection_witness,
      ⟨@N1.PropWitness.witness.{_, 0} _ FTN_V2_Synthesis.ftn_v2_theorem,
        ⟨FTN_V2_Four_Pillars.zero_ne_truth.{nu_u}, FTN_V2_Four_Pillars.all_universe_closure.{nu_u}⟩⟩⟩⟩

def Decomposition_witness_staged.{nu_u} := N1.atStage 8 Decomposition_witness.{nu_u}

def PhaseDichotomy : Type 1 :=
  N1.Pair ((n : Nat) -> FTN_V2_Four_Pillars.Not.{0} (N1.Eq Nat (Nat.succ n) n))
      (N1.Pair
        ((c : Nat) -> (a : Nat) -> (b : Nat) -> FTN_V2_Four_Pillars.E (FTN_V2_Four_Pillars.add c a)
          (FTN_V2_Four_Pillars.add c b) -> FTN_V2_Four_Pillars.E a b)
        (N1.Pair (FTN_V2_Four_Pillars.Iso.{0} (N1.Sum N1.Unit Nat) Nat)
          (FTN_V2_Four_Pillars.Not.{1}
            ((X : Type 0) -> FTN_V2_Four_Pillars.Not.{0} (FTN_V2_Four_Pillars.Iso.{0} (N1.Sum N1.Unit X) X)))))

-- [PROVED | CertMLTT | U(1)] PhaseDichotomy_witness
def PhaseDichotomy_witness : FTN_V2_Four_Pillars.PhaseDichotomy :=
  ⟨FTN_V2_Four_Pillars.finite_no_self_succ,
    ⟨FTN_V2_Four_Pillars.add_cancel_l,
      ⟨FTN_V2_Four_Pillars.hilbert_hotel_iso, FTN_V2_Four_Pillars.disprove_cardinal_cancellation⟩⟩⟩

def PhaseDichotomy_witness_staged := N1.atStage 8 PhaseDichotomy_witness

def VerticalFrontier.{nu_u} : Type (max 1 (nu_u + 1)) :=
  N1.Pair FTN_V2_Four_Pillars.LiftMap.{nu_u}
      (N1.Pair FTN_V2_Four_Pillars.Collapse.{nu_u}
        (N1.Pair
          ((X : FTN_V2_Four_Pillars.Polar.{nu_u}) -> FTN_V2_Four_Pillars.Not.{max 1 (nu_u + 1)}
            (N1.fst (N1.snd (FTN_V2_Four_Pillars.Lift.{nu_u} X))) -> FTN_V2_Four_Pillars.Not.{nu_u}
            (N1.fst (N1.snd X)))
          (N1.Pair
            ((A : Type nu_u) -> (f : A -> A -> N1.Bool) -> FTN_V2_Four_Pillars.Not.{nu_u}
              ((g : A -> N1.Bool) -> N1.Sig A (fun (a : A) => (x : A) -> N1.Eq N1.Bool (f a x) (g x))))
            ((s : Nat) -> FTN_V2_Four_Pillars.LT s s -> N1.Empty))))

-- [PROVED | CertMLTT | U(u + 1)] VerticalFrontier_witness
def VerticalFrontier_witness.{nu_u} : FTN_V2_Four_Pillars.VerticalFrontier.{nu_u} :=
  ⟨FTN_V2_Four_Pillars.lift_witnesses.{nu_u},
    ⟨FTN_V2_Four_Pillars.pi01_collapse.{nu_u},
      ⟨FTN_V2_Four_Pillars.downward_refutation_collapse.{nu_u},
        ⟨FTN_V2_Four_Pillars.asymmetry_cantor_escape.{nu_u},
          FTN_V2_Four_Pillars.strict_stage_irreflexive⟩⟩⟩⟩

def VerticalFrontier_witness_staged.{nu_u} := N1.atStage 8 VerticalFrontier_witness.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] ftn_v2_4pillar_theorem
def ftn_v2_4pillar_theorem.{nu_u} :
    N1.Pair FTN_V2_Four_Pillars.Irreducibility
        (N1.Pair FTN_V2_Four_Pillars.Decomposition.{nu_u}
          (N1.Pair FTN_V2_Four_Pillars.PhaseDichotomy FTN_V2_Four_Pillars.VerticalFrontier.{nu_u})) :=
  ⟨FTN_V2_Four_Pillars.Irreducibility_witness,
    ⟨FTN_V2_Four_Pillars.Decomposition_witness.{nu_u},
      ⟨FTN_V2_Four_Pillars.PhaseDichotomy_witness,
        FTN_V2_Four_Pillars.VerticalFrontier_witness.{nu_u}⟩⟩⟩

def ftn_v2_4pillar_theorem_staged.{nu_u} := N1.atStage 8 ftn_v2_4pillar_theorem.{nu_u}

-- [PARADOX PROBE BLOCKED] girard_frontier : Type mismatch: inferred type is not convertible/subtype of expected type

-- [PARADOX PROBE BLOCKED] cantor_diagonal_fixed : Type mismatch: refl requires convertible lhs and rhs

-- [LOB ARROW-OF-TIME GUARD BLOCKED] strict_stage_frontier : stage 8 cannot reflect stage 8 (requires s < t)

end FTN_V2_Four_Pillars

end

namespace FTN.Motion
noncomputable section
open FTN_NTheory_Ceiling
open FTN_V2_NTheory_Core (StageLT StageAdd)
universe i j

open FTN_V2_Four_Pillars

def laterPillars (t : Nat) (gap : StageLT 8 t) :=
  testify gap ftn_v2_4pillar_theorem_staged.{i}

theorem recoverPillars (t : Nat) (gap : StageLT 8 t) :
    Eq (N1.Staged.proof (N1.snd (laterPillars.{i} t gap))) ftn_v2_4pillar_theorem.{i} :=
  Eq.refl _

end
end FTN.Motion

/-! ## Axiom Audit (`#print axioms` -- Literal Zero Axioms) -/
#print axioms FTN_V2_NTheory_Core.ftn1_root
#print axioms FTN_V2_NTheory_Core.hq_compass
#print axioms FTN_V2_NTheory_Core.hq_s4
#print axioms FTN_V2_NTheory_Core.hq_laver
#print axioms FTN_V2_NTheory_Core.hq_hopf
#print axioms FTN_V2_NTheory_Core.hq_sink
#print axioms FTN_V2_NTheory_Core.ftn_v2_stage6_core
#print axioms FTN_V2_Synthesis.ref_stage6
#print axioms FTN_V2_Synthesis.ftn_v2_explosion
#print axioms FTN_V2_Synthesis.ftn_v2_theorem
#print axioms FTN_V2_Four_Pillars.irreducible
#print axioms FTN_V2_Four_Pillars.closure
#print axioms FTN_V2_Four_Pillars.elevator
#print axioms FTN_V2_Four_Pillars.pi01
#print axioms FTN_V2_Four_Pillars.scaffold_witnesses
#print axioms FTN_V2_Four_Pillars.downward_refutation_collapse
#print axioms FTN_V2_Four_Pillars.downward_pi01_collapse
#print axioms FTN_V2_Four_Pillars.bnot_sym_no_fix
#print axioms FTN_V2_Four_Pillars.asymmetry_cantor_escape
#print axioms FTN_V2_Four_Pillars.all_universe_closure
#print axioms FTN_V2_Four_Pillars.zero_ne_truth
#print axioms FTN_V2_Four_Pillars.lift_witnesses
#print axioms FTN_V2_Four_Pillars.pi01_collapse
#print axioms FTN_V2_Four_Pillars.strict_stage_irreflexive
#print axioms FTN_V2_Four_Pillars.Irreducibility_witness
#print axioms FTN_V2_Four_Pillars.Decomposition_witness
#print axioms FTN_V2_Four_Pillars.PhaseDichotomy_witness
#print axioms FTN_V2_Four_Pillars.VerticalFrontier_witness
#print axioms FTN_V2_Four_Pillars.ftn_v2_4pillar_theorem

#print axioms FTN.Motion.recoverPillars

noncomputable section
namespace FTN
open FTN_V2_Four_Pillars

def foundation.{u} :
    N1.Pair Irreducibility
      (N1.Pair Decomposition.{u} (N1.Pair PhaseDichotomy VerticalFrontier.{u})) :=
  ftn_v2_4pillar_theorem.{u}

end FTN
end

#print axioms FTN.foundation
