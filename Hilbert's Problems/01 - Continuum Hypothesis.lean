prelude
import N

/-! # Hilbert 1 · The continuum -/

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
set_option genCtorIdx false
set_option bootstrap.genMatcherCode false

universe u v w

noncomputable section

/-! ## Theory `FTN_Syntactic_Forcing` (Stage 1) -/

namespace FTN_Syntactic_Forcing

-- --- 4.1 Internal Double-Negation `~~` Classical Boolean Logic ---
def DN : Type 0 -> Type 0 :=
  fun P => FTN_Logic_And_Boundary.Not (FTN_Logic_And_Boundary.Not P)

-- [PROVED | CertMLTT | U(1)] dn_inflationary
def dn_inflationary : (P : Type 0) -> P -> FTN_Syntactic_Forcing.DN P :=
  fun P p np => np p

def dn_inflationary_staged := N1.atStage 1 dn_inflationary

-- [PROVED | CertMLTT | U(1)] dn_monotone
def dn_monotone :
    (P : Type 0) ->
    (Q : Type 0) ->
    (P -> Q) ->
    FTN_Syntactic_Forcing.DN P ->
    FTN_Syntactic_Forcing.DN Q :=
  fun P Q f dnp nq => dnp (fun (p : P) => nq (f p))

def dn_monotone_staged := N1.atStage 1 dn_monotone

-- [PROVED | CertMLTT | U(1)] dn_elim_on_neg
def dn_elim_on_neg :
    (P : Type 0) ->
    FTN_Logic_And_Boundary.Not (FTN_Logic_And_Boundary.Not (FTN_Logic_And_Boundary.Not P)) ->
    FTN_Logic_And_Boundary.Not P :=
  fun P nnnp p => nnnp (fun (np : FTN_Logic_And_Boundary.Not P) => np p)

def dn_elim_on_neg_staged := N1.atStage 1 dn_elim_on_neg

-- [PROVED | CertMLTT | U(1)] dn_idempotent
def dn_idempotent :
    (P : Type 0) ->
    FTN_Syntactic_Forcing.DN (FTN_Syntactic_Forcing.DN P) ->
    FTN_Syntactic_Forcing.DN P :=
  fun P => FTN_Syntactic_Forcing.dn_elim_on_neg (FTN_Logic_And_Boundary.Not P)

def dn_idempotent_staged := N1.atStage 1 dn_idempotent

-- [PROVED | CertMLTT | U(1)] dn_preserves_and
def dn_preserves_and :
    (P : Type 0) ->
    (Q : Type 0) ->
    N1.Pair (FTN_Syntactic_Forcing.DN P) (FTN_Syntactic_Forcing.DN Q) ->
    FTN_Syntactic_Forcing.DN (N1.Pair P Q) :=
  fun P Q pq npq =>
    (N1.fst pq) (fun (p : P) => (N1.snd pq) (fun (q : Q) => npq (@N1.Sig.mk P (fun (_ : P) => Q) p q)))

def dn_preserves_and_staged := N1.atStage 1 dn_preserves_and

-- [PROVED | CertMLTT | U(1)] dn_lem
def dn_lem :
    (P : Type 0) ->
    FTN_Logic_And_Boundary.Not (FTN_Logic_And_Boundary.Not (N1.Sum P (FTN_Logic_And_Boundary.Not P))) :=
  fun P h =>
    h
        (@N1.Sum.inr P (FTN_Logic_And_Boundary.Not P)
          (fun (p : P) => h (@N1.Sum.inl P (FTN_Logic_And_Boundary.Not P) p)))

def dn_lem_staged := N1.atStage 1 dn_lem

-- [PROVED | CertMLTT | U(1)] dn_peirce
def dn_peirce :
    (P : Type 0) ->
    (Q : Type 0) ->
    FTN_Logic_And_Boundary.Not (FTN_Logic_And_Boundary.Not (((P -> Q) -> P) -> P)) :=
  fun P Q h =>
    h (fun (f : (P -> Q) -> P) => f (fun (p : P) => N1.empty_elim Q (h (fun (_ : (P -> Q) -> P) => p))))

def dn_peirce_staged := N1.atStage 1 dn_peirce

-- [PROVED | CertMLTT | U(1)] dn_de_morgan
def dn_de_morgan :
    (P : Type 0) ->
    (Q : Type 0) ->
    FTN_Logic_And_Boundary.Not (N1.Pair P Q) ->
    FTN_Syntactic_Forcing.DN (N1.Sum (FTN_Logic_And_Boundary.Not P) (FTN_Logic_And_Boundary.Not Q)) :=
  fun P Q h k =>
    k
        (@N1.Sum.inl (FTN_Logic_And_Boundary.Not P) (FTN_Logic_And_Boundary.Not Q)
          (fun (p : P) => k
            (@N1.Sum.inr (FTN_Logic_And_Boundary.Not P) (FTN_Logic_And_Boundary.Not Q)
              (fun (q : Q) => h (@N1.Sig.mk P (fun (_ : P) => Q) p q)))))

def dn_de_morgan_staged := N1.atStage 1 dn_de_morgan

-- [PROVED | CertMLTT | U(1)] dn_contraposition
def dn_contraposition :
    (P : Type 0) ->
    (Q : Type 0) ->
    (FTN_Logic_And_Boundary.Not Q -> FTN_Logic_And_Boundary.Not P) ->
    P ->
    FTN_Syntactic_Forcing.DN Q :=
  fun P Q h p nq => h nq p

def dn_contraposition_staged := N1.atStage 1 dn_contraposition

-- --- 4.2 Kripke `SplitPoset` (`Root=0`, `Left=1`, `Right=2`) ---
def Root : Nat :=
  0

def Left : Nat :=
  1

def Right : Nat :=
  2

def nat_match3 : Nat -> Type 0 -> Type 0 -> Type 0 -> Type 0 -> Type 0 :=
  fun n z o t d =>
    N1.nat_ind (fun (_ : Nat) => Type 0) n z
        (fun (k : Nat) (_ : (fun (_ : Nat) => Type 0) k) => N1.nat_ind (fun (_ : Nat) => Type 0) k o
          (fun (m : Nat) (_ : (fun (_ : Nat) => Type 0) m) => N1.nat_ind (fun (_ : Nat) => Type 0) m t
            (fun (nk : Nat) (_ : (fun (_ : Nat) => Type 0) nk) => d)))

def nat_dep3 :
    (P : Nat -> Type 0) ->
    P 0 ->
    P 1 ->
    P 2 ->
    ((m : Nat) -> P (Nat.succ (Nat.succ (Nat.succ m)))) ->
    (n : Nat) ->
    P n :=
  fun P p0 p1 p2 pm n =>
    N1.nat_ind P n p0
        (fun (k : Nat) (_ : P k) => N1.nat_ind (fun (j : Nat) => P (Nat.succ j)) k p1
          (fun (j : Nat) (_ : (fun (j1 : Nat) => P (Nat.succ j1)) j) => N1.nat_ind
            (fun (m : Nat) => P (Nat.succ (Nat.succ m))) j p2
            (fun (m : Nat) (_ : (fun (m1 : Nat) => P (Nat.succ (Nat.succ m1))) m) => pm m)))

def IsSplitCond : Nat -> Type 0 :=
  fun p => FTN_Syntactic_Forcing.nat_match3 p N1.Unit N1.Unit N1.Unit N1.Empty

def SplitLe : Nat -> Nat -> Type 0 :=
  fun q p =>
    FTN_Syntactic_Forcing.nat_match3 q (FTN_Syntactic_Forcing.nat_match3 p N1.Unit N1.Empty N1.Empty N1.Empty)
        (FTN_Syntactic_Forcing.nat_match3 p N1.Unit N1.Unit N1.Empty N1.Empty)
        (FTN_Syntactic_Forcing.nat_match3 p N1.Unit N1.Empty N1.Unit N1.Empty) N1.Empty

-- [PROVED | CertMLTT | U(0)] split_le_refl
def split_le_refl : (p : Nat) -> FTN_Syntactic_Forcing.IsSplitCond p -> FTN_Syntactic_Forcing.SplitLe p p :=
  FTN_Syntactic_Forcing.nat_dep3
      (fun (p : Nat) => FTN_Syntactic_Forcing.IsSplitCond p -> FTN_Syntactic_Forcing.SplitLe p p)
      (fun (_ : FTN_Syntactic_Forcing.IsSplitCond 0) => N1.Unit.tt)
      (fun (_ : FTN_Syntactic_Forcing.IsSplitCond 1) => N1.Unit.tt)
      (fun (_ : FTN_Syntactic_Forcing.IsSplitCond 2) => N1.Unit.tt)
      (fun (m : Nat) (e : FTN_Syntactic_Forcing.IsSplitCond (Nat.succ (Nat.succ (Nat.succ m)))) => e)

def split_le_refl_staged := N1.atStage 1 split_le_refl

-- [PROVED | CertMLTT | U(0)] split_le_trans
def split_le_trans :
    (r : Nat) ->
    (q : Nat) ->
    (p : Nat) ->
    FTN_Syntactic_Forcing.SplitLe r q ->
    FTN_Syntactic_Forcing.SplitLe q p ->
    FTN_Syntactic_Forcing.SplitLe r p :=
  FTN_Syntactic_Forcing.nat_dep3
      (fun (r : Nat) => (q : Nat) ->
        (p : Nat) -> FTN_Syntactic_Forcing.SplitLe r q -> FTN_Syntactic_Forcing.SplitLe q p ->
        FTN_Syntactic_Forcing.SplitLe r p)
      (FTN_Syntactic_Forcing.nat_dep3
        (fun (q : Nat) =>
          (p : Nat) -> FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root q ->
          FTN_Syntactic_Forcing.SplitLe q p -> FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root p)
        (fun (p : Nat) (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 0)
          (hqp : FTN_Syntactic_Forcing.SplitLe 0 p) => hqp)
        (fun (p : Nat) (e : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 1)
          (_ : FTN_Syntactic_Forcing.SplitLe 1 p) => N1.empty_elim
          (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root p) e)
        (fun (p : Nat) (e : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 2)
          (_ : FTN_Syntactic_Forcing.SplitLe 2 p) => N1.empty_elim
          (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root p) e)
        (fun (m : Nat) (p : Nat)
          (e : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root (Nat.succ (Nat.succ (Nat.succ m))))
          (_ : FTN_Syntactic_Forcing.SplitLe (Nat.succ (Nat.succ (Nat.succ m))) p) => N1.empty_elim
          (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root p) e))
      (FTN_Syntactic_Forcing.nat_dep3
        (fun (q : Nat) =>
          (p : Nat) -> FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left q ->
          FTN_Syntactic_Forcing.SplitLe q p -> FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left p)
        (FTN_Syntactic_Forcing.nat_dep3
          (fun
            (p : Nat) => FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.Root ->
            FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root p -> FTN_Syntactic_Forcing.SplitLe
            FTN_Syntactic_Forcing.Left p)
          (fun (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.Root)
            (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 0) => N1.Unit.tt)
          (fun (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.Root)
            (e : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 1) => N1.empty_elim
            (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left 1) e)
          (fun (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.Root)
            (e : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 2) => e)
          (fun (m : Nat)
            (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.Root)
            (e : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root (Nat.succ (Nat.succ (Nat.succ m))))
            => e))
        (fun (p : Nat) (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left 1)
          (hqp : FTN_Syntactic_Forcing.SplitLe 1 p) => hqp)
        (fun (p : Nat) (e : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left 2)
          (_ : FTN_Syntactic_Forcing.SplitLe 2 p) => N1.empty_elim
          (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left p) e)
        (fun (m : Nat) (p : Nat)
          (e : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left (Nat.succ (Nat.succ (Nat.succ m))))
          (_ : FTN_Syntactic_Forcing.SplitLe (Nat.succ (Nat.succ (Nat.succ m))) p) => N1.empty_elim
          (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left p) e))
      (FTN_Syntactic_Forcing.nat_dep3
        (fun (q : Nat) =>
          (p : Nat) -> FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right q ->
          FTN_Syntactic_Forcing.SplitLe q p -> FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right p)
        (FTN_Syntactic_Forcing.nat_dep3
          (fun
            (p : Nat) => FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right FTN_Syntactic_Forcing.Root
            -> FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root p -> FTN_Syntactic_Forcing.SplitLe
            FTN_Syntactic_Forcing.Right p)
          (fun (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right FTN_Syntactic_Forcing.Root)
            (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 0) => N1.Unit.tt)
          (fun (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right FTN_Syntactic_Forcing.Root)
            (e : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 1) => e)
          (fun (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right FTN_Syntactic_Forcing.Root)
            (e : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 2) => N1.empty_elim
            (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right 2) e)
          (fun (m : Nat)
            (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right FTN_Syntactic_Forcing.Root)
            (e : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root (Nat.succ (Nat.succ (Nat.succ m))))
            => e))
        (fun (p : Nat) (e : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right 1)
          (_ : FTN_Syntactic_Forcing.SplitLe 1 p) => N1.empty_elim
          (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right p) e)
        (fun (p : Nat) (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right 2)
          (hqp : FTN_Syntactic_Forcing.SplitLe 2 p) => hqp)
        (fun (m : Nat) (p : Nat)
          (e : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right (Nat.succ (Nat.succ (Nat.succ m))))
          (_ : FTN_Syntactic_Forcing.SplitLe (Nat.succ (Nat.succ (Nat.succ m))) p) => N1.empty_elim
          (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right p) e))
      (fun (m : Nat) (q : Nat) (p : Nat)
        (e : FTN_Syntactic_Forcing.SplitLe (Nat.succ (Nat.succ (Nat.succ m))) q)
        (_ : FTN_Syntactic_Forcing.SplitLe q p) => e)

def split_le_trans_staged := N1.atStage 1 split_le_trans

-- [PROVED | CertMLTT | U(0)] split_le_irrel
def split_le_irrel :
    (q : Nat) ->
    (p : Nat) ->
    (h1 : FTN_Syntactic_Forcing.SplitLe q p) ->
    (h2 : FTN_Syntactic_Forcing.SplitLe q p) ->
    N1.Eq (FTN_Syntactic_Forcing.SplitLe q p) h1 h2 :=
  FTN_Syntactic_Forcing.nat_dep3
      (fun (q : Nat) => (p : Nat) -> (h1 : FTN_Syntactic_Forcing.SplitLe q p) ->
        (h2 : FTN_Syntactic_Forcing.SplitLe q p) -> N1.Eq (FTN_Syntactic_Forcing.SplitLe q p) h1 h2)
      (FTN_Syntactic_Forcing.nat_dep3
        (fun (p : Nat) => (h1 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root p) ->
          (h2 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root p) -> N1.Eq
          (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root p) h1 h2) FTN_Logic_And_Boundary.unit_eq
        (fun (h1 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 1)
          (h2 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 1) => N1.empty_elim
          (N1.Eq (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 1) h1 h2) h1)
        (fun (h1 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 2)
          (h2 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 2) => N1.empty_elim
          (N1.Eq (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root 2) h1 h2) h1)
        (fun (m : Nat)
          (h1 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root (Nat.succ (Nat.succ (Nat.succ m))))
          (h2 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root (Nat.succ (Nat.succ (Nat.succ m)))) =>
          N1.empty_elim
          (N1.Eq
            (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Root (Nat.succ (Nat.succ (Nat.succ m)))) h1
            h2) h1))
      (FTN_Syntactic_Forcing.nat_dep3
        (fun (p : Nat) => (h1 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left p) ->
          (h2 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left p) -> N1.Eq
          (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left p) h1 h2) FTN_Logic_And_Boundary.unit_eq
        FTN_Logic_And_Boundary.unit_eq
        (fun (h1 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left 2)
          (h2 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left 2) => N1.empty_elim
          (N1.Eq (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left 2) h1 h2) h1)
        (fun (m : Nat)
          (h1 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left (Nat.succ (Nat.succ (Nat.succ m))))
          (h2 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left (Nat.succ (Nat.succ (Nat.succ m)))) =>
          N1.empty_elim
          (N1.Eq
            (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left (Nat.succ (Nat.succ (Nat.succ m)))) h1
            h2) h1))
      (FTN_Syntactic_Forcing.nat_dep3
        (fun (p : Nat) => (h1 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right p) ->
          (h2 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right p) -> N1.Eq
          (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right p) h1 h2) FTN_Logic_And_Boundary.unit_eq
        (fun (h1 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right 1)
          (h2 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right 1) => N1.empty_elim
          (N1.Eq (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right 1) h1 h2) h1)
        FTN_Logic_And_Boundary.unit_eq
        (fun (m : Nat)
          (h1 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right (Nat.succ (Nat.succ (Nat.succ m))))
          (h2 : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right (Nat.succ (Nat.succ (Nat.succ m))))
          => N1.empty_elim
          (N1.Eq
            (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right (Nat.succ (Nat.succ (Nat.succ m)))) h1
            h2) h1))
      (fun (m : Nat) (p : Nat) (h1 : FTN_Syntactic_Forcing.SplitLe (Nat.succ (Nat.succ (Nat.succ m))) p)
        (h2 : FTN_Syntactic_Forcing.SplitLe (Nat.succ (Nat.succ (Nat.succ m))) p) => N1.empty_elim
        (N1.Eq (FTN_Syntactic_Forcing.SplitLe (Nat.succ (Nat.succ (Nat.succ m))) p) h1 h2) h1)

def split_le_irrel_staged := N1.atStage 1 split_le_irrel

-- --- 4.3 Atomic Forcing & Independence on `SplitPoset` ---
def G : Nat :=
  0

def Forces : Nat -> Nat -> Type 0 :=
  fun cond atom =>
    N1.nat_ind (fun (_ : Nat) => Type 0) atom
        (FTN_Syntactic_Forcing.nat_match3 cond N1.Empty N1.Unit N1.Empty N1.Empty)
        (fun (nk : Nat) (_ : (fun (_ : Nat) => Type 0) nk) => N1.Empty)

def ForcesNot : Nat -> (Nat -> Type 0) -> Type 0 :=
  fun p phi => (q : Nat) -> FTN_Syntactic_Forcing.SplitLe q p -> FTN_Logic_And_Boundary.Not (phi q)

def ForcesG : Nat -> Type 0 :=
  fun p => FTN_Syntactic_Forcing.Forces p FTN_Syntactic_Forcing.G

def ForcesNotG : Nat -> Type 0 :=
  fun p => FTN_Syntactic_Forcing.ForcesNot p FTN_Syntactic_Forcing.ForcesG

-- [PROVED | CertMLTT | U(0)] forces_mono
def forces_mono :
    (p : Nat) ->
    (q : Nat) ->
    (atom : Nat) ->
    FTN_Syntactic_Forcing.SplitLe q p ->
    FTN_Syntactic_Forcing.Forces p atom ->
    FTN_Syntactic_Forcing.Forces q atom :=
  fun p q atom =>
    N1.nat_ind
        (fun
          (a : Nat) => FTN_Syntactic_Forcing.SplitLe q p -> FTN_Syntactic_Forcing.Forces p a ->
          FTN_Syntactic_Forcing.Forces q a) atom
        (FTN_Syntactic_Forcing.nat_dep3
          (fun
            (x : Nat) => FTN_Syntactic_Forcing.SplitLe q x -> FTN_Syntactic_Forcing.Forces x
            FTN_Syntactic_Forcing.G -> FTN_Syntactic_Forcing.Forces q FTN_Syntactic_Forcing.G)
          (fun (_ : FTN_Syntactic_Forcing.SplitLe q 0)
            (e : FTN_Syntactic_Forcing.Forces 0 FTN_Syntactic_Forcing.G) => N1.empty_elim
            (FTN_Syntactic_Forcing.Forces q FTN_Syntactic_Forcing.G) e)
          (FTN_Syntactic_Forcing.nat_dep3
            (fun
              (y : Nat) => FTN_Syntactic_Forcing.SplitLe y FTN_Syntactic_Forcing.Left ->
              FTN_Syntactic_Forcing.Forces FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.G ->
              FTN_Syntactic_Forcing.Forces y FTN_Syntactic_Forcing.G)
            (fun (e : FTN_Syntactic_Forcing.SplitLe 0 FTN_Syntactic_Forcing.Left)
              (_ : FTN_Syntactic_Forcing.Forces FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.G) => e)
            (fun (_ : FTN_Syntactic_Forcing.SplitLe 1 FTN_Syntactic_Forcing.Left)
              (_ : FTN_Syntactic_Forcing.Forces FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.G) =>
              N1.Unit.tt)
            (fun (e : FTN_Syntactic_Forcing.SplitLe 2 FTN_Syntactic_Forcing.Left)
              (_ : FTN_Syntactic_Forcing.Forces FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.G) => e)
            (fun (m : Nat)
              (e : FTN_Syntactic_Forcing.SplitLe (Nat.succ (Nat.succ (Nat.succ m))) FTN_Syntactic_Forcing.Left)
              (_ : FTN_Syntactic_Forcing.Forces FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.G) => e) q)
          (fun (_ : FTN_Syntactic_Forcing.SplitLe q 2)
            (e : FTN_Syntactic_Forcing.Forces 2 FTN_Syntactic_Forcing.G) => N1.empty_elim
            (FTN_Syntactic_Forcing.Forces q FTN_Syntactic_Forcing.G) e)
          (fun (m : Nat) (_ : FTN_Syntactic_Forcing.SplitLe q (Nat.succ (Nat.succ (Nat.succ m))))
            (e : FTN_Syntactic_Forcing.Forces (Nat.succ (Nat.succ (Nat.succ m))) FTN_Syntactic_Forcing.G) =>
            N1.empty_elim (FTN_Syntactic_Forcing.Forces q FTN_Syntactic_Forcing.G) e) p)
        (fun (a : Nat)
          (_ :
            (fun
              (a1 : Nat) => FTN_Syntactic_Forcing.SplitLe q p -> FTN_Syntactic_Forcing.Forces p a1 ->
              FTN_Syntactic_Forcing.Forces q a1) a) (_ : FTN_Syntactic_Forcing.SplitLe q p)
          (e : FTN_Syntactic_Forcing.Forces p (Nat.succ a)) => e)

def forces_mono_staged := N1.atStage 1 forces_mono

-- [PROVED | CertMLTT | U(1)] forces_not_mono
def forces_not_mono :
    (p : Nat) ->
    (q : Nat) ->
    (phi : Nat -> Type 0) ->
    FTN_Syntactic_Forcing.SplitLe q p ->
    FTN_Syntactic_Forcing.ForcesNot p phi ->
    FTN_Syntactic_Forcing.ForcesNot q phi :=
  fun p q phi hqp hp r hrq => hp r (FTN_Syntactic_Forcing.split_le_trans r q p hrq hqp)

def forces_not_mono_staged := N1.atStage 1 forces_not_mono

-- [PROVED | CertMLTT | U(0)] left_forces_G
def left_forces_G : FTN_Syntactic_Forcing.Forces FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.G :=
  N1.Unit.tt

def left_forces_G_staged := N1.atStage 1 left_forces_G

-- [PROVED | CertMLTT | U(0)] right_forces_not_G
def right_forces_not_G : FTN_Syntactic_Forcing.ForcesNot FTN_Syntactic_Forcing.Right
    FTN_Syntactic_Forcing.ForcesG :=
  FTN_Syntactic_Forcing.nat_dep3
      (fun
        (q : Nat) => FTN_Syntactic_Forcing.SplitLe q FTN_Syntactic_Forcing.Right -> FTN_Logic_And_Boundary.Not
        (FTN_Syntactic_Forcing.Forces q FTN_Syntactic_Forcing.G))
      (fun (e : FTN_Syntactic_Forcing.SplitLe 0 FTN_Syntactic_Forcing.Right)
        (_ : FTN_Syntactic_Forcing.Forces 0 FTN_Syntactic_Forcing.G) => e)
      (fun (e : FTN_Syntactic_Forcing.SplitLe 1 FTN_Syntactic_Forcing.Right)
        (_ : FTN_Syntactic_Forcing.Forces 1 FTN_Syntactic_Forcing.G) => e)
      (fun (_ : FTN_Syntactic_Forcing.SplitLe 2 FTN_Syntactic_Forcing.Right)
        (e : FTN_Syntactic_Forcing.Forces 2 FTN_Syntactic_Forcing.G) => e)
      (fun (m : Nat)
        (e : FTN_Syntactic_Forcing.SplitLe (Nat.succ (Nat.succ (Nat.succ m))) FTN_Syntactic_Forcing.Right)
        (_ : FTN_Syntactic_Forcing.Forces (Nat.succ (Nat.succ (Nat.succ m))) FTN_Syntactic_Forcing.G) => e)

def right_forces_not_G_staged := N1.atStage 1 right_forces_not_G

-- [PROVED | CertMLTT | U(0)] root_not_forces_G
def root_not_forces_G :
    FTN_Logic_And_Boundary.Not
        (FTN_Syntactic_Forcing.Forces FTN_Syntactic_Forcing.Root FTN_Syntactic_Forcing.G) :=
  fun h => h

def root_not_forces_G_staged := N1.atStage 1 root_not_forces_G

-- [PROVED | CertMLTT | U(0)] root_not_forces_not_G
def root_not_forces_not_G :
    FTN_Logic_And_Boundary.Not
        (FTN_Syntactic_Forcing.ForcesNot FTN_Syntactic_Forcing.Root FTN_Syntactic_Forcing.ForcesG) :=
  fun h => h FTN_Syntactic_Forcing.Left N1.Unit.tt FTN_Syntactic_Forcing.left_forces_G

def root_not_forces_not_G_staged := N1.atStage 1 root_not_forces_not_G

-- [PROVED | CertMLTT | U(0)] root_forcing_independent
def root_forcing_independent :
    N1.Pair
        (FTN_Logic_And_Boundary.Not
          (FTN_Syntactic_Forcing.Forces FTN_Syntactic_Forcing.Root FTN_Syntactic_Forcing.G))
        (FTN_Logic_And_Boundary.Not
          (FTN_Syntactic_Forcing.ForcesNot FTN_Syntactic_Forcing.Root FTN_Syntactic_Forcing.ForcesG)) :=
  ⟨FTN_Syntactic_Forcing.root_not_forces_G, FTN_Syntactic_Forcing.root_not_forces_not_G⟩

def root_forcing_independent_staged := N1.atStage 1 root_forcing_independent

-- [PROVED | CertMLTT | U(0)] split_left_right_incompatible
def split_left_right_incompatible :
    (r : Nat) ->
    FTN_Syntactic_Forcing.SplitLe r FTN_Syntactic_Forcing.Left ->
    FTN_Syntactic_Forcing.SplitLe r FTN_Syntactic_Forcing.Right ->
    N1.Empty :=
  FTN_Syntactic_Forcing.nat_dep3
      (fun
        (r : Nat) => FTN_Syntactic_Forcing.SplitLe r FTN_Syntactic_Forcing.Left ->
        FTN_Syntactic_Forcing.SplitLe r FTN_Syntactic_Forcing.Right -> N1.Empty)
      (fun (hl : FTN_Syntactic_Forcing.SplitLe 0 FTN_Syntactic_Forcing.Left)
        (_ : FTN_Syntactic_Forcing.SplitLe 0 FTN_Syntactic_Forcing.Right) => hl)
      (fun (_ : FTN_Syntactic_Forcing.SplitLe 1 FTN_Syntactic_Forcing.Left)
        (hr : FTN_Syntactic_Forcing.SplitLe 1 FTN_Syntactic_Forcing.Right) => hr)
      (fun (hl : FTN_Syntactic_Forcing.SplitLe 2 FTN_Syntactic_Forcing.Left)
        (_ : FTN_Syntactic_Forcing.SplitLe 2 FTN_Syntactic_Forcing.Right) => hl)
      (fun (m : Nat)
        (hl : FTN_Syntactic_Forcing.SplitLe (Nat.succ (Nat.succ (Nat.succ m))) FTN_Syntactic_Forcing.Left)
        (_ : FTN_Syntactic_Forcing.SplitLe (Nat.succ (Nat.succ (Nat.succ m))) FTN_Syntactic_Forcing.Right) =>
        hl)

def split_left_right_incompatible_staged := N1.atStage 1 split_left_right_incompatible

-- [PROVED | CertMLTT | U(0)] split_no_contradiction
def split_no_contradiction :
    (p : Nat) ->
    FTN_Syntactic_Forcing.IsSplitCond p ->
    FTN_Logic_And_Boundary.Not
        (N1.Pair (FTN_Syntactic_Forcing.Forces p FTN_Syntactic_Forcing.G)
          (FTN_Syntactic_Forcing.ForcesNot p FTN_Syntactic_Forcing.ForcesG)) :=
  fun p hp pr => (N1.snd pr) p (FTN_Syntactic_Forcing.split_le_refl p hp) (N1.fst pr)

def split_no_contradiction_staged := N1.atStage 1 split_no_contradiction

-- [PROVED | CertMLTT | U(0)] split_root_dense_decides_G
def split_root_dense_decides_G :
    (q : Nat) ->
    FTN_Syntactic_Forcing.SplitLe q FTN_Syntactic_Forcing.Root ->
    N1.Sig Nat
        (fun (r : Nat) => N1.Pair (FTN_Syntactic_Forcing.SplitLe r q)
          (N1.Sum (FTN_Syntactic_Forcing.Forces r FTN_Syntactic_Forcing.G)
            (FTN_Syntactic_Forcing.ForcesNot r FTN_Syntactic_Forcing.ForcesG))) :=
  FTN_Syntactic_Forcing.nat_dep3
      (fun (q : Nat) => FTN_Syntactic_Forcing.SplitLe q FTN_Syntactic_Forcing.Root -> N1.Sig Nat
        (fun (r : Nat) => N1.Pair (FTN_Syntactic_Forcing.SplitLe r q)
          (N1.Sum (FTN_Syntactic_Forcing.Forces r FTN_Syntactic_Forcing.G)
            (FTN_Syntactic_Forcing.ForcesNot r FTN_Syntactic_Forcing.ForcesG))))
      (fun (_ : FTN_Syntactic_Forcing.SplitLe 0 FTN_Syntactic_Forcing.Root) => @N1.Sig.mk Nat
        (fun (r : Nat) => N1.Pair (FTN_Syntactic_Forcing.SplitLe r 0)
          (N1.Sum (FTN_Syntactic_Forcing.Forces r FTN_Syntactic_Forcing.G)
            (FTN_Syntactic_Forcing.ForcesNot r FTN_Syntactic_Forcing.ForcesG))) FTN_Syntactic_Forcing.Left
        (@N1.Sig.mk (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left 0)
          (fun (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left 0) => N1.Sum
            (FTN_Syntactic_Forcing.Forces FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.G)
            (FTN_Syntactic_Forcing.ForcesNot FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.ForcesG))
          N1.Unit.tt
          (@N1.Sum.inl (FTN_Syntactic_Forcing.Forces FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.G)
            (FTN_Syntactic_Forcing.ForcesNot FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.ForcesG)
            FTN_Syntactic_Forcing.left_forces_G)))
      (fun (_ : FTN_Syntactic_Forcing.SplitLe 1 FTN_Syntactic_Forcing.Root) => @N1.Sig.mk Nat
        (fun (r : Nat) => N1.Pair (FTN_Syntactic_Forcing.SplitLe r 1)
          (N1.Sum (FTN_Syntactic_Forcing.Forces r FTN_Syntactic_Forcing.G)
            (FTN_Syntactic_Forcing.ForcesNot r FTN_Syntactic_Forcing.ForcesG))) FTN_Syntactic_Forcing.Left
        (@N1.Sig.mk (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left 1)
          (fun (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Left 1) => N1.Sum
            (FTN_Syntactic_Forcing.Forces FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.G)
            (FTN_Syntactic_Forcing.ForcesNot FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.ForcesG))
          N1.Unit.tt
          (@N1.Sum.inl (FTN_Syntactic_Forcing.Forces FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.G)
            (FTN_Syntactic_Forcing.ForcesNot FTN_Syntactic_Forcing.Left FTN_Syntactic_Forcing.ForcesG)
            FTN_Syntactic_Forcing.left_forces_G)))
      (fun (_ : FTN_Syntactic_Forcing.SplitLe 2 FTN_Syntactic_Forcing.Root) => @N1.Sig.mk Nat
        (fun (r : Nat) => N1.Pair (FTN_Syntactic_Forcing.SplitLe r 2)
          (N1.Sum (FTN_Syntactic_Forcing.Forces r FTN_Syntactic_Forcing.G)
            (FTN_Syntactic_Forcing.ForcesNot r FTN_Syntactic_Forcing.ForcesG))) FTN_Syntactic_Forcing.Right
        (@N1.Sig.mk (FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right 2)
          (fun (_ : FTN_Syntactic_Forcing.SplitLe FTN_Syntactic_Forcing.Right 2) => N1.Sum
            (FTN_Syntactic_Forcing.Forces FTN_Syntactic_Forcing.Right FTN_Syntactic_Forcing.G)
            (FTN_Syntactic_Forcing.ForcesNot FTN_Syntactic_Forcing.Right FTN_Syntactic_Forcing.ForcesG))
          N1.Unit.tt
          (@N1.Sum.inr (FTN_Syntactic_Forcing.Forces FTN_Syntactic_Forcing.Right FTN_Syntactic_Forcing.G)
            (FTN_Syntactic_Forcing.ForcesNot FTN_Syntactic_Forcing.Right FTN_Syntactic_Forcing.ForcesG)
            FTN_Syntactic_Forcing.right_forces_not_G)))
      (fun (m : Nat)
        (e : FTN_Syntactic_Forcing.SplitLe (Nat.succ (Nat.succ (Nat.succ m))) FTN_Syntactic_Forcing.Root) =>
        N1.empty_elim
        (N1.Sig Nat
          (fun (r : Nat) => N1.Pair (FTN_Syntactic_Forcing.SplitLe r (Nat.succ (Nat.succ (Nat.succ m))))
            (N1.Sum (FTN_Syntactic_Forcing.Forces r FTN_Syntactic_Forcing.G)
              (FTN_Syntactic_Forcing.ForcesNot r FTN_Syntactic_Forcing.ForcesG)))) e)

def split_root_dense_decides_G_staged := N1.atStage 1 split_root_dense_decides_G

-- [PROVED | CertMLTT | U(0)] split_root_bforces_lem_G
def split_root_bforces_lem_G :
    (q : Nat) ->
    FTN_Syntactic_Forcing.SplitLe q FTN_Syntactic_Forcing.Root ->
    FTN_Syntactic_Forcing.DN
        (N1.Sig Nat
          (fun (r : Nat) => N1.Pair (FTN_Syntactic_Forcing.SplitLe r q)
            (N1.Sum (FTN_Syntactic_Forcing.Forces r FTN_Syntactic_Forcing.G)
              (FTN_Syntactic_Forcing.ForcesNot r FTN_Syntactic_Forcing.ForcesG)))) :=
  fun q hle =>
    FTN_Syntactic_Forcing.dn_inflationary
        (N1.Sig Nat
          (fun (r : Nat) => N1.Pair (FTN_Syntactic_Forcing.SplitLe r q)
            (N1.Sum (FTN_Syntactic_Forcing.Forces r FTN_Syntactic_Forcing.G)
              (FTN_Syntactic_Forcing.ForcesNot r FTN_Syntactic_Forcing.ForcesG))))
        (FTN_Syntactic_Forcing.split_root_dense_decides_G q hle)

def split_root_bforces_lem_G_staged := N1.atStage 1 split_root_bforces_lem_G

-- --- 4.4 `SplitPoset` IS a `SmallCat` and Embeds via Yoneda ---
def SplitObj : Type 0 :=
  N1.Sig Nat (fun (p : Nat) => FTN_Syntactic_Forcing.IsSplitCond p)

def SplitPosetCat : FTN_Topos_NNO_Yoneda.SmallCat :=
  ⟨FTN_Syntactic_Forcing.SplitObj,
    ⟨fun A B => FTN_Syntactic_Forcing.SplitLe (N1.fst A) (N1.fst B),
      ⟨fun A => FTN_Syntactic_Forcing.split_le_refl (N1.fst A) (N1.snd A),
        ⟨fun A B D g f => FTN_Syntactic_Forcing.split_le_trans (N1.fst A) (N1.fst B) (N1.fst D) f g,
          ⟨fun A B f =>
              FTN_Syntactic_Forcing.split_le_irrel (N1.fst A) (N1.fst B)
                  (FTN_Syntactic_Forcing.split_le_trans (N1.fst A) (N1.fst B) (N1.fst B) f
                    (FTN_Syntactic_Forcing.split_le_refl (N1.fst B) (N1.snd B))) f,
            ⟨fun A B f =>
                FTN_Syntactic_Forcing.split_le_irrel (N1.fst A) (N1.fst B)
                    (FTN_Syntactic_Forcing.split_le_trans (N1.fst A) (N1.fst A) (N1.fst B)
                      (FTN_Syntactic_Forcing.split_le_refl (N1.fst A) (N1.snd A)) f) f,
              fun A B D E h g f =>
                FTN_Syntactic_Forcing.split_le_irrel (N1.fst A) (N1.fst E)
                    (FTN_Syntactic_Forcing.split_le_trans (N1.fst A) (N1.fst B) (N1.fst E) f
                      (FTN_Syntactic_Forcing.split_le_trans (N1.fst B) (N1.fst D) (N1.fst E) g h))
                    (FTN_Syntactic_Forcing.split_le_trans (N1.fst A) (N1.fst D) (N1.fst E)
                      (FTN_Syntactic_Forcing.split_le_trans (N1.fst A) (N1.fst B) (N1.fst D) f g)
                      h)⟩⟩⟩⟩⟩⟩

def SplitRootObj : FTN_Syntactic_Forcing.SplitObj :=
  ⟨FTN_Syntactic_Forcing.Root, N1.Unit.tt⟩

def split_to_root :
    (p : Nat) ->
    FTN_Syntactic_Forcing.IsSplitCond p ->
    FTN_Syntactic_Forcing.SplitLe p FTN_Syntactic_Forcing.Root :=
  FTN_Syntactic_Forcing.nat_dep3
      (fun
        (p : Nat) => FTN_Syntactic_Forcing.IsSplitCond p -> FTN_Syntactic_Forcing.SplitLe p
        FTN_Syntactic_Forcing.Root) (fun (_ : FTN_Syntactic_Forcing.IsSplitCond 0) => N1.Unit.tt)
      (fun (_ : FTN_Syntactic_Forcing.IsSplitCond 1) => N1.Unit.tt)
      (fun (_ : FTN_Syntactic_Forcing.IsSplitCond 2) => N1.Unit.tt)
      (fun (m : Nat) (e : FTN_Syntactic_Forcing.IsSplitCond (Nat.succ (Nat.succ (Nat.succ m)))) => e)

-- [PROVED | CertMLTT | U(0)] split_root_is_terminal
def split_root_is_terminal :
    FTN_Topos_NNO_Yoneda.IsTerminal FTN_Syntactic_Forcing.SplitPosetCat FTN_Syntactic_Forcing.SplitRootObj :=
  ⟨fun X => FTN_Syntactic_Forcing.split_to_root (N1.fst X) (N1.snd X),
    fun X f =>
      FTN_Syntactic_Forcing.split_le_irrel (N1.fst X) FTN_Syntactic_Forcing.Root f
          (FTN_Syntactic_Forcing.split_to_root (N1.fst X) (N1.snd X))⟩

def split_root_is_terminal_staged := N1.atStage 1 split_root_is_terminal

-- [PROVED | CertMLTT | U(0)] split_poset_embeds_via_yoneda
def split_poset_embeds_via_yoneda :
    (A : FTN_Syntactic_Forcing.SplitObj) ->
    (B : FTN_Syntactic_Forcing.SplitObj) ->
    FTN_Topos_NNO_Yoneda.YonedaFF FTN_Syntactic_Forcing.SplitPosetCat A B :=
  fun A B => FTN_Topos_NNO_Yoneda.yoneda_full_faithful FTN_Syntactic_Forcing.SplitPosetCat A B

def split_poset_embeds_via_yoneda_staged := N1.atStage 1 split_poset_embeds_via_yoneda

end FTN_Syntactic_Forcing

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

/-! ## Theory `FTN_Woodin_Continuum_CH` (Stage 0) -/

namespace FTN_Woodin_Continuum_CH

-- --- 1. Constructive Nat Order (`<`, `<=`) & Infinite Cohen Poset `P = 2^{<omega}` ---
def DN : Type 0 -> Type 0 :=
  fun A => FTN_Omega_Maximality.Not (FTN_Omega_Maximality.Not A)

def lt_bool : Nat -> Nat -> N1.Bool :=
  fun a =>
    N1.nat_ind (fun (_ : Nat) => Nat -> N1.Bool) a
        (fun (b : Nat) => N1.nat_ind (fun (_ : Nat) => N1.Bool) b N1.Bool.bfalse
          (fun (nk : Nat) (_ : (fun (_ : Nat) => N1.Bool) nk) => N1.Bool.btrue))
        (fun (nk : Nat) (ih : (fun (_ : Nat) => Nat -> N1.Bool) nk) (b : Nat) => N1.nat_ind
          (fun (_ : Nat) => N1.Bool) b N1.Bool.bfalse
          (fun (k : Nat) (_ : (fun (_ : Nat) => N1.Bool) k) => ih k))

def NatLt : Nat -> Nat -> Type 0 :=
  fun a b => N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool a b) N1.Bool.btrue

def NatLe : Nat -> Nat -> Type 0 :=
  fun a b => FTN_Woodin_Continuum_CH.NatLt a (Nat.succ b)

-- [PROVED | CertMLTT | U(0)] lt_bool_self_false
def lt_bool_self_false : (n : Nat) -> N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool n n) N1.Bool.bfalse :=
  fun n =>
    N1.nat_ind (fun (k : Nat) => N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool k k) N1.Bool.bfalse) n
        (@N1.Eq.refl N1.Bool (FTN_Woodin_Continuum_CH.lt_bool 0 0))
        (fun (nk : Nat)
          (ih : (fun (k : Nat) => N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool k k) N1.Bool.bfalse) nk) => ih)

def lt_bool_self_false_staged := N1.atStage 0 lt_bool_self_false

-- [PROVED | CertMLTT | U(0)] lt_succ_self
def lt_succ_self : (n : Nat) -> FTN_Woodin_Continuum_CH.NatLt n (Nat.succ n) :=
  fun n =>
    N1.nat_ind (fun (k : Nat) => FTN_Woodin_Continuum_CH.NatLt k (Nat.succ k)) n
        (@N1.Eq.refl N1.Bool (FTN_Woodin_Continuum_CH.lt_bool 0 1))
        (fun (nk : Nat) (ih : (fun (k : Nat) => FTN_Woodin_Continuum_CH.NatLt k (Nat.succ k)) nk) => ih)

def lt_succ_self_staged := N1.atStage 0 lt_succ_self

-- [PROVED | CertMLTT | U(0)] lt_step
def lt_step :
    (a : Nat) ->
    (b : Nat) ->
    FTN_Woodin_Continuum_CH.NatLt a b ->
    FTN_Woodin_Continuum_CH.NatLt a (Nat.succ b) :=
  fun a =>
    N1.nat_ind
        (fun (x : Nat) => (y : Nat) -> FTN_Woodin_Continuum_CH.NatLt x y -> FTN_Woodin_Continuum_CH.NatLt x
          (Nat.succ y)) a
        (fun (y : Nat) (_ : FTN_Woodin_Continuum_CH.NatLt 0 y) => @N1.Eq.refl N1.Bool
          (FTN_Woodin_Continuum_CH.lt_bool 0 (Nat.succ y)))
        (fun (x : Nat)
          (ih :
            (fun (x1 : Nat) =>
              (y : Nat) -> FTN_Woodin_Continuum_CH.NatLt x1 y -> FTN_Woodin_Continuum_CH.NatLt x1 (Nat.succ y))
            x) (y : Nat) => N1.nat_ind
          (fun (z : Nat) => FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) z -> FTN_Woodin_Continuum_CH.NatLt
            (Nat.succ x) (Nat.succ z)) y
          (fun (h : FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) 0) => N1.empty_elim
            (FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) 1) (FTN_Omega_Maximality.bfalse_ne_btrue h))
          (fun (z : Nat)
            (_ :
              (fun (z1 : Nat) => FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) z1 -> FTN_Woodin_Continuum_CH.NatLt
                (Nat.succ x) (Nat.succ z1)) z)
            (h : FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) (Nat.succ z)) => ih z h))

def lt_step_staged := N1.atStage 0 lt_step

-- [PROVED | CertMLTT | U(0)] lt_zero_false
def lt_zero_false : (n : Nat) -> N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool n 0) N1.Bool.bfalse :=
  fun n =>
    N1.nat_ind (fun (k : Nat) => N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool k 0) N1.Bool.bfalse) n
        (@N1.Eq.refl N1.Bool (FTN_Woodin_Continuum_CH.lt_bool 0 0))
        (fun (nk : Nat)
          (_ : (fun (k : Nat) => N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool k 0) N1.Bool.bfalse) nk) =>
          @N1.Eq.refl N1.Bool (FTN_Woodin_Continuum_CH.lt_bool (Nat.succ nk) 0))

def lt_zero_false_staged := N1.atStage 0 lt_zero_false

-- [PROVED | CertMLTT | U(0)] lt_of_lt_of_le
def lt_of_lt_of_le :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    FTN_Woodin_Continuum_CH.NatLt a b ->
    FTN_Woodin_Continuum_CH.NatLe b c ->
    FTN_Woodin_Continuum_CH.NatLt a c :=
  fun a =>
    N1.nat_ind
        (fun (x : Nat) => (y : Nat) ->
          (z : Nat) -> FTN_Woodin_Continuum_CH.NatLt x y -> FTN_Woodin_Continuum_CH.NatLe y z ->
          FTN_Woodin_Continuum_CH.NatLt x z) a
        (fun (y : Nat) (z : Nat) => N1.nat_ind
          (fun
            (yy : Nat) => FTN_Woodin_Continuum_CH.NatLt 0 yy -> FTN_Woodin_Continuum_CH.NatLe yy z ->
            FTN_Woodin_Continuum_CH.NatLt 0 z) y
          (fun (h : FTN_Woodin_Continuum_CH.NatLt 0 0) (_ : FTN_Woodin_Continuum_CH.NatLe 0 z) => N1.empty_elim
            (FTN_Woodin_Continuum_CH.NatLt 0 z) (FTN_Omega_Maximality.bfalse_ne_btrue h))
          (fun (y0 : Nat)
            (_ :
              (fun
                (yy : Nat) => FTN_Woodin_Continuum_CH.NatLt 0 yy -> FTN_Woodin_Continuum_CH.NatLe yy z ->
                FTN_Woodin_Continuum_CH.NatLt 0 z) y0) (_ : FTN_Woodin_Continuum_CH.NatLt 0 (Nat.succ y0))
            (hle : FTN_Woodin_Continuum_CH.NatLe (Nat.succ y0) z) =>
            (N1.nat_ind
              (fun (zz : Nat) => FTN_Woodin_Continuum_CH.NatLe
                (Nat.succ y0) zz -> FTN_Woodin_Continuum_CH.NatLt 0 zz) z
              (fun (h : FTN_Woodin_Continuum_CH.NatLe (Nat.succ y0) 0) => N1.empty_elim
                (FTN_Woodin_Continuum_CH.NatLt 0 0)
                (FTN_Omega_Maximality.bfalse_ne_btrue
                  (FTN_Omega_Maximality.trans N1.Bool N1.Bool.bfalse
                    (FTN_Woodin_Continuum_CH.lt_bool y0 0) N1.Bool.btrue
                    (FTN_Omega_Maximality.sym N1.Bool (FTN_Woodin_Continuum_CH.lt_bool y0 0) N1.Bool.bfalse
                      (FTN_Woodin_Continuum_CH.lt_zero_false y0)) h)))
              (fun (nk : Nat)
                (_ :
                  (fun (zz : Nat) => FTN_Woodin_Continuum_CH.NatLe
                    (Nat.succ y0) zz -> FTN_Woodin_Continuum_CH.NatLt 0 zz) nk)
                (_ : FTN_Woodin_Continuum_CH.NatLe (Nat.succ y0) (Nat.succ nk)) => @N1.Eq.refl N1.Bool
                (FTN_Woodin_Continuum_CH.lt_bool 0 (Nat.succ nk)))) hle))
        (fun (x : Nat)
          (ih :
            (fun (x1 : Nat) => (y : Nat) ->
              (z : Nat) -> FTN_Woodin_Continuum_CH.NatLt x1 y -> FTN_Woodin_Continuum_CH.NatLe y z ->
              FTN_Woodin_Continuum_CH.NatLt x1 z) x) (y : Nat) => N1.nat_ind
          (fun (yy : Nat) => (z : Nat) -> FTN_Woodin_Continuum_CH.NatLt
            (Nat.succ x) yy -> FTN_Woodin_Continuum_CH.NatLe yy z -> FTN_Woodin_Continuum_CH.NatLt
            (Nat.succ x) z) y
          (fun (z : Nat) (hxy : FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) 0)
            (_ : FTN_Woodin_Continuum_CH.NatLe 0 z) => N1.empty_elim
            (FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) z) (FTN_Omega_Maximality.bfalse_ne_btrue hxy))
          (fun (y0 : Nat)
            (_ :
              (fun (yy : Nat) => (z : Nat) -> FTN_Woodin_Continuum_CH.NatLt
                (Nat.succ x) yy -> FTN_Woodin_Continuum_CH.NatLe yy z -> FTN_Woodin_Continuum_CH.NatLt
                (Nat.succ x) z) y0) (z : Nat) => N1.nat_ind
            (fun (zz : Nat) => FTN_Woodin_Continuum_CH.NatLt (Nat.succ x)
              (Nat.succ y0) -> FTN_Woodin_Continuum_CH.NatLe (Nat.succ y0) zz -> FTN_Woodin_Continuum_CH.NatLt
              (Nat.succ x) zz) z
            (fun (_ : FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) (Nat.succ y0))
              (hle : FTN_Woodin_Continuum_CH.NatLe (Nat.succ y0) 0) => N1.empty_elim
              (FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) 0)
              (FTN_Omega_Maximality.bfalse_ne_btrue
                (FTN_Omega_Maximality.trans N1.Bool N1.Bool.bfalse
                  (FTN_Woodin_Continuum_CH.lt_bool y0 0) N1.Bool.btrue
                  (FTN_Omega_Maximality.sym N1.Bool (FTN_Woodin_Continuum_CH.lt_bool y0 0) N1.Bool.bfalse
                    (FTN_Woodin_Continuum_CH.lt_zero_false y0)) hle)))
            (fun (z0 : Nat)
              (_ :
                (fun (zz : Nat) => FTN_Woodin_Continuum_CH.NatLt (Nat.succ x)
                  (Nat.succ y0) -> FTN_Woodin_Continuum_CH.NatLe
                  (Nat.succ y0) zz -> FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) zz) z0)
              (h1 : FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) (Nat.succ y0))
              (h2 : FTN_Woodin_Continuum_CH.NatLe (Nat.succ y0) (Nat.succ z0)) => ih y0 z0 h1 h2)))

def lt_of_lt_of_le_staged := N1.atStage 0 lt_of_lt_of_le

-- [PROVED | CertMLTT | U(0)] le_trans
def le_trans :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    FTN_Woodin_Continuum_CH.NatLe a b ->
    FTN_Woodin_Continuum_CH.NatLe b c ->
    FTN_Woodin_Continuum_CH.NatLe a c :=
  fun a b c h1 h2 => FTN_Woodin_Continuum_CH.lt_of_lt_of_le a (Nat.succ b) (Nat.succ c) h1 h2

def le_trans_staged := N1.atStage 0 le_trans

-- --- 2. Cantor Space `2^N` & Constructive CH <=> Excluded Middle ---
def ZoomPath : Type 0 :=
  Nat -> N1.Bool

def const_false : FTN_Woodin_Continuum_CH.ZoomPath :=
  fun (_ : Nat) => N1.Bool.bfalse

def zoom_diag : (Nat -> FTN_Woodin_Continuum_CH.ZoomPath) -> FTN_Woodin_Continuum_CH.ZoomPath :=
  fun f n => FTN_Omega_Maximality.bnot (f n n)

-- [PROVED | CertMLTT | U(0)] zoom_path_diag
def zoom_path_diag :
    (f : Nat -> FTN_Woodin_Continuum_CH.ZoomPath) ->
    N1.Sig FTN_Woodin_Continuum_CH.ZoomPath
        (fun (d : FTN_Woodin_Continuum_CH.ZoomPath) => (n : Nat) -> FTN_Omega_Maximality.Not
          (N1.Eq FTN_Woodin_Continuum_CH.ZoomPath (f n) d)) :=
  fun f =>
    ⟨FTN_Woodin_Continuum_CH.zoom_diag f,
      fun n eq_fn =>
        FTN_Omega_Maximality.bnot_no_fixpoint (f n n)
            (FTN_Omega_Maximality.sym N1.Bool (f n n) (FTN_Omega_Maximality.bnot (f n n))
              (FTN_Omega_Maximality.cong FTN_Woodin_Continuum_CH.ZoomPath N1.Bool
                (fun (g : FTN_Woodin_Continuum_CH.ZoomPath) => g n) (f n)
                (FTN_Woodin_Continuum_CH.zoom_diag f) eq_fn))⟩

def zoom_path_diag_staged := N1.atStage 0 zoom_path_diag

-- [PROVED | CertMLTT | U(0)] zoom_path_uncountable
def zoom_path_uncountable :
    FTN_Omega_Maximality.Not
        (N1.Sig (Nat -> FTN_Woodin_Continuum_CH.ZoomPath)
          (fun (f : Nat -> FTN_Woodin_Continuum_CH.ZoomPath) =>
            (p : FTN_Woodin_Continuum_CH.ZoomPath) -> N1.Sig Nat
            (fun (n : Nat) => N1.Eq FTN_Woodin_Continuum_CH.ZoomPath (f n) p))) :=
  fun surj =>
    let d := (FTN_Woodin_Continuum_CH.zoom_path_diag (N1.fst surj));
    let hit := ((N1.snd surj) (N1.fst d));
    (N1.snd d) (N1.fst hit) (N1.snd hit)

def zoom_path_uncountable_staged := N1.atStage 0 zoom_path_uncountable

def EnumerableTree : (FTN_Woodin_Continuum_CH.ZoomPath -> Type 0) -> Type 0 :=
  fun S =>
    N1.Sig (Nat -> FTN_Woodin_Continuum_CH.ZoomPath)
        (fun (enum : Nat -> FTN_Woodin_Continuum_CH.ZoomPath) =>
          (p : FTN_Woodin_Continuum_CH.ZoomPath) -> S p -> N1.Sig Nat
          (fun (n : Nat) => N1.Eq FTN_Woodin_Continuum_CH.ZoomPath (enum n) p))

def PerfectMitosisKernel : (FTN_Woodin_Continuum_CH.ZoomPath -> Type 0) -> Type 0 :=
  fun S =>
    N1.Sig (FTN_Woodin_Continuum_CH.ZoomPath -> FTN_Woodin_Continuum_CH.ZoomPath)
        (fun (embed : FTN_Woodin_Continuum_CH.ZoomPath -> FTN_Woodin_Continuum_CH.ZoomPath) => N1.Sig
          (FTN_Woodin_Continuum_CH.ZoomPath -> FTN_Woodin_Continuum_CH.ZoomPath)
          (fun (decode : FTN_Woodin_Continuum_CH.ZoomPath -> FTN_Woodin_Continuum_CH.ZoomPath) => N1.Pair
            ((p : FTN_Woodin_Continuum_CH.ZoomPath) -> S (embed p))
            ((p : FTN_Woodin_Continuum_CH.ZoomPath) -> N1.Eq FTN_Woodin_Continuum_CH.ZoomPath
              (decode (embed p)) p)))

-- [PROVED | CertMLTT | U(1)] dichotomy_exclusive
def dichotomy_exclusive :
    (S : FTN_Woodin_Continuum_CH.ZoomPath -> Type 0) ->
    FTN_Woodin_Continuum_CH.EnumerableTree S ->
    FTN_Woodin_Continuum_CH.PerfectMitosisKernel S ->
    N1.Empty :=
  fun S E K =>
    let emb := (N1.fst K);
    let dec := (N1.fst (N1.snd K));
    let dw := (FTN_Woodin_Continuum_CH.zoom_path_diag (fun (n : Nat) => dec ((N1.fst E) n)));
    let hit := ((N1.snd E) (emb (N1.fst dw)) ((N1.fst (N1.snd (N1.snd K))) (N1.fst dw)));
    (N1.snd dw) (N1.fst hit)
        (FTN_Omega_Maximality.trans FTN_Woodin_Continuum_CH.ZoomPath (dec ((N1.fst E) (N1.fst hit)))
          (dec (emb (N1.fst dw))) (N1.fst dw)
          (FTN_Omega_Maximality.cong FTN_Woodin_Continuum_CH.ZoomPath FTN_Woodin_Continuum_CH.ZoomPath dec
            ((N1.fst E) (N1.fst hit)) (emb (N1.fst dw)) (N1.snd hit))
          ((N1.snd (N1.snd (N1.snd K))) (N1.fst dw)))

def dichotomy_exclusive_staged := N1.atStage 0 dichotomy_exclusive

-- [PROVED | CertMLTT | U(1)] ch_strong_implies_lem
def ch_strong_implies_lem :
    ((S : FTN_Woodin_Continuum_CH.ZoomPath -> Type 0) -> N1.Sum (FTN_Woodin_Continuum_CH.EnumerableTree S)
          (FTN_Woodin_Continuum_CH.PerfectMitosisKernel S)) ->
    (P : Type 0) ->
    N1.Sum P (FTN_Omega_Maximality.Not P) :=
  fun hCH P =>
    @N1.sum_ind (FTN_Woodin_Continuum_CH.EnumerableTree (fun (_ : FTN_Woodin_Continuum_CH.ZoomPath) => P))
        (FTN_Woodin_Continuum_CH.PerfectMitosisKernel (fun (_ : FTN_Woodin_Continuum_CH.ZoomPath) => P))
        (fun
          (_ : N1.Sum
            (FTN_Woodin_Continuum_CH.EnumerableTree (fun (_ : FTN_Woodin_Continuum_CH.ZoomPath) => P))
            (FTN_Woodin_Continuum_CH.PerfectMitosisKernel (fun (_ : FTN_Woodin_Continuum_CH.ZoomPath) => P)))
          => N1.Sum P (FTN_Omega_Maximality.Not P)) (hCH (fun (_ : FTN_Woodin_Continuum_CH.ZoomPath) => P))
        (fun
          (hE : FTN_Woodin_Continuum_CH.EnumerableTree (fun (_ : FTN_Woodin_Continuum_CH.ZoomPath) => P)) =>
          @N1.Sum.inr P (FTN_Omega_Maximality.Not P)
          (fun (hp : P) => FTN_Woodin_Continuum_CH.zoom_path_uncountable
            (@N1.Sig.mk (Nat -> FTN_Woodin_Continuum_CH.ZoomPath)
              (fun (f : Nat -> FTN_Woodin_Continuum_CH.ZoomPath) =>
                (p : FTN_Woodin_Continuum_CH.ZoomPath) -> N1.Sig Nat
                (fun (n : Nat) => N1.Eq FTN_Woodin_Continuum_CH.ZoomPath (f n) p)) (N1.fst hE)
              (fun (x : FTN_Woodin_Continuum_CH.ZoomPath) => (N1.snd hE) x hp))))
        (fun
          (hK : FTN_Woodin_Continuum_CH.PerfectMitosisKernel (fun (_ : FTN_Woodin_Continuum_CH.ZoomPath) => P))
          => @N1.Sum.inl P (FTN_Omega_Maximality.Not P)
          ((N1.fst (N1.snd (N1.snd hK))) FTN_Woodin_Continuum_CH.const_false))

def ch_strong_implies_lem_staged := N1.atStage 0 ch_strong_implies_lem

-- --- 3. Infinite Cohen Forcing Poset `P = 2^{<omega}`, Absoluteness & CH Extendability ---
def CohenCond : Type 0 :=
  N1.Pair Nat (Nat -> N1.Bool)

def clen : FTN_Woodin_Continuum_CH.CohenCond -> Nat :=
  fun p => N1.fst p

def cbits : FTN_Woodin_Continuum_CH.CohenCond -> Nat -> N1.Bool :=
  fun p => N1.snd p

def croot : FTN_Woodin_Continuum_CH.CohenCond :=
  ⟨0, FTN_Woodin_Continuum_CH.const_false⟩

def CohenExt : FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.CohenCond -> Type 0 :=
  fun q p =>
    N1.Pair (FTN_Woodin_Continuum_CH.NatLe (FTN_Woodin_Continuum_CH.clen p) (FTN_Woodin_Continuum_CH.clen q))
        ((k : Nat) -> FTN_Woodin_Continuum_CH.NatLt k (FTN_Woodin_Continuum_CH.clen p) -> N1.Eq N1.Bool
          (FTN_Woodin_Continuum_CH.cbits q k) (FTN_Woodin_Continuum_CH.cbits p k))

-- [PROVED | CertMLTT | U(0)] cohen_ext_refl
def cohen_ext_refl : (p : FTN_Woodin_Continuum_CH.CohenCond) -> FTN_Woodin_Continuum_CH.CohenExt p p :=
  fun p =>
    ⟨FTN_Woodin_Continuum_CH.lt_succ_self (FTN_Woodin_Continuum_CH.clen p),
      fun k (_ : FTN_Woodin_Continuum_CH.NatLt k (FTN_Woodin_Continuum_CH.clen p)) =>
        @N1.Eq.refl N1.Bool (FTN_Woodin_Continuum_CH.cbits p k)⟩

def cohen_ext_refl_staged := N1.atStage 0 cohen_ext_refl

-- [PROVED | CertMLTT | U(0)] cohen_ext_trans
def cohen_ext_trans :
    (r : FTN_Woodin_Continuum_CH.CohenCond) ->
    (q : FTN_Woodin_Continuum_CH.CohenCond) ->
    (p : FTN_Woodin_Continuum_CH.CohenCond) ->
    FTN_Woodin_Continuum_CH.CohenExt r q ->
    FTN_Woodin_Continuum_CH.CohenExt q p ->
    FTN_Woodin_Continuum_CH.CohenExt r p :=
  fun r q p hrq hqp =>
    ⟨FTN_Woodin_Continuum_CH.le_trans (FTN_Woodin_Continuum_CH.clen p) (FTN_Woodin_Continuum_CH.clen q)
        (FTN_Woodin_Continuum_CH.clen r) (N1.fst hqp) (N1.fst hrq),
      fun k hkp =>
        FTN_Omega_Maximality.trans N1.Bool (FTN_Woodin_Continuum_CH.cbits r k)
            (FTN_Woodin_Continuum_CH.cbits q k) (FTN_Woodin_Continuum_CH.cbits p k)
            ((N1.snd hrq) k
              (FTN_Woodin_Continuum_CH.lt_of_lt_of_le k (FTN_Woodin_Continuum_CH.clen p)
                (FTN_Woodin_Continuum_CH.clen q) hkp (N1.fst hqp))) ((N1.snd hqp) k hkp)⟩

def cohen_ext_trans_staged := N1.atStage 0 cohen_ext_trans

def cpush : FTN_Woodin_Continuum_CH.CohenCond -> N1.Bool -> FTN_Woodin_Continuum_CH.CohenCond :=
  fun p b =>
    ⟨Nat.succ (FTN_Woodin_Continuum_CH.clen p),
      fun k =>
        N1.bool_ind (fun (_ : N1.Bool) => N1.Bool)
            (FTN_Woodin_Continuum_CH.lt_bool k (FTN_Woodin_Continuum_CH.clen p))
            (FTN_Woodin_Continuum_CH.cbits p k) b⟩

-- [PROVED | CertMLTT | U(0)] cpush_ext
def cpush_ext :
    (p : FTN_Woodin_Continuum_CH.CohenCond) ->
    (b : N1.Bool) ->
    FTN_Woodin_Continuum_CH.CohenExt (FTN_Woodin_Continuum_CH.cpush p b) p :=
  fun p b =>
    ⟨FTN_Woodin_Continuum_CH.lt_step (FTN_Woodin_Continuum_CH.clen p)
        (Nat.succ (FTN_Woodin_Continuum_CH.clen p))
        (FTN_Woodin_Continuum_CH.lt_succ_self (FTN_Woodin_Continuum_CH.clen p)),
      fun k hk =>
        FTN_Omega_Maximality.subst N1.Bool
            (fun (flag : N1.Bool) => N1.Eq N1.Bool
              (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) flag (FTN_Woodin_Continuum_CH.cbits p k) b)
              (FTN_Woodin_Continuum_CH.cbits p k)) N1.Bool.btrue
            (FTN_Woodin_Continuum_CH.lt_bool k (FTN_Woodin_Continuum_CH.clen p))
            (FTN_Omega_Maximality.sym N1.Bool
              (FTN_Woodin_Continuum_CH.lt_bool k (FTN_Woodin_Continuum_CH.clen p)) N1.Bool.btrue hk)
            (@N1.Eq.refl N1.Bool
              (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) N1.Bool.btrue
                (FTN_Woodin_Continuum_CH.cbits p k) b))⟩

def cpush_ext_staged := N1.atStage 0 cpush_ext

-- [PROVED | CertMLTT | U(0)] cpush_at_len
def cpush_at_len :
    (p : FTN_Woodin_Continuum_CH.CohenCond) ->
    (b : N1.Bool) ->
    N1.Eq N1.Bool
        (FTN_Woodin_Continuum_CH.cbits (FTN_Woodin_Continuum_CH.cpush p b) (FTN_Woodin_Continuum_CH.clen p)) b
        :=
  fun p b =>
    FTN_Omega_Maximality.subst N1.Bool
        (fun (flag : N1.Bool) => N1.Eq N1.Bool
          (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) flag
            (FTN_Woodin_Continuum_CH.cbits p (FTN_Woodin_Continuum_CH.clen p)) b) b) N1.Bool.bfalse
        (FTN_Woodin_Continuum_CH.lt_bool (FTN_Woodin_Continuum_CH.clen p) (FTN_Woodin_Continuum_CH.clen p))
        (FTN_Omega_Maximality.sym N1.Bool
          (FTN_Woodin_Continuum_CH.lt_bool (FTN_Woodin_Continuum_CH.clen p) (FTN_Woodin_Continuum_CH.clen p))
          N1.Bool.bfalse (FTN_Woodin_Continuum_CH.lt_bool_self_false (FTN_Woodin_Continuum_CH.clen p)))
        (@N1.Eq.refl N1.Bool
          (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) N1.Bool.bfalse
            (FTN_Woodin_Continuum_CH.cbits p (FTN_Woodin_Continuum_CH.clen p)) b))

def cpush_at_len_staged := N1.atStage 0 cpush_at_len

-- [PROVED | CertMLTT | U(0)] cohen_atomless_split
def cohen_atomless_split :
    (p : FTN_Woodin_Continuum_CH.CohenCond) ->
    (r : FTN_Woodin_Continuum_CH.CohenCond) ->
    FTN_Woodin_Continuum_CH.CohenExt r (FTN_Woodin_Continuum_CH.cpush p N1.Bool.btrue) ->
    FTN_Woodin_Continuum_CH.CohenExt r (FTN_Woodin_Continuum_CH.cpush p N1.Bool.bfalse) ->
    N1.Empty :=
  fun p r hT hF =>
    let eqT :=
        (FTN_Omega_Maximality.trans N1.Bool (FTN_Woodin_Continuum_CH.cbits r (FTN_Woodin_Continuum_CH.clen p))
          (FTN_Woodin_Continuum_CH.cbits (FTN_Woodin_Continuum_CH.cpush p N1.Bool.btrue)
            (FTN_Woodin_Continuum_CH.clen p)) N1.Bool.btrue
          ((N1.snd hT) (FTN_Woodin_Continuum_CH.clen p)
            (FTN_Woodin_Continuum_CH.lt_succ_self (FTN_Woodin_Continuum_CH.clen p)))
          (FTN_Woodin_Continuum_CH.cpush_at_len p N1.Bool.btrue));
    let eqF :=
        (FTN_Omega_Maximality.trans N1.Bool (FTN_Woodin_Continuum_CH.cbits r (FTN_Woodin_Continuum_CH.clen p))
          (FTN_Woodin_Continuum_CH.cbits (FTN_Woodin_Continuum_CH.cpush p N1.Bool.bfalse)
            (FTN_Woodin_Continuum_CH.clen p)) N1.Bool.bfalse
          ((N1.snd hF) (FTN_Woodin_Continuum_CH.clen p)
            (FTN_Woodin_Continuum_CH.lt_succ_self (FTN_Woodin_Continuum_CH.clen p)))
          (FTN_Woodin_Continuum_CH.cpush_at_len p N1.Bool.bfalse));
    FTN_Omega_Maximality.btrue_ne_bfalse
        (FTN_Omega_Maximality.trans N1.Bool N1.Bool.btrue
          (FTN_Woodin_Continuum_CH.cbits r (FTN_Woodin_Continuum_CH.clen p)) N1.Bool.bfalse
          (FTN_Omega_Maximality.sym N1.Bool
            (FTN_Woodin_Continuum_CH.cbits r (FTN_Woodin_Continuum_CH.clen p)) N1.Bool.btrue eqT) eqF)

def cohen_atomless_split_staged := N1.atStage 0 cohen_atomless_split

def FPred : Type 1 :=
  FTN_Woodin_Continuum_CH.CohenCond -> Type 0

def FNot : FTN_Woodin_Continuum_CH.FPred -> FTN_Woodin_Continuum_CH.FPred :=
  fun Phi p =>
    (q : FTN_Woodin_Continuum_CH.CohenCond) -> FTN_Woodin_Continuum_CH.CohenExt q p -> FTN_Omega_Maximality.Not
        (Phi q)

def FOr : FTN_Woodin_Continuum_CH.FPred -> FTN_Woodin_Continuum_CH.FPred -> FTN_Woodin_Continuum_CH.FPred :=
  fun Phi Psi p => N1.Sum (Phi p) (Psi p)

def ExistsExt : FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.FPred -> Type 0 :=
  fun q Phi =>
    N1.Sig FTN_Woodin_Continuum_CH.CohenCond
        (fun (r : FTN_Woodin_Continuum_CH.CohenCond) => N1.Pair (FTN_Woodin_Continuum_CH.CohenExt r q) (Phi r))

def BForces : FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.FPred -> Type 0 :=
  fun p Phi =>
    (q : FTN_Woodin_Continuum_CH.CohenCond) -> FTN_Woodin_Continuum_CH.CohenExt q p ->
        FTN_Woodin_Continuum_CH.DN (FTN_Woodin_Continuum_CH.ExistsExt q Phi)

def OmegaValid : FTN_Woodin_Continuum_CH.FPred -> Type 0 :=
  fun Phi => (p : FTN_Woodin_Continuum_CH.CohenCond) -> FTN_Woodin_Continuum_CH.BForces p Phi

-- [PROVED | CertMLTT | U(1)] bforces_monotone
def bforces_monotone :
    (p : FTN_Woodin_Continuum_CH.CohenCond) ->
    (q : FTN_Woodin_Continuum_CH.CohenCond) ->
    (Phi : FTN_Woodin_Continuum_CH.FPred) ->
    FTN_Woodin_Continuum_CH.CohenExt q p ->
    FTN_Woodin_Continuum_CH.BForces p Phi ->
    FTN_Woodin_Continuum_CH.BForces q Phi :=
  fun p q Phi hqp hb r hrq => hb r (FTN_Woodin_Continuum_CH.cohen_ext_trans r q p hrq hqp)

def bforces_monotone_staged := N1.atStage 0 bforces_monotone

-- [PROVED | CertMLTT | U(1)] bforces_lem
def bforces_lem :
    (p : FTN_Woodin_Continuum_CH.CohenCond) ->
    (Phi : FTN_Woodin_Continuum_CH.FPred) ->
    FTN_Woodin_Continuum_CH.BForces p (FTN_Woodin_Continuum_CH.FOr Phi (FTN_Woodin_Continuum_CH.FNot Phi)) :=
  fun p Phi q (_ : FTN_Woodin_Continuum_CH.CohenExt q p) k =>
    k
        (@N1.Sig.mk FTN_Woodin_Continuum_CH.CohenCond
          (fun (r : FTN_Woodin_Continuum_CH.CohenCond) => N1.Pair (FTN_Woodin_Continuum_CH.CohenExt r q)
            (FTN_Woodin_Continuum_CH.FOr Phi (FTN_Woodin_Continuum_CH.FNot Phi) r)) q
          (@N1.Sig.mk (FTN_Woodin_Continuum_CH.CohenExt q q)
            (fun (_ : FTN_Woodin_Continuum_CH.CohenExt q q) => FTN_Woodin_Continuum_CH.FOr Phi
              (FTN_Woodin_Continuum_CH.FNot Phi) q) (FTN_Woodin_Continuum_CH.cohen_ext_refl q)
            (@N1.Sum.inr (Phi q) (FTN_Woodin_Continuum_CH.FNot Phi q)
              (fun (r : FTN_Woodin_Continuum_CH.CohenCond) (hrq : FTN_Woodin_Continuum_CH.CohenExt r q)
                (hphi : Phi r) => k
                (@N1.Sig.mk FTN_Woodin_Continuum_CH.CohenCond
                  (fun (r1 : FTN_Woodin_Continuum_CH.CohenCond) => N1.Pair
                    (FTN_Woodin_Continuum_CH.CohenExt r1 q)
                    (FTN_Woodin_Continuum_CH.FOr Phi (FTN_Woodin_Continuum_CH.FNot Phi) r1)) r
                  (@N1.Sig.mk (FTN_Woodin_Continuum_CH.CohenExt r q)
                    (fun (_ : FTN_Woodin_Continuum_CH.CohenExt r q) => FTN_Woodin_Continuum_CH.FOr Phi
                      (FTN_Woodin_Continuum_CH.FNot Phi) r) hrq
                    (@N1.Sum.inl (Phi r) (FTN_Woodin_Continuum_CH.FNot Phi r) hphi)))))))

def bforces_lem_staged := N1.atStage 0 bforces_lem

def ConstPred : Type 0 -> FTN_Woodin_Continuum_CH.FPred :=
  fun P (_ : FTN_Woodin_Continuum_CH.CohenCond) => P

-- [PROVED | CertMLTT | U(1)] shoenfield_upward_absoluteness
def shoenfield_upward_absoluteness : (P : Type 0) -> P -> FTN_Woodin_Continuum_CH.OmegaValid
    (FTN_Woodin_Continuum_CH.ConstPred P) :=
  fun P hp p q (_ : FTN_Woodin_Continuum_CH.CohenExt q p) k =>
    k
        (@N1.Sig.mk FTN_Woodin_Continuum_CH.CohenCond
          (fun (r : FTN_Woodin_Continuum_CH.CohenCond) => N1.Pair (FTN_Woodin_Continuum_CH.CohenExt r q)
            (FTN_Woodin_Continuum_CH.ConstPred P r)) q
          (@N1.Sig.mk (FTN_Woodin_Continuum_CH.CohenExt q q)
            (fun (_ : FTN_Woodin_Continuum_CH.CohenExt q q) => FTN_Woodin_Continuum_CH.ConstPred P q)
            (FTN_Woodin_Continuum_CH.cohen_ext_refl q) hp))

def shoenfield_upward_absoluteness_staged := N1.atStage 0 shoenfield_upward_absoluteness

-- [PROVED | CertMLTT | U(1)] shoenfield_downward_absoluteness
def shoenfield_downward_absoluteness :
    (P : Type 0) ->
    (p : FTN_Woodin_Continuum_CH.CohenCond) ->
    FTN_Woodin_Continuum_CH.BForces p (FTN_Woodin_Continuum_CH.ConstPred P) ->
    FTN_Woodin_Continuum_CH.DN P :=
  fun P p hb np =>
    hb p (FTN_Woodin_Continuum_CH.cohen_ext_refl p)
        (fun (ex : FTN_Woodin_Continuum_CH.ExistsExt p (FTN_Woodin_Continuum_CH.ConstPred P)) => np
          (N1.snd (N1.snd ex)))

def shoenfield_downward_absoluteness_staged := N1.atStage 0 shoenfield_downward_absoluteness

-- [PROVED | CertMLTT | U(1)] shoenfield_extension_invariance
def shoenfield_extension_invariance :
    (P : Type 0) ->
    (p : FTN_Woodin_Continuum_CH.CohenCond) ->
    (q : FTN_Woodin_Continuum_CH.CohenCond) ->
    N1.Sum P (FTN_Omega_Maximality.Not P) ->
    FTN_Omega_Maximality.Iff (FTN_Woodin_Continuum_CH.BForces p (FTN_Woodin_Continuum_CH.ConstPred P))
        (FTN_Woodin_Continuum_CH.BForces q (FTN_Woodin_Continuum_CH.ConstPred P)) :=
  fun P p q dec =>
    let extract :
        ((c : FTN_Woodin_Continuum_CH.CohenCond) -> FTN_Woodin_Continuum_CH.BForces c
          (FTN_Woodin_Continuum_CH.ConstPred P) -> P) :=
        ((fun (c : FTN_Woodin_Continuum_CH.CohenCond)
            (hb : FTN_Woodin_Continuum_CH.BForces c (FTN_Woodin_Continuum_CH.ConstPred P)) => @N1.sum_ind P
            (FTN_Omega_Maximality.Not P) (fun (_ : N1.Sum P (FTN_Omega_Maximality.Not P)) => P) dec
            (fun (hp : P) => hp)
            (fun (np : FTN_Omega_Maximality.Not P) => N1.empty_elim
              ((fun (_ : N1.Sum P (FTN_Omega_Maximality.Not P)) => P)
                (@N1.Sum.inr P (FTN_Omega_Maximality.Not P) np))
              (FTN_Woodin_Continuum_CH.shoenfield_downward_absoluteness P c hb np))));
    ⟨fun hbp => FTN_Woodin_Continuum_CH.shoenfield_upward_absoluteness P (extract p hbp) q,
      fun hbq => FTN_Woodin_Continuum_CH.shoenfield_upward_absoluteness P (extract q hbq) p⟩

def shoenfield_extension_invariance_staged := N1.atStage 0 shoenfield_extension_invariance

-- [PROVED | CertMLTT | U(0)] woodin_omega_consistent
def woodin_omega_consistent :
    FTN_Omega_Maximality.Not
        (FTN_Woodin_Continuum_CH.OmegaValid (FTN_Woodin_Continuum_CH.ConstPred N1.Empty)) :=
  fun h =>
    FTN_Woodin_Continuum_CH.shoenfield_downward_absoluteness N1.Empty FTN_Woodin_Continuum_CH.croot
        (h FTN_Woodin_Continuum_CH.croot) (fun (e : N1.Empty) => e)

def woodin_omega_consistent_staged := N1.atStage 0 woodin_omega_consistent

-- Dense escape from EVERY ground-model real `g : Nat -> Bool`
def GDiffers : FTN_Woodin_Continuum_CH.ZoomPath -> FTN_Woodin_Continuum_CH.FPred :=
  fun g p =>
    N1.Sig Nat
        (fun (n : Nat) => N1.Pair (FTN_Woodin_Continuum_CH.NatLt n (FTN_Woodin_Continuum_CH.clen p))
          (FTN_Omega_Maximality.Not (N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.cbits p n) (g n))))

-- [PROVED | CertMLTT | U(0)] cohen_dense_escape_ground
def cohen_dense_escape_ground :
    (g : FTN_Woodin_Continuum_CH.ZoomPath) ->
    (p : FTN_Woodin_Continuum_CH.CohenCond) ->
    N1.Sig FTN_Woodin_Continuum_CH.CohenCond
        (fun (q : FTN_Woodin_Continuum_CH.CohenCond) => N1.Pair (FTN_Woodin_Continuum_CH.CohenExt q p)
          (FTN_Woodin_Continuum_CH.GDiffers g q)) :=
  fun g p =>
    let b := (FTN_Omega_Maximality.bnot (g (FTN_Woodin_Continuum_CH.clen p)));
    let q := (FTN_Woodin_Continuum_CH.cpush p b);
    ⟨q,
      ⟨FTN_Woodin_Continuum_CH.cpush_ext p b,
        ⟨FTN_Woodin_Continuum_CH.clen p,
          ⟨FTN_Woodin_Continuum_CH.lt_succ_self (FTN_Woodin_Continuum_CH.clen p),
            fun heq =>
              FTN_Omega_Maximality.bnot_no_fixpoint (g (FTN_Woodin_Continuum_CH.clen p))
                  (FTN_Omega_Maximality.trans N1.Bool b
                    (FTN_Woodin_Continuum_CH.cbits q (FTN_Woodin_Continuum_CH.clen p))
                    (g (FTN_Woodin_Continuum_CH.clen p))
                    (FTN_Omega_Maximality.sym N1.Bool
                      (FTN_Woodin_Continuum_CH.cbits q (FTN_Woodin_Continuum_CH.clen p)) b
                      (FTN_Woodin_Continuum_CH.cpush_at_len p b)) heq)⟩⟩⟩⟩

def cohen_dense_escape_ground_staged := N1.atStage 0 cohen_dense_escape_ground

-- [PROVED | CertMLTT | U(0)] cohen_forces_escape_ground
def cohen_forces_escape_ground :
    (g : FTN_Woodin_Continuum_CH.ZoomPath) ->
    (p : FTN_Woodin_Continuum_CH.CohenCond) ->
    FTN_Woodin_Continuum_CH.BForces p (FTN_Woodin_Continuum_CH.GDiffers g) :=
  fun g p q (_ : FTN_Woodin_Continuum_CH.CohenExt q p) k =>
    let esc := (FTN_Woodin_Continuum_CH.cohen_dense_escape_ground g q);
    k
        (@N1.Sig.mk FTN_Woodin_Continuum_CH.CohenCond
          (fun (r : FTN_Woodin_Continuum_CH.CohenCond) => N1.Pair (FTN_Woodin_Continuum_CH.CohenExt r q)
            (FTN_Woodin_Continuum_CH.GDiffers g r)) (N1.fst esc)
          (@N1.Sig.mk (FTN_Woodin_Continuum_CH.CohenExt (N1.fst esc) q)
            (fun (_ : FTN_Woodin_Continuum_CH.CohenExt (N1.fst esc) q) => FTN_Woodin_Continuum_CH.GDiffers g
              (N1.fst esc)) (N1.fst (N1.snd esc)) (N1.snd (N1.snd esc))))

def cohen_forces_escape_ground_staged := N1.atStage 0 cohen_forces_escape_ground

-- CH undecided at EVERY finite stage `p in 2^{<omega}`, yet branches to BOTH Enumerable and PerfectKernel!
def GenSubset : Nat -> FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.ZoomPath -> Type 0 :=
  fun n q (_ : FTN_Woodin_Continuum_CH.ZoomPath) =>
    N1.Pair (FTN_Woodin_Continuum_CH.NatLt n (FTN_Woodin_Continuum_CH.clen q))
        (N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.cbits q n) N1.Bool.btrue)

def KripkeEnum : Nat -> FTN_Woodin_Continuum_CH.CohenCond -> Type 0 :=
  fun n p =>
    (q : FTN_Woodin_Continuum_CH.CohenCond) -> FTN_Woodin_Continuum_CH.CohenExt q p ->
        FTN_Woodin_Continuum_CH.EnumerableTree (FTN_Woodin_Continuum_CH.GenSubset n q)

def KripkePerf : Nat -> FTN_Woodin_Continuum_CH.CohenCond -> Type 0 :=
  fun n p =>
    (q : FTN_Woodin_Continuum_CH.CohenCond) -> FTN_Woodin_Continuum_CH.CohenExt q p ->
        FTN_Woodin_Continuum_CH.PerfectMitosisKernel (FTN_Woodin_Continuum_CH.GenSubset n q)

-- [PROVED | CertMLTT | U(0)] ch_branches_to_perfect
def ch_branches_to_perfect :
    (p : FTN_Woodin_Continuum_CH.CohenCond) ->
    N1.Pair (FTN_Woodin_Continuum_CH.CohenExt (FTN_Woodin_Continuum_CH.cpush p N1.Bool.btrue) p)
        (FTN_Woodin_Continuum_CH.PerfectMitosisKernel
          (FTN_Woodin_Continuum_CH.GenSubset (FTN_Woodin_Continuum_CH.clen p)
            (FTN_Woodin_Continuum_CH.cpush p N1.Bool.btrue))) :=
  fun p =>
    ⟨FTN_Woodin_Continuum_CH.cpush_ext p N1.Bool.btrue,
      ⟨fun x => x,
        ⟨fun x => x,
          ⟨fun p1 =>
              ⟨FTN_Woodin_Continuum_CH.lt_succ_self (FTN_Woodin_Continuum_CH.clen p),
                FTN_Woodin_Continuum_CH.cpush_at_len p N1.Bool.btrue⟩,
            fun p1 =>
              @N1.Eq.refl FTN_Woodin_Continuum_CH.ZoomPath
                  ((fun (x : FTN_Woodin_Continuum_CH.ZoomPath) => x)
                    ((fun (x : FTN_Woodin_Continuum_CH.ZoomPath) => x) p1))⟩⟩⟩⟩

def ch_branches_to_perfect_staged := N1.atStage 0 ch_branches_to_perfect

-- [PROVED | CertMLTT | U(0)] ch_branches_to_enumerable
def ch_branches_to_enumerable :
    (p : FTN_Woodin_Continuum_CH.CohenCond) ->
    N1.Pair (FTN_Woodin_Continuum_CH.CohenExt (FTN_Woodin_Continuum_CH.cpush p N1.Bool.bfalse) p)
        (FTN_Woodin_Continuum_CH.EnumerableTree
          (FTN_Woodin_Continuum_CH.GenSubset (FTN_Woodin_Continuum_CH.clen p)
            (FTN_Woodin_Continuum_CH.cpush p N1.Bool.bfalse))) :=
  fun p =>
    ⟨FTN_Woodin_Continuum_CH.cpush_ext p N1.Bool.bfalse,
      ⟨fun (_ : Nat) => FTN_Woodin_Continuum_CH.const_false,
        fun p1 hg =>
          N1.empty_elim
              (N1.Sig Nat
                (fun (n : Nat) => N1.Eq FTN_Woodin_Continuum_CH.ZoomPath
                  ((fun (_ : Nat) => FTN_Woodin_Continuum_CH.const_false) n) p1))
              (FTN_Omega_Maximality.btrue_ne_bfalse
                (FTN_Omega_Maximality.trans N1.Bool N1.Bool.btrue
                  (FTN_Woodin_Continuum_CH.cbits (FTN_Woodin_Continuum_CH.cpush p N1.Bool.bfalse)
                    (FTN_Woodin_Continuum_CH.clen p)) N1.Bool.bfalse
                  (FTN_Omega_Maximality.sym N1.Bool
                    (FTN_Woodin_Continuum_CH.cbits (FTN_Woodin_Continuum_CH.cpush p N1.Bool.bfalse)
                      (FTN_Woodin_Continuum_CH.clen p)) N1.Bool.btrue (N1.snd hg))
                  (FTN_Woodin_Continuum_CH.cpush_at_len p N1.Bool.bfalse)))⟩⟩

def ch_branches_to_enumerable_staged := N1.atStage 0 ch_branches_to_enumerable

-- [PROVED | CertMLTT | U(0)] kripke_ch_undecidable_at_every_stage
def kripke_ch_undecidable_at_every_stage :
    (p : FTN_Woodin_Continuum_CH.CohenCond) ->
    N1.Pair (FTN_Omega_Maximality.Not (FTN_Woodin_Continuum_CH.KripkeEnum (FTN_Woodin_Continuum_CH.clen p) p))
        (FTN_Omega_Maximality.Not (FTN_Woodin_Continuum_CH.KripkePerf (FTN_Woodin_Continuum_CH.clen p) p)) :=
  fun p =>
    ⟨fun hKE =>
        FTN_Woodin_Continuum_CH.dichotomy_exclusive
            (FTN_Woodin_Continuum_CH.GenSubset (FTN_Woodin_Continuum_CH.clen p)
              (FTN_Woodin_Continuum_CH.cpush p N1.Bool.btrue))
            (hKE (FTN_Woodin_Continuum_CH.cpush p N1.Bool.btrue)
              (FTN_Woodin_Continuum_CH.cpush_ext p N1.Bool.btrue))
            (N1.snd (FTN_Woodin_Continuum_CH.ch_branches_to_perfect p)),
      fun hKP =>
        FTN_Omega_Maximality.bfalse_ne_btrue
            (FTN_Omega_Maximality.trans N1.Bool N1.Bool.bfalse
              (FTN_Woodin_Continuum_CH.lt_bool (FTN_Woodin_Continuum_CH.clen p)
                (FTN_Woodin_Continuum_CH.clen p)) N1.Bool.btrue
              (FTN_Omega_Maximality.sym N1.Bool
                (FTN_Woodin_Continuum_CH.lt_bool (FTN_Woodin_Continuum_CH.clen p)
                  (FTN_Woodin_Continuum_CH.clen p)) N1.Bool.bfalse
                (FTN_Woodin_Continuum_CH.lt_bool_self_false (FTN_Woodin_Continuum_CH.clen p)))
              (N1.fst
                ((N1.fst (N1.snd (N1.snd (hKP p (FTN_Woodin_Continuum_CH.cohen_ext_refl p)))))
                  FTN_Woodin_Continuum_CH.const_false)))⟩

def kripke_ch_undecidable_at_every_stage_staged := N1.atStage 0 kripke_ch_undecidable_at_every_stage

-- --- 4. Multi-Index Cohen Forcing `Fn(I x N, 2)` & Fresh-Coordinate Support-Escape Obstruction ---
def MultiCond : Type 0 -> Type 0 :=
  fun I => N1.Pair Nat (I -> Nat -> N1.Bool)

def mlen : (I : Type 0) -> FTN_Woodin_Continuum_CH.MultiCond I -> Nat :=
  fun I p => N1.fst p

def mbits : (I : Type 0) -> FTN_Woodin_Continuum_CH.MultiCond I -> I -> Nat -> N1.Bool :=
  fun I p => N1.snd p

def MultiExt :
    (I : Type 0) ->
    FTN_Woodin_Continuum_CH.MultiCond I ->
    FTN_Woodin_Continuum_CH.MultiCond I ->
    Type 0 :=
  fun I q p =>
    N1.Pair
        (FTN_Woodin_Continuum_CH.NatLe (FTN_Woodin_Continuum_CH.mlen I p) (FTN_Woodin_Continuum_CH.mlen I q))
        ((i : I) -> (k : Nat) -> FTN_Woodin_Continuum_CH.NatLt k
          (FTN_Woodin_Continuum_CH.mlen I p) -> N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.mbits I q i k)
          (FTN_Woodin_Continuum_CH.mbits I p i k))

def mpush_at :
    (I : Type 0) ->
    ((a : I) -> (b : I) -> N1.Sum (N1.Eq I a b) (FTN_Omega_Maximality.Not (N1.Eq I a b))) ->
    FTN_Woodin_Continuum_CH.MultiCond I ->
    I ->
    N1.Bool ->
    N1.Bool ->
    FTN_Woodin_Continuum_CH.MultiCond I :=
  fun I eqI p i0 bh bo =>
    ⟨Nat.succ (FTN_Woodin_Continuum_CH.mlen I p),
      fun i k =>
        N1.bool_ind (fun (_ : N1.Bool) => N1.Bool)
            (FTN_Woodin_Continuum_CH.lt_bool k (FTN_Woodin_Continuum_CH.mlen I p))
            (FTN_Woodin_Continuum_CH.mbits I p i k)
            (@N1.sum_ind (N1.Eq I i i0) (FTN_Omega_Maximality.Not (N1.Eq I i i0))
              (fun (_ : N1.Sum (N1.Eq I i i0) (FTN_Omega_Maximality.Not (N1.Eq I i i0))) => N1.Bool) (eqI i i0)
              (fun (xl : N1.Eq I i i0) => bh) (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I i i0)) => bo))⟩

-- [PROVED | CertMLTT | U(1)] mpush_ext
def mpush_ext :
    (I : Type 0) ->
    (eqI : (a : I) -> (b : I) -> N1.Sum (N1.Eq I a b) (FTN_Omega_Maximality.Not (N1.Eq I a b))) ->
    (p : FTN_Woodin_Continuum_CH.MultiCond I) ->
    (i0 : I) ->
    (bh : N1.Bool) ->
    (bo : N1.Bool) ->
    FTN_Woodin_Continuum_CH.MultiExt I (FTN_Woodin_Continuum_CH.mpush_at I eqI p i0 bh bo) p :=
  fun I eqI p i0 bh bo =>
    ⟨FTN_Woodin_Continuum_CH.lt_step (FTN_Woodin_Continuum_CH.mlen I p)
        (Nat.succ (FTN_Woodin_Continuum_CH.mlen I p))
        (FTN_Woodin_Continuum_CH.lt_succ_self (FTN_Woodin_Continuum_CH.mlen I p)),
      fun i k hk =>
        FTN_Omega_Maximality.subst N1.Bool
            (fun (flag : N1.Bool) => N1.Eq N1.Bool
              (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) flag (FTN_Woodin_Continuum_CH.mbits I p i k)
                (@N1.sum_ind (N1.Eq I i i0) (FTN_Omega_Maximality.Not (N1.Eq I i i0))
                  (fun (_ : N1.Sum (N1.Eq I i i0) (FTN_Omega_Maximality.Not (N1.Eq I i i0))) => N1.Bool)
                  (eqI i i0) (fun (xl : N1.Eq I i i0) => bh)
                  (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I i i0)) => bo)))
              (FTN_Woodin_Continuum_CH.mbits I p i k)) N1.Bool.btrue
            (FTN_Woodin_Continuum_CH.lt_bool k (FTN_Woodin_Continuum_CH.mlen I p))
            (FTN_Omega_Maximality.sym N1.Bool
              (FTN_Woodin_Continuum_CH.lt_bool k (FTN_Woodin_Continuum_CH.mlen I p)) N1.Bool.btrue hk)
            (@N1.Eq.refl N1.Bool
              (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) N1.Bool.btrue (FTN_Woodin_Continuum_CH.mbits I p i k)
                (@N1.sum_ind (N1.Eq I i i0) (FTN_Omega_Maximality.Not (N1.Eq I i i0))
                  (fun (_ : N1.Sum (N1.Eq I i i0) (FTN_Omega_Maximality.Not (N1.Eq I i i0))) => N1.Bool)
                  (eqI i i0) (fun (xl : N1.Eq I i i0) => bh)
                  (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I i i0)) => bo))))⟩

def mpush_ext_staged := N1.atStage 0 mpush_ext

-- [PROVED | CertMLTT | U(1)] mpush_at_hit
def mpush_at_hit :
    (I : Type 0) ->
    (eqI : (a : I) -> (b : I) -> N1.Sum (N1.Eq I a b) (FTN_Omega_Maximality.Not (N1.Eq I a b))) ->
    (p : FTN_Woodin_Continuum_CH.MultiCond I) ->
    (i0 : I) ->
    (bh : N1.Bool) ->
    (bo : N1.Bool) ->
    N1.Eq N1.Bool
        (FTN_Woodin_Continuum_CH.mbits I (FTN_Woodin_Continuum_CH.mpush_at I eqI p i0 bh bo) i0
          (FTN_Woodin_Continuum_CH.mlen I p)) bh :=
  fun I eqI p i0 bh bo =>
    FTN_Omega_Maximality.trans N1.Bool
        (FTN_Woodin_Continuum_CH.mbits I (FTN_Woodin_Continuum_CH.mpush_at I eqI p i0 bh bo) i0
          (FTN_Woodin_Continuum_CH.mlen I p))
        (@N1.sum_ind (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))
          (fun (_ : N1.Sum (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))) => N1.Bool) (eqI i0 i0)
          (fun (xl : N1.Eq I i0 i0) => bh) (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I i0 i0)) => bo)) bh
        (FTN_Omega_Maximality.subst N1.Bool
          (fun (flag : N1.Bool) => N1.Eq N1.Bool
            (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) flag
              (FTN_Woodin_Continuum_CH.mbits I p i0 (FTN_Woodin_Continuum_CH.mlen I p))
              (@N1.sum_ind (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))
                (fun (_ : N1.Sum (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))) => N1.Bool)
                (eqI i0 i0) (fun (xl : N1.Eq I i0 i0) => bh)
                (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I i0 i0)) => bo)))
            (@N1.sum_ind (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))
              (fun (_ : N1.Sum (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))) => N1.Bool)
              (eqI i0 i0) (fun (xl : N1.Eq I i0 i0) => bh)
              (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I i0 i0)) => bo))) N1.Bool.bfalse
          (FTN_Woodin_Continuum_CH.lt_bool (FTN_Woodin_Continuum_CH.mlen I p)
            (FTN_Woodin_Continuum_CH.mlen I p))
          (FTN_Omega_Maximality.sym N1.Bool
            (FTN_Woodin_Continuum_CH.lt_bool (FTN_Woodin_Continuum_CH.mlen I p)
              (FTN_Woodin_Continuum_CH.mlen I p)) N1.Bool.bfalse
            (FTN_Woodin_Continuum_CH.lt_bool_self_false (FTN_Woodin_Continuum_CH.mlen I p)))
          (@N1.Eq.refl N1.Bool
            (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) N1.Bool.bfalse
              (FTN_Woodin_Continuum_CH.mbits I p i0 (FTN_Woodin_Continuum_CH.mlen I p))
              (@N1.sum_ind (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))
                (fun (_ : N1.Sum (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))) => N1.Bool)
                (eqI i0 i0) (fun (xl : N1.Eq I i0 i0) => bh)
                (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I i0 i0)) => bo)))))
        (@N1.sum_ind (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))
          (fun (s : N1.Sum (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))) => N1.Eq N1.Bool
            (@N1.sum_ind (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))
              (fun (_ : N1.Sum (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))) => N1.Bool) s
              (fun (xl : N1.Eq I i0 i0) => bh) (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I i0 i0)) => bo)) bh)
          (eqI i0 i0)
          (fun (xl : N1.Eq I i0 i0) => @N1.Eq.refl N1.Bool
            (@N1.sum_ind (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))
              (fun (_ : N1.Sum (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))) => N1.Bool)
              (@N1.Sum.inl (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0)) xl)
              (fun (xl1 : N1.Eq I i0 i0) => bh) (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I i0 i0)) => bo)))
          (fun (hne : FTN_Omega_Maximality.Not (N1.Eq I i0 i0)) => N1.empty_elim
            ((fun (s : N1.Sum (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))) => N1.Eq N1.Bool
                (@N1.sum_ind (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))
                  (fun (_ : N1.Sum (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0))) => N1.Bool) s
                  (fun (xl : N1.Eq I i0 i0) => bh) (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I i0 i0)) => bo))
                bh) (@N1.Sum.inr (N1.Eq I i0 i0) (FTN_Omega_Maximality.Not (N1.Eq I i0 i0)) hne))
            (hne (@N1.Eq.refl I i0))))

def mpush_at_hit_staged := N1.atStage 0 mpush_at_hit

-- [PROVED | CertMLTT | U(1)] multi_cohen_distinct_generics
def multi_cohen_distinct_generics :
    (I : Type 0) ->
    (eqI : (a : I) -> (b : I) -> N1.Sum (N1.Eq I a b) (FTN_Omega_Maximality.Not (N1.Eq I a b))) ->
    (p : FTN_Woodin_Continuum_CH.MultiCond I) ->
    (i : I) ->
    (j : I) ->
    FTN_Omega_Maximality.Not (N1.Eq I j i) ->
    N1.Sig (FTN_Woodin_Continuum_CH.MultiCond I)
        (fun (q : FTN_Woodin_Continuum_CH.MultiCond I) => N1.Pair (FTN_Woodin_Continuum_CH.MultiExt I q p)
          (N1.Sig Nat
            (fun (n : Nat) => N1.Pair (FTN_Woodin_Continuum_CH.NatLt n (FTN_Woodin_Continuum_CH.mlen I q))
              (FTN_Omega_Maximality.Not
                (N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.mbits I q i n)
                  (FTN_Woodin_Continuum_CH.mbits I q j n)))))) :=
  fun I eqI p i j hne =>
    let q := (FTN_Woodin_Continuum_CH.mpush_at I eqI p i N1.Bool.btrue N1.Bool.bfalse);
    let hitJ :
        (N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.mbits I q j (FTN_Woodin_Continuum_CH.mlen I p)) N1.Bool.bfalse)
        :=
        (FTN_Omega_Maximality.trans N1.Bool
          (FTN_Woodin_Continuum_CH.mbits I q j (FTN_Woodin_Continuum_CH.mlen I p))
          (@N1.sum_ind (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))
            (fun (_ : N1.Sum (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))) => N1.Bool) (eqI j i)
            (fun (xl : N1.Eq I j i) => N1.Bool.btrue)
            (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i)) => N1.Bool.bfalse)) N1.Bool.bfalse
          (FTN_Omega_Maximality.subst N1.Bool
            (fun (flag : N1.Bool) => N1.Eq N1.Bool
              (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) flag
                (FTN_Woodin_Continuum_CH.mbits I p j (FTN_Woodin_Continuum_CH.mlen I p))
                (@N1.sum_ind (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))
                  (fun (_ : N1.Sum (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))) => N1.Bool)
                  (eqI j i) (fun (xl : N1.Eq I j i) => N1.Bool.btrue)
                  (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i)) => N1.Bool.bfalse)))
              (@N1.sum_ind (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))
                (fun (_ : N1.Sum (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))) => N1.Bool) (eqI j i)
                (fun (xl : N1.Eq I j i) => N1.Bool.btrue)
                (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i)) => N1.Bool.bfalse))) N1.Bool.bfalse
            (FTN_Woodin_Continuum_CH.lt_bool (FTN_Woodin_Continuum_CH.mlen I p)
              (FTN_Woodin_Continuum_CH.mlen I p))
            (FTN_Omega_Maximality.sym N1.Bool
              (FTN_Woodin_Continuum_CH.lt_bool (FTN_Woodin_Continuum_CH.mlen I p)
                (FTN_Woodin_Continuum_CH.mlen I p)) N1.Bool.bfalse
              (FTN_Woodin_Continuum_CH.lt_bool_self_false (FTN_Woodin_Continuum_CH.mlen I p)))
            (@N1.Eq.refl N1.Bool
              (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) N1.Bool.bfalse
                (FTN_Woodin_Continuum_CH.mbits I p j (FTN_Woodin_Continuum_CH.mlen I p))
                (@N1.sum_ind (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))
                  (fun (_ : N1.Sum (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))) => N1.Bool)
                  (eqI j i) (fun (xl : N1.Eq I j i) => N1.Bool.btrue)
                  (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i)) => N1.Bool.bfalse)))))
          (@N1.sum_ind (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))
            (fun (s : N1.Sum (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))) => N1.Eq N1.Bool
              (@N1.sum_ind (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))
                (fun (_ : N1.Sum (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))) => N1.Bool) s
                (fun (xl : N1.Eq I j i) => N1.Bool.btrue)
                (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i)) => N1.Bool.bfalse)) N1.Bool.bfalse)
            (eqI j i)
            (fun (heq : N1.Eq I j i) => N1.empty_elim
              ((fun (s : N1.Sum (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))) => N1.Eq N1.Bool
                  (@N1.sum_ind (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))
                    (fun (_ : N1.Sum (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))) => N1.Bool) s
                    (fun (xl : N1.Eq I j i) => N1.Bool.btrue)
                    (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i)) => N1.Bool.bfalse)) N1.Bool.bfalse)
                (@N1.Sum.inl (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i)) heq)) (hne heq))
            (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i)) => @N1.Eq.refl N1.Bool
              (@N1.sum_ind (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))
                (fun (_ : N1.Sum (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i))) => N1.Bool)
                (@N1.Sum.inr (N1.Eq I j i) (FTN_Omega_Maximality.Not (N1.Eq I j i)) xr)
                (fun (xl : N1.Eq I j i) => N1.Bool.btrue)
                (fun (xr1 : FTN_Omega_Maximality.Not (N1.Eq I j i)) => N1.Bool.bfalse)))));
    ⟨q,
      ⟨FTN_Woodin_Continuum_CH.mpush_ext I eqI p i N1.Bool.btrue N1.Bool.bfalse,
        ⟨FTN_Woodin_Continuum_CH.mlen I p,
          ⟨FTN_Woodin_Continuum_CH.lt_succ_self (FTN_Woodin_Continuum_CH.mlen I p),
            fun heq =>
              FTN_Omega_Maximality.btrue_ne_bfalse
                  (FTN_Omega_Maximality.trans N1.Bool N1.Bool.btrue
                    (FTN_Woodin_Continuum_CH.mbits I q i (FTN_Woodin_Continuum_CH.mlen I p)) N1.Bool.bfalse
                    (FTN_Omega_Maximality.sym N1.Bool
                      (FTN_Woodin_Continuum_CH.mbits I q i (FTN_Woodin_Continuum_CH.mlen I p)) N1.Bool.btrue
                      (FTN_Woodin_Continuum_CH.mpush_at_hit I eqI p i N1.Bool.btrue N1.Bool.bfalse))
                    (FTN_Omega_Maximality.trans N1.Bool
                      (FTN_Woodin_Continuum_CH.mbits I q i (FTN_Woodin_Continuum_CH.mlen I p))
                      (FTN_Woodin_Continuum_CH.mbits I q j (FTN_Woodin_Continuum_CH.mlen I p)) N1.Bool.bfalse
                      heq hitJ))⟩⟩⟩⟩

def multi_cohen_distinct_generics_staged := N1.atStage 0 multi_cohen_distinct_generics

def SupportedOn :
    (I : Type 0) ->
    (I -> Type 0) ->
    (FTN_Woodin_Continuum_CH.MultiCond I -> Nat -> N1.Bool) ->
    Type 0 :=
  fun I J F =>
    (p1 : FTN_Woodin_Continuum_CH.MultiCond I) -> (p2 : FTN_Woodin_Continuum_CH.MultiCond I) -> N1.Eq Nat
        (FTN_Woodin_Continuum_CH.mlen I p1) (FTN_Woodin_Continuum_CH.mlen I p2) ->
        ((j : I) -> (k : Nat) -> J j -> N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.mbits I p1 j k)
          (FTN_Woodin_Continuum_CH.mbits I p2 j k)) -> (n : Nat) -> N1.Eq N1.Bool (F p1 n) (F p2 n)

-- [PROVED | CertMLTT | U(1)] cohen_support_escape_obstruction
def cohen_support_escape_obstruction :
    (I : Type 0) ->
    (eqI : (a : I) -> (b : I) -> N1.Sum (N1.Eq I a b) (FTN_Omega_Maximality.Not (N1.Eq I a b))) ->
    (J : I -> Type 0) ->
    (F : FTN_Woodin_Continuum_CH.MultiCond I -> Nat -> N1.Bool) ->
    (i_star : I) ->
    FTN_Omega_Maximality.Not (J i_star) ->
    FTN_Woodin_Continuum_CH.SupportedOn I J F ->
    (p : FTN_Woodin_Continuum_CH.MultiCond I) ->
    N1.Sig (FTN_Woodin_Continuum_CH.MultiCond I)
        (fun (q : FTN_Woodin_Continuum_CH.MultiCond I) => N1.Pair (FTN_Woodin_Continuum_CH.MultiExt I q p)
          (N1.Sig Nat
            (fun (n : Nat) => N1.Pair (FTN_Woodin_Continuum_CH.NatLt n (FTN_Woodin_Continuum_CH.mlen I q))
              (FTN_Omega_Maximality.Not
                (N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.mbits I q i_star n) (F q n)))))) :=
  fun I eqI J F i_star hnotJ hsupp p =>
    let q0 := (FTN_Woodin_Continuum_CH.mpush_at I eqI p i_star N1.Bool.bfalse N1.Bool.bfalse);
    let target := (FTN_Omega_Maximality.bnot (F q0 (FTN_Woodin_Continuum_CH.mlen I p)));
    let q := (FTN_Woodin_Continuum_CH.mpush_at I eqI p i_star target N1.Bool.bfalse);
    let agreeJ :
        ((j : I) -> (k : Nat) -> J j -> N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.mbits I q j k)
          (FTN_Woodin_Continuum_CH.mbits I q0 j k)) :=
        ((fun (j : I) (k : Nat) (hJj : J j) => let hne_ji : (FTN_Omega_Maximality.Not (N1.Eq I j i_star)) :=
            ((fun (heq : N1.Eq I j i_star) => hnotJ (FTN_Omega_Maximality.subst I J j i_star heq hJj)));
            N1.bool_ind
            (fun (flag : N1.Bool) => N1.Eq N1.Bool
              (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) flag (FTN_Woodin_Continuum_CH.mbits I p j k)
                (@N1.sum_ind (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))
                  (fun
                    (_ : N1.Sum (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))) => N1.Bool)
                  (eqI j i_star) (fun (xl : N1.Eq I j i_star) => target)
                  (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i_star)) => N1.Bool.bfalse)))
              (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) flag (FTN_Woodin_Continuum_CH.mbits I p j k)
                (@N1.sum_ind (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))
                  (fun
                    (_ : N1.Sum (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))) => N1.Bool)
                  (eqI j i_star) (fun (xl : N1.Eq I j i_star) => N1.Bool.bfalse)
                  (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i_star)) => N1.Bool.bfalse))))
            (FTN_Woodin_Continuum_CH.lt_bool k (FTN_Woodin_Continuum_CH.mlen I p))
            (@N1.Eq.refl N1.Bool
              (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) N1.Bool.btrue (FTN_Woodin_Continuum_CH.mbits I p j k)
                (@N1.sum_ind (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))
                  (fun
                    (_ : N1.Sum (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))) => N1.Bool)
                  (eqI j i_star) (fun (xl : N1.Eq I j i_star) => target)
                  (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i_star)) => N1.Bool.bfalse))))
            (@N1.sum_ind (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))
              (fun
                (s : N1.Sum (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))) => N1.Eq N1.Bool
                (@N1.sum_ind (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))
                  (fun
                    (_ : N1.Sum (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))) => N1.Bool) s
                  (fun (xl : N1.Eq I j i_star) => target)
                  (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i_star)) => N1.Bool.bfalse))
                (@N1.sum_ind (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))
                  (fun
                    (_ : N1.Sum (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))) => N1.Bool) s
                  (fun (xl : N1.Eq I j i_star) => N1.Bool.bfalse)
                  (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i_star)) => N1.Bool.bfalse))) (eqI j i_star)
              (fun (heq : N1.Eq I j i_star) => N1.empty_elim
                ((fun
                    (s : N1.Sum (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))) => N1.Eq
                    N1.Bool
                    (@N1.sum_ind (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))
                      (fun
                        (_ : N1.Sum (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))) =>
                        N1.Bool) s (fun (xl : N1.Eq I j i_star) => target)
                      (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i_star)) => N1.Bool.bfalse))
                    (@N1.sum_ind (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))
                      (fun
                        (_ : N1.Sum (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))) =>
                        N1.Bool) s (fun (xl : N1.Eq I j i_star) => N1.Bool.bfalse)
                      (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i_star)) => N1.Bool.bfalse)))
                  (@N1.Sum.inl (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star)) heq))
                (hne_ji heq))
              (fun (xr : FTN_Omega_Maximality.Not (N1.Eq I j i_star)) => @N1.Eq.refl N1.Bool
                (@N1.sum_ind (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))
                  (fun
                    (_ : N1.Sum (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star))) => N1.Bool)
                  (@N1.Sum.inr (N1.Eq I j i_star) (FTN_Omega_Maximality.Not (N1.Eq I j i_star)) xr)
                  (fun (xl : N1.Eq I j i_star) => target)
                  (fun (xr1 : FTN_Omega_Maximality.Not (N1.Eq I j i_star)) => N1.Bool.bfalse))))));
    let eqF :
        (N1.Eq N1.Bool (F q (FTN_Woodin_Continuum_CH.mlen I p)) (F q0 (FTN_Woodin_Continuum_CH.mlen I p))) :=
        (hsupp q q0 (@N1.Eq.refl Nat (FTN_Woodin_Continuum_CH.mlen I q)) agreeJ
          (FTN_Woodin_Continuum_CH.mlen I p));
    ⟨q,
      ⟨FTN_Woodin_Continuum_CH.mpush_ext I eqI p i_star target N1.Bool.bfalse,
        ⟨FTN_Woodin_Continuum_CH.mlen I p,
          ⟨FTN_Woodin_Continuum_CH.lt_succ_self (FTN_Woodin_Continuum_CH.mlen I p),
            fun heq =>
              FTN_Omega_Maximality.bnot_no_fixpoint (F q0 (FTN_Woodin_Continuum_CH.mlen I p))
                  (FTN_Omega_Maximality.trans N1.Bool target
                    (FTN_Woodin_Continuum_CH.mbits I q i_star (FTN_Woodin_Continuum_CH.mlen I p))
                    (F q0 (FTN_Woodin_Continuum_CH.mlen I p))
                    (FTN_Omega_Maximality.sym N1.Bool
                      (FTN_Woodin_Continuum_CH.mbits I q i_star (FTN_Woodin_Continuum_CH.mlen I p)) target
                      (FTN_Woodin_Continuum_CH.mpush_at_hit I eqI p i_star target N1.Bool.bfalse))
                    (FTN_Omega_Maximality.trans N1.Bool
                      (FTN_Woodin_Continuum_CH.mbits I q i_star (FTN_Woodin_Continuum_CH.mlen I p))
                      (F q (FTN_Woodin_Continuum_CH.mlen I p))
                      (F q0 (FTN_Woodin_Continuum_CH.mlen I p)) heq eqF))⟩⟩⟩⟩

def cohen_support_escape_obstruction_staged := N1.atStage 0 cohen_support_escape_obstruction

-- --- 5. Cantor-Bendixson Perfect-Set Theorem for ALL Perfect Pruned Binary Trees ---
def InTree : (FTN_Woodin_Continuum_CH.CohenCond -> N1.Bool) -> FTN_Woodin_Continuum_CH.CohenCond -> Type 0 :=
  fun T p => N1.Eq N1.Bool (T p) N1.Bool.btrue

def TreeOracle : (FTN_Woodin_Continuum_CH.CohenCond -> N1.Bool) -> Type 0 :=
  fun T =>
    N1.Sig (FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.CohenCond)
        (fun (L : FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.CohenCond) => N1.Sig
          (FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.CohenCond)
          (fun (R : FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.CohenCond) => N1.Pair
            (FTN_Woodin_Continuum_CH.InTree T FTN_Woodin_Continuum_CH.croot)
            (N1.Pair
              ((p : FTN_Woodin_Continuum_CH.CohenCond) -> FTN_Woodin_Continuum_CH.InTree T p -> N1.Pair
                (FTN_Woodin_Continuum_CH.CohenExt (L p) (FTN_Woodin_Continuum_CH.cpush p N1.Bool.bfalse))
                (FTN_Woodin_Continuum_CH.InTree T (L p)))
              ((p : FTN_Woodin_Continuum_CH.CohenCond) -> FTN_Woodin_Continuum_CH.InTree T p -> N1.Pair
                (FTN_Woodin_Continuum_CH.CohenExt (R p) (FTN_Woodin_Continuum_CH.cpush p N1.Bool.btrue))
                (FTN_Woodin_Continuum_CH.InTree T (R p))))))

def oracle_walk :
    (FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.CohenCond) ->
    (FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.CohenCond) ->
    FTN_Woodin_Continuum_CH.ZoomPath ->
    Nat ->
    FTN_Woodin_Continuum_CH.CohenCond :=
  fun L R x n =>
    N1.nat_ind (fun (_ : Nat) => FTN_Woodin_Continuum_CH.CohenCond) n FTN_Woodin_Continuum_CH.croot
        (fun (k : Nat) (p : (fun (_ : Nat) => FTN_Woodin_Continuum_CH.CohenCond) k) => N1.bool_ind
          (fun (_ : N1.Bool) => FTN_Woodin_Continuum_CH.CohenCond) (x k) (R p) (L p))

def lim_branch :
    (FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.CohenCond) ->
    (FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.CohenCond) ->
    FTN_Woodin_Continuum_CH.ZoomPath ->
    FTN_Woodin_Continuum_CH.ZoomPath :=
  fun L R x m =>
    FTN_Woodin_Continuum_CH.cbits (FTN_Woodin_Continuum_CH.oracle_walk L R x (Nat.succ m)) m

def decode_state :
    (FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.CohenCond) ->
    (FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.CohenCond) ->
    FTN_Woodin_Continuum_CH.ZoomPath ->
    Nat ->
    FTN_Woodin_Continuum_CH.CohenCond :=
  fun L R y k =>
    N1.nat_ind (fun (_ : Nat) => FTN_Woodin_Continuum_CH.CohenCond) k FTN_Woodin_Continuum_CH.croot
        (fun (nk : Nat) (p : (fun (_ : Nat) => FTN_Woodin_Continuum_CH.CohenCond) nk) => N1.bool_ind
          (fun (_ : N1.Bool) => FTN_Woodin_Continuum_CH.CohenCond) (y (FTN_Woodin_Continuum_CH.clen p)) (R p)
          (L p))

def oracle_decode :
    (FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.CohenCond) ->
    (FTN_Woodin_Continuum_CH.CohenCond -> FTN_Woodin_Continuum_CH.CohenCond) ->
    FTN_Woodin_Continuum_CH.ZoomPath ->
    FTN_Woodin_Continuum_CH.ZoomPath :=
  fun L R y k => y (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.decode_state L R y k))

-- [PROVED | CertMLTT | U(0)] oracle_walk_in_tree
def oracle_walk_in_tree :
    (T : FTN_Woodin_Continuum_CH.CohenCond -> N1.Bool) ->
    (O : FTN_Woodin_Continuum_CH.TreeOracle T) ->
    (x : FTN_Woodin_Continuum_CH.ZoomPath) ->
    (n : Nat) ->
    FTN_Woodin_Continuum_CH.InTree T (FTN_Woodin_Continuum_CH.oracle_walk (N1.fst O) (N1.fst (N1.snd O)) x n) :=
  fun T O x n =>
    let L := (N1.fst O);
    let R := (N1.fst (N1.snd O));
    N1.nat_ind
        (fun (k : Nat) => FTN_Woodin_Continuum_CH.InTree T (FTN_Woodin_Continuum_CH.oracle_walk L R x k)) n
        (N1.fst (N1.snd (N1.snd O)))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => FTN_Woodin_Continuum_CH.InTree T (FTN_Woodin_Continuum_CH.oracle_walk L R x k1))
            k) => N1.bool_ind
          (fun (b : N1.Bool) => FTN_Woodin_Continuum_CH.InTree T
            (N1.bool_ind (fun (_ : N1.Bool) => FTN_Woodin_Continuum_CH.CohenCond) b
              (R (FTN_Woodin_Continuum_CH.oracle_walk L R x k))
              (L (FTN_Woodin_Continuum_CH.oracle_walk L R x k)))) (x k)
          (N1.snd ((N1.snd (N1.snd (N1.snd (N1.snd O)))) (FTN_Woodin_Continuum_CH.oracle_walk L R x k) ih))
          (N1.snd ((N1.fst (N1.snd (N1.snd (N1.snd O)))) (FTN_Woodin_Continuum_CH.oracle_walk L R x k) ih)))

def oracle_walk_in_tree_staged := N1.atStage 0 oracle_walk_in_tree

-- [PROVED | CertMLTT | U(0)] oracle_walk_step_ext
def oracle_walk_step_ext :
    (T : FTN_Woodin_Continuum_CH.CohenCond -> N1.Bool) ->
    (O : FTN_Woodin_Continuum_CH.TreeOracle T) ->
    (x : FTN_Woodin_Continuum_CH.ZoomPath) ->
    (n : Nat) ->
    FTN_Woodin_Continuum_CH.CohenExt
        (FTN_Woodin_Continuum_CH.oracle_walk (N1.fst O) (N1.fst (N1.snd O)) x (Nat.succ n))
        (FTN_Woodin_Continuum_CH.cpush (FTN_Woodin_Continuum_CH.oracle_walk (N1.fst O) (N1.fst (N1.snd O)) x n)
          (x n)) :=
  fun T O x n =>
    let L := (N1.fst O);
    let R := (N1.fst (N1.snd O));
    let p := (FTN_Woodin_Continuum_CH.oracle_walk L R x n);
    let hp := (FTN_Woodin_Continuum_CH.oracle_walk_in_tree T O x n);
    N1.bool_ind
        (fun (b : N1.Bool) => FTN_Woodin_Continuum_CH.CohenExt
          (N1.bool_ind (fun (_ : N1.Bool) => FTN_Woodin_Continuum_CH.CohenCond) b (R p) (L p))
          (FTN_Woodin_Continuum_CH.cpush p b)) (x n) (N1.fst ((N1.snd (N1.snd (N1.snd (N1.snd O)))) p hp))
        (N1.fst ((N1.fst (N1.snd (N1.snd (N1.snd O)))) p hp))

def oracle_walk_step_ext_staged := N1.atStage 0 oracle_walk_step_ext

-- [PROVED | CertMLTT | U(0)] oracle_walk_len_ge
def oracle_walk_len_ge :
    (T : FTN_Woodin_Continuum_CH.CohenCond -> N1.Bool) ->
    (O : FTN_Woodin_Continuum_CH.TreeOracle T) ->
    (x : FTN_Woodin_Continuum_CH.ZoomPath) ->
    (n : Nat) ->
    FTN_Woodin_Continuum_CH.NatLe n
        (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.oracle_walk (N1.fst O) (N1.fst (N1.snd O)) x n))
        :=
  fun T O x n =>
    let L := (N1.fst O);
    let R := (N1.fst (N1.snd O));
    N1.nat_ind
        (fun (k : Nat) => FTN_Woodin_Continuum_CH.NatLe k
          (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.oracle_walk L R x k))) n
        (@N1.Eq.refl N1.Bool
          (FTN_Woodin_Continuum_CH.lt_bool 0
            (Nat.succ (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.oracle_walk L R x 0)))))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => FTN_Woodin_Continuum_CH.NatLe k1
              (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.oracle_walk L R x k1))) k) =>
          FTN_Woodin_Continuum_CH.le_trans (Nat.succ k)
          (Nat.succ (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.oracle_walk L R x k)))
          (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.oracle_walk L R x (Nat.succ k))) ih
          (N1.fst (FTN_Woodin_Continuum_CH.oracle_walk_step_ext T O x k)))

def oracle_walk_len_ge_staged := N1.atStage 0 oracle_walk_len_ge

-- [PROVED | CertMLTT | U(0)] oracle_walk_monotone
def oracle_walk_monotone :
    (T : FTN_Woodin_Continuum_CH.CohenCond -> N1.Bool) ->
    (O : FTN_Woodin_Continuum_CH.TreeOracle T) ->
    (x : FTN_Woodin_Continuum_CH.ZoomPath) ->
    (d : Nat) ->
    (n : Nat) ->
    FTN_Woodin_Continuum_CH.CohenExt
        (FTN_Woodin_Continuum_CH.oracle_walk (N1.fst O) (N1.fst (N1.snd O)) x (FTN_Omega_Maximality.add d n))
        (FTN_Woodin_Continuum_CH.oracle_walk (N1.fst O) (N1.fst (N1.snd O)) x n) :=
  fun T O x d n =>
    let L := (N1.fst O);
    let R := (N1.fst (N1.snd O));
    N1.nat_ind
        (fun (dd : Nat) => FTN_Woodin_Continuum_CH.CohenExt
          (FTN_Woodin_Continuum_CH.oracle_walk L R x (FTN_Omega_Maximality.add dd n))
          (FTN_Woodin_Continuum_CH.oracle_walk L R x n)) d
        (FTN_Woodin_Continuum_CH.cohen_ext_refl (FTN_Woodin_Continuum_CH.oracle_walk L R x n))
        (fun (dd : Nat)
          (ih :
            (fun (dd1 : Nat) => FTN_Woodin_Continuum_CH.CohenExt
              (FTN_Woodin_Continuum_CH.oracle_walk L R x (FTN_Omega_Maximality.add dd1 n))
              (FTN_Woodin_Continuum_CH.oracle_walk L R x n)) dd) => FTN_Woodin_Continuum_CH.cohen_ext_trans
          (FTN_Woodin_Continuum_CH.oracle_walk L R x (Nat.succ (FTN_Omega_Maximality.add dd n)))
          (FTN_Woodin_Continuum_CH.oracle_walk L R x (FTN_Omega_Maximality.add dd n))
          (FTN_Woodin_Continuum_CH.oracle_walk L R x n)
          (FTN_Woodin_Continuum_CH.cohen_ext_trans
            (FTN_Woodin_Continuum_CH.oracle_walk L R x (Nat.succ (FTN_Omega_Maximality.add dd n)))
            (FTN_Woodin_Continuum_CH.cpush
              (FTN_Woodin_Continuum_CH.oracle_walk L R x (FTN_Omega_Maximality.add dd n))
              (x (FTN_Omega_Maximality.add dd n)))
            (FTN_Woodin_Continuum_CH.oracle_walk L R x (FTN_Omega_Maximality.add dd n))
            (FTN_Woodin_Continuum_CH.oracle_walk_step_ext T O x (FTN_Omega_Maximality.add dd n))
            (FTN_Woodin_Continuum_CH.cpush_ext
              (FTN_Woodin_Continuum_CH.oracle_walk L R x (FTN_Omega_Maximality.add dd n))
              (x (FTN_Omega_Maximality.add dd n)))) ih)

def oracle_walk_monotone_staged := N1.atStage 0 oracle_walk_monotone

-- [PROVED | CertMLTT | U(0)] lt_exists_add
def lt_exists_add :
    (a : Nat) ->
    (b : Nat) ->
    FTN_Woodin_Continuum_CH.NatLt a b ->
    N1.Sig Nat (fun (d : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add d (Nat.succ a)) b) :=
  fun a =>
    N1.nat_ind
        (fun (x : Nat) => (y : Nat) -> FTN_Woodin_Continuum_CH.NatLt x y -> N1.Sig Nat
          (fun (d : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add d (Nat.succ x)) y)) a
        (fun (y : Nat) => N1.nat_ind
          (fun (yy : Nat) => FTN_Woodin_Continuum_CH.NatLt 0 yy -> N1.Sig Nat
            (fun (d : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add d 1) yy)) y
          (fun (h : FTN_Woodin_Continuum_CH.NatLt 0 0) => N1.empty_elim
            (N1.Sig Nat (fun (d : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add d 1) 0))
            (FTN_Omega_Maximality.bfalse_ne_btrue h))
          (fun (y0 : Nat)
            (_ :
              (fun (yy : Nat) => FTN_Woodin_Continuum_CH.NatLt 0 yy -> N1.Sig Nat
                (fun (d : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add d 1) yy)) y0)
            (_ : FTN_Woodin_Continuum_CH.NatLt 0 (Nat.succ y0)) => @N1.Sig.mk Nat
            (fun (d : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add d 1) (Nat.succ y0)) y0
            (N1.nat_ind (fun (k : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add k 1) (Nat.succ k)) y0
              (@N1.Eq.refl Nat (FTN_Omega_Maximality.add 0 1))
              (fun (k : Nat)
                (ih : (fun (k1 : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add k1 1) (Nat.succ k1)) k) =>
                FTN_Omega_Maximality.cong Nat Nat (fun (z : Nat) => Nat.succ z) (FTN_Omega_Maximality.add k 1)
                (Nat.succ k) ih))))
        (fun (x : Nat)
          (ih :
            (fun (x1 : Nat) => (y : Nat) -> FTN_Woodin_Continuum_CH.NatLt x1 y -> N1.Sig Nat
              (fun (d : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add d (Nat.succ x1)) y)) x)
          (y : Nat) => N1.nat_ind
          (fun (yy : Nat) => FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) yy -> N1.Sig Nat
            (fun (d : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add d (Nat.succ (Nat.succ x))) yy)) y
          (fun (h : FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) 0) => N1.empty_elim
            (N1.Sig Nat (fun (d : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add d (Nat.succ (Nat.succ x))) 0))
            (FTN_Omega_Maximality.bfalse_ne_btrue h))
          (fun (y0 : Nat)
            (_ :
              (fun (yy : Nat) => FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) yy -> N1.Sig Nat
                (fun (d : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add d (Nat.succ (Nat.succ x))) yy)) y0)
            (h : FTN_Woodin_Continuum_CH.NatLt (Nat.succ x) (Nat.succ y0)) => let w :=
            (ih y0 h); @N1.Sig.mk Nat
            (fun (d : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add d (Nat.succ (Nat.succ x))) (Nat.succ y0))
            (N1.fst w)
            (FTN_Omega_Maximality.trans Nat (FTN_Omega_Maximality.add (N1.fst w) (Nat.succ (Nat.succ x)))
              (Nat.succ (FTN_Omega_Maximality.add (N1.fst w) (Nat.succ x))) (Nat.succ y0)
              (N1.nat_ind
                (fun (dd : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add dd (Nat.succ (Nat.succ x)))
                  (Nat.succ (FTN_Omega_Maximality.add dd (Nat.succ x)))) (N1.fst w)
                (@N1.Eq.refl Nat (FTN_Omega_Maximality.add 0 (Nat.succ (Nat.succ x))))
                (fun (dd : Nat)
                  (ihd :
                    (fun (dd1 : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add dd1 (Nat.succ (Nat.succ x)))
                      (Nat.succ (FTN_Omega_Maximality.add dd1 (Nat.succ x)))) dd) => FTN_Omega_Maximality.cong
                  Nat Nat (fun (z : Nat) => Nat.succ z) (FTN_Omega_Maximality.add dd (Nat.succ (Nat.succ x)))
                  (Nat.succ (FTN_Omega_Maximality.add dd (Nat.succ x))) ihd))
              (FTN_Omega_Maximality.cong Nat Nat (fun (z : Nat) => Nat.succ z)
                (FTN_Omega_Maximality.add (N1.fst w) (Nat.succ x)) y0 (N1.snd w)))))

def lt_exists_add_staged := N1.atStage 0 lt_exists_add

-- [PROVED | CertMLTT | U(0)] lim_branch_agrees_with_walk
def lim_branch_agrees_with_walk :
    (T : FTN_Woodin_Continuum_CH.CohenCond -> N1.Bool) ->
    (O : FTN_Woodin_Continuum_CH.TreeOracle T) ->
    (x : FTN_Woodin_Continuum_CH.ZoomPath) ->
    (n : Nat) ->
    (m : Nat) ->
    FTN_Woodin_Continuum_CH.NatLt m
        (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.oracle_walk (N1.fst O) (N1.fst (N1.snd O)) x n))
        ->
    N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lim_branch (N1.fst O) (N1.fst (N1.snd O)) x m)
        (FTN_Woodin_Continuum_CH.cbits
          (FTN_Woodin_Continuum_CH.oracle_walk (N1.fst O) (N1.fst (N1.snd O)) x n) m) :=
  fun T O x n m hmlen =>
    let L := (N1.fst O);
    let R := (N1.fst (N1.snd O));
    @N1.sum_ind (N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool m n) N1.Bool.btrue)
        (N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool m n) N1.Bool.bfalse)
        (fun
          (_ : N1.Sum (N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool m n) N1.Bool.btrue)
            (N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool m n) N1.Bool.bfalse)) => N1.Eq N1.Bool
          (FTN_Woodin_Continuum_CH.lim_branch L R x m)
          (FTN_Woodin_Continuum_CH.cbits (FTN_Woodin_Continuum_CH.oracle_walk L R x n) m))
        (N1.bool_ind
          (fun (flag : N1.Bool) => N1.Sum (N1.Eq N1.Bool flag N1.Bool.btrue)
            (N1.Eq N1.Bool flag N1.Bool.bfalse)) (FTN_Woodin_Continuum_CH.lt_bool m n)
          (@N1.Sum.inl (N1.Eq N1.Bool N1.Bool.btrue N1.Bool.btrue) (N1.Eq N1.Bool N1.Bool.btrue N1.Bool.bfalse)
            (@N1.Eq.refl N1.Bool N1.Bool.btrue))
          (@N1.Sum.inr (N1.Eq N1.Bool N1.Bool.bfalse N1.Bool.btrue)
            (N1.Eq N1.Bool N1.Bool.bfalse N1.Bool.bfalse) (@N1.Eq.refl N1.Bool N1.Bool.bfalse)))
        (fun (hmn : N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool m n) N1.Bool.btrue) => let wd :=
          (FTN_Woodin_Continuum_CH.lt_exists_add m n hmn); let hext :=
          (FTN_Omega_Maximality.subst Nat
            (fun (idx : Nat) => FTN_Woodin_Continuum_CH.CohenExt
              (FTN_Woodin_Continuum_CH.oracle_walk L R x idx)
              (FTN_Woodin_Continuum_CH.oracle_walk L R x (Nat.succ m)))
            (FTN_Omega_Maximality.add (N1.fst wd) (Nat.succ m)) n (N1.snd wd)
            (FTN_Woodin_Continuum_CH.oracle_walk_monotone T O x (N1.fst wd) (Nat.succ m)));
          FTN_Omega_Maximality.sym N1.Bool
          (FTN_Woodin_Continuum_CH.cbits (FTN_Woodin_Continuum_CH.oracle_walk L R x n) m)
          (FTN_Woodin_Continuum_CH.cbits (FTN_Woodin_Continuum_CH.oracle_walk L R x (Nat.succ m)) m)
          ((N1.snd hext) m
            (FTN_Woodin_Continuum_CH.lt_of_lt_of_le m (Nat.succ m)
              (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.oracle_walk L R x (Nat.succ m)))
              (FTN_Woodin_Continuum_CH.lt_succ_self m)
              (FTN_Woodin_Continuum_CH.oracle_walk_len_ge T O x (Nat.succ m)))))
        (fun (hnotmn : N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool m n) N1.Bool.bfalse) => let hnsm :
          (FTN_Woodin_Continuum_CH.NatLt n (Nat.succ m)) :=
          ((N1.nat_ind
              (fun (a : Nat) => (b : Nat) -> N1.Eq N1.Bool
                (FTN_Woodin_Continuum_CH.lt_bool b a) N1.Bool.bfalse -> FTN_Woodin_Continuum_CH.NatLt a
                (Nat.succ b)) n
              (fun (b : Nat)
                (_ : N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool b 0) N1.Bool.bfalse) => @N1.Eq.refl N1.Bool
                (FTN_Woodin_Continuum_CH.lt_bool 0 (Nat.succ b)))
              (fun (a : Nat)
                (ih :
                  (fun (a1 : Nat) => (b : Nat) -> N1.Eq N1.Bool
                    (FTN_Woodin_Continuum_CH.lt_bool b a1) N1.Bool.bfalse -> FTN_Woodin_Continuum_CH.NatLt a1
                    (Nat.succ b)) a) (b : Nat) => N1.nat_ind
                (fun (bb : Nat) => N1.Eq N1.Bool
                  (FTN_Woodin_Continuum_CH.lt_bool bb (Nat.succ a)) N1.Bool.bfalse ->
                  FTN_Woodin_Continuum_CH.NatLt (Nat.succ a) (Nat.succ bb)) b
                (fun
                  (h : N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.lt_bool 0 (Nat.succ a)) N1.Bool.bfalse) =>
                  N1.empty_elim (FTN_Woodin_Continuum_CH.NatLt (Nat.succ a) 1)
                  (FTN_Omega_Maximality.btrue_ne_bfalse h))
                (fun (b0 : Nat)
                  (_ :
                    (fun (bb : Nat) => N1.Eq N1.Bool
                      (FTN_Woodin_Continuum_CH.lt_bool bb (Nat.succ a)) N1.Bool.bfalse ->
                      FTN_Woodin_Continuum_CH.NatLt (Nat.succ a) (Nat.succ bb)) b0)
                  (h : N1.Eq N1.Bool
                    (FTN_Woodin_Continuum_CH.lt_bool (Nat.succ b0) (Nat.succ a)) N1.Bool.bfalse) => ih b0 h)))
            m hnotmn); let wd := (FTN_Woodin_Continuum_CH.lt_exists_add n (Nat.succ m) hnsm); let hext :=
          (FTN_Woodin_Continuum_CH.cohen_ext_trans (FTN_Woodin_Continuum_CH.oracle_walk L R x (Nat.succ m))
            (FTN_Woodin_Continuum_CH.oracle_walk L R x (Nat.succ n))
            (FTN_Woodin_Continuum_CH.oracle_walk L R x n)
            (FTN_Omega_Maximality.subst Nat
              (fun (idx : Nat) => FTN_Woodin_Continuum_CH.CohenExt
                (FTN_Woodin_Continuum_CH.oracle_walk L R x idx)
                (FTN_Woodin_Continuum_CH.oracle_walk L R x (Nat.succ n)))
              (FTN_Omega_Maximality.add (N1.fst wd) (Nat.succ n)) (Nat.succ m) (N1.snd wd)
              (FTN_Woodin_Continuum_CH.oracle_walk_monotone T O x (N1.fst wd) (Nat.succ n)))
            (FTN_Woodin_Continuum_CH.cohen_ext_trans (FTN_Woodin_Continuum_CH.oracle_walk L R x (Nat.succ n))
              (FTN_Woodin_Continuum_CH.cpush (FTN_Woodin_Continuum_CH.oracle_walk L R x n) (x n))
              (FTN_Woodin_Continuum_CH.oracle_walk L R x n)
              (FTN_Woodin_Continuum_CH.oracle_walk_step_ext T O x n)
              (FTN_Woodin_Continuum_CH.cpush_ext (FTN_Woodin_Continuum_CH.oracle_walk L R x n) (x n))));
          (N1.snd hext) m hmlen)

def lim_branch_agrees_with_walk_staged := N1.atStage 0 lim_branch_agrees_with_walk

def InClosedTree :
    (FTN_Woodin_Continuum_CH.CohenCond -> N1.Bool) -> FTN_Woodin_Continuum_CH.ZoomPath -> Type 0 :=
  fun T y =>
    (m : Nat) -> N1.Sig FTN_Woodin_Continuum_CH.CohenCond
        (fun (p : FTN_Woodin_Continuum_CH.CohenCond) => N1.Pair (FTN_Woodin_Continuum_CH.InTree T p)
          (N1.Pair (FTN_Woodin_Continuum_CH.NatLt m (FTN_Woodin_Continuum_CH.clen p))
            ((j : Nat) -> FTN_Woodin_Continuum_CH.NatLt j (FTN_Woodin_Continuum_CH.clen p) -> N1.Eq N1.Bool
              (y j) (FTN_Woodin_Continuum_CH.cbits p j))))

-- [PROVED | CertMLTT | U(0)] cantor_bendixson_in_tree
def cantor_bendixson_in_tree :
    (T : FTN_Woodin_Continuum_CH.CohenCond -> N1.Bool) ->
    (O : FTN_Woodin_Continuum_CH.TreeOracle T) ->
    (x : FTN_Woodin_Continuum_CH.ZoomPath) ->
    FTN_Woodin_Continuum_CH.InClosedTree T
        (FTN_Woodin_Continuum_CH.lim_branch (N1.fst O) (N1.fst (N1.snd O)) x) :=
  fun T O x m =>
    let L := (N1.fst O);
    let R := (N1.fst (N1.snd O));
    let p := (FTN_Woodin_Continuum_CH.oracle_walk L R x (Nat.succ m));
    ⟨p,
      ⟨FTN_Woodin_Continuum_CH.oracle_walk_in_tree T O x (Nat.succ m),
        ⟨FTN_Woodin_Continuum_CH.lt_of_lt_of_le m (Nat.succ m) (FTN_Woodin_Continuum_CH.clen p)
            (FTN_Woodin_Continuum_CH.lt_succ_self m)
            (FTN_Woodin_Continuum_CH.oracle_walk_len_ge T O x (Nat.succ m)),
          fun j hj => FTN_Woodin_Continuum_CH.lim_branch_agrees_with_walk T O x (Nat.succ m) j hj⟩⟩⟩

def cantor_bendixson_in_tree_staged := N1.atStage 0 cantor_bendixson_in_tree

-- [PROVED | CertMLTT | U(0)] cantor_bendixson_retract_pointwise
def cantor_bendixson_retract_pointwise :
    (T : FTN_Woodin_Continuum_CH.CohenCond -> N1.Bool) ->
    (O : FTN_Woodin_Continuum_CH.TreeOracle T) ->
    (x : FTN_Woodin_Continuum_CH.ZoomPath) ->
    (k : Nat) ->
    N1.Eq N1.Bool
        (FTN_Woodin_Continuum_CH.oracle_decode (N1.fst O) (N1.fst (N1.snd O))
          (FTN_Woodin_Continuum_CH.lim_branch (N1.fst O) (N1.fst (N1.snd O)) x) k) (x k) :=
  fun T O x k =>
    let L := (N1.fst O);
    let R := (N1.fst (N1.snd O));
    let y := (FTN_Woodin_Continuum_CH.lim_branch L R x);
    let bit_at :
        ((j : Nat) -> N1.Eq N1.Bool
          (y (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.oracle_walk L R x j))) (x j)) :=
        ((fun (j : Nat) => let p := (FTN_Woodin_Continuum_CH.oracle_walk L R x j); let p1 :=
            (FTN_Woodin_Continuum_CH.oracle_walk L R x (Nat.succ j)); let hstep :=
            (FTN_Woodin_Continuum_CH.oracle_walk_step_ext T O x j); FTN_Omega_Maximality.trans N1.Bool
            (y (FTN_Woodin_Continuum_CH.clen p))
            (FTN_Woodin_Continuum_CH.cbits p1 (FTN_Woodin_Continuum_CH.clen p)) (x j)
            (FTN_Woodin_Continuum_CH.lim_branch_agrees_with_walk T O x (Nat.succ j)
              (FTN_Woodin_Continuum_CH.clen p)
              (FTN_Woodin_Continuum_CH.lt_of_lt_of_le (FTN_Woodin_Continuum_CH.clen p)
                (Nat.succ (FTN_Woodin_Continuum_CH.clen p)) (FTN_Woodin_Continuum_CH.clen p1)
                (FTN_Woodin_Continuum_CH.lt_succ_self (FTN_Woodin_Continuum_CH.clen p)) (N1.fst hstep)))
            (FTN_Omega_Maximality.trans N1.Bool
              (FTN_Woodin_Continuum_CH.cbits p1 (FTN_Woodin_Continuum_CH.clen p))
              (FTN_Woodin_Continuum_CH.cbits (FTN_Woodin_Continuum_CH.cpush p (x j))
                (FTN_Woodin_Continuum_CH.clen p)) (x j)
              ((N1.snd hstep) (FTN_Woodin_Continuum_CH.clen p)
                (FTN_Woodin_Continuum_CH.lt_succ_self (FTN_Woodin_Continuum_CH.clen p)))
              (FTN_Woodin_Continuum_CH.cpush_at_len p (x j)))));
    let hds :
        (N1.Eq FTN_Woodin_Continuum_CH.CohenCond (FTN_Woodin_Continuum_CH.decode_state L R y k)
          (FTN_Woodin_Continuum_CH.oracle_walk L R x k)) :=
        (N1.nat_ind
          (fun (j : Nat) => N1.Eq FTN_Woodin_Continuum_CH.CohenCond
            (FTN_Woodin_Continuum_CH.decode_state L R y j) (FTN_Woodin_Continuum_CH.oracle_walk L R x j)) k
          (@N1.Eq.refl FTN_Woodin_Continuum_CH.CohenCond (FTN_Woodin_Continuum_CH.decode_state L R y 0))
          (fun (j : Nat)
            (ih :
              (fun (j1 : Nat) => N1.Eq FTN_Woodin_Continuum_CH.CohenCond
                (FTN_Woodin_Continuum_CH.decode_state L R y j1) (FTN_Woodin_Continuum_CH.oracle_walk L R x j1))
              j) => let p := (FTN_Woodin_Continuum_CH.oracle_walk L R x j); let ds :=
            (FTN_Woodin_Continuum_CH.decode_state L R y j); FTN_Omega_Maximality.trans
            FTN_Woodin_Continuum_CH.CohenCond
            (N1.bool_ind (fun (_ : N1.Bool) => FTN_Woodin_Continuum_CH.CohenCond)
              (y (FTN_Woodin_Continuum_CH.clen ds)) (R ds) (L ds))
            (N1.bool_ind (fun (_ : N1.Bool) => FTN_Woodin_Continuum_CH.CohenCond)
              (y (FTN_Woodin_Continuum_CH.clen p)) (R p) (L p))
            (N1.bool_ind (fun (_ : N1.Bool) => FTN_Woodin_Continuum_CH.CohenCond) (x j) (R p) (L p))
            (FTN_Omega_Maximality.cong FTN_Woodin_Continuum_CH.CohenCond FTN_Woodin_Continuum_CH.CohenCond
              (fun (q : FTN_Woodin_Continuum_CH.CohenCond) => N1.bool_ind
                (fun (_ : N1.Bool) => FTN_Woodin_Continuum_CH.CohenCond) (y (FTN_Woodin_Continuum_CH.clen q))
                (R q) (L q)) ds p ih)
            (FTN_Omega_Maximality.cong N1.Bool FTN_Woodin_Continuum_CH.CohenCond
              (fun (b : N1.Bool) => N1.bool_ind (fun (_ : N1.Bool) => FTN_Woodin_Continuum_CH.CohenCond) b
                (R p) (L p)) (y (FTN_Woodin_Continuum_CH.clen p)) (x j) (bit_at j))));
    FTN_Omega_Maximality.trans N1.Bool
        (y (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.decode_state L R y k)))
        (y (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.oracle_walk L R x k))) (x k)
        (FTN_Omega_Maximality.cong FTN_Woodin_Continuum_CH.CohenCond N1.Bool
          (fun (q : FTN_Woodin_Continuum_CH.CohenCond) => y (FTN_Woodin_Continuum_CH.clen q))
          (FTN_Woodin_Continuum_CH.decode_state L R y k) (FTN_Woodin_Continuum_CH.oracle_walk L R x k) hds)
        (bit_at k)

def cantor_bendixson_retract_pointwise_staged := N1.atStage 0 cantor_bendixson_retract_pointwise

def PtEnumerable : (FTN_Woodin_Continuum_CH.ZoomPath -> Type 0) -> Type 0 :=
  fun S =>
    N1.Sig (Nat -> FTN_Woodin_Continuum_CH.ZoomPath)
        (fun (e : Nat -> FTN_Woodin_Continuum_CH.ZoomPath) =>
          (y : FTN_Woodin_Continuum_CH.ZoomPath) -> S y -> N1.Sig Nat
          (fun (n : Nat) => (k : Nat) -> N1.Eq N1.Bool (e n k) (y k)))

-- [PROVED | CertMLTT | U(0)] cantor_bendixson_perfect_tree_uncountable
def cantor_bendixson_perfect_tree_uncountable :
    (T : FTN_Woodin_Continuum_CH.CohenCond -> N1.Bool) ->
    (O : FTN_Woodin_Continuum_CH.TreeOracle T) ->
    FTN_Omega_Maximality.Not (FTN_Woodin_Continuum_CH.PtEnumerable (FTN_Woodin_Continuum_CH.InClosedTree T)) :=
  fun T O hE =>
    let L := (N1.fst O);
    let R := (N1.fst (N1.snd O));
    let e := (N1.fst hE);
    let d : (FTN_Woodin_Continuum_CH.ZoomPath) :=
        ((fun (k : Nat) => FTN_Omega_Maximality.bnot (FTN_Woodin_Continuum_CH.oracle_decode L R (e k) k)));
    let y : (FTN_Woodin_Continuum_CH.ZoomPath) := (FTN_Woodin_Continuum_CH.lim_branch L R d);
    let hit := ((N1.snd hE) y (FTN_Woodin_Continuum_CH.cantor_bendixson_in_tree T O d));
    let n := (N1.fst hit);
    let hpt := (N1.snd hit);
    let hds :
        (N1.Eq FTN_Woodin_Continuum_CH.CohenCond (FTN_Woodin_Continuum_CH.decode_state L R (e n) n)
          (FTN_Woodin_Continuum_CH.decode_state L R y n)) :=
        (N1.nat_ind
          (fun (k : Nat) => N1.Eq FTN_Woodin_Continuum_CH.CohenCond
            (FTN_Woodin_Continuum_CH.decode_state L R (e n) k) (FTN_Woodin_Continuum_CH.decode_state L R y k))
          n (@N1.Eq.refl FTN_Woodin_Continuum_CH.CohenCond (FTN_Woodin_Continuum_CH.decode_state L R (e n) 0))
          (fun (k : Nat)
            (ih :
              (fun (k1 : Nat) => N1.Eq FTN_Woodin_Continuum_CH.CohenCond
                (FTN_Woodin_Continuum_CH.decode_state L R (e n) k1)
                (FTN_Woodin_Continuum_CH.decode_state L R y k1)) k) => let p1 :=
            (FTN_Woodin_Continuum_CH.decode_state L R (e n) k); let p2 :=
            (FTN_Woodin_Continuum_CH.decode_state L R y k); FTN_Omega_Maximality.trans
            FTN_Woodin_Continuum_CH.CohenCond
            (N1.bool_ind (fun (_ : N1.Bool) => FTN_Woodin_Continuum_CH.CohenCond)
              (e n (FTN_Woodin_Continuum_CH.clen p1)) (R p1) (L p1))
            (N1.bool_ind (fun (_ : N1.Bool) => FTN_Woodin_Continuum_CH.CohenCond)
              (y (FTN_Woodin_Continuum_CH.clen p1)) (R p1) (L p1))
            (N1.bool_ind (fun (_ : N1.Bool) => FTN_Woodin_Continuum_CH.CohenCond)
              (y (FTN_Woodin_Continuum_CH.clen p2)) (R p2) (L p2))
            (FTN_Omega_Maximality.cong N1.Bool FTN_Woodin_Continuum_CH.CohenCond
              (fun (b : N1.Bool) => N1.bool_ind (fun (_ : N1.Bool) => FTN_Woodin_Continuum_CH.CohenCond) b
                (R p1) (L p1)) (e n (FTN_Woodin_Continuum_CH.clen p1)) (y (FTN_Woodin_Continuum_CH.clen p1))
              (hpt (FTN_Woodin_Continuum_CH.clen p1)))
            (FTN_Omega_Maximality.cong FTN_Woodin_Continuum_CH.CohenCond FTN_Woodin_Continuum_CH.CohenCond
              (fun (q : FTN_Woodin_Continuum_CH.CohenCond) => N1.bool_ind
                (fun (_ : N1.Bool) => FTN_Woodin_Continuum_CH.CohenCond) (y (FTN_Woodin_Continuum_CH.clen q))
                (R q) (L q)) p1 p2 ih)));
    let hdec_eq :
        (N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.oracle_decode L R (e n) n)
          (FTN_Woodin_Continuum_CH.oracle_decode L R y n)) :=
        (FTN_Omega_Maximality.trans N1.Bool
          (e n (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.decode_state L R (e n) n)))
          (y (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.decode_state L R (e n) n)))
          (y (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.decode_state L R y n)))
          (hpt (FTN_Woodin_Continuum_CH.clen (FTN_Woodin_Continuum_CH.decode_state L R (e n) n)))
          (FTN_Omega_Maximality.cong FTN_Woodin_Continuum_CH.CohenCond N1.Bool
            (fun (q : FTN_Woodin_Continuum_CH.CohenCond) => y (FTN_Woodin_Continuum_CH.clen q))
            (FTN_Woodin_Continuum_CH.decode_state L R (e n) n)
            (FTN_Woodin_Continuum_CH.decode_state L R y n) hds));
    FTN_Omega_Maximality.bnot_no_fixpoint (FTN_Woodin_Continuum_CH.oracle_decode L R (e n) n)
        (FTN_Omega_Maximality.sym N1.Bool (FTN_Woodin_Continuum_CH.oracle_decode L R (e n) n) (d n)
          (FTN_Omega_Maximality.trans N1.Bool (FTN_Woodin_Continuum_CH.oracle_decode L R (e n) n)
            (FTN_Woodin_Continuum_CH.oracle_decode L R y n) (d n) hdec_eq
            (FTN_Woodin_Continuum_CH.cantor_bendixson_retract_pointwise T O d n)))

def cantor_bendixson_perfect_tree_uncountable_staged := N1.atStage 0 cantor_bendixson_perfect_tree_uncountable

end FTN_Woodin_Continuum_CH

namespace FTN_Synthesis

-- [PROVED | CertReflected] l4_ch_implies_lem from FTN_Woodin_Continuum_CH.ch_strong_implies_lem (Stage 0 -> Stage 4)
def l4_ch_implies_lem_staged : N1.Staged 4
    (((S : FTN_Woodin_Continuum_CH.ZoomPath -> Type 0) -> N1.Sum (FTN_Woodin_Continuum_CH.EnumerableTree S)
        (FTN_Woodin_Continuum_CH.PerfectMitosisKernel S)) -> (P : Type 0) -> N1.Sum P
      (FTN_Omega_Maximality.Not P)) :=
  N1.Staged.reflect
      (N1.NatLe.step 1 3 (N1.NatLe.step 1 2 (N1.NatLe.step 1 1 (N1.NatLe.refl 1))))
      FTN_Woodin_Continuum_CH.ch_strong_implies_lem_staged

def l4_ch_implies_lem :
    ((S : FTN_Woodin_Continuum_CH.ZoomPath -> Type 0) -> N1.Sum (FTN_Woodin_Continuum_CH.EnumerableTree S)
      (FTN_Woodin_Continuum_CH.PerfectMitosisKernel S)) -> (P : Type 0) -> N1.Sum P
    (FTN_Omega_Maximality.Not P) :=
  N1.Staged.proof l4_ch_implies_lem_staged

-- [PROVED | CertReflected] l4_cohen_escape_ground from FTN_Woodin_Continuum_CH.cohen_forces_escape_ground (Stage 0 -> Stage 4)
def l4_cohen_escape_ground_staged : N1.Staged 4
    ((g : FTN_Woodin_Continuum_CH.ZoomPath) ->
      (p : FTN_Woodin_Continuum_CH.CohenCond) -> FTN_Woodin_Continuum_CH.BForces p
      (FTN_Woodin_Continuum_CH.GDiffers g)) :=
  N1.Staged.reflect
      (N1.NatLe.step 1 3 (N1.NatLe.step 1 2 (N1.NatLe.step 1 1 (N1.NatLe.refl 1))))
      FTN_Woodin_Continuum_CH.cohen_forces_escape_ground_staged

def l4_cohen_escape_ground : (g : FTN_Woodin_Continuum_CH.ZoomPath) ->
    (p : FTN_Woodin_Continuum_CH.CohenCond) -> FTN_Woodin_Continuum_CH.BForces p
    (FTN_Woodin_Continuum_CH.GDiffers g) :=
  N1.Staged.proof l4_cohen_escape_ground_staged

-- [PROVED | CertReflected] l4_kripke_ch_undecidable from FTN_Woodin_Continuum_CH.kripke_ch_undecidable_at_every_stage (Stage 0 -> Stage 4)
def l4_kripke_ch_undecidable_staged : N1.Staged 4
    ((p : FTN_Woodin_Continuum_CH.CohenCond) -> N1.Pair
      (FTN_Omega_Maximality.Not (FTN_Woodin_Continuum_CH.KripkeEnum (FTN_Woodin_Continuum_CH.clen p) p))
      (FTN_Omega_Maximality.Not (FTN_Woodin_Continuum_CH.KripkePerf (FTN_Woodin_Continuum_CH.clen p) p))) :=
  N1.Staged.reflect
      (N1.NatLe.step 1 3 (N1.NatLe.step 1 2 (N1.NatLe.step 1 1 (N1.NatLe.refl 1))))
      FTN_Woodin_Continuum_CH.kripke_ch_undecidable_at_every_stage_staged

def l4_kripke_ch_undecidable : (p : FTN_Woodin_Continuum_CH.CohenCond) -> N1.Pair
    (FTN_Omega_Maximality.Not (FTN_Woodin_Continuum_CH.KripkeEnum (FTN_Woodin_Continuum_CH.clen p) p))
    (FTN_Omega_Maximality.Not (FTN_Woodin_Continuum_CH.KripkePerf (FTN_Woodin_Continuum_CH.clen p) p)) :=
  N1.Staged.proof l4_kripke_ch_undecidable_staged

-- [PROVED | CertReflected] l4_cohen_support_escape from FTN_Woodin_Continuum_CH.cohen_support_escape_obstruction (Stage 0 -> Stage 4)
def l4_cohen_support_escape_staged : N1.Staged 4
    ((I : Type 0) ->
      (eqI : (a : I) -> (b : I) -> N1.Sum (N1.Eq I a b) (FTN_Omega_Maximality.Not (N1.Eq I a b))) ->
      (J : I -> Type 0) -> (F : FTN_Woodin_Continuum_CH.MultiCond I -> Nat -> N1.Bool) ->
      (i_star : I) -> FTN_Omega_Maximality.Not (J i_star) -> FTN_Woodin_Continuum_CH.SupportedOn I J F ->
      (p : FTN_Woodin_Continuum_CH.MultiCond I) -> N1.Sig (FTN_Woodin_Continuum_CH.MultiCond I)
      (fun (q : FTN_Woodin_Continuum_CH.MultiCond I) => N1.Pair (FTN_Woodin_Continuum_CH.MultiExt I q p)
        (N1.Sig Nat
          (fun (n : Nat) => N1.Pair (FTN_Woodin_Continuum_CH.NatLt n (FTN_Woodin_Continuum_CH.mlen I q))
            (FTN_Omega_Maximality.Not (N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.mbits I q i_star n) (F q n)))))))
    :=
  N1.Staged.reflect
      (N1.NatLe.step 1 3 (N1.NatLe.step 1 2 (N1.NatLe.step 1 1 (N1.NatLe.refl 1))))
      FTN_Woodin_Continuum_CH.cohen_support_escape_obstruction_staged

def l4_cohen_support_escape : (I : Type 0) ->
    (eqI : (a : I) -> (b : I) -> N1.Sum (N1.Eq I a b) (FTN_Omega_Maximality.Not (N1.Eq I a b))) ->
    (J : I -> Type 0) -> (F : FTN_Woodin_Continuum_CH.MultiCond I -> Nat -> N1.Bool) ->
    (i_star : I) -> FTN_Omega_Maximality.Not (J i_star) -> FTN_Woodin_Continuum_CH.SupportedOn I J F ->
    (p : FTN_Woodin_Continuum_CH.MultiCond I) -> N1.Sig (FTN_Woodin_Continuum_CH.MultiCond I)
    (fun (q : FTN_Woodin_Continuum_CH.MultiCond I) => N1.Pair (FTN_Woodin_Continuum_CH.MultiExt I q p)
      (N1.Sig Nat
        (fun (n : Nat) => N1.Pair (FTN_Woodin_Continuum_CH.NatLt n (FTN_Woodin_Continuum_CH.mlen I q))
          (FTN_Omega_Maximality.Not (N1.Eq N1.Bool (FTN_Woodin_Continuum_CH.mbits I q i_star n) (F q n)))))) :=
  N1.Staged.proof l4_cohen_support_escape_staged

-- [PROVED | CertReflected] l4_cantor_bendixson_tree from FTN_Woodin_Continuum_CH.cantor_bendixson_perfect_tree_uncountable (Stage 0 -> Stage 4)
def l4_cantor_bendixson_tree_staged : N1.Staged 4
    ((T : FTN_Woodin_Continuum_CH.CohenCond -> N1.Bool) ->
      (O : FTN_Woodin_Continuum_CH.TreeOracle T) -> FTN_Omega_Maximality.Not
      (FTN_Woodin_Continuum_CH.PtEnumerable (FTN_Woodin_Continuum_CH.InClosedTree T))) :=
  N1.Staged.reflect
      (N1.NatLe.step 1 3 (N1.NatLe.step 1 2 (N1.NatLe.step 1 1 (N1.NatLe.refl 1))))
      FTN_Woodin_Continuum_CH.cantor_bendixson_perfect_tree_uncountable_staged

def l4_cantor_bendixson_tree : (T : FTN_Woodin_Continuum_CH.CohenCond -> N1.Bool) ->
    (O : FTN_Woodin_Continuum_CH.TreeOracle T) -> FTN_Omega_Maximality.Not
    (FTN_Woodin_Continuum_CH.PtEnumerable (FTN_Woodin_Continuum_CH.InClosedTree T)) :=
  N1.Staged.proof l4_cantor_bendixson_tree_staged

end FTN_Synthesis

#print axioms FTN_Woodin_Continuum_CH.lt_bool_self_false
#print axioms FTN_Woodin_Continuum_CH.lt_succ_self
#print axioms FTN_Woodin_Continuum_CH.lt_step
#print axioms FTN_Woodin_Continuum_CH.lt_zero_false
#print axioms FTN_Woodin_Continuum_CH.lt_of_lt_of_le
#print axioms FTN_Woodin_Continuum_CH.le_trans
#print axioms FTN_Woodin_Continuum_CH.zoom_path_diag
#print axioms FTN_Woodin_Continuum_CH.zoom_path_uncountable
#print axioms FTN_Woodin_Continuum_CH.dichotomy_exclusive
#print axioms FTN_Woodin_Continuum_CH.ch_strong_implies_lem
#print axioms FTN_Woodin_Continuum_CH.cohen_ext_refl
#print axioms FTN_Woodin_Continuum_CH.cohen_ext_trans
#print axioms FTN_Woodin_Continuum_CH.cpush_ext
#print axioms FTN_Woodin_Continuum_CH.cpush_at_len
#print axioms FTN_Woodin_Continuum_CH.cohen_atomless_split
#print axioms FTN_Woodin_Continuum_CH.bforces_monotone
#print axioms FTN_Woodin_Continuum_CH.bforces_lem
#print axioms FTN_Woodin_Continuum_CH.shoenfield_upward_absoluteness
#print axioms FTN_Woodin_Continuum_CH.shoenfield_downward_absoluteness
#print axioms FTN_Woodin_Continuum_CH.shoenfield_extension_invariance
#print axioms FTN_Woodin_Continuum_CH.woodin_omega_consistent
#print axioms FTN_Woodin_Continuum_CH.cohen_dense_escape_ground
#print axioms FTN_Woodin_Continuum_CH.cohen_forces_escape_ground
#print axioms FTN_Woodin_Continuum_CH.ch_branches_to_perfect
#print axioms FTN_Woodin_Continuum_CH.ch_branches_to_enumerable
#print axioms FTN_Woodin_Continuum_CH.kripke_ch_undecidable_at_every_stage
#print axioms FTN_Woodin_Continuum_CH.mpush_ext
#print axioms FTN_Woodin_Continuum_CH.mpush_at_hit
#print axioms FTN_Woodin_Continuum_CH.multi_cohen_distinct_generics
#print axioms FTN_Woodin_Continuum_CH.cohen_support_escape_obstruction
#print axioms FTN_Woodin_Continuum_CH.oracle_walk_in_tree
#print axioms FTN_Woodin_Continuum_CH.oracle_walk_step_ext
#print axioms FTN_Woodin_Continuum_CH.oracle_walk_len_ge
#print axioms FTN_Woodin_Continuum_CH.oracle_walk_monotone
#print axioms FTN_Woodin_Continuum_CH.lt_exists_add
#print axioms FTN_Woodin_Continuum_CH.lim_branch_agrees_with_walk
#print axioms FTN_Woodin_Continuum_CH.cantor_bendixson_in_tree
#print axioms FTN_Woodin_Continuum_CH.cantor_bendixson_retract_pointwise
#print axioms FTN_Woodin_Continuum_CH.cantor_bendixson_perfect_tree_uncountable
#print axioms FTN_Synthesis.l4_ch_implies_lem
#print axioms FTN_Synthesis.l4_cohen_escape_ground
#print axioms FTN_Synthesis.l4_kripke_ch_undecidable
#print axioms FTN_Synthesis.l4_cohen_support_escape
#print axioms FTN_Synthesis.l4_cantor_bendixson_tree

/-! ## Hilbert 1 · Constructing the path that a proposed list misses

Rows and choices start at zero. A fork may append several bits. Its decision is
the first new bit, so decision number n need not occur at bit position n.
The supplied TreeOracle includes the root and both extensions of each node.
Nothing here selects such an oracle for an arbitrary uncountable family.
-/

namespace FTN.Hilbert01
open FTN_Woodin_Continuum_CH FTN_Omega_Maximality

def diagonal (rows : Nat -> ZoomPath) (n : Nat) :
    Not (N1.Eq N1.Bool (zoom_diag rows n) (rows n n)) :=
  bnot_no_fixpoint (rows n n)

def Agree (n : Nat) (x y : ZoomPath) : Type :=
  (j : Nat) -> NatLt j n -> N1.Eq N1.Bool (x j) (y j)

variable {T : CohenCond -> N1.Bool} (O : TreeOracle T)

def encode : ZoomPath -> ZoomPath := lim_branch (N1.fst O) (N1.fst (N1.snd O))
def decode : ZoomPath -> ZoomPath := oracle_decode (N1.fst O) (N1.fst (N1.snd O))

def recover (x : ZoomPath) (n : Nat) :
    N1.Eq N1.Bool (decode O (encode O x) n) (x n) :=
  cantor_bendixson_retract_pointwise T O x n

def walk : ZoomPath -> Nat -> CohenCond :=
  oracle_walk (N1.fst O) (N1.fst (N1.snd O))

def advance (p : CohenCond) (b : N1.Bool) : CohenCond :=
  N1.bool_ind (fun _ => CohenCond) b (N1.fst (N1.snd O) p) (N1.fst O p)

-- The full finite nodes coincide after any shared sequence of choices.
def walkPrefix (x y : ZoomPath) (n : Nat) :
    Agree n x y -> N1.Eq CohenCond (walk O x n) (walk O y n) :=
  N1.nat_ind (fun k => Agree k x y -> N1.Eq CohenCond (walk O x k) (walk O y k)) n
    (fun _ => @N1.Eq.refl CohenCond croot)
    (fun k ih h =>
      trans CohenCond (walk O x (Nat.succ k)) (advance O (walk O x k) (y k))
        (walk O y (Nat.succ k))
        (cong N1.Bool CohenCond (advance O (walk O x k)) (x k) (y k)
          (h k (lt_succ_self k)))
        (cong CohenCond CohenCond (fun p => advance O p (y k)) (walk O x k) (walk O y k)
          (ih (fun j hj => h j (lt_step j k hj)))))

def encodePrefix (x y : ZoomPath) (n : Nat) (h : Agree n x y) :
    Agree n (encode O x) (encode O y) :=
  fun j hj =>
    cong CohenCond N1.Bool (fun p => cbits p j)
      (walk O x (Nat.succ j)) (walk O y (Nat.succ j))
      (walkPrefix O x y (Nat.succ j)
        (fun k hk => h k (lt_of_lt_of_le k (Nat.succ j) n hk hj)))

def missing (rows : Nat -> ZoomPath) : ZoomPath :=
  encode O (zoom_diag (fun n => decode O (rows n)))

def missingDecision (rows : Nat -> ZoomPath) (n : Nat) :
    N1.Eq N1.Bool (decode O (missing O rows) n) (bnot (decode O (rows n) n)) :=
  recover O (zoom_diag (fun j => decode O (rows j))) n

def differs (rows : Nat -> ZoomPath) (n : Nat) :
    Not (N1.Eq N1.Bool (decode O (missing O rows) n) (decode O (rows n) n)) :=
  fun h =>
    let b := decode O (rows n) n
    let a := decode O (missing O rows) n
    bnot_no_fixpoint b (trans N1.Bool (bnot b) a b
      (sym N1.Bool a (bnot b) (missingDecision O rows n)) h)

end FTN.Hilbert01

#print axioms FTN.Hilbert01.diagonal
#print axioms FTN.Hilbert01.recover
#print axioms FTN.Hilbert01.walkPrefix
#print axioms FTN.Hilbert01.encodePrefix
#print axioms FTN.Hilbert01.missingDecision
#print axioms FTN.Hilbert01.differs

/-! ## A concrete route · LL or RR

Each decision occupies two consecutive turns. Instead of testing membership in
a larger tree, construct these routes directly. Reading the first turn of each
pair works even on an arbitrary proposed row, so the list needs no validation.
-/

namespace FTN.Hilbert01.Doubled
open FTN_Woodin_Continuum_CH FTN_Omega_Maximality

def twice (n : Nat) : Nat :=
  N1.nat_ind (fun _ => Nat) n 0 (fun _ k => Nat.succ (Nat.succ k))

-- Keep the decision indices for this turn and the next. Starting at (0,0),
-- two updates send (a,b) to (a+1,b+1), so each index occurs exactly twice.
def indices (k : Nat) : N1.Pair Nat Nat :=
  N1.nat_ind (fun _ => N1.Pair Nat Nat) k ⟨0, 0⟩
    (fun _ p => ⟨N1.snd p, Nat.succ (N1.fst p)⟩)

def index (k : Nat) : Nat := N1.fst (indices k)

def trace (x : ZoomPath) : ZoomPath := fun k => x (index k)
def read (y : ZoomPath) : ZoomPath := fun n => y (twice n)

def pairIndices (n : Nat) :
    N1.Pair (N1.Eq Nat (index (twice n)) n) (N1.Eq Nat (index (Nat.succ (twice n))) n) :=
  N1.nat_ind (fun j =>
    N1.Pair (N1.Eq Nat (index (twice j)) j) (N1.Eq Nat (index (Nat.succ (twice j))) j)) n
    ⟨@N1.Eq.refl Nat 0, @N1.Eq.refl Nat 0⟩
    (fun j h =>
      ⟨cong Nat Nat Nat.succ (index (twice j)) j (N1.fst h),
       cong Nat Nat Nat.succ (index (Nat.succ (twice j))) j (N1.snd h)⟩)

def readPair (x : ZoomPath) (n : Nat) :
    N1.Pair (N1.Eq N1.Bool (read (trace x) n) (x n))
      (N1.Eq N1.Bool (trace x (Nat.succ (twice n))) (x n)) :=
  ⟨cong Nat N1.Bool x (index (twice n)) n (N1.fst (pairIndices n)),
   cong Nat N1.Bool x (index (Nat.succ (twice n))) n (N1.snd (pairIndices n))⟩

def escape (rows : Nat -> ZoomPath) : ZoomPath :=
  trace (zoom_diag (fun n => read (rows n)))

def escapePair (rows : Nat -> ZoomPath) (n : Nat) :
    N1.Pair (N1.Eq N1.Bool (escape rows (twice n)) (bnot (rows n (twice n))))
      (N1.Eq N1.Bool (escape rows (Nat.succ (twice n))) (bnot (rows n (twice n)))) :=
  readPair (zoom_diag (fun j => read (rows j))) n

def differsFromRow (rows : Nat -> ZoomPath) (n : Nat) :
    Not (N1.Eq N1.Bool (escape rows (twice n)) (rows n (twice n))) :=
  fun h =>
    let b := rows n (twice n)
    let a := escape rows (twice n)
    diagonal (fun j => read (rows j)) n
      (trans N1.Bool (bnot b) a b (sym N1.Bool a (bnot b) (N1.fst (escapePair rows n))) h)

end FTN.Hilbert01.Doubled

#print axioms FTN.Hilbert01.Doubled.pairIndices
#print axioms FTN.Hilbert01.Doubled.readPair
#print axioms FTN.Hilbert01.Doubled.escapePair
#print axioms FTN.Hilbert01.Doubled.differsFromRow

/-! ## Axiom Audit (`#print axioms` -- Literal Zero Axioms) -/
#print axioms FTN_Syntactic_Forcing.dn_inflationary
#print axioms FTN_Syntactic_Forcing.dn_monotone
#print axioms FTN_Syntactic_Forcing.dn_elim_on_neg
#print axioms FTN_Syntactic_Forcing.dn_idempotent
#print axioms FTN_Syntactic_Forcing.dn_preserves_and
#print axioms FTN_Syntactic_Forcing.dn_lem
#print axioms FTN_Syntactic_Forcing.dn_peirce
#print axioms FTN_Syntactic_Forcing.dn_de_morgan
#print axioms FTN_Syntactic_Forcing.dn_contraposition
#print axioms FTN_Syntactic_Forcing.split_le_refl
#print axioms FTN_Syntactic_Forcing.split_le_trans
#print axioms FTN_Syntactic_Forcing.split_le_irrel
#print axioms FTN_Syntactic_Forcing.forces_mono
#print axioms FTN_Syntactic_Forcing.forces_not_mono
#print axioms FTN_Syntactic_Forcing.left_forces_G
#print axioms FTN_Syntactic_Forcing.right_forces_not_G
#print axioms FTN_Syntactic_Forcing.root_not_forces_G
#print axioms FTN_Syntactic_Forcing.root_not_forces_not_G
#print axioms FTN_Syntactic_Forcing.root_forcing_independent
#print axioms FTN_Syntactic_Forcing.split_left_right_incompatible
#print axioms FTN_Syntactic_Forcing.split_no_contradiction
#print axioms FTN_Syntactic_Forcing.split_root_dense_decides_G
#print axioms FTN_Syntactic_Forcing.split_root_bforces_lem_G
#print axioms FTN_Syntactic_Forcing.split_root_is_terminal
#print axioms FTN_Syntactic_Forcing.split_poset_embeds_via_yoneda
#print axioms FTN_V2_Four_Pillars.hilbert_hotel_iso
#print axioms FTN_V2_Four_Pillars.disprove_cardinal_cancellation

/-! ## Hilbert 1 · Continuum Hypothesis
The construction uses binary paths (ZoomPath = Nat → N1.Bool).
Hilbert01.diagonal flips bit n of row n, defeating any proposed list.
Given a TreeOracle, each accepted node has extensions on both sides.
The first n choices determine at least n output bits. Decoding recovers
each choice, even when a fork appends more than one bit. Diagonalizing
the decoded rows gives a missing path with arbitrarily long accepted
prefixes (InClosedTree). The mismatch is at decoded decision n.

The oracle is input. The result does not settle the continuum hypothesis
for arbitrary sets of reals. The chapter also retains the forcing models
and the implication from the internal strong dichotomy to excluded middle.
-/

namespace FTN
open FTN_Woodin_Continuum_CH Hilbert01

-- One construction works for every pattern, finite observation and list.
def hilbert01 (T : CohenCond -> N1.Bool) (O : TreeOracle T) :
    N1.Pair
      ((x : ZoomPath) -> N1.Pair (InClosedTree T (encode O x))
        ((n : Nat) -> N1.Eq N1.Bool (decode O (encode O x) n) (x n)))
      (N1.Pair
        ((x y : ZoomPath) -> (n : Nat) -> Agree n x y -> Agree n (encode O x) (encode O y))
        ((rows : Nat -> ZoomPath) -> N1.Pair (InClosedTree T (missing O rows))
          ((n : Nat) -> FTN_Omega_Maximality.Not
            (N1.Eq N1.Bool (decode O (missing O rows) n) (decode O (rows n) n))))) :=
  ⟨fun x => ⟨cantor_bendixson_in_tree T O x, recover O x⟩,
   ⟨encodePrefix O, fun rows =>
     ⟨cantor_bendixson_in_tree T O (zoom_diag (fun n => decode O (rows n))), differs O rows⟩⟩⟩

end FTN

#print axioms FTN.hilbert01
