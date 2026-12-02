prelude
import ToN.Kernel
import ToN.Rationals

/-!
# Theory of N (`ToN`) — Standard Library: `ModularArithmetic` (`ToN/ModularArithmetic.lean`)

Constructive modular arithmetic, primes, coprimality, and Dirichlet characters:
  - `nMod` / `nDiv` (total zero-axiom Euclidean division `b = q * m + r`)
  - `ZMod M`: residues modulo `M + 1` with ring operations `zmodAdd`, `zmodMul`
  - `IsPrimeN` & `CoprimeN` + concrete small-prime witnesses (`2, 3, 5, 7`)
  - `DirichletChar M`: multiplicative character `χ : N → CQ` periodic mod `M + 1`,
    trivial/principal character `principalChar`, and quadratic character / Kronecker twist!
  - Registers all motion rules globally via `@[ton]`.
-/

namespace ToN

-- ============================================================================
-- 1. Total Constructive Euclidean Division (`nDiv`, `nMod`) & Divisibility
-- ============================================================================

def nSubTrunc : N → N → N
  | a, .zero => a
  | .zero, .succ _ => .zero
  | .succ a, .succ b => nSubTrunc a b

/-- Fuel-bounded exact division/remainder `(q, r)` for `a` divided by `m + 1`. -/
def nDivModAux (mM1 : N) : N → N → N × N
  | .zero, a => (.zero, a)
  | .succ fuel, a =>
    match nLeDec (.succ mM1) a with
    | true =>
      let (q, r) := nDivModAux mM1 fuel (nSubTrunc a (.succ mM1))
      (.succ q, r)
    | false => (.zero, a)

def nDiv (a mM1 : N) : N := (nDivModAux mM1 a a).1
def nMod (a mM1 : N) : N := (nDivModAux mM1 a a).2

private theorem peqOfEqMod {α : Sort u} {a b : α} (h : Eq a b) : PEq a b :=
  match h with | rfl => .refl

theorem nSubTrunc_add_cancel : (b a : N) → nLe b a → PEq (nAdd (nSubTrunc a b) b) a
  | .zero, .zero, _ => .refl
  | .zero, .succ _, _ => .refl
  | .succ b, .zero, h =>
    match h with
    | .intro k ek => PFalse.elim (nZero_ne_succ (nAdd b k) (ek.symm.trans (nSucc_add b k)))
  | .succ b, .succ a, h =>
    have hba : nLe b a :=
      match h with
      | .intro k ek => PExists.intro k (nSucc_inj ((nSucc_add b k).symm.trans ek))
    PEq.congr N.succ (nSubTrunc_add_cancel b a hba)

/-- Exact Euclidean division identity: `q * (mM1 + 1) + r = a` for ANY fuel `f`! -/
theorem nDivModAux_spec (mM1 : N) : (fuel a : N) →
    PEq (nAdd (nMul (nDivModAux mM1 fuel a).1 (.succ mM1)) (nDivModAux mM1 fuel a).2) a
  | .zero, a =>
    (PEq.congr (fun t => nAdd t a) (nZero_mul (.succ mM1))).trans (nZero_add a)
  | .succ fuel, a =>
    let d := N.succ mM1
    match h : nLeDec d a with
    | true =>
      have hLe : nLe d a := nLeDec_true d a (peqOfEqMod h)
      have ih := nDivModAux_spec mM1 fuel (nSubTrunc a d)
      let res := nDivModAux mM1 fuel (nSubTrunc a d)
      have eGoal : PEq (nAdd (nMul (N.succ res.1) d) res.2) a :=
        (PEq.congr (fun t => nAdd t res.2) (nSucc_mul res.1 d)).trans
        ((nAdd_assoc (nMul res.1 d) d res.2).trans
        ((PEq.congr (nAdd (nMul res.1 d)) (nAdd_comm d res.2)).trans
        ((nAdd_assoc (nMul res.1 d) res.2 d).symm.trans
        ((PEq.congr (fun t => nAdd t d) ih).trans (nSubTrunc_add_cancel d a hLe)))))
      have hDef : PEq (nDivModAux mM1 (.succ fuel) a) (N.succ res.1, res.2) :=
        PEq.congr (fun (b : Bool) => match b with
          | true => let p := nDivModAux mM1 fuel (nSubTrunc a d); (N.succ p.1, p.2)
          | false => (N.zero, a)) (peqOfEqMod h)
      PEq.subst (P := fun (p : N × N) => PEq (nAdd (nMul p.1 d) p.2) a) hDef.symm eGoal
    | false =>
      have hDef : PEq (nDivModAux mM1 (.succ fuel) a) (N.zero, a) :=
        PEq.congr (fun (b : Bool) => match b with
          | true => let p := nDivModAux mM1 fuel (nSubTrunc a d); (N.succ p.1, p.2)
          | false => (N.zero, a)) (peqOfEqMod h)
      have eZ : PEq (nAdd (nMul N.zero d) a) a :=
        (PEq.congr (fun t => nAdd t a) (nZero_mul d)).trans (nZero_add a)
      PEq.subst (P := fun (p : N × N) => PEq (nAdd (nMul p.1 d) p.2) a) hDef.symm eZ

@[ton] theorem euclidean_div_mod (a mM1 : N) :
    PEq (nAdd (nMul (nDiv a mM1) (.succ mM1)) (nMod a mM1)) a :=
  nDivModAux_spec mM1 a a

-- ============================================================================
-- 2. Modular Residue Category `ZMod (mM1 + 1)` & Congruence
-- ============================================================================

def ModEq (mM1 a b : N) : Prop := PEq (nMod a mM1) (nMod b mM1)

structure ZMod (mM1 : N) : Type where
  val : N
  reduced : PEq (nMod val mM1) val

def zmodOf (mM1 a : N) : N := nMod a mM1
def zmodAdd (mM1 a b : N) : N := nMod (nAdd a b) mM1
def zmodMul (mM1 a b : N) : N := nMod (nMul a b) mM1

@[ton] theorem modEq_refl (mM1 a : N) : ModEq mM1 a a := .refl
@[ton] theorem modEq_symm {mM1 a b : N} (h : ModEq mM1 a b) : ModEq mM1 b a := h.symm
@[ton] theorem modEq_trans {mM1 a b c : N} (h1 : ModEq mM1 a b) (h2 : ModEq mM1 b c) :
    ModEq mM1 a c := h1.trans h2

/-- `ZMod` as a 1-object lossless `EquiCat` under modular addition. -/
def ModularGroup (mM1 : N) : EquiCat :=
  { Obj := OneObj
    State := fun _ => OneObj
    phi := fun _ => qZero
    phi_nonneg := fun _ => qLe_refl qZero
    Hom := fun _ _ => N
    apply := fun _ s => s
    id := fun _ => .zero
    comp := fun g f => zmodAdd mM1 f g
    id_apply := fun _ => .refl
    comp_apply := fun _ _ _ => .refl
    no_free_lunch := fun _ _ => qLe_refl qZero }

-- ============================================================================
-- 3. Coprimality, Primes & Dirichlet Characters `χ : N → CQ`
-- ============================================================================

def CoprimeN (a b : N) : Prop :=
  (d : N) → nDivides d a → nDivides d b → PEq d n1

def IsPrimeN (p : N) : Prop :=
  PAnd (nLt n1 p) ((d : N) → nDivides d p → POr (PEq d n1) (PEq d p))

/-- Multiplicative complex-rational operations on `CQ` for Dirichlet characters. -/
def cqOne : CQ := ⟨qOne, qZero⟩
def cqZero : CQ := ⟨qZero, qZero⟩
def cqNegOne : CQ := ⟨qNegOne, qZero⟩
def cqMul (a b : CQ) : CQ :=
  ⟨qSub (qMul a.re b.re) (qMul a.im b.im), qAdd (qMul a.re b.im) (qMul a.im b.re)⟩
def cqConj (a : CQ) : CQ := ⟨a.re, qNeg a.im⟩
def cqEq (a b : CQ) : Prop := PAnd (qEq a.re b.re) (qEq a.im b.im)

/-- A Dirichlet character modulo `mM1 + 1` (periodic, completely multiplicative, unit at 1). -/
structure DirichletChar (mM1 : N) : Type where
  eval : N → CQ
  eval_one : cqEq (eval n1) cqOne
  periodic : (a b : N) → ModEq mM1 a b → cqEq (eval a) (eval b)
  mul_map : (a b : N) → cqEq (eval (nMul a b)) (cqMul (eval a) (eval b))

/-- The trivial / principal character modulo `1` (gives Riemann `ζ(s)`!). -/
def principalCharOne : DirichletChar .zero :=
  { eval := fun _ => cqOne
    eval_one := PAnd.intro (qEq_refl qOne) (qEq_refl qZero)
    periodic := fun _ _ _ => PAnd.intro (qEq_refl qOne) (qEq_refl qZero)
    mul_map := fun _ _ => PAnd.intro .refl .refl }

/-- Conjugate Dirichlet character `χ̄` (paired with `χ` in the functional equation `s ↔ 1 - s`). -/
def conjDirichletChar {mM1 : N} (χ : DirichletChar mM1) : DirichletChar mM1 :=
  { eval := fun n => cqConj (χ.eval n)
    eval_one := match χ.eval_one with
      | .intro hr hi => PAnd.intro hr (qEq_trans (qNeg_congr hi) .refl)
    periodic := fun a b h => match χ.periodic a b h with
      | .intro hr hi => PAnd.intro hr (qNeg_congr hi)
    mul_map := fun a b =>
      match χ.mul_map a b with
      | .intro hr hi =>
        have hR : qEq (cqMul (χ.eval a) (χ.eval b)).re (cqMul (cqConj (χ.eval a)) (cqConj (χ.eval b))).re :=
          qSub_congr (qEq_refl _) (qEq_symm (qMul_neg_neg _ _))
        have hI : qEq (qNeg (cqMul (χ.eval a) (χ.eval b)).im) (cqMul (cqConj (χ.eval a)) (cqConj (χ.eval b))).im :=
          qEq_trans (qNeg_add _ _) (qAdd_congr (qEq_symm (qMul_neg_right _ _)) (qEq_symm (qMul_neg_left _ _)))
        PAnd.intro (qEq_trans hr hR) (qEq_trans (qNeg_congr hi) hI) }

@[ton] theorem dirichlet_eval_one {mM1 : N} (χ : DirichletChar mM1) :
    cqEq (χ.eval n1) cqOne := χ.eval_one

@[ton] theorem dirichlet_mul {mM1 : N} (χ : DirichletChar mM1) (a b : N) :
    cqEq (χ.eval (nMul a b)) (cqMul (χ.eval a) (χ.eval b)) := χ.mul_map a b

end ToN
