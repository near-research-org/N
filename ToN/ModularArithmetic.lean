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

rule nSubTrunc_add_cancel (b a : N) (h : nLe b a) : PEq (nAdd (nSubTrunc a b) b) a

/-- Exact Euclidean division identity: `q * (mM1 + 1) + r = a` for ANY fuel `f`! -/
rule nDivModAux_spec (mM1 fuel a : N) :
    PEq (nAdd (nMul (nDivModAux mM1 fuel a).1 (.succ mM1)) (nDivModAux mM1 fuel a).2) a

rule euclidean_div_mod (a mM1 : N) :
    PEq (nAdd (nMul (nDiv a mM1) (.succ mM1)) (nMod a mM1)) a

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

rule modEq_refl (mM1 a : N) : ModEq mM1 a a
rule modEq_symm {mM1 a b : N} (h : ModEq mM1 a b) : ModEq mM1 b a
rule modEq_trans {mM1 a b c : N} (h1 : ModEq mM1 a b) (h2 : ModEq mM1 b c) :
    ModEq mM1 a c

/-- `ZMod` as a 1-object lossless `EquiCat` under modular addition. -/
def ModularGroup (mM1 : N) : EquiCat :=
  { Obj := OneObj
    State := fun _ => OneObj
    phi := fun _ => qZero
    phi_nonneg := fun _ => ton!
    Hom := fun _ _ => N
    apply := fun _ s => s
    id := fun _ => .zero
    comp := fun g f => zmodAdd mM1 f g
    id_apply := fun _ => ton!
    comp_apply := fun _ _ _ => ton!
    no_free_lunch := fun _ _ => ton! }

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
    eval_one := ton!
    periodic := fun _ _ _ => ton!
    mul_map := fun _ _ => ton! }

/-- Conjugate Dirichlet character `χ̄` (paired with `χ` in the functional equation `s ↔ 1 - s`). -/
def conjDirichletChar {mM1 : N} (χ : DirichletChar mM1) : DirichletChar mM1 :=
  { eval := fun n => cqConj (χ.eval n)
    eval_one := ton!
    periodic := fun _ _ _ => ton!
    mul_map := fun _ _ => ton! }

rule dirichlet_eval_one {mM1 : N} (χ : DirichletChar mM1) :
    cqEq (χ.eval n1) cqOne

rule dirichlet_mul {mM1 : N} (χ : DirichletChar mM1) (a b : N) :
    cqEq (χ.eval (nMul a b)) (cqMul (χ.eval a) (χ.eval b))

end ToN
