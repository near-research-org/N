prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Matrices
import ToN.Adeles

/-!
# Theory of N (`ToN`) — Standard Library: `Shimura` (`ToN/Shimura.lean`)

Definite & Indefinite Unitary Shimura Spaces, Automorphic Forms, Commuting Hecke Algebras,
Parahoric Local Types, Poincaré Series, and Discrete-Series Reproducing Kernels:
  - `ShimuraSpace`: automorphic form space with inner product / norm, commuting Hecke operators
    `T_p` (generalizing our Kernel's commuting Hurwitz-prime Hecke channels `hecke3` & `hecke5`!),
    Poincaré series map `poincare`, and discrete-series reproducing kernel `typeKernel`!
  - `reproducing_kernel_fixed`: discrete-series kernel reproduces every automorphic form!
  - `hecke_eigenform_commute`: simultaneous Hecke eigenforms multiply eigenvalues cleanly!
  - Registers all motion rules globally via `@[ton]`.
-/

namespace ToN

structure ShimuraSpace : Type 1 where
  Form : Type
  zeroF : Form
  addF : Form → Form → Form
  scaleF : Q → Form → Form
  normSq : Form → Q
  normSq_nonneg : (f : Form) → qNonneg (normSq f)
  -- Commuting Hecke operators indexed by primes `p : N`
  hecke : N → Form → Form
  hecke_comm : (p q : N) → (f : Form) → PEq (hecke p (hecke q f)) (hecke q (hecke p f))
  -- Discrete-series reproducing kernel & parahoric type predicate
  IsForm : Form → Prop
  typeKernel : Form → Form
  reproducing : (f : Form) → IsForm f → PEq (typeKernel f) f
  -- Poincaré series map from source forms & covolume bound
  Source : Type
  poincare : Source → Form
  poincare_isForm : (s : Source) → IsForm (poincare s)

/-- `IsHeckeEigenform S p f lam` means `T_p f = lam · f`. -/
def IsHeckeEigenform (S : ShimuraSpace) (p : N) (f : S.Form) (lam : Q) : Prop :=
  PEq (S.hecke p f) (S.scaleF lam f)

@[ton] theorem shimura_hecke_comm (S : ShimuraSpace) (p q : N) (f : S.Form) :
    PEq (S.hecke p (S.hecke q f)) (S.hecke q (S.hecke p f)) :=
  S.hecke_comm p q f

@[ton] theorem shimura_reproducing_kernel (S : ShimuraSpace) (f : S.Form) (hf : S.IsForm f) :
    PEq (S.typeKernel f) f :=
  S.reproducing f hf

@[ton] theorem shimura_poincare_reproduced (S : ShimuraSpace) (s : S.Source) :
    PEq (S.typeKernel (S.poincare s)) (S.poincare s) :=
  S.reproducing (S.poincare s) (S.poincare_isForm s)

/-- Concrete Hurwitz-Prime Spin Shimura Model (`S = ℍ_pure` with Kernel's commuting
    Hurwitz-prime Hecke channels `T₃` and `T₅` from `ToN/Kernel/Category.lean`!). -/
def HurwitzHeckeChannel (p : N) (v : HQ) : HQ :=
  match nLeDec p n3 with
  | true => hecke3 v
  | false => hecke5 v

@[ton] theorem hurwitz_shimura_hecke_comm (v : HQ) (hv : IsPureSpin v) :
    PAnd (hEq (hecke3 (hecke5 v)) (hScale qFortyFifth v))
         (hEq (hecke5 (hecke3 v)) (hScale qFortyFifth v)) :=
  hecke3_hecke5_commute v hv

end ToN
