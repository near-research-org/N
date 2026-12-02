prelude
import ToN.Kernel.Primes
import ToN.Kernel.Time

/-!
# Theory of N (`ToN`) — Kernel Pillar 3: Category (`ToN/Kernel/Category.lean`)

**Wiring / Force / Exchange** of Theory of N:
  1. **Abstract Equidynamics Category (`EquiCat`) & Categorical Arrow of Time:**
     - `erasure_comp_additive`: `Erased(g ∘ f; s) = Erased(f; s) + Erased(g; f(s))`
     - `iso_forces_zero_erasure`: EVERY isomorphism (`e⁻¹ ∘ e = id`) MUST have `Erased = 0`!
     - `strict_erasure_forbids_inverse`: ANY morphism with `Erased > 0` CANNOT have an inverse!
     - `EquiFunctor` & `equiFunctor_comp`: coarse-graining / renormalization functors
  2. **Continuous `SU(2)` Quaternionic Dagger Category & `dt² = 0` Tangent Functor:**
     - `SpinFrame`, `spinFrame_id_act`, `spinFrame_comp_act`, `spinFrame_dag_comp`, `spinFrame_dag_inv`
     - `tangent_functor_chain_rule`: `T(v ∘ u) = T(v) ∘ T(u)` on `DualHQ`
  3. **Arbitrary-Length Loop Gauge Invariance = Natural Isomorphism (`GaugePath`):**
     - `naturality_path_transport`: `U'(P) * g_start = g_end * U(P)` for ANY path of ANY length `n`
     - `natural_iso_loop_conjugation` & `natural_iso_preserves_wilson_action`: `S_YM(loop') = S_YM(loop)`
  4. **Hurwitz-Prime Hecke Channels (`T₃`, `T₅`) & 1-Wire Spin Exchange Category (`spinExchCat`):**
     - `hecke3_contracts_pure_spin`: `T₃(v) = (-1/3) v`; `hecke5_contracts_pure_spin`: `T₅(v) = (-1/15) v`
     - `hecke3_hecke5_commute`: `T₃(T₅(v)) = T₅(T₃(v)) = (1/45) v` despite `α₁ * β₁ ≠ β₁ * α₁`
     - `hecke_erasure_exact_balance`, `hecke3_strict_entropy_drop`, `hecke5_strict_entropy_drop`
     - `hecke3_not_iso_in_spinExch`, `hecke5_not_iso_in_spinExch`
  5. **2-Wire Monoidal Web (`A ⊗ B`), Interchange Law & Coupled 2-Agent Bilateral Trade:**
     - `interchange_law`: `(f₂ ∘ f₁) ⊗ (g₂ ∘ g₁) = (f₂ ⊗ g₂) ∘ (f₁ ⊗ g₁)`
     - `par_erasure_additive`: independent parallel wires add their erasures
     - `bilateral_trade_conserves_total_spin` (1st Law), `bilateral_trade_erasure_balance` &
       `bilateral_trade_strict_drop` (2nd Law), `bilateral_trade_zero_erasure_forces_eq` (Equilibrium),
       `bilateral_trade_not_iso` (Arrow of Time), `marginalize_wire1_le`
  6. **Adelic Prime-Place Wallet Subcategory (`ℍ(𝔸)`) & Universal Heights (`WalletSystem`, `HeightLe`):**
     - `adelic_log_norm_product_zero`: `∏ᵥ |N(q)|ᵥ = 1 ⇒ ∑ᵥ ln |N(q)|ᵥ = 0` (`p = 3`, `p = 5` witnesses)
     - `adelic_wallet_negentropy_nonneg`, `adelic_wallet_zero_forces_global_heat_death`,
       `adelic_wallet_global_log_sobolev`
     - `WalletSystem`, `factored_product_formula`, `HeightLe` (`heightLe_mono`, `heightLe_one`,
       `heightLe_mul`, `heightLe_pow`, `heightLe_nonneg`)

ZERO Mathlib. ZERO Lean `Prelude`. ZERO custom elaborator. ZERO axioms (`#print axioms = []`).
-/

namespace ToN

-- ============================================================================
-- 1. Abstract Equidynamics Category (`EquiCat`) & Categorical Arrow of Time!
-- ============================================================================

inductive OneObj : Type where
  | star : OneObj

structure EquiCat : Type 2 where
  Obj : Type
  State : Obj → Type
  phi : {A : Obj} → State A → Q
  phi_nonneg : {A : Obj} → (s : State A) → qNonneg (phi s)
  Hom : Obj → Obj → Type
  apply : {A B : Obj} → Hom A B → State A → State B
  id : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  id_apply : {A : Obj} → (s : State A) → PEq (apply (id A) s) s
  comp_apply : {A B C : Obj} → (g : Hom B C) → (f : Hom A B) → (s : State A) →
               PEq (apply (comp g f) s) (apply g (apply f s))
  -- Universal Rule of Every Exchange ("No Free Lunch / Time Equidynamics"):
  no_free_lunch : {A B : Obj} → (f : Hom A B) → (s : State A) → qLe (phi (apply f s)) (phi s)

def catErased (C : EquiCat) {A B : C.Obj} (f : C.Hom A B) (s : C.State A) : Q :=
  qSub (C.phi s) (C.phi (C.apply f s))

theorem catErased_nonneg (C : EquiCat) {A B : C.Obj} (f : C.Hom A B) (s : C.State A) :
    qNonneg (catErased C f s) :=
  qLe_trans (qLe_of_eq (qEq_symm (qAdd_neg_self (C.phi (C.apply f s)))))
            (qLe_add_le (C.no_free_lunch f s) (qLe_refl (qNeg (C.phi (C.apply f s)))))

theorem catErased_id_zero (C : EquiCat) (A : C.Obj) (s : C.State A) :
    qEq (catErased C (C.id A) s) qZero :=
  have hPhi : PEq (C.phi (C.apply (C.id A) s)) (C.phi s) := PEq.congr C.phi (C.id_apply s)
  have hQ : qEq (C.phi (C.apply (C.id A) s)) (C.phi s) :=
    PEq.subst (P := fun x => qEq x (C.phi s)) hPhi.symm (qEq_refl (C.phi s))
  qEq_trans (qSub_congr (qEq_refl (C.phi s)) hQ) (qAdd_neg_self (C.phi s))

-- FUNCTORIALITY OF ERASURE UNDER SEQUENTIAL COMPOSITION (`∘`):
--   `Erased(g ∘ f; s) = Erased(f; s) + Erased(g; f(s))`
theorem erasure_comp_additive (C : EquiCat) {A B D : C.Obj}
    (g : C.Hom B D) (f : C.Hom A B) (s : C.State A) :
    qEq (catErased C (C.comp g f) s)
        (qAdd (catErased C f s) (catErased C g (C.apply f s))) :=
  let p0 := C.phi s
  let p1 := C.phi (C.apply f s)
  let p2 := C.phi (C.apply g (C.apply f s))
  have hComp : qEq (C.phi (C.apply (C.comp g f) s)) p2 :=
    PEq.subst (P := fun x => qEq (C.phi x) p2) (C.comp_apply g f s).symm (qEq_refl p2)
  have hTel : qEq (qAdd (qSub p0 p1) (qSub p1 p2)) (qSub p0 p2) :=
    qEq_trans (qAdd_assoc p0 (qNeg p1) (qSub p1 p2))
      (qAdd_congr (qEq_refl p0)
        (qEq_trans (qEq_symm (qAdd_assoc (qNeg p1) p1 (qNeg p2)))
          (qEq_trans (qAdd_congr (qNeg_add_self p1) (qEq_refl (qNeg p2))) (qAdd_zero_left (qNeg p2)))))
  qEq_trans (qSub_congr (qEq_refl p0) hComp) (qEq_symm hTel)

-- Isomorphism (fully reversible / lossless Exchange) in an Equidynamics Category:
structure EquiIso (C : EquiCat) (A B : C.Obj) : Type where
  fwd : C.Hom A B
  bwd : C.Hom B A
  bwd_fwd : (s : C.State A) → PEq (C.apply bwd (C.apply fwd s)) s
  fwd_bwd : (t : C.State B) → PEq (C.apply fwd (C.apply bwd t)) t

-- CATEGORICAL CONSERVATION OF ISOMORPHISMS: every invertible Exchange has `Erased = 0`!
theorem iso_forces_zero_erasure (C : EquiCat) {A B : C.Obj} (e : EquiIso C A B) (s : C.State A) :
    qEq (catErased C e.fwd s) qZero :=
  have h1 : qLe (C.phi (C.apply e.fwd s)) (C.phi s) := C.no_free_lunch e.fwd s
  have hBack : qLe (C.phi (C.apply e.bwd (C.apply e.fwd s))) (C.phi (C.apply e.fwd s)) :=
    C.no_free_lunch e.bwd (C.apply e.fwd s)
  have hEqBack : qEq (C.phi (C.apply e.bwd (C.apply e.fwd s))) (C.phi s) :=
    PEq.subst (P := fun x => qEq (C.phi x) (C.phi s)) (e.bwd_fwd s).symm (qEq_refl (C.phi s))
  have h2 : qLe (C.phi s) (C.phi (C.apply e.fwd s)) :=
    qLe_trans (qLe_of_eq (qEq_symm hEqBack)) hBack
  have hPhiEq : qEq (C.phi s) (C.phi (C.apply e.fwd s)) := qLe_antisymm h2 h1
  qEq_trans (qSub_congr hPhiEq (qEq_refl _)) (qAdd_neg_self (C.phi (C.apply e.fwd s)))

-- CATEGORICAL ARROW OF TIME: strict surplus drop forbids ANY inverse morphism!
theorem strict_erasure_forbids_inverse (C : EquiCat) {A B : C.Obj}
    (f : C.Hom A B) (s : C.State A) (hDrop : qLt (C.phi (C.apply f s)) (C.phi s)) :
    PNot (PExists fun g : C.Hom B A => (x : C.State A) → PEq (C.apply g (C.apply f x)) x) :=
  fun hInv =>
    match hInv with
    | .intro g hGF =>
      have hBack : qLe (C.phi (C.apply g (C.apply f s))) (C.phi (C.apply f s)) :=
        C.no_free_lunch g (C.apply f s)
      have hEq : qEq (C.phi (C.apply g (C.apply f s))) (C.phi s) :=
        PEq.subst (P := fun x => qEq (C.phi x) (C.phi s)) (hGF s).symm (qEq_refl (C.phi s))
      qLt_not_le hDrop (qLe_trans (qLe_of_eq (qEq_symm hEq)) hBack)

-- Coarse-Graining / Renormalization Functor between Equidynamics Categories:
structure EquiFunctor (C D : EquiCat) : Type 1 where
  mapObj : C.Obj → D.Obj
  mapState : {A : C.Obj} → C.State A → D.State (mapObj A)
  mapHom : {A B : C.Obj} → C.Hom A B → D.Hom (mapObj A) (mapObj B)
  map_id : (A : C.Obj) → (s : C.State A) → PEq (D.apply (mapHom (C.id A)) (mapState s)) (mapState s)
  map_apply : {A B : C.Obj} → (f : C.Hom A B) → (s : C.State A) →
              PEq (D.apply (mapHom f) (mapState s)) (mapState (C.apply f s))
  coarse_le : {A : C.Obj} → (s : C.State A) → qLe (D.phi (mapState s)) (C.phi s)

def equiFunctor_comp {C D E : EquiCat} (G : EquiFunctor D E) (F : EquiFunctor C D) : EquiFunctor C E :=
  { mapObj := fun A => G.mapObj (F.mapObj A)
    mapState := fun s => G.mapState (F.mapState s)
    mapHom := fun f => G.mapHom (F.mapHom f)
    map_id := fun A s =>
      (G.map_apply (F.mapHom (C.id A)) (F.mapState s)).trans (PEq.congr G.mapState (F.map_id A s))
    map_apply := fun f s =>
      (G.map_apply (F.mapHom f) (F.mapState s)).trans (PEq.congr G.mapState (F.map_apply f s))
    coarse_le := fun s => qLe_trans (G.coarse_le (F.mapState s)) (F.coarse_le s) }

-- ============================================================================
-- 2. Continuous Quaternionic `SU(2)` Dagger Category & `dt² = 0` Tangent Functor
-- ============================================================================

structure SpinFrame : Type where
  g : HQ
  unit : IsUnitSpin g

def spinFrame_id : SpinFrame := ⟨hOne, .refl⟩

def spinFrame_dag (u : SpinFrame) : SpinFrame :=
  ⟨hConj u.g, qEq_trans (hNormSq_conj u.g) u.unit⟩

def spinFrame_comp (v u : SpinFrame) : SpinFrame :=
  ⟨hMul v.g u.g, qEq_trans (hNormSq_mul v.g u.g)
                   (qEq_trans (qMul_congr v.unit u.unit) (qMul_one_right qOne))⟩

def spinFrame_act (u : SpinFrame) (X : HQ) : HQ := hMul (hMul u.g X) (hConj u.g)
def spinFrame_tangent (u : SpinFrame) (X : DualHQ) : DualHQ :=
  ⟨spinFrame_act u X.val, spinFrame_act u X.d⟩

theorem spinFrame_id_act (X : HQ) : hEq (spinFrame_act spinFrame_id X) X :=
  hEq_trans (hMul_congr (hMul_one_left X) (hEq_refl (hConj hOne))) (hMul_one_right X)

theorem spinFrame_comp_act (v u : SpinFrame) (X : HQ) :
    hEq (spinFrame_act (spinFrame_comp v u) X) (spinFrame_act v (spinFrame_act u X)) :=
  have s1 := hMul_congr (hMul_assoc v.g u.g X) (hConj_mul v.g u.g)
  have s2 := hEq_symm (hMul_assoc (hMul v.g (hMul u.g X)) (hConj u.g) (hConj v.g))
  have s3 := hMul_congr (hMul_assoc v.g (hMul u.g X) (hConj u.g)) (hEq_refl (hConj v.g))
  hEq_trans s1 (hEq_trans s2 s3)

theorem spinFrame_dag_comp (v u : SpinFrame) :
    hEq (spinFrame_dag (spinFrame_comp v u)).g (spinFrame_comp (spinFrame_dag u) (spinFrame_dag v)).g :=
  hConj_mul v.g u.g

theorem spinFrame_dag_inv (u : SpinFrame) (X : HQ) :
    hEq (spinFrame_act (spinFrame_dag u) (spinFrame_act u X)) X :=
  have s1 := hEq_symm (spinFrame_comp_act (spinFrame_dag u) u X)
  have s2 : hEq (spinFrame_act (spinFrame_comp (spinFrame_dag u) u) X) (spinFrame_act spinFrame_id X) :=
    hMul_congr (hMul_congr (hConj_mul_unit u.g u.unit) (hEq_refl X))
               (hConj_congr (hConj_mul_unit u.g u.unit))
  hEq_trans s1 (hEq_trans s2 (spinFrame_id_act X))

-- CONTINUOUS `dt² = 0` TANGENT FUNCTOR CHAIN RULE (`T(v ∘ u) = T(v) ∘ T(u)`):
theorem tangent_functor_chain_rule (v u : SpinFrame) (X : DualHQ) :
    dualH_eq (spinFrame_tangent (spinFrame_comp v u) X)
             (spinFrame_tangent v (spinFrame_tangent u X)) :=
  PAnd.intro (spinFrame_comp_act v u X.val) (spinFrame_comp_act v u X.d)

-- ============================================================================
-- 3. Arbitrary-Length Loop Gauge Invariance = Natural Isomorphism (`GaugePath`)
-- ============================================================================

structure GaugeEdge (x y : SpinFrame) : Type where
  U : HQ
  U' : HQ
  naturality : hEq (hMul U' x.g) (hMul y.g U)

inductive GaugePath : SpinFrame → SpinFrame → Type where
  | nil : (x : SpinFrame) → GaugePath x x
  | cons : {x y z : SpinFrame} → GaugeEdge x y → GaugePath y z → GaugePath x z

def pathProdOrig : {x y : SpinFrame} → GaugePath x y → HQ
  | _, _, .nil _ => hOne
  | _, _, .cons e rest => hMul (pathProdOrig rest) e.U

def pathProdTrans : {x y : SpinFrame} → GaugePath x y → HQ
  | _, _, .nil _ => hOne
  | _, _, .cons e rest => hMul (pathProdTrans rest) e.U'

theorem naturality_path_transport :
    {x y : SpinFrame} → (P : GaugePath x y) →
    hEq (hMul (pathProdTrans P) x.g) (hMul y.g (pathProdOrig P))
  | x, _, .nil _ => hEq_trans (hMul_one_left x.g) (hEq_symm (hMul_one_right x.g))
  | x, z, .cons (y := y) e rest =>
    have ih := naturality_path_transport rest
    have s1 := hMul_assoc (pathProdTrans rest) e.U' x.g
    have s2 := hMul_congr (hEq_refl (pathProdTrans rest)) e.naturality
    have s3 := hEq_symm (hMul_assoc (pathProdTrans rest) y.g e.U)
    have s4 := hMul_congr ih (hEq_refl e.U)
    have s5 := hMul_assoc z.g (pathProdOrig rest) e.U
    hEq_trans s1 (hEq_trans s2 (hEq_trans s3 (hEq_trans s4 s5)))

theorem natural_iso_loop_conjugation {x : SpinFrame} (loop : GaugePath x x) :
    hEq (pathProdTrans loop) (hMul (hMul x.g (pathProdOrig loop)) (hConj x.g)) :=
  have s1 : hEq (pathProdTrans loop) (hMul (pathProdTrans loop) (hMul x.g (hConj x.g))) :=
    hEq_symm (hEq_trans (hMul_congr (hEq_refl _) (hUnit_mul_conj x.g x.unit)) (hMul_one_right _))
  have s2 := hEq_symm (hMul_assoc (pathProdTrans loop) x.g (hConj x.g))
  have s3 := hMul_congr (naturality_path_transport loop) (hEq_refl (hConj x.g))
  hEq_trans s1 (hEq_trans s2 s3)

theorem natural_iso_preserves_wilson_action {x : SpinFrame} (loop : GaugePath x x) :
    qEq (wilsonAction (pathProdTrans loop)) (wilsonAction (pathProdOrig loop)) :=
  have hRe := qEq_trans (hEq_w (natural_iso_loop_conjugation loop))
                        (hRe_conj_invariant x.g (pathProdOrig loop) x.unit)
  qSub_congr (qEq_refl qOne) hRe

-- ============================================================================
-- 4. Hurwitz-Prime Hecke Channels (`T₃`, `T₅`) & 1-Wire Spin Exchange Category
-- ============================================================================

def posTwelfth : PosQ := ⟨.zero, .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ n1)))))))))⟩
def posFifteenth : PosQ := ⟨.zero, .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ n1))))))))))))⟩
def posThirtieth : PosQ := posMul posHalf posFifteenth
def posFortyFifth : PosQ := posMul posThird posFifteenth
def posFifteen : PosQ := posMul posThree posFive
def posEightFifteenths : PosQ := posMul posEight posFifteenth
def posSevenFifteenths : PosQ := posMul posSeven posFifteenth

def qThird : Q := qOfPos posThird
def qNegThird : Q := qNeg qThird
def qTwelfth : Q := qOfPos posTwelfth
def qFifteenth : Q := qOfPos posFifteenth
def qNegFifteenth : Q := qNeg qFifteenth
def qThirtieth : Q := qOfPos posThirtieth
def qFortyFifth : Q := qOfPos posFortyFifth

theorem qMul_twelfth_twelve : qEq (qMul qTwelfth (qOfN n12)) qOne := .refl
theorem qMul_twelfth_negFour : qEq (qMul qTwelfth qNegFour) qNegThird := .refl
theorem qMul_thirtieth_thirty : qEq (qMul qThirtieth (qOfN n30)) qOne := .refl
theorem qMul_thirtieth_negTwo : qEq (qMul qThirtieth qNegTwo) qNegFifteenth := .refl
theorem qMul_negThird_negFifteenth : qEq (qMul qNegThird qNegFifteenth) qFortyFifth := .refl
theorem qMul_fifteen_fifteenth : qEq (qMul (qOfPos posFifteen) qFifteenth) qOne := .refl

def conjBy (p v : HQ) : HQ := hMul (hMul p v) (hConj p)

theorem conjBy_congr {p v v' : HQ} (hv : hEq v v') : hEq (conjBy p v) (conjBy p v') :=
  hMul_congr (hMul_congr (hEq_refl p) hv) (hEq_refl (hConj p))

theorem conjBy_add (p a b : HQ) : hEq (conjBy p (hAdd a b)) (hAdd (conjBy p a) (conjBy p b)) :=
  hEq_trans (hMul_congr (hMul_add_right p a b) (hEq_refl (hConj p)))
            (hMul_add_left (hMul p a) (hMul p b) (hConj p))

theorem conjBy_scale (p : HQ) (s : Q) (v : HQ) : hEq (conjBy p (hScale s v)) (hScale s (conjBy p v)) :=
  hEq_trans (hMul_congr (hMul_scale_right s p v) (hEq_refl (hConj p)))
            (hMul_scale_left s (hMul p v) (hConj p))

def pureBasisDecomp (v : HQ) : HQ :=
  hAdd (hScale v.x hI) (hAdd (hScale v.y hJ) (hScale v.z hK))

theorem pureBasisDecomp_eq (v : HQ) (hPure : IsPureSpin v) : hEq (pureBasisDecomp v) v :=
  have hw : qEq (pureBasisDecomp v).w v.w :=
    have h0 : qEq (pureBasisDecomp v).w qZero :=
      qEq_trans (qAdd_congr (qMul_zero_right v.x)
                  (qEq_trans (qAdd_congr (qMul_zero_right v.y) (qMul_zero_right v.z)) (qAdd_zero_right qZero)))
                (qAdd_zero_right qZero)
    qEq_trans h0 (qEq_symm hPure)
  have hx : qEq (pureBasisDecomp v).x v.x :=
    qEq_trans (qAdd_congr (qMul_one_right v.x)
                (qEq_trans (qAdd_congr (qMul_zero_right v.y) (qMul_zero_right v.z)) (qAdd_zero_right qZero)))
              (qAdd_zero_right v.x)
  have hy : qEq (pureBasisDecomp v).y v.y :=
    qEq_trans (qAdd_congr (qMul_zero_right v.x)
                (qEq_trans (qAdd_congr (qMul_one_right v.y) (qMul_zero_right v.z)) (qAdd_zero_right v.y)))
              (qAdd_zero_left v.y)
  have hz : qEq (pureBasisDecomp v).z v.z :=
    qEq_trans (qAdd_congr (qMul_zero_right v.x)
                (qEq_trans (qAdd_congr (qMul_zero_right v.y) (qMul_one_right v.z)) (qAdd_zero_left v.z)))
              (qAdd_zero_left v.z)
  PAnd.intro hw (PAnd.intro hx (PAnd.intro hy hz))

theorem linear_pure_spin_lift (F : HQ → HQ) (c : Q)
    (hCongr : ∀ {a b : HQ}, hEq a b → hEq (F a) (F b))
    (hAddF : ∀ a b : HQ, hEq (F (hAdd a b)) (hAdd (F a) (F b)))
    (hScaleF : ∀ (s : Q) (v : HQ), hEq (F (hScale s v)) (hScale s (F v)))
    (hI_eq : hEq (F hI) (hScale c hI))
    (hJ_eq : hEq (F hJ) (hScale c hJ))
    (hK_eq : hEq (F hK) (hScale c hK))
    (v : HQ) (hPure : IsPureSpin v) :
    hEq (F v) (hScale c v) :=
  have liftE : ∀ (s : Q) (e : HQ), hEq (F e) (hScale c e) → hEq (F (hScale s e)) (hScale c (hScale s e)) :=
    fun s e he =>
      hEq_trans (hScaleF s e)
        (hEq_trans (hScale_congr (qEq_refl s) he)
          (hEq_trans (hScale_scale s c e)
            (hEq_trans (hScale_congr (qMul_comm s c) (hEq_refl e)) (hEq_symm (hScale_scale c s e)))))
  have hD1 : hEq (F (pureBasisDecomp v)) (hScale c (pureBasisDecomp v)) :=
    have s1 := hAddF (hScale v.x hI) (hAdd (hScale v.y hJ) (hScale v.z hK))
    have s2 := hAdd_congr (liftE v.x hI hI_eq)
                 (hEq_trans (hAddF (hScale v.y hJ) (hScale v.z hK))
                   (hAdd_congr (liftE v.y hJ hJ_eq) (liftE v.z hK hK_eq)))
    have s3 := hEq_trans (hAdd_congr (hEq_refl _) (hEq_symm (hScale_add c (hScale v.y hJ) (hScale v.z hK))))
                 (hEq_symm (hScale_add c (hScale v.x hI) (hAdd (hScale v.y hJ) (hScale v.z hK))))
    hEq_trans s1 (hEq_trans s2 s3)
  hEq_trans (hCongr (hEq_symm (pureBasisDecomp_eq v hPure)))
    (hEq_trans hD1 (hScale_congr (qEq_refl c) (pureBasisDecomp_eq v hPure)))

-- Exact `p = 3` Tetrahedral Hurwitz-Prime Hecke Channel (`T₃(v) = (-1/3) · v`):
def hecke3Sum (v : HQ) : HQ :=
  hAdd (hAdd (conjBy alpha1 v) (conjBy alpha2 v))
       (hAdd (conjBy alpha3 v) (conjBy alpha4 v))

def hecke3 (v : HQ) : HQ := hScale qTwelfth (hecke3Sum v)

theorem hecke3Sum_congr {a b : HQ} (h : hEq a b) : hEq (hecke3Sum a) (hecke3Sum b) :=
  hAdd_congr (hAdd_congr (conjBy_congr h) (conjBy_congr h))
             (hAdd_congr (conjBy_congr h) (conjBy_congr h))

theorem hecke3Sum_add (a b : HQ) : hEq (hecke3Sum (hAdd a b)) (hAdd (hecke3Sum a) (hecke3Sum b)) :=
  have s1 := hAdd_congr (hAdd_congr (conjBy_add alpha1 a b) (conjBy_add alpha2 a b))
                        (hAdd_congr (conjBy_add alpha3 a b) (conjBy_add alpha4 a b))
  have s2 := hAdd_congr (hAdd4 (conjBy alpha1 a) (conjBy alpha1 b) (conjBy alpha2 a) (conjBy alpha2 b))
                        (hAdd4 (conjBy alpha3 a) (conjBy alpha3 b) (conjBy alpha4 a) (conjBy alpha4 b))
  hEq_trans s1 (hEq_trans s2 (hAdd4 _ _ _ _))

theorem hecke3Sum_scale (s : Q) (v : HQ) : hEq (hecke3Sum (hScale s v)) (hScale s (hecke3Sum v)) :=
  have s1 := hAdd_congr (hAdd_congr (conjBy_scale alpha1 s v) (conjBy_scale alpha2 s v))
                        (hAdd_congr (conjBy_scale alpha3 s v) (conjBy_scale alpha4 s v))
  have s2 := hAdd_congr (hEq_symm (hScale_add s (conjBy alpha1 v) (conjBy alpha2 v)))
                        (hEq_symm (hScale_add s (conjBy alpha3 v) (conjBy alpha4 v)))
  hEq_trans s1 (hEq_trans s2 (hEq_symm (hScale_add s _ _)))

theorem hecke3Sum_one : hEq (hecke3Sum hOne) (hScale (qOfN n12) hOne) :=
  PAnd.intro .refl (PAnd.intro .refl (PAnd.intro .refl .refl))
theorem hecke3Sum_I : hEq (hecke3Sum hI) (hScale qNegFour hI) :=
  PAnd.intro .refl (PAnd.intro .refl (PAnd.intro .refl .refl))
theorem hecke3Sum_J : hEq (hecke3Sum hJ) (hScale qNegFour hJ) :=
  PAnd.intro .refl (PAnd.intro .refl (PAnd.intro .refl .refl))
theorem hecke3Sum_K : hEq (hecke3Sum hK) (hScale qNegFour hK) :=
  PAnd.intro .refl (PAnd.intro .refl (PAnd.intro .refl .refl))

theorem hecke3_preserves_scalar : hEq (hecke3 hOne) hOne :=
  hEq_trans (hScale_congr (qEq_refl qTwelfth) hecke3Sum_one)
    (hEq_trans (hScale_scale qTwelfth (qOfN n12) hOne)
      (hEq_trans (hScale_congr qMul_twelfth_twelve (hEq_refl hOne)) (hScale_one_id hOne)))

theorem hecke3_contracts_pure_spin (v : HQ) (hPure : IsPureSpin v) :
    hEq (hecke3 v) (hScale qNegThird v) :=
  have hSum : hEq (hecke3Sum v) (hScale qNegFour v) :=
    linear_pure_spin_lift hecke3Sum qNegFour
      (fun h => hecke3Sum_congr h) hecke3Sum_add hecke3Sum_scale
      hecke3Sum_I hecke3Sum_J hecke3Sum_K v hPure
  hEq_trans (hScale_congr (qEq_refl qTwelfth) hSum)
    (hEq_trans (hScale_scale qTwelfth qNegFour v)
               (hScale_congr qMul_twelfth_negFour (hEq_refl v)))

-- Exact `p = 5` Octahedral LPS Hurwitz-Prime Hecke Channel (`T₅(v) = (-1/15) · v`):
def hecke5Sum (v : HQ) : HQ :=
  hAdd (hAdd (conjBy beta1 v) (conjBy beta2 v))
       (hAdd (hAdd (conjBy beta3 v) (conjBy beta4 v))
             (hAdd (conjBy beta5 v) (conjBy beta6 v)))

def hecke5 (v : HQ) : HQ := hScale qThirtieth (hecke5Sum v)

theorem hecke5Sum_congr {a b : HQ} (h : hEq a b) : hEq (hecke5Sum a) (hecke5Sum b) :=
  hAdd_congr (hAdd_congr (conjBy_congr h) (conjBy_congr h))
             (hAdd_congr (hAdd_congr (conjBy_congr h) (conjBy_congr h))
                         (hAdd_congr (conjBy_congr h) (conjBy_congr h)))

theorem hecke5Sum_add (a b : HQ) : hEq (hecke5Sum (hAdd a b)) (hAdd (hecke5Sum a) (hecke5Sum b)) :=
  have p12 := hEq_trans (hAdd_congr (conjBy_add beta1 a b) (conjBy_add beta2 a b)) (hAdd4 _ _ _ _)
  have p34 := hEq_trans (hAdd_congr (conjBy_add beta3 a b) (conjBy_add beta4 a b)) (hAdd4 _ _ _ _)
  have p56 := hEq_trans (hAdd_congr (conjBy_add beta5 a b) (conjBy_add beta6 a b)) (hAdd4 _ _ _ _)
  have p36 := hEq_trans (hAdd_congr p34 p56) (hAdd4 _ _ _ _)
  hEq_trans (hAdd_congr p12 p36) (hAdd4 _ _ _ _)

theorem hecke5Sum_scale (s : Q) (v : HQ) : hEq (hecke5Sum (hScale s v)) (hScale s (hecke5Sum v)) :=
  have p12 := hEq_trans (hAdd_congr (conjBy_scale beta1 s v) (conjBy_scale beta2 s v)) (hEq_symm (hScale_add s _ _))
  have p34 := hEq_trans (hAdd_congr (conjBy_scale beta3 s v) (conjBy_scale beta4 s v)) (hEq_symm (hScale_add s _ _))
  have p56 := hEq_trans (hAdd_congr (conjBy_scale beta5 s v) (conjBy_scale beta6 s v)) (hEq_symm (hScale_add s _ _))
  have p36 := hEq_trans (hAdd_congr p34 p56) (hEq_symm (hScale_add s _ _))
  hEq_trans (hAdd_congr p12 p36) (hEq_symm (hScale_add s _ _))

theorem hecke5Sum_one : hEq (hecke5Sum hOne) (hScale (qOfN n30) hOne) :=
  PAnd.intro .refl (PAnd.intro .refl (PAnd.intro .refl .refl))
theorem hecke5Sum_I : hEq (hecke5Sum hI) (hScale qNegTwo hI) :=
  PAnd.intro .refl (PAnd.intro .refl (PAnd.intro .refl .refl))
theorem hecke5Sum_J : hEq (hecke5Sum hJ) (hScale qNegTwo hJ) :=
  PAnd.intro .refl (PAnd.intro .refl (PAnd.intro .refl .refl))
theorem hecke5Sum_K : hEq (hecke5Sum hK) (hScale qNegTwo hK) :=
  PAnd.intro .refl (PAnd.intro .refl (PAnd.intro .refl .refl))

theorem hecke5_preserves_scalar : hEq (hecke5 hOne) hOne :=
  hEq_trans (hScale_congr (qEq_refl qThirtieth) hecke5Sum_one)
    (hEq_trans (hScale_scale qThirtieth (qOfN n30) hOne)
      (hEq_trans (hScale_congr qMul_thirtieth_thirty (hEq_refl hOne)) (hScale_one_id hOne)))

theorem hecke5_contracts_pure_spin (v : HQ) (hPure : IsPureSpin v) :
    hEq (hecke5 v) (hScale qNegFifteenth v) :=
  have hSum : hEq (hecke5Sum v) (hScale qNegTwo v) :=
    linear_pure_spin_lift hecke5Sum qNegTwo
      (fun h => hecke5Sum_congr h) hecke5Sum_add hecke5Sum_scale
      hecke5Sum_I hecke5Sum_J hecke5Sum_K v hPure
  hEq_trans (hScale_congr (qEq_refl qThirtieth) hSum)
    (hEq_trans (hScale_scale qThirtieth qNegTwo v)
               (hScale_congr qMul_thirtieth_negTwo (hEq_refl v)))

-- Hecke Commutativity from Non-Commuting Hurwitz Primes (`T₃ ∘ T₅ = T₅ ∘ T₃ = +(1/45) · id`):
theorem hecke3_hecke5_commute (v : HQ) (hPure : IsPureSpin v) :
    PAnd (hEq (hecke3 (hecke5 v)) (hScale qFortyFifth v))
         (hEq (hecke5 (hecke3 v)) (hScale qFortyFifth v)) :=
  have h5Pure : IsPureSpin (hecke5 v) :=
    match hecke5_contracts_pure_spin v hPure with
    | .intro hw _ => qEq_trans hw (qEq_trans (qMul_congr (qEq_refl qNegFifteenth) hPure) (qMul_zero_right qNegFifteenth))
  have h3Pure : IsPureSpin (hecke3 v) :=
    match hecke3_contracts_pure_spin v hPure with
    | .intro hw _ => qEq_trans hw (qEq_trans (qMul_congr (qEq_refl qNegThird) hPure) (qMul_zero_right qNegThird))
  have h35 : hEq (hecke3 (hecke5 v)) (hScale qFortyFifth v) :=
    hEq_trans (hecke3_contracts_pure_spin (hecke5 v) h5Pure)
      (hEq_trans (hScale_congr (qEq_refl qNegThird) (hecke5_contracts_pure_spin v hPure))
        (hEq_trans (hScale_scale qNegThird qNegFifteenth v)
                   (hScale_congr qMul_negThird_negFifteenth (hEq_refl v))))
  have h53 : hEq (hecke5 (hecke3 v)) (hScale qFortyFifth v) :=
    hEq_trans (hecke5_contracts_pure_spin (hecke3 v) h3Pure)
      (hEq_trans (hScale_congr (qEq_refl qNegFifteenth) (hecke3_contracts_pure_spin v hPure))
        (hEq_trans (hScale_scale qNegFifteenth qNegThird v)
          (hScale_congr (qEq_trans (qMul_comm qNegFifteenth qNegThird) qMul_negThird_negFifteenth) (hEq_refl v))))
  PAnd.intro h35 h53

-- Exact Spin Contraction Channels (`r ↦ c·r`) & Exact Hecke Erasure Conservation:
structure SpinContraction : Type where
  wPlus : PosQ
  wMinus : PosQ
  wSum_one : qEq (qAdd (qOfPos wPlus) (qOfPos wMinus)) qOne
  c : Q
  c_eq : qEq c (qSub (qOfPos wPlus) (qOfPos wMinus))
  c_nonneg : qNonneg c

def applyContraction (C : SpinContraction) (s : SpinState) : SpinState :=
  let newP := posAdd (posMul C.wPlus s.pPlus) (posMul C.wMinus s.pMinus)
  let newM := posAdd (posMul C.wMinus s.pPlus) (posMul C.wPlus s.pMinus)
  have pullH : ∀ a b : Q, qEq (qMul a (qMul qHalf b)) (qMul qHalf (qMul a b)) := fun a b =>
    qEq_trans (qEq_symm (qMul_assoc a qHalf b))
      (qEq_trans (qMul_congr (qMul_comm a qHalf) (qEq_refl b)) (qMul_assoc qHalf a b))
  have hNewP : qEq (qOfPos newP) (qMul qHalf (qAdd qOne (qMul C.c s.r))) :=
    have e1 := qEq_trans (qOfPos_add _ _)
      (qAdd_congr (qEq_trans (qOfPos_mul _ _) (qMul_congr (qEq_refl _) s.pPlus_eq))
                  (qEq_trans (qOfPos_mul _ _) (qMul_congr (qEq_refl _) s.pMinus_eq)))
    have e2 := qEq_trans (qAdd_congr (pullH _ _) (pullH _ _)) (qEq_symm (qMul_add qHalf _ _))
    have eInner : qEq (qAdd (qMul (qOfPos C.wPlus) (qAdd qOne s.r))
                            (qMul (qOfPos C.wMinus) (qSub qOne s.r)))
                      (qAdd qOne (qMul C.c s.r)) :=
      have t1 := qAdd_congr (qEq_trans (qMul_add _ qOne s.r) (qAdd_congr (qMul_one_right _) (qEq_refl _)))
                            (qEq_trans (qMul_sub _ qOne s.r) (qSub_congr (qMul_one_right _) (qEq_refl _)))
      have t2 := qAdd4 (qOfPos C.wPlus) (qMul (qOfPos C.wPlus) s.r) (qOfPos C.wMinus) (qNeg (qMul (qOfPos C.wMinus) s.r))
      have t3 : qEq (qSub (qMul (qOfPos C.wPlus) s.r) (qMul (qOfPos C.wMinus) s.r)) (qMul C.c s.r) :=
        qEq_trans (qEq_symm (qSub_mul_r (qOfPos C.wPlus) (qOfPos C.wMinus) s.r))
                  (qMul_congr (qEq_symm C.c_eq) (qEq_refl s.r))
      qEq_trans t1 (qEq_trans t2 (qAdd_congr C.wSum_one t3))
    qEq_trans e1 (qEq_trans e2 (qMul_congr (qEq_refl qHalf) eInner))
  have hNewM : qEq (qOfPos newM) (qMul qHalf (qSub qOne (qMul C.c s.r))) :=
    have e1 := qEq_trans (qOfPos_add _ _)
      (qAdd_congr (qEq_trans (qOfPos_mul _ _) (qMul_congr (qEq_refl _) s.pPlus_eq))
                  (qEq_trans (qOfPos_mul _ _) (qMul_congr (qEq_refl _) s.pMinus_eq)))
    have e2 := qEq_trans (qAdd_congr (pullH _ _) (pullH _ _)) (qEq_symm (qMul_add qHalf _ _))
    have eInner : qEq (qAdd (qMul (qOfPos C.wMinus) (qAdd qOne s.r))
                            (qMul (qOfPos C.wPlus) (qSub qOne s.r)))
                      (qSub qOne (qMul C.c s.r)) :=
      have t1 := qAdd_congr (qEq_trans (qMul_add _ qOne s.r) (qAdd_congr (qMul_one_right _) (qEq_refl _)))
                            (qEq_trans (qMul_sub _ qOne s.r) (qSub_congr (qMul_one_right _) (qEq_refl _)))
      have t2 := qAdd4 (qOfPos C.wMinus) (qMul (qOfPos C.wMinus) s.r) (qOfPos C.wPlus) (qNeg (qMul (qOfPos C.wPlus) s.r))
      have t3 : qEq (qSub (qMul (qOfPos C.wMinus) s.r) (qMul (qOfPos C.wPlus) s.r)) (qNeg (qMul C.c s.r)) :=
        have hFlip : qEq (qSub (qMul (qOfPos C.wMinus) s.r) (qMul (qOfPos C.wPlus) s.r))
                         (qNeg (qSub (qMul (qOfPos C.wPlus) s.r) (qMul (qOfPos C.wMinus) s.r))) :=
          qEq_symm (qEq_trans (qNeg_add (qMul (qOfPos C.wPlus) s.r) (qNeg (qMul (qOfPos C.wMinus) s.r)))
            (qEq_trans (qAdd_congr (qEq_refl _) (qNeg_neg _)) (qAdd_comm _ _)))
        have hCR : qEq (qSub (qMul (qOfPos C.wPlus) s.r) (qMul (qOfPos C.wMinus) s.r)) (qMul C.c s.r) :=
          qEq_trans (qEq_symm (qSub_mul_r (qOfPos C.wPlus) (qOfPos C.wMinus) s.r))
                    (qMul_congr (qEq_symm C.c_eq) (qEq_refl s.r))
        qEq_trans hFlip (qNeg_congr hCR)
      qEq_trans t1 (qEq_trans t2 (qAdd_congr (qEq_trans (qAdd_comm _ _) C.wSum_one) t3))
    qEq_trans e1 (qEq_trans e2 (qMul_congr (qEq_refl qHalf) eInner))
  { axis := hNeg s.axis
    axis_pure := hNeg_pure s.axis s.axis_pure
    axis_unit := qEq_trans (hNormSq_neg s.axis) s.axis_unit
    r := qMul C.c s.r
    r_nonneg := qLe_trans (qLe_of_eq (qEq_symm (qMul_zero_left s.r))) (qLe_mul_nonneg C.c_nonneg s.r_nonneg)
    pPlus := newP
    pMinus := newM
    pPlus_eq := hNewP
    pMinus_eq := hNewM }

def contractionErased (L : LogSystem) (C : SpinContraction) (s : SpinState) : Q :=
  qAdd (erasedInfo L (posMul C.wPlus s.pPlus) (posMul C.wPlus posHalf)
                     (posMul C.wMinus s.pMinus) (posMul C.wMinus posHalf))
       (erasedInfo L (posMul C.wMinus s.pPlus) (posMul C.wMinus posHalf)
                     (posMul C.wPlus s.pMinus) (posMul C.wPlus posHalf))

theorem posAdd_weights_mul (C : SpinContraction) (h : PosQ) :
    posEq (posAdd (posMul C.wPlus h) (posMul C.wMinus h)) h :=
  have hQ : qEq (qOfPos (posAdd (posMul C.wPlus h) (posMul C.wMinus h))) (qOfPos h) :=
    qEq_trans (qOfPos_add _ _)
      (qEq_trans (qAdd_congr (qOfPos_mul C.wPlus h) (qOfPos_mul C.wMinus h))
        (qEq_trans (qEq_symm (qAdd_mul_r (qOfPos C.wPlus) (qOfPos C.wMinus) (qOfPos h)))
          (qEq_trans (qMul_congr C.wSum_one (qEq_refl (qOfPos h))) (qMul_one_left (qOfPos h)))))
  posEq_of_qEq hQ

theorem hecke_erasure_exact_balance
    (L : LogSystem) (C : SpinContraction) (s : SpinState) :
    qEq (spinNegentropy L s)
        (qAdd (spinNegentropy L (applyContraction C s)) (contractionErased L C s)) :=
  let a1 := posMul C.wPlus s.pPlus;   let b1 := posMul C.wPlus posHalf
  let a2 := posMul C.wMinus s.pMinus; let b2 := posMul C.wMinus posHalf
  let a3 := posMul C.wMinus s.pPlus;  let b3 := posMul C.wMinus posHalf
  let a4 := posMul C.wPlus s.pMinus;  let b4 := posMul C.wPlus posHalf
  have splitSlot : ∀ p : PosQ,
      qEq (klTerm L p posHalf)
          (qAdd (klTerm L (posMul C.wPlus p) (posMul C.wPlus posHalf))
                (klTerm L (posMul C.wMinus p) (posMul C.wMinus posHalf))) := fun p =>
    qEq_symm
      (qEq_trans (qAdd_congr (klTerm_scale L C.wPlus p posHalf) (klTerm_scale L C.wMinus p posHalf))
        (qEq_trans (qEq_symm (qAdd_mul_r (qOfPos C.wPlus) (qOfPos C.wMinus) (klTerm L p posHalf)))
          (qEq_trans (qMul_congr C.wSum_one (qEq_refl _)) (qMul_one_left _))))
  have hSplit : qEq (spinNegentropy L s)
                    (qAdd (qAdd (klTerm L a1 b1) (klTerm L a2 b2))
                          (qAdd (klTerm L a3 b3) (klTerm L a4 b4))) :=
    have hI0 : qEq (spinNegentropy L s) (qAdd (klTerm L s.pPlus posHalf) (klTerm L s.pMinus posHalf)) :=
      qAdd_congr (qEq_refl _) (qAdd_zero_right _)
    have h1 := qAdd_congr (splitSlot s.pPlus) (qEq_trans (splitSlot s.pMinus) (qAdd_comm _ _))
    qEq_trans hI0 (qEq_trans h1 (qAdd4 _ _ _ _))
  have hM1 := exact_erasure_balance L a1 b1 a2 b2
  have hM2 := exact_erasure_balance L a3 b3 a4 b4
  have eB12 : posEq (posAdd b1 b2) posHalf := posAdd_weights_mul C posHalf
  have eB34 : posEq (posAdd b3 b4) posHalf :=
    have hSwap : qEq (qOfPos (posAdd b3 b4)) (qOfPos (posAdd b1 b2)) :=
      qEq_trans (qOfPos_add b3 b4)
        (qEq_trans (qAdd_comm (qOfPos b3) (qOfPos b4)) (qEq_symm (qOfPos_add b1 b2)))
    nLe_antisymm
      (posLe_trans (posLe_of_eq (posEq_of_qEq hSwap)) (posLe_of_eq eB12))
      (posLe_trans (posLe_of_eq (posEq_symm eB12)) (posLe_of_eq (posEq_symm (posEq_of_qEq hSwap))))
  have klRefEq : ∀ (p q1 q2 : PosQ), posEq q1 q2 → qEq (klTerm L p q1) (klTerm L p q2) := fun p q1 q2 hq =>
    have hInv : posEq (posInv q1) (posInv q2) :=
      (nMul_comm q1.den q2.num).trans (hq.symm.trans (nMul_comm q1.num q2.den))
    have hDiv : posEq (posDiv p q1) (posDiv p q2) :=
      nLe_antisymm
        (posLe_mul_le (posLe_refl p) (posLe_of_eq hInv))
        (posLe_mul_le (posLe_refl p) (posLe_of_eq (posEq_symm hInv)))
    qMul_congr (qEq_refl (qOfPos p)) (L.ln_congr hDiv)
  have hCoarse : qEq (qAdd (klTerm L (posAdd a1 a2) (posAdd b1 b2))
                           (klTerm L (posAdd a3 a4) (posAdd b3 b4)))
                     (spinNegentropy L (applyContraction C s)) :=
    qEq_trans (qAdd_congr (klRefEq _ _ _ eB12) (klRefEq _ _ _ eB34))
              (qEq_symm (qAdd_congr (qEq_refl _) (qAdd_zero_right _)))
  qEq_trans hSplit
    (qEq_trans (qAdd_congr hM1 hM2)
      (qEq_trans (qAdd4 _ _ _ _) (qAdd_congr hCoarse (qEq_refl (contractionErased L C s)))))

theorem hecke_strict_entropy_drop
    (L : LogSystem) (C : SpinContraction) (s : SpinState) (hOrd : qPos s.r) :
    qLt (spinNegentropy L (applyContraction C s)) (spinNegentropy L s) :=
  let a1 := posMul C.wPlus s.pPlus;   let b1 := posMul C.wPlus posHalf
  let a2 := posMul C.wMinus s.pMinus; let b2 := posMul C.wMinus posHalf
  let a3 := posMul C.wMinus s.pPlus;  let b3 := posMul C.wMinus posHalf
  let a4 := posMul C.wPlus s.pMinus;  let b4 := posMul C.wPlus posHalf
  have hNePM : PNot (posEq s.pPlus s.pMinus) := fun hEq =>
    have hR0 : qEq s.r qZero :=
      qEq_trans (qEq_symm (spin_eigen_diff s))
        (qEq_trans (qSub_congr (qEq_of_posEq hEq) (qEq_refl _)) (qAdd_neg_self (qOfPos s.pMinus)))
    qLt_not_le hOrd (qLe_of_eq hR0)
  have hDiff1 : PNot (posEq (posMul a1 b2) (posMul a2 b1)) := fun hEq =>
    have rearr : ∀ w1 w2 p : PosQ,
        qEq (qOfPos (posMul (posMul w1 p) (posMul w2 posHalf)))
            (qMul (qOfPos (posMul (posMul w1 w2) posHalf)) (qOfPos p)) := fun w1 w2 p =>
      have h1 := qEq_trans (qOfPos_mul _ _) (qMul_congr (qOfPos_mul w1 p) (qOfPos_mul w2 posHalf))
      have h2 := qMul_congr (qEq_trans (qOfPos_mul _ _) (qMul_congr (qOfPos_mul w1 w2) (qEq_refl _))) (qEq_refl _)
      have hAlg : qEq (qMul (qMul (qOfPos w1) (qOfPos p)) (qMul (qOfPos w2) qHalf))
                      (qMul (qMul (qMul (qOfPos w1) (qOfPos w2)) qHalf) (qOfPos p)) :=
        qEq_trans (qMul_assoc (qOfPos w1) (qOfPos p) (qMul (qOfPos w2) qHalf))
          (qEq_trans (qMul_congr (qEq_refl (qOfPos w1)) (qMul_comm (qOfPos p) (qMul (qOfPos w2) qHalf)))
            (qEq_trans (qEq_symm (qMul_assoc (qOfPos w1) (qMul (qOfPos w2) qHalf) (qOfPos p)))
              (qMul_congr (qEq_symm (qMul_assoc (qOfPos w1) (qOfPos w2) qHalf)) (qEq_refl (qOfPos p)))))
      qEq_trans h1 (qEq_trans hAlg (qEq_symm h2))
    have swapW : qEq (qOfPos (posMul (posMul C.wMinus C.wPlus) posHalf))
                     (qOfPos (posMul (posMul C.wPlus C.wMinus) posHalf)) :=
      qEq_of_posEq (nLe_antisymm
        (posLe_mul_le (posLe_of_eq (posMul_comm C.wMinus C.wPlus)) (posLe_refl posHalf))
        (posLe_mul_le (posLe_of_eq (posMul_comm C.wPlus C.wMinus)) (posLe_refl posHalf)))
    have hQ : qEq (qMul (qOfPos (posMul (posMul C.wPlus C.wMinus) posHalf)) (qOfPos s.pPlus))
                  (qMul (qOfPos (posMul (posMul C.wPlus C.wMinus) posHalf)) (qOfPos s.pMinus)) :=
      qEq_trans (qEq_symm (rearr C.wPlus C.wMinus s.pPlus))
        (qEq_trans (qEq_of_posEq hEq)
          (qEq_trans (rearr C.wMinus C.wPlus s.pMinus) (qMul_congr swapW (qEq_refl _))))
    let K := posMul (posMul C.wPlus C.wMinus) posHalf
    have hDiff0 : qEq (qMul (qOfPos K) (qSub (qOfPos s.pPlus) (qOfPos s.pMinus))) qZero :=
      qEq_trans (qMul_sub (qOfPos K) _ _) (qEq_trans (qSub_congr hQ (qEq_refl _)) (qAdd_neg_self _))
    have hSub0 := qMul_pos_eq_zero (qPos_ofPos K) hDiff0
    have hEqQ : qEq (qOfPos s.pPlus) (qOfPos s.pMinus) :=
      qEq_trans (qEq_symm (qSub_add_cancel (qOfPos s.pPlus) (qOfPos s.pMinus)))
        (qEq_trans (qAdd_congr hSub0 (qEq_refl _)) (qAdd_zero_left _))
    hNePM (posEq_of_qEq hEqQ)
  have hPos1 : qPos (erasedInfo L a1 b1 a2 b2) := strict_erasure_positive L a1 b1 a2 b2 hDiff1
  have hNonneg2 : qNonneg (erasedInfo L a3 b3 a4 b4) := erasedInfo_nonneg L a3 b3 a4 b4
  have hPosTot : qPos (contractionErased L C s) :=
    have hLe : qLe (erasedInfo L a1 b1 a2 b2) (contractionErased L C s) :=
      qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero_right _))) (qLe_add_le (qLe_refl _) hNonneg2)
    match qTri qZero (contractionErased L C s) with
    | .inl hlt => hlt
    | .inr (.inl heq) => PFalse.elim (qLt_not_le hPos1 (qLe_trans hLe (qLe_of_eq (qEq_symm heq))))
    | .inr (.inr hgt) =>
      have hT0 : qLe (contractionErased L C s) qZero :=
        match hgt with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)
      PFalse.elim (qLt_not_le hPos1 (qLe_trans hLe hT0))
  qLt_rw (qEq_refl _) (qEq_symm (hecke_erasure_exact_balance L C s)) (qLt_add_pos_right hPosTot)

theorem hecke_no_undo_after_erasure
    (L : LogSystem) (C : SpinContraction) (s : SpinState) (klRecovered : Q)
    (hOrd : qPos s.r) (hDPI : qLe klRecovered (spinNegentropy L (applyContraction C s))) :
    PNot (qEq klRecovered (spinNegentropy L s)) :=
  fun hRestored =>
    qLt_not_le (hecke_strict_entropy_drop L C s hOrd)
      (qLe_trans (qLe_of_eq (qEq_symm hRestored)) hDPI)

def hecke3Contraction : SpinContraction :=
  { wPlus := posTwoThirds
    wMinus := posThird
    wSum_one := .refl
    c := qThird
    c_eq := .refl
    c_nonneg := qNonneg_ofPos posThird }

def hecke5Contraction : SpinContraction :=
  have hSum : qEq (qAdd (qOfPos posEightFifteenths) (qOfPos posSevenFifteenths)) qOne :=
    have e87 : qEq (qAdd (qOfPos posEight) (qOfPos posSeven)) (qOfPos posFifteen) := .refl
    qEq_trans (qAdd_congr (qOfPos_mul posEight posFifteenth) (qOfPos_mul posSeven posFifteenth))
      (qEq_trans (qEq_symm (qAdd_mul_r (qOfPos posEight) (qOfPos posSeven) qFifteenth))
        (qEq_trans (qMul_congr e87 (qEq_refl qFifteenth)) qMul_fifteen_fifteenth))
  have hDiff : qEq qFifteenth (qSub (qOfPos posEightFifteenths) (qOfPos posSevenFifteenths)) :=
    have e8m7 : qEq (qSub (qOfPos posEight) (qOfPos posSeven)) qOne := .refl
    qEq_symm
      (qEq_trans (qSub_congr (qOfPos_mul posEight posFifteenth) (qOfPos_mul posSeven posFifteenth))
        (qEq_trans (qEq_symm (qSub_mul_r (qOfPos posEight) (qOfPos posSeven) qFifteenth))
          (qEq_trans (qMul_congr e8m7 (qEq_refl qFifteenth)) (qMul_one_left qFifteenth))))
  { wPlus := posEightFifteenths
    wMinus := posSevenFifteenths
    wSum_one := hSum
    c := qFifteenth
    c_eq := hDiff
    c_nonneg := qNonneg_ofPos posFifteenth }

theorem hecke3_strict_entropy_drop (L : LogSystem) (s : SpinState) (hOrd : qPos s.r) :
    qLt (spinNegentropy L (applyContraction hecke3Contraction s)) (spinNegentropy L s) :=
  hecke_strict_entropy_drop L hecke3Contraction s hOrd

theorem hecke5_strict_entropy_drop (L : LogSystem) (s : SpinState) (hOrd : qPos s.r) :
    qLt (spinNegentropy L (applyContraction hecke5Contraction s)) (spinNegentropy L s) :=
  hecke_strict_entropy_drop L hecke5Contraction s hOrd

-- Concrete 1-Wire Spin Equidynamics Category (`spinExchCat` — Unifies Lossless + Lossy!):
structure SpinMorph (L : LogSystem) : Type where
  run : SpinState → SpinState
  decreases : (s : SpinState) → qLe (spinNegentropy L (run s)) (spinNegentropy L s)

def spinExchCat (L : LogSystem) : EquiCat :=
  { Obj := OneObj
    State := fun _ => SpinState
    phi := fun s => spinNegentropy L s
    phi_nonneg := fun s => spin_negentropy_nonneg L s
    Hom := fun _ _ => SpinMorph L
    apply := fun f s => f.run s
    id := fun _ => ⟨fun s => s, fun s => qLe_refl (spinNegentropy L s)⟩
    comp := fun g f => ⟨fun s => g.run (f.run s),
                        fun s => qLe_trans (g.decreases (f.run s)) (f.decreases s)⟩
    id_apply := fun _ => .refl
    comp_apply := fun _ _ _ => .refl
    no_free_lunch := fun f s => f.decreases s }

def spinRotMorph (L : LogSystem) (u : SpinFrame) : SpinMorph L :=
  ⟨fun s => rotateSpinState u.g u.unit s, fun s => qLe_refl (spinNegentropy L s)⟩

def heckeMorph (L : LogSystem) (C : SpinContraction) : SpinMorph L :=
  ⟨fun s => applyContraction C s, fun s =>
    have hBal := hecke_erasure_exact_balance L C s
    have hE0 : qNonneg (contractionErased L C s) :=
      qAdd_nonneg (erasedInfo_nonneg L _ _ _ _) (erasedInfo_nonneg L _ _ _ _)
    qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero_right _)))
      (qLe_trans (qLe_add_le (qLe_refl _) hE0) (qLe_of_eq (qEq_symm hBal)))⟩

def testOrderedSpin : SpinState :=
  { axis := hI
    axis_pure := .refl
    axis_unit := .refl
    r := qHalf
    r_nonneg := qNonneg_half
    pPlus := posThreeQuarters
    pMinus := posOneQuarter
    pPlus_eq := .refl
    pMinus_eq := .refl }

def heatDeathSpin : SpinState :=
  { axis := hI
    axis_pure := .refl
    axis_unit := .refl
    r := qZero
    r_nonneg := qLe_refl qZero
    pPlus := posHalf
    pMinus := posHalf
    pPlus_eq := .refl
    pMinus_eq := .refl }

theorem hecke3_not_iso_in_spinExch (L : LogSystem) :
    PNot (PExists fun g : (spinExchCat L).Hom OneObj.star OneObj.star =>
          (x : SpinState) → PEq ((spinExchCat L).apply (A := OneObj.star) (B := OneObj.star) g
                                ((spinExchCat L).apply (A := OneObj.star) (B := OneObj.star) (heckeMorph L hecke3Contraction) x)) x) :=
  strict_erasure_forbids_inverse (spinExchCat L) (A := OneObj.star) (B := OneObj.star)
    (heckeMorph L hecke3Contraction) testOrderedSpin
    (hecke3_strict_entropy_drop L testOrderedSpin qPos_half)

theorem hecke5_not_iso_in_spinExch (L : LogSystem) :
    PNot (PExists fun g : (spinExchCat L).Hom OneObj.star OneObj.star =>
          (x : SpinState) → PEq ((spinExchCat L).apply (A := OneObj.star) (B := OneObj.star) g
                                ((spinExchCat L).apply (A := OneObj.star) (B := OneObj.star) (heckeMorph L hecke5Contraction) x)) x) :=
  strict_erasure_forbids_inverse (spinExchCat L) (A := OneObj.star) (B := OneObj.star)
    (heckeMorph L hecke5Contraction) testOrderedSpin
    (hecke5_strict_entropy_drop L testOrderedSpin qPos_half)

-- ============================================================================
-- 5. 2-Wire Monoidal Web (`A ⊗ B`), Interchange Law & Coupled Bilateral Trade!
-- ============================================================================

structure TwoSpin : Type where
  s1 : SpinState
  s2 : SpinState

def twoPhi (L : LogSystem) (p : TwoSpin) : Q :=
  qAdd (spinNegentropy L p.s1) (spinNegentropy L p.s2)

structure TwoSpinMorph (L : LogSystem) : Type where
  run : TwoSpin → TwoSpin
  decreases : (p : TwoSpin) → qLe (twoPhi L (run p)) (twoPhi L p)

def twoSpinExchCat (L : LogSystem) : EquiCat :=
  { Obj := OneObj
    State := fun _ => TwoSpin
    phi := fun p => twoPhi L p
    phi_nonneg := fun p => qAdd_nonneg (spin_negentropy_nonneg L p.s1) (spin_negentropy_nonneg L p.s2)
    Hom := fun _ _ => TwoSpinMorph L
    apply := fun f p => f.run p
    id := fun _ => ⟨fun p => p, fun p => qLe_refl (twoPhi L p)⟩
    comp := fun g f => ⟨fun p => g.run (f.run p),
                        fun p => qLe_trans (g.decreases (f.run p)) (f.decreases p)⟩
    id_apply := fun _ => .refl
    comp_apply := fun _ _ _ => .refl
    no_free_lunch := fun f p => f.decreases p }

def parTensor (L : LogSystem) (f g : SpinMorph L) : TwoSpinMorph L :=
  ⟨fun p => ⟨f.run p.s1, g.run p.s2⟩,
   fun p => qLe_add_le (f.decreases p.s1) (g.decreases p.s2)⟩

-- 2D STRING-DIAGRAM INTERCHANGE LAW: `(f₂ ∘ f₁) ⊗ (g₂ ∘ g₁) = (f₂ ⊗ g₂) ∘ (f₁ ⊗ g₁)`!
theorem interchange_law (L : LogSystem)
    (f1 f2 g1 g2 : SpinMorph L) (p : TwoSpin) :
    PEq ((parTensor L ((spinExchCat L).comp (A := OneObj.star) (B := OneObj.star) (C := OneObj.star) f2 f1)
                      ((spinExchCat L).comp (A := OneObj.star) (B := OneObj.star) (C := OneObj.star) g2 g1)).run p)
        (((twoSpinExchCat L).comp (A := OneObj.star) (B := OneObj.star) (C := OneObj.star)
            (parTensor L f2 g2) (parTensor L f1 g1)).run p) :=
  .refl

theorem par_erasure_additive (L : LogSystem) (f g : SpinMorph L) (p : TwoSpin) :
    qEq (catErased (twoSpinExchCat L) (A := OneObj.star) (B := OneObj.star) (parTensor L f g) p)
        (qAdd (catErased (spinExchCat L) (A := OneObj.star) (B := OneObj.star) f p.s1)
              (catErased (spinExchCat L) (A := OneObj.star) (B := OneObj.star) g p.s2)) :=
  qEq_trans (qAdd_congr (qEq_refl _) (qNeg_add (spinNegentropy L (f.run p.s1)) (spinNegentropy L (g.run p.s2))))
            (qAdd4 (spinNegentropy L p.s1) (spinNegentropy L p.s2)
                   (qNeg (spinNegentropy L (f.run p.s1))) (qNeg (spinNegentropy L (g.run p.s2))))

-- Coupled 2-Agent Bilateral Trade Box (`r'₁ = w₁ r₁ + w₂ r₂`, `r'₂ = w₂ r₁ + w₁ r₂`):
structure TradeWeight : Type where
  w1 : PosQ
  w2 : PosQ
  sum_one : qEq (qAdd (qOfPos w1) (qOfPos w2)) qOne

def mixTwoSpins (W : TradeWeight) (a b : SpinState) : SpinState :=
  let newP := posAdd (posMul W.w1 a.pPlus) (posMul W.w2 b.pPlus)
  let newM := posAdd (posMul W.w1 a.pMinus) (posMul W.w2 b.pMinus)
  let newR := qAdd (qMul (qOfPos W.w1) a.r) (qMul (qOfPos W.w2) b.r)
  have pullH : ∀ x y : Q, qEq (qMul x (qMul qHalf y)) (qMul qHalf (qMul x y)) := fun x y =>
    qEq_trans (qEq_symm (qMul_assoc x qHalf y))
      (qEq_trans (qMul_congr (qMul_comm x qHalf) (qEq_refl y)) (qMul_assoc qHalf x y))
  have hNewP : qEq (qOfPos newP) (qMul qHalf (qAdd qOne newR)) :=
    have e1 := qEq_trans (qOfPos_add _ _)
      (qAdd_congr (qEq_trans (qOfPos_mul _ _) (qMul_congr (qEq_refl _) a.pPlus_eq))
                  (qEq_trans (qOfPos_mul _ _) (qMul_congr (qEq_refl _) b.pPlus_eq)))
    have e2 := qEq_trans (qAdd_congr (pullH _ _) (pullH _ _)) (qEq_symm (qMul_add qHalf _ _))
    have eIn : qEq (qAdd (qMul (qOfPos W.w1) (qAdd qOne a.r)) (qMul (qOfPos W.w2) (qAdd qOne b.r)))
                   (qAdd qOne newR) :=
      qEq_trans (qAdd_congr (qEq_trans (qMul_add _ qOne a.r) (qAdd_congr (qMul_one_right _) (qEq_refl _)))
                            (qEq_trans (qMul_add _ qOne b.r) (qAdd_congr (qMul_one_right _) (qEq_refl _))))
        (qEq_trans (qAdd4 _ _ _ _) (qAdd_congr W.sum_one (qEq_refl newR)))
    qEq_trans e1 (qEq_trans e2 (qMul_congr (qEq_refl qHalf) eIn))
  have hNewM : qEq (qOfPos newM) (qMul qHalf (qSub qOne newR)) :=
    have e1 := qEq_trans (qOfPos_add _ _)
      (qAdd_congr (qEq_trans (qOfPos_mul _ _) (qMul_congr (qEq_refl _) a.pMinus_eq))
                  (qEq_trans (qOfPos_mul _ _) (qMul_congr (qEq_refl _) b.pMinus_eq)))
    have e2 := qEq_trans (qAdd_congr (pullH _ _) (pullH _ _)) (qEq_symm (qMul_add qHalf _ _))
    have eIn : qEq (qAdd (qMul (qOfPos W.w1) (qSub qOne a.r)) (qMul (qOfPos W.w2) (qSub qOne b.r)))
                   (qSub qOne newR) :=
      qEq_trans (qAdd_congr (qEq_trans (qMul_sub _ qOne a.r) (qSub_congr (qMul_one_right _) (qEq_refl _)))
                            (qEq_trans (qMul_sub _ qOne b.r) (qSub_congr (qMul_one_right _) (qEq_refl _))))
        (qEq_trans (qAdd4 _ _ _ _) (qAdd_congr W.sum_one (qEq_symm (qNeg_add _ _))))
    qEq_trans e1 (qEq_trans e2 (qMul_congr (qEq_refl qHalf) eIn))
  have hR0 : qNonneg newR :=
    qAdd_nonneg
      (qLe_trans (qLe_of_eq (qEq_symm (qMul_zero_left a.r))) (qLe_mul_nonneg (qNonneg_ofPos W.w1) a.r_nonneg))
      (qLe_trans (qLe_of_eq (qEq_symm (qMul_zero_left b.r))) (qLe_mul_nonneg (qNonneg_ofPos W.w2) b.r_nonneg))
  { axis := a.axis
    axis_pure := a.axis_pure
    axis_unit := a.axis_unit
    r := newR
    r_nonneg := hR0
    pPlus := newP
    pMinus := newM
    pPlus_eq := hNewP
    pMinus_eq := hNewM }

def tradeFlip (W : TradeWeight) : TradeWeight :=
  ⟨W.w2, W.w1, qEq_trans (qAdd_comm _ _) W.sum_one⟩

def runBilateralTrade (W : TradeWeight) (p : TwoSpin) : TwoSpin :=
  ⟨mixTwoSpins W p.s1 p.s2, mixTwoSpins (tradeFlip W) p.s1 p.s2⟩

def tradeErased (L : LogSystem) (W : TradeWeight) (p : TwoSpin) : Q :=
  qAdd
    (qAdd (erasedInfo L (posMul W.w1 p.s1.pPlus) (posMul W.w1 posHalf)
                        (posMul W.w2 p.s2.pPlus) (posMul W.w2 posHalf))
          (erasedInfo L (posMul W.w1 p.s1.pMinus) (posMul W.w1 posHalf)
                        (posMul W.w2 p.s2.pMinus) (posMul W.w2 posHalf)))
    (qAdd (erasedInfo L (posMul W.w2 p.s1.pPlus) (posMul W.w2 posHalf)
                        (posMul W.w1 p.s2.pPlus) (posMul W.w1 posHalf))
          (erasedInfo L (posMul W.w2 p.s1.pMinus) (posMul W.w2 posHalf)
                        (posMul W.w1 p.s2.pMinus) (posMul W.w1 posHalf)))

theorem tradeErased_nonneg (L : LogSystem) (W : TradeWeight) (p : TwoSpin) :
    qNonneg (tradeErased L W p) :=
  qAdd_nonneg
    (qAdd_nonneg (erasedInfo_nonneg L _ _ _ _) (erasedInfo_nonneg L _ _ _ _))
    (qAdd_nonneg (erasedInfo_nonneg L _ _ _ _) (erasedInfo_nonneg L _ _ _ _))

-- 1st LAW OF BILATERAL EXCHANGE: Total Spin Conserved (`r'₁ + r'₂ = r₁ + r₂`)!
theorem bilateral_trade_conserves_total_spin (W : TradeWeight) (p : TwoSpin) :
    qEq (qAdd (runBilateralTrade W p).s1.r (runBilateralTrade W p).s2.r)
        (qAdd p.s1.r p.s2.r) :=
  have s1 := qAdd4 (qMul (qOfPos W.w1) p.s1.r) (qMul (qOfPos W.w2) p.s2.r)
                   (qMul (qOfPos W.w2) p.s1.r) (qMul (qOfPos W.w1) p.s2.r)
  have e1 : qEq (qAdd (qMul (qOfPos W.w1) p.s1.r) (qMul (qOfPos W.w2) p.s1.r)) p.s1.r :=
    qEq_trans (qEq_symm (qAdd_mul_r (qOfPos W.w1) (qOfPos W.w2) p.s1.r))
      (qEq_trans (qMul_congr W.sum_one (qEq_refl p.s1.r)) (qMul_one_left p.s1.r))
  have e2 : qEq (qAdd (qMul (qOfPos W.w2) p.s2.r) (qMul (qOfPos W.w1) p.s2.r)) p.s2.r :=
    qEq_trans (qEq_symm (qAdd_mul_r (qOfPos W.w2) (qOfPos W.w1) p.s2.r))
      (qEq_trans (qMul_congr (qEq_trans (qAdd_comm _ _) W.sum_one) (qEq_refl p.s2.r)) (qMul_one_left p.s2.r))
  qEq_trans s1 (qAdd_congr e1 e2)

theorem trade_klRefEq (L : LogSystem) (W : TradeWeight) (p : PosQ) :
    qEq (klTerm L p (posAdd (posMul W.w1 posHalf) (posMul W.w2 posHalf)))
        (klTerm L p posHalf) :=
  have hQ : qEq (qOfPos (posAdd (posMul W.w1 posHalf) (posMul W.w2 posHalf))) qHalf :=
    qEq_trans (qOfPos_add _ _)
      (qEq_trans (qAdd_congr (qOfPos_mul W.w1 posHalf) (qOfPos_mul W.w2 posHalf))
        (qEq_trans (qEq_symm (qAdd_mul_r (qOfPos W.w1) (qOfPos W.w2) qHalf))
          (qEq_trans (qMul_congr W.sum_one (qEq_refl qHalf)) (qMul_one_left qHalf))))
  have hPos : posEq (posAdd (posMul W.w1 posHalf) (posMul W.w2 posHalf)) posHalf :=
    posEq_of_qEq (y := posHalf) hQ
  have hInv : posEq (posInv (posAdd (posMul W.w1 posHalf) (posMul W.w2 posHalf))) (posInv posHalf) :=
    (nMul_comm _ _).trans (hPos.symm.trans (nMul_comm _ _))
  have hDiv : posEq (posDiv p (posAdd (posMul W.w1 posHalf) (posMul W.w2 posHalf)))
                    (posDiv p posHalf) :=
    nLe_antisymm (posLe_mul_le (posLe_refl p) (posLe_of_eq hInv))
                 (posLe_mul_le (posLe_refl p) (posLe_of_eq (posEq_symm hInv)))
  qMul_congr (qEq_refl (qOfPos p)) (L.ln_congr hDiv)

-- 2nd LAW OF BILATERAL EXCHANGE: Exact 2-Agent Erasure Conservation!
theorem bilateral_trade_erasure_balance
    (L : LogSystem) (W : TradeWeight) (p : TwoSpin) :
    qEq (twoPhi L p) (qAdd (twoPhi L (runBilateralTrade W p)) (tradeErased L W p)) :=
  have oneMix : ∀ (Tw : TradeWeight) (a b : SpinState),
      qEq (qAdd (qMul (qOfPos Tw.w1) (spinNegentropy L a)) (qMul (qOfPos Tw.w2) (spinNegentropy L b)))
          (qAdd (spinNegentropy L (mixTwoSpins Tw a b))
                (qAdd (erasedInfo L (posMul Tw.w1 a.pPlus) (posMul Tw.w1 posHalf)
                                    (posMul Tw.w2 b.pPlus) (posMul Tw.w2 posHalf))
                      (erasedInfo L (posMul Tw.w1 a.pMinus) (posMul Tw.w1 posHalf)
                                    (posMul Tw.w2 b.pMinus) (posMul Tw.w2 posHalf)))) :=
    fun Tw a b =>
      have eA : qEq (qMul (qOfPos Tw.w1) (spinNegentropy L a))
                    (qAdd (klTerm L (posMul Tw.w1 a.pPlus) (posMul Tw.w1 posHalf))
                          (klTerm L (posMul Tw.w1 a.pMinus) (posMul Tw.w1 posHalf))) :=
        qEq_trans (qMul_congr (qEq_refl _) (qAdd_congr (qEq_refl _) (qAdd_zero_right _)))
          (qEq_trans (qMul_add (qOfPos Tw.w1) _ _)
            (qAdd_congr (qEq_symm (klTerm_scale L Tw.w1 a.pPlus posHalf))
                        (qEq_symm (klTerm_scale L Tw.w1 a.pMinus posHalf))))
      have eB : qEq (qMul (qOfPos Tw.w2) (spinNegentropy L b))
                    (qAdd (klTerm L (posMul Tw.w2 b.pPlus) (posMul Tw.w2 posHalf))
                          (klTerm L (posMul Tw.w2 b.pMinus) (posMul Tw.w2 posHalf))) :=
        qEq_trans (qMul_congr (qEq_refl _) (qAdd_congr (qEq_refl _) (qAdd_zero_right _)))
          (qEq_trans (qMul_add (qOfPos Tw.w2) _ _)
            (qAdd_congr (qEq_symm (klTerm_scale L Tw.w2 b.pPlus posHalf))
                        (qEq_symm (klTerm_scale L Tw.w2 b.pMinus posHalf))))
      have hMPlus := exact_erasure_balance L
        (posMul Tw.w1 a.pPlus) (posMul Tw.w1 posHalf) (posMul Tw.w2 b.pPlus) (posMul Tw.w2 posHalf)
      have hMMinus := exact_erasure_balance L
        (posMul Tw.w1 a.pMinus) (posMul Tw.w1 posHalf) (posMul Tw.w2 b.pMinus) (posMul Tw.w2 posHalf)
      have hCoarse : qEq (qAdd (klTerm L (mixTwoSpins Tw a b).pPlus (posAdd (posMul Tw.w1 posHalf) (posMul Tw.w2 posHalf)))
                               (klTerm L (mixTwoSpins Tw a b).pMinus (posAdd (posMul Tw.w1 posHalf) (posMul Tw.w2 posHalf))))
                         (spinNegentropy L (mixTwoSpins Tw a b)) :=
        qEq_trans (qAdd_congr (trade_klRefEq L Tw _) (trade_klRefEq L Tw _))
                  (qEq_symm (qAdd_congr (qEq_refl _) (qAdd_zero_right _)))
      qEq_trans (qAdd_congr eA eB)
        (qEq_trans (qAdd4 _ _ _ _)
          (qEq_trans (qAdd_congr hMPlus hMMinus)
            (qEq_trans (qAdd4 _ _ _ _) (qAdd_congr hCoarse (qEq_refl _)))))
  have split1 : qEq (spinNegentropy L p.s1)
                    (qAdd (qMul (qOfPos W.w1) (spinNegentropy L p.s1))
                          (qMul (qOfPos W.w2) (spinNegentropy L p.s1))) :=
    qEq_symm (qEq_trans (qEq_symm (qAdd_mul_r (qOfPos W.w1) (qOfPos W.w2) (spinNegentropy L p.s1)))
               (qEq_trans (qMul_congr W.sum_one (qEq_refl _)) (qMul_one_left _)))
  have split2 : qEq (spinNegentropy L p.s2)
                    (qAdd (qMul (qOfPos W.w2) (spinNegentropy L p.s2))
                          (qMul (qOfPos W.w1) (spinNegentropy L p.s2))) :=
    qEq_symm (qEq_trans (qEq_symm (qAdd_mul_r (qOfPos W.w2) (qOfPos W.w1) (spinNegentropy L p.s2)))
               (qEq_trans (qMul_congr (qEq_trans (qAdd_comm _ _) W.sum_one) (qEq_refl _)) (qMul_one_left _)))
  qEq_trans (qAdd_congr split1 split2)
    (qEq_trans (qAdd4 _ _ _ _)
      (qEq_trans (qAdd_congr (oneMix W p.s1 p.s2) (oneMix (tradeFlip W) p.s1 p.s2))
                 (qAdd4 _ _ _ _)))

def bilateralTradeMorph (L : LogSystem) (W : TradeWeight) : TwoSpinMorph L :=
  ⟨runBilateralTrade W, fun p =>
    qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero_right _)))
      (qLe_trans (qLe_add_le (qLe_refl _) (tradeErased_nonneg L W p))
                 (qLe_of_eq (qEq_symm (bilateral_trade_erasure_balance L W p))))⟩

theorem bilateral_trade_strict_erasure (L : LogSystem) (W : TradeWeight) (p : TwoSpin)
    (hDiffR : PNot (qEq p.s1.r p.s2.r)) : qPos (tradeErased L W p) :=
  have hNeP : PNot (posEq p.s1.pPlus p.s2.pPlus) := fun hEq =>
    have h1 : qEq (qMul qHalf (qAdd qOne p.s1.r)) (qMul qHalf (qAdd qOne p.s2.r)) :=
      qEq_trans (qEq_symm p.s1.pPlus_eq) (qEq_trans (qEq_of_posEq hEq) p.s2.pPlus_eq)
    have hDiff0 : qEq (qMul qHalf (qSub (qAdd qOne p.s1.r) (qAdd qOne p.s2.r))) qZero :=
      qEq_trans (qMul_sub qHalf _ _) (qEq_trans (qSub_congr h1 (qEq_refl _)) (qAdd_neg_self _))
    have hSub0 := qMul_pos_eq_zero qPos_half hDiff0
    have hAddEq : qEq (qAdd qOne p.s1.r) (qAdd qOne p.s2.r) :=
      qEq_trans (qEq_symm (qSub_add_cancel _ _)) (qEq_trans (qAdd_congr hSub0 (qEq_refl _)) (qAdd_zero_left _))
    have hREq : qEq p.s1.r p.s2.r :=
      qEq_trans (qEq_symm (qEq_trans (qAdd_congr (qAdd_comm qOne p.s1.r) (qEq_refl (qNeg qOne))) (qAdd_sub_cancel p.s1.r qOne)))
        (qEq_trans (qSub_congr hAddEq (qEq_refl qOne))
          (qEq_trans (qAdd_congr (qAdd_comm qOne p.s2.r) (qEq_refl (qNeg qOne))) (qAdd_sub_cancel p.s2.r qOne)))
    hDiffR hREq
  have hDiffCross : PNot (posEq (posMul (posMul W.w1 p.s1.pPlus) (posMul W.w2 posHalf))
                                (posMul (posMul W.w2 p.s2.pPlus) (posMul W.w1 posHalf))) := fun hEq =>
    let K := posMul (posMul W.w1 W.w2) posHalf
    have rearr : ∀ u v x : PosQ,
        qEq (qOfPos (posMul (posMul u x) (posMul v posHalf)))
            (qMul (qOfPos (posMul (posMul u v) posHalf)) (qOfPos x)) := fun u v x =>
      have h1 := qEq_trans (qOfPos_mul _ _) (qMul_congr (qOfPos_mul u x) (qOfPos_mul v posHalf))
      have h2 := qMul_congr (qEq_trans (qOfPos_mul _ _) (qMul_congr (qOfPos_mul u v) (qEq_refl _))) (qEq_refl _)
      have hAlg : qEq (qMul (qMul (qOfPos u) (qOfPos x)) (qMul (qOfPos v) qHalf))
                      (qMul (qMul (qMul (qOfPos u) (qOfPos v)) qHalf) (qOfPos x)) :=
        qEq_trans (qMul_assoc (qOfPos u) (qOfPos x) (qMul (qOfPos v) qHalf))
          (qEq_trans (qMul_congr (qEq_refl _) (qMul_comm (qOfPos x) (qMul (qOfPos v) qHalf)))
            (qEq_trans (qEq_symm (qMul_assoc (qOfPos u) (qMul (qOfPos v) qHalf) (qOfPos x)))
              (qMul_congr (qEq_symm (qMul_assoc (qOfPos u) (qOfPos v) qHalf)) (qEq_refl _))))
      qEq_trans h1 (qEq_trans hAlg (qEq_symm h2))
    have swapW : qEq (qOfPos (posMul (posMul W.w2 W.w1) posHalf)) (qOfPos K) :=
      qEq_of_posEq (nLe_antisymm
        (posLe_mul_le (posLe_of_eq (posMul_comm W.w2 W.w1)) (posLe_refl posHalf))
        (posLe_mul_le (posLe_of_eq (posMul_comm W.w1 W.w2)) (posLe_refl posHalf)))
    have hMulEq : qEq (qMul (qOfPos K) (qOfPos p.s1.pPlus)) (qMul (qOfPos K) (qOfPos p.s2.pPlus)) :=
      qEq_trans (qEq_symm (rearr W.w1 W.w2 p.s1.pPlus))
        (qEq_trans (qEq_of_posEq hEq)
          (qEq_trans (rearr W.w2 W.w1 p.s2.pPlus) (qMul_congr swapW (qEq_refl _))))
    have hDiff0 : qEq (qMul (qOfPos K) (qSub (qOfPos p.s1.pPlus) (qOfPos p.s2.pPlus))) qZero :=
      qEq_trans (qMul_sub (qOfPos K) _ _) (qEq_trans (qSub_congr hMulEq (qEq_refl _)) (qAdd_neg_self _))
    have hSub0 := qMul_pos_eq_zero (qPos_ofPos K) hDiff0
    have hEqQ : qEq (qOfPos p.s1.pPlus) (qOfPos p.s2.pPlus) :=
      qEq_trans (qEq_symm (qSub_add_cancel _ _)) (qEq_trans (qAdd_congr hSub0 (qEq_refl _)) (qAdd_zero_left _))
    hNeP (posEq_of_qEq hEqQ)
  have hPos1 := strict_erasure_positive L
    (posMul W.w1 p.s1.pPlus) (posMul W.w1 posHalf) (posMul W.w2 p.s2.pPlus) (posMul W.w2 posHalf) hDiffCross
  have hRestNonneg : qNonneg (qAdd (erasedInfo L (posMul W.w1 p.s1.pMinus) (posMul W.w1 posHalf)
                                                 (posMul W.w2 p.s2.pMinus) (posMul W.w2 posHalf))
                                   (qAdd (erasedInfo L (posMul W.w2 p.s1.pPlus) (posMul W.w2 posHalf)
                                                       (posMul W.w1 p.s2.pPlus) (posMul W.w1 posHalf))
                                         (erasedInfo L (posMul W.w2 p.s1.pMinus) (posMul W.w2 posHalf)
                                                       (posMul W.w1 p.s2.pMinus) (posMul W.w1 posHalf)))) :=
    qAdd_nonneg (erasedInfo_nonneg L _ _ _ _)
      (qAdd_nonneg (erasedInfo_nonneg L _ _ _ _) (erasedInfo_nonneg L _ _ _ _))
  have hLe : qLe (erasedInfo L (posMul W.w1 p.s1.pPlus) (posMul W.w1 posHalf)
                               (posMul W.w2 p.s2.pPlus) (posMul W.w2 posHalf))
                 (tradeErased L W p) :=
    qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero_right _)))
      (qLe_trans (qLe_add_le (qLe_refl _) hRestNonneg)
                 (qLe_of_eq (qEq_symm (qAdd_assoc _ _ _))))
  match qTri qZero (tradeErased L W p) with
  | .inl hlt => hlt
  | .inr (.inl heq) => PFalse.elim (qLt_not_le hPos1 (qLe_trans hLe (qLe_of_eq (qEq_symm heq))))
  | .inr (.inr hgt) =>
    have hT0 : qLe (tradeErased L W p) qZero :=
      match hgt with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)
    PFalse.elim (qLt_not_le hPos1 (qLe_trans hLe hT0))

theorem bilateral_trade_strict_drop (L : LogSystem) (W : TradeWeight) (p : TwoSpin)
    (hDiffR : PNot (qEq p.s1.r p.s2.r)) :
    qLt (twoPhi L (runBilateralTrade W p)) (twoPhi L p) :=
  qLt_rw (qEq_refl _) (qEq_symm (bilateral_trade_erasure_balance L W p))
    (qLt_add_pos_right (bilateral_trade_strict_erasure L W p hDiffR))

theorem bilateral_trade_zero_erasure_forces_eq (L : LogSystem) (W : TradeWeight) (p : TwoSpin)
    (hZeroE : qEq (tradeErased L W p) qZero) : qEq p.s1.r p.s2.r :=
  match qTri p.s1.r p.s2.r with
  | .inl hlt =>
    have hNe : PNot (qEq p.s1.r p.s2.r) := fun h => qLt_not_le hlt (qLe_of_eq (qEq_symm h))
    PFalse.elim (qLt_not_le (bilateral_trade_strict_erasure L W p hNe) (qLe_of_eq hZeroE))
  | .inr (.inl heq) => heq
  | .inr (.inr hgt) =>
    have hNe : PNot (qEq p.s1.r p.s2.r) := fun h => qLt_not_le hgt (qLe_of_eq h)
    PFalse.elim (qLt_not_le (bilateral_trade_strict_erasure L W p hNe) (qLe_of_eq hZeroE))

theorem bilateral_trade_not_iso (L : LogSystem) (W : TradeWeight) :
    PNot (PExists fun g : (twoSpinExchCat L).Hom OneObj.star OneObj.star =>
          (x : TwoSpin) → PEq ((twoSpinExchCat L).apply (A := OneObj.star) (B := OneObj.star) g
                               ((twoSpinExchCat L).apply (A := OneObj.star) (B := OneObj.star) (bilateralTradeMorph L W) x)) x) :=
  let pTest : TwoSpin := ⟨testOrderedSpin, heatDeathSpin⟩
  have hDiff : PNot (qEq pTest.s1.r pTest.s2.r) := fun h => qLt_not_le qPos_half (qLe_of_eq h)
  strict_erasure_forbids_inverse (twoSpinExchCat L) (A := OneObj.star) (B := OneObj.star)
    (bilateralTradeMorph L W) pTest (bilateral_trade_strict_drop L W pTest hDiff)

theorem marginalize_wire1_le (L : LogSystem) (p : TwoSpin) :
    qLe (spinNegentropy L p.s1) (twoPhi L p) :=
  qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero_right (spinNegentropy L p.s1))))
            (qLe_add_le (qLe_refl _) (spin_negentropy_nonneg L p.s2))

-- ============================================================================
-- 6. Adelic Prime-Place Wallet Subcategory (`ℍ(𝔸)`) & Universal Heights!
-- ============================================================================

-- 6A. Adelic Log-Norm Product Formula (`∏ᵥ |N(q)|ᵥ = 1 ⇒ ∑ᵥ ln |N(q)|ᵥ = 0`):
def sumLnPos (L : LogSystem) : PList PosQ → Q
  | .nil => qZero
  | .cons x xs => qAdd (L.ln x) (sumLnPos L xs)

theorem sumLnPos_eq_ln_prod (L : LogSystem) :
    (xs : PList PosQ) → qEq (sumLnPos L xs) (L.ln (prodPosQ xs))
  | .nil => qEq_symm L.ln_one
  | .cons x xs =>
    qEq_trans (qAdd_congr (qEq_refl (L.ln x)) (sumLnPos_eq_ln_prod L xs))
              (qEq_symm (L.ln_mul x (prodPosQ xs)))

theorem adelic_log_norm_product_zero (L : LogSystem) (places : PList PosQ)
    (hProdOne : posEq (prodPosQ places) posOne) :
    qEq (sumLnPos L places) qZero :=
  qEq_trans (sumLnPos_eq_ln_prod L places) (qEq_trans (L.ln_congr hProdOne) L.ln_one)

theorem hurwitz_prime3_adelic_balance (L : LogSystem) :
    qEq (sumLnPos L (.cons posThree (.cons posThird .nil))) qZero :=
  adelic_log_norm_product_zero L (.cons posThree (.cons posThird .nil)) .refl

theorem hurwitz_prime5_adelic_balance (L : LogSystem) :
    qEq (sumLnPos L (.cons posFive (.cons posFifth .nil))) qZero :=
  adelic_log_norm_product_zero L (.cons posFive (.cons posFifth .nil)) .refl

-- 6B. Multi-Place Adelic Spin Wallet (`ℍ(𝔸)`): Global Negentropy & Global Log-Sobolev:
structure PlaceSpin : Type where
  state : SpinState
  gamma : Q

def adelicNegentropy (L : LogSystem) : PList PlaceSpin → Q
  | .nil => qZero
  | .cons ps rest => qAdd (spinNegentropy L ps.state) (adelicNegentropy L rest)

def adelicRadiusSqSum : PList PlaceSpin → Q
  | .nil => qZero
  | .cons ps rest => qAdd (qSq ps.state.r) (adelicRadiusSqSum rest)

def adelicDissipation (L : LogSystem) : PList PlaceSpin → Q
  | .nil => qZero
  | .cons ps rest =>
    qAdd (qNeg (dualSpinNegentropy L ps.state (qNeg (qMul ps.gamma ps.state.r))).d)
         (adelicDissipation L rest)

def AllPlacesHeatDeath : PList PlaceSpin → Prop
  | .nil => PTrue
  | .cons ps rest => PAnd (qEq ps.state.r qZero) (AllPlacesHeatDeath rest)

def AllGammaGe (γMin : Q) : PList PlaceSpin → Prop
  | .nil => PTrue
  | .cons ps rest => PAnd (qLe γMin ps.gamma) (AllGammaGe γMin rest)

theorem adelic_wallet_negentropy_nonneg (L : LogSystem) :
    (ws : PList PlaceSpin) → qNonneg (adelicNegentropy L ws)
  | .nil => qLe_refl qZero
  | .cons ps rest =>
    qAdd_nonneg (spin_negentropy_nonneg L ps.state) (adelic_wallet_negentropy_nonneg L rest)

theorem adelic_wallet_zero_forces_global_heat_death (L : LogSystem) :
    (ws : PList PlaceSpin) → qEq (adelicNegentropy L ws) qZero → AllPlacesHeatDeath ws
  | .nil, _ => PTrue.intro
  | .cons ps rest, hZ =>
    have hHead0 := qAdd_nonneg_eq_zero_left
      (spin_negentropy_nonneg L ps.state) (adelic_wallet_negentropy_nonneg L rest) hZ
    have hTail0 := qAdd_nonneg_eq_zero_right
      (spin_negentropy_nonneg L ps.state) (adelic_wallet_negentropy_nonneg L rest) hZ
    PAnd.intro (spin_zero_negentropy_forces_heat_death L ps.state hHead0)
               (adelic_wallet_zero_forces_global_heat_death L rest hTail0)

theorem adelic_wallet_global_log_sobolev (L : LogSystem) (γMin : Q) (hG0 : qNonneg γMin) :
    (ws : PList PlaceSpin) → AllGammaGe γMin ws →
    qLe (qAdd (qMul γMin (adelicNegentropy L ws))
              (qMul γMin (qMul qHalf (adelicRadiusSqSum ws))))
        (adelicDissipation L ws)
  | .nil, _ =>
    qLe_of_eq (qEq_trans (qAdd_congr (qMul_zero_right γMin)
                (qEq_trans (qMul_congr (qEq_refl γMin) (qMul_zero_right qHalf)) (qMul_zero_right γMin)))
              (qAdd_zero_right qZero))
  | .cons ps rest, .intro hGe hRest =>
    have hGammaNonneg : qNonneg ps.gamma := qLe_trans hG0 hGe
    have hHeadLS := continuous_spin_log_sobolev L ps.state ps.gamma hGammaNonneg
    have hHeadMono : qLe (qAdd (qMul γMin (spinNegentropy L ps.state))
                               (qMul γMin (qMul qHalf (qSq ps.state.r))))
                         (qAdd (qMul ps.gamma (spinNegentropy L ps.state))
                               (qMul ps.gamma (qMul qHalf (qSq ps.state.r)))) :=
      have hHalfSqNonneg : qNonneg (qMul qHalf (qSq ps.state.r)) :=
        qLe_trans (qLe_of_eq (qEq_symm (qMul_zero_left (qSq ps.state.r))))
                  (qLe_mul_nonneg qNonneg_half (qSq_nonneg ps.state.r))
      qLe_add_le (qLe_mul_nonneg hGe (spin_negentropy_nonneg L ps.state))
                 (qLe_mul_nonneg hGe hHalfSqNonneg)
    have hHead := qLe_trans hHeadMono hHeadLS
    have hTail := adelic_wallet_global_log_sobolev L γMin hG0 rest hRest
    have eSplit : qEq (qAdd (qMul γMin (adelicNegentropy L (.cons ps rest)))
                            (qMul γMin (qMul qHalf (adelicRadiusSqSum (.cons ps rest)))))
                      (qAdd (qAdd (qMul γMin (spinNegentropy L ps.state))
                                  (qMul γMin (qMul qHalf (qSq ps.state.r))))
                            (qAdd (qMul γMin (adelicNegentropy L rest))
                                  (qMul γMin (qMul qHalf (adelicRadiusSqSum rest))))) :=
      have e1 := qMul_add γMin (spinNegentropy L ps.state) (adelicNegentropy L rest)
      have e2 := qEq_trans (qMul_congr (qEq_refl γMin) (qMul_add qHalf (qSq ps.state.r) (adelicRadiusSqSum rest)))
                           (qMul_add γMin (qMul qHalf (qSq ps.state.r)) (qMul qHalf (adelicRadiusSqSum rest)))
      qEq_trans (qAdd_congr e1 e2) (qAdd4 _ _ _ _)
    qLe_trans (qLe_of_eq eSplit) (qLe_add_le hHead hTail)

-- 6C. Universal Adelic Wallet System & Product-Formula Heights (`WalletSystem`, `HeightLe`):
theorem prodPosQ_mul {α : Type u} (f g : α → PosQ) :
    (l : PList α) → posEq (prodPosQ (mapPosQ (fun x => posMul (f x) (g x)) l))
                          (posMul (prodPosQ (mapPosQ f l)) (prodPosQ (mapPosQ g l)))
  | .nil => .refl
  | .cons x xs =>
    have ih := prodPosQ_mul f g xs
    have s1 : posEq (posMul (posMul (f x) (g x)) (prodPosQ (mapPosQ (fun y => posMul (f y) (g y)) xs)))
                    (posMul (posMul (f x) (g x)) (posMul (prodPosQ (mapPosQ f xs)) (prodPosQ (mapPosQ g xs)))) :=
      nLe_antisymm
        (posLe_mul_le (posLe_refl _) (posLe_of_eq ih))
        (posLe_mul_le (posLe_refl _) (posLe_of_eq (posEq_symm ih)))
    have e4 := posMul4 (f x) (g x) (prodPosQ (mapPosQ f xs)) (prodPosQ (mapPosQ g xs))
    nLe_antisymm
      (posLe_trans (posLe_of_eq s1) (posLe_of_eq e4))
      (posLe_trans (posLe_of_eq (posEq_symm e4)) (posLe_of_eq (posEq_symm s1)))

structure WalletSystem : Type 1 where
  Coin : Type
  Place : Type
  oneC : Coin
  mulC : Coin → Coin → Coin
  archNorm : Coin → PosQ
  localNorm : Place → Coin → PosQ
  arch_one : posEq (archNorm oneC) posOne
  local_one : (p : Place) → posEq (localNorm p oneC) posOne
  arch_mul : (x y : Coin) → posEq (archNorm (mulC x y)) (posMul (archNorm x) (archNorm y))
  local_mul : (p : Place) → (x y : Coin) →
    posEq (localNorm p (mulC x y)) (posMul (localNorm p x) (localNorm p y))
  support : Coin → PList Place
  product_formula : (g : Coin) →
    posEq (posMul (archNorm g) (prodPosQ (mapPosQ (fun p => localNorm p g) (support g)))) posOne

structure FactorEntry : Type where
  baseM1 : N
  posExp : N
  negExp : N

abbrev powPosQ (baseM1 : N) (e : N) : PosQ := posPow (posOfN baseM1) e
def entryArch (fe : FactorEntry) : PosQ := posMul (powPosQ fe.baseM1 fe.posExp) (posInv (powPosQ fe.baseM1 fe.negExp))
def entryPadic (fe : FactorEntry) : PosQ := posMul (powPosQ fe.baseM1 fe.negExp) (posInv (powPosQ fe.baseM1 fe.posExp))

theorem entry_product_formula (fe : FactorEntry) : posEq (posMul (entryArch fe) (entryPadic fe)) posOne :=
  let A := powPosQ fe.baseM1 fe.posExp
  let B := powPosQ fe.baseM1 fe.negExp
  have sw : posEq (posMul (posMul A B) (posMul (posInv B) (posInv A)))
                  (posMul (posMul A B) (posMul (posInv A) (posInv B))) :=
    nLe_antisymm
      (posLe_mul_le (posLe_refl _) (posLe_of_eq (posMul_comm (posInv B) (posInv A))))
      (posLe_mul_le (posLe_refl _) (posLe_of_eq (posMul_comm (posInv A) (posInv B))))
  have t2 := posMul4 A B (posInv A) (posInv B)
  have sw2 : posEq (posMul (posMul A (posInv A)) (posMul B (posInv B)))
                   (posMul (posMul A (posInv A)) (posMul (posInv B) B)) :=
    nLe_antisymm
      (posLe_mul_le (posLe_refl _) (posLe_of_eq (posMul_comm B (posInv B))))
      (posLe_mul_le (posLe_refl _) (posLe_of_eq (posMul_comm (posInv B) B)))
  have e1 : posEq (posMul (posMul A (posInv B)) (posMul B (posInv A)))
                  (posMul (posMul A (posInv A)) (posMul (posInv B) B)) :=
    have s1 := posMul4 A (posInv B) B (posInv A)
    have s2 : posEq (posMul (posMul A B) (posMul (posInv B) (posInv A)))
                    (posMul (posMul A (posInv A)) (posMul (posInv B) B)) :=
      nLe_antisymm
        (posLe_trans (posLe_of_eq sw) (posLe_trans (posLe_of_eq t2) (posLe_of_eq sw2)))
        (posLe_trans (posLe_of_eq (posEq_symm sw2)) (posLe_trans (posLe_of_eq (posEq_symm t2)) (posLe_of_eq (posEq_symm sw))))
    nLe_antisymm
      (posLe_trans (posLe_of_eq s1) (posLe_of_eq s2))
      (posLe_trans (posLe_of_eq (posEq_symm s2)) (posLe_of_eq (posEq_symm s1)))
  have eA := posInv_cancel A
  have eB : posEq (posMul (posInv B) B) posOne :=
    nLe_antisymm
      (posLe_trans (posLe_of_eq (posMul_comm (posInv B) B)) (posLe_of_eq (posInv_cancel B)))
      (posLe_trans (posLe_of_eq (posEq_symm (posInv_cancel B))) (posLe_of_eq (posMul_comm B (posInv B))))
  have eEnd : posEq (posMul (posMul A (posInv A)) (posMul (posInv B) B)) posOne :=
    nLe_antisymm
      (posLe_trans (posLe_mul_le (posLe_of_eq eA) (posLe_of_eq eB)) (posLe_of_eq (posMul_one_right posOne)))
      (posLe_trans (posLe_of_eq (posEq_symm (posMul_one_right posOne))) (posLe_mul_le (posLe_of_eq (posEq_symm eA)) (posLe_of_eq (posEq_symm eB))))
  nLe_antisymm
    (posLe_trans (posLe_of_eq e1) (posLe_of_eq eEnd))
    (posLe_trans (posLe_of_eq (posEq_symm eEnd)) (posLe_of_eq (posEq_symm e1)))

def factoredArch : PList FactorEntry → PosQ
  | .nil => posOne
  | .cons fe rest => posMul (entryArch fe) (factoredArch rest)

def factoredPadicProd : PList FactorEntry → PosQ
  | .nil => posOne
  | .cons fe rest => posMul (entryPadic fe) (factoredPadicProd rest)

theorem factored_product_formula : (fs : PList FactorEntry) →
    posEq (posMul (factoredArch fs) (factoredPadicProd fs)) posOne
  | .nil => .refl
  | .cons fe rest =>
    have ih := factored_product_formula rest
    have e4 := posMul4 (entryArch fe) (factoredArch rest) (entryPadic fe) (factoredPadicProd rest)
    have eEnd : posEq (posMul (posMul (entryArch fe) (entryPadic fe)) (posMul (factoredArch rest) (factoredPadicProd rest))) posOne :=
      nLe_antisymm
        (posLe_trans (posLe_mul_le (posLe_of_eq (entry_product_formula fe)) (posLe_of_eq ih)) (posLe_of_eq (posMul_one_right posOne)))
        (posLe_trans (posLe_of_eq (posEq_symm (posMul_one_right posOne))) (posLe_mul_le (posLe_of_eq (posEq_symm (entry_product_formula fe))) (posLe_of_eq (posEq_symm ih))))
    nLe_antisymm
      (posLe_trans (posLe_of_eq e4) (posLe_of_eq eEnd))
      (posLe_trans (posLe_of_eq (posEq_symm eEnd)) (posLe_of_eq (posEq_symm e4)))

def HeightLe (W : WalletSystem) (C : PosQ) (y : W.Place → W.Coin) : Prop :=
  PExists (fun H : W.Coin =>
  PExists (fun A : PosQ =>
  PExists (fun E : W.Place → PosQ =>
    PAnd (posLe (W.archNorm H) A)
    (PAnd ((p : W.Place) → posLe (W.localNorm p (W.mulC H (y p))) (E p))
          ((L : PList W.Place) → posLe (posMul A (prodPosQ (mapPosQ E L))) C)))))

def unitFamily (W : WalletSystem) : W.Place → W.Coin := fun _ => W.oneC
def mulFamily (W : WalletSystem) (y y' : W.Place → W.Coin) : W.Place → W.Coin := fun p => W.mulC (y p) (y' p)
def powFamily (W : WalletSystem) (y : W.Place → W.Coin) : N → W.Place → W.Coin
  | .zero => unitFamily W
  | .succ k => mulFamily W (powFamily W y k) y

theorem heightLe_mono (W : WalletSystem) {C C' : PosQ} {y y' : W.Place → W.Coin}
    (h : HeightLe W C y) (hC : posLe C C')
    (hy : (p : W.Place) → posLe (W.localNorm p (y' p)) (W.localNorm p (y p))) :
    HeightLe W C' y' :=
  match h with
  | .intro H (.intro A (.intro E (.intro hA (.intro hE hB)))) =>
    PExists.intro H (PExists.intro A (PExists.intro E
      (PAnd.intro hA
      (PAnd.intro
        (fun p =>
          posLe_trans (posLe_of_eq (W.local_mul p H (y' p)))
            (posLe_trans (posLe_mul_le (posLe_refl (W.localNorm p H)) (hy p))
              (posLe_trans (posLe_of_eq (posEq_symm (W.local_mul p H (y p)))) (hE p))))
        (fun L => posLe_trans (hB L) hC)))))

theorem heightLe_one (W : WalletSystem) : HeightLe W posOne (unitFamily W) :=
  PExists.intro W.oneC (PExists.intro posOne (PExists.intro (fun _ => posOne)
    (PAnd.intro (posLe_of_eq W.arch_one)
    (PAnd.intro
      (fun p =>
        posLe_trans (posLe_of_eq (W.local_mul p W.oneC W.oneC))
          (posLe_trans (posLe_mul_le (posLe_of_eq (W.local_one p)) (posLe_of_eq (W.local_one p)))
            (posLe_of_eq (posMul_one_right posOne))))
      (fun L =>
        let rec prodOnes : (l : PList W.Place) → posLe (prodPosQ (mapPosQ (fun _ => posOne) l)) posOne
          | .nil => posLe_refl posOne
          | .cons _ xs => posLe_trans (posLe_mul_le (posLe_refl posOne) (prodOnes xs)) (posLe_of_eq (posMul_one_right posOne))
        posLe_trans (posLe_mul_le (posLe_refl posOne) (prodOnes L)) (posLe_of_eq (posMul_one_right posOne)))))))

theorem wallet_local_mul4 (W : WalletSystem) (H K a b : W.Coin) (p : W.Place) :
    posEq (W.localNorm p (W.mulC (W.mulC H K) (W.mulC a b)))
          (posMul (W.localNorm p (W.mulC H a)) (W.localNorm p (W.mulC K b))) :=
  have s1 := W.local_mul p (W.mulC H K) (W.mulC a b)
  have s2 : posEq (posMul (W.localNorm p (W.mulC H K)) (W.localNorm p (W.mulC a b)))
                  (posMul (posMul (W.localNorm p H) (W.localNorm p K)) (posMul (W.localNorm p a) (W.localNorm p b))) :=
    nLe_antisymm
      (posLe_mul_le (posLe_of_eq (W.local_mul p H K)) (posLe_of_eq (W.local_mul p a b)))
      (posLe_mul_le (posLe_of_eq (posEq_symm (W.local_mul p H K))) (posLe_of_eq (posEq_symm (W.local_mul p a b))))
  have e4 := posMul4 (W.localNorm p H) (W.localNorm p K) (W.localNorm p a) (W.localNorm p b)
  have s3 : posEq (posMul (posMul (W.localNorm p H) (W.localNorm p a)) (posMul (W.localNorm p K) (W.localNorm p b)))
                  (posMul (W.localNorm p (W.mulC H a)) (W.localNorm p (W.mulC K b))) :=
    nLe_antisymm
      (posLe_mul_le (posLe_of_eq (posEq_symm (W.local_mul p H a))) (posLe_of_eq (posEq_symm (W.local_mul p K b))))
      (posLe_mul_le (posLe_of_eq (W.local_mul p H a)) (posLe_of_eq (W.local_mul p K b)))
  nLe_antisymm
    (posLe_trans (posLe_of_eq s1) (posLe_trans (posLe_of_eq s2) (posLe_trans (posLe_of_eq e4) (posLe_of_eq s3))))
    (posLe_trans (posLe_of_eq (posEq_symm s3)) (posLe_trans (posLe_of_eq (posEq_symm e4)) (posLe_trans (posLe_of_eq (posEq_symm s2)) (posLe_of_eq (posEq_symm s1)))))

theorem heightLe_mul (W : WalletSystem) {C C' : PosQ} {y y' : W.Place → W.Coin}
    (h1 : HeightLe W C y) (h2 : HeightLe W C' y') :
    HeightLe W (posMul C C') (mulFamily W y y') :=
  match h1 with
  | .intro H (.intro A (.intro E (.intro hA (.intro hE hB)))) =>
    match h2 with
    | .intro K (.intro B (.intro F (.intro hB2 (.intro hF hB')))) =>
      PExists.intro (W.mulC H K)
        (PExists.intro (posMul A B)
        (PExists.intro (fun p => posMul (E p) (F p))
          (PAnd.intro
            (posLe_trans (posLe_of_eq (W.arch_mul H K)) (posLe_mul_le hA hB2))
          (PAnd.intro
            (fun p => posLe_trans (posLe_of_eq (wallet_local_mul4 W H K (y p) (y' p) p)) (posLe_mul_le (hE p) (hF p)))
            (fun L =>
              have s1 := posLe_mul_le (posLe_refl (posMul A B)) (posLe_of_eq (prodPosQ_mul E F L))
              have e4 := posMul4 A B (prodPosQ (mapPosQ E L)) (prodPosQ (mapPosQ F L))
              posLe_trans s1 (posLe_trans (posLe_of_eq e4) (posLe_mul_le (hB L) (hB' L))))))))

theorem heightLe_pow (W : WalletSystem) {C : PosQ} {y : W.Place → W.Coin}
    (h : HeightLe W C y) : (n : N) → HeightLe W (posPow C n) (powFamily W y n)
  | .zero => heightLe_one W
  | .succ k => heightLe_mul W (heightLe_pow W h k) h

-- THE PRODUCT-FORMULA LOWER BOUND (`HeightLe W C 1 ⇒ 1 ≤ C`!):
theorem heightLe_nonneg (W : WalletSystem) {C : PosQ} (h : HeightLe W C (unitFamily W)) : posLe posOne C :=
  match h with
  | .intro H (.intro _A (.intro E (.intro hA (.intro hE hB)))) =>
    let L := W.support H
    have hLoc : ∀ p : W.Place, posLe (W.localNorm p H) (E p) := fun p =>
      posLe_trans (posLe_of_eq (posEq_symm (posMul_one_right (W.localNorm p H))))
        (posLe_trans (posLe_mul_le (posLe_refl (W.localNorm p H)) (posLe_of_eq (posEq_symm (W.local_one p))))
          (posLe_trans (posLe_of_eq (posEq_symm (W.local_mul p H W.oneC))) (hE p)))
    let rec prodLe : (l : PList W.Place) →
        posLe (prodPosQ (mapPosQ (fun p => W.localNorm p H) l)) (prodPosQ (mapPosQ E l))
      | .nil => posLe_refl posOne
      | .cons p ps => posLe_mul_le (hLoc p) (prodLe ps)
    posLe_trans (posLe_of_eq (posEq_symm (W.product_formula H)))
      (posLe_trans (posLe_mul_le hA (prodLe L)) (hB L))

-- ============================================================================
-- 7. Every `Governed α` World IS Automatically an `EquiCat`!
-- ============================================================================

/-- Thin-flow morphism witnessing `erased(a, b) ≥ 0` (`Flow b a`) under the Law of Time. -/
structure GovernedHom {α : Type} [Governed α] (a b : α) : Type where
  valid : Flow b a

/-- Every category governed by the Law of Time (`Governed α`) automatically forms an `EquiCat`. -/
def governedToEquiCat (α : Type) [Governed α] : EquiCat :=
  { Obj := α
    State := fun _ => OneObj
    phi := fun {a} _ => Governed.phi a
    phi_nonneg := fun {a} _ => Governed.phi_nonneg a
    Hom := fun a b => GovernedHom a b
    apply := fun _ _ => OneObj.star
    id := fun a => ⟨flow_refl_law a⟩
    comp := fun g f => ⟨flow_trans_law g.valid f.valid⟩
    id_apply := fun _ => .refl
    comp_apply := fun _ _ _ => .refl
    no_free_lunch := fun f _ => qLe_of_qNonneg_sub f.valid }

/-- Any `EquiIso` in `governedToEquiCat α` forces `erased = 0` (`Φ(a) = Φ(b)`). -/
theorem governed_iso_zero_erasure {α : Type} [Governed α] {a b : α}
    (iso : EquiIso (governedToEquiCat α) a b) : qEq (erased b a) qZero :=
  qEq_trans (qSub_congr (qEq_symm (qLe_antisymm (qLe_of_qNonneg_sub iso.bwd.valid) (qLe_of_qNonneg_sub iso.fwd.valid))) (qEq_refl _))
            (qAdd_neg_self _)

end ToN
