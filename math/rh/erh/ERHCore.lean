import grh.Endgame

/-! Reductions for totally real and CM norm twists. The field, character and
literature dictionaries are explicit parameters. The scalar and analytic
computations use the real and complex fields of Phase 1. -/

set_option autoImplicit false

namespace RH.ERH

open Lean.Grind Std RH.GRH
universe u

/-- A faithful field map to the Cauchy complex numbers. -/
structure Embedding (K : Type u) [Field K] where
  eval : K → Complex
  injective : ∀ {x y}, eval x = eval y → x = y
  zero : eval 0 = 0
  one : eval 1 = 1
  add : ∀ x y, eval (x+y) = eval x + eval y
  mul : ∀ x y, eval (x*y) = eval x * eval y

variable {K : Type u} [Field K]

def CentralConjugation (K : Type u) [Field K] : Prop :=
  ∀ x : K, ∃ y : K, ∀ φ : Embedding K, φ.eval y = Complex.conj (φ.eval x)

def RealAtAll (x : K) : Prop := ∀ φ : Embedding K, Complex.conj (φ.eval x) = φ.eval x

def TotallyReal (K : Type u) [Field K] : Prop := ∀ x : K, RealAtAll x

/-- A basis 1,u over the real fixed elements. Its generator is imaginary and
nonzero in every embedding, with totally negative square. -/
structure CMBasis (u : K) : Prop where
  nonzero : u ≠ 0
  imaginary : ∀ φ : Embedding K, Complex.conj (φ.eval u) = -φ.eval u
  negativeSquare : ∀ φ : Embedding K, (φ.eval (u*u)).re < 0
  spans : ∀ x, ∃ a b : K, RealAtAll a ∧ RealAtAll b ∧ x = a + b*u
  independent : ∀ {a b : K}, RealAtAll a → RealAtAll b → a+b*u = 0 → a = 0 ∧ b = 0

/-- With an embedding, the conjugate of each element is uniquely determined.
A nontrivial conjugation yields a quadratic, totally imaginary extension of
its real fixed elements. -/
theorem totallyReal_or_cm_of_centralConj (φ₀ : Embedding K) (h : CentralConjugation K) :
    TotallyReal K ∨ ∃ u : K, CMBasis u := by
  classical
  let c (x : K) := (h x).choose
  have ev (x : K) (φ : Embedding K) : φ.eval (c x) = Complex.conj (φ.eval x) := (h x).choose_spec φ
  have inv (x : K) : c (c x) = x := φ₀.injective (by rw [ev, ev, Complex.conj_conj])
  have add (x y : K) : c (x+y) = c x + c y := φ₀.injective (by
    rw [ev, φ₀.add, φ₀.add, ev, ev, Complex.conj_add])
  have mul (x y : K) : c (x*y) = c x * c y := φ₀.injective (by
    rw [ev, φ₀.mul, φ₀.mul, ev, ev, Complex.conj_mul])
  have cz : c 0 = 0 := φ₀.injective (by rw [ev, φ₀.zero]; apply Complex.ext <;> simp [Complex.conj, AddCommGroup.neg_zero])
  have co : c 1 = 1 := φ₀.injective (by rw [ev, φ₀.one]; apply Complex.ext <;> simp [Complex.conj, AddCommGroup.neg_zero])
  have csub (x y : K) : c (x-y) = c x - c y := by
    have t := add (x-y) y
    rw [show x-y+y = x by grind only] at t
    grind only
  have creal (x : K) : c x = x ↔ RealAtAll x :=
    ⟨fun hx φ => (ev x φ).symm.trans (congrArg φ.eval hx),
     fun hx => φ₀.injective ((ev x φ₀).trans (hx φ₀))⟩
  by_cases all : ∀ x, c x = x
  · exact .inl fun x => (creal x).mp (all x)
  have someMoved : ∃ t, c t ≠ t := Classical.byContradiction fun hn =>
    all (fun t => Classical.byContradiction fun ht => hn ⟨t,ht⟩)
  obtain ⟨t, ht⟩ := someMoved
  let u := t-c t
  have hu : u ≠ 0 := by dsimp [u]; grind only
  have cu : c u = -u := by dsimp [u]; rw [csub,inv]; grind only
  have c2 : c 2 = 2 := by simpa only [show (2:K) = 1+1 by grind only, co] using add 1 1
  have e2 : φ₀.eval 2 = 2 := by simpa only [show (2:K) = 1+1 by grind only, φ₀.one,
    show (1:Complex)+1 = 2 from by grind only] using φ₀.add 1 1
  have hn2 : (2:K) ≠ 0 := fun he => by
    have he' := congrArg φ₀.eval he
    rw [e2, φ₀.zero] at he'
    have : (2:Real) = 0 := congrArg Complex.re he'
    grind only
  have i2 := Field.mul_inv_cancel hn2
  have iu := Field.mul_inv_cancel hu
  have imag (φ : Embedding K) : Complex.conj (φ.eval u) = -φ.eval u := by
    have hneg := φ.add (-u) u
    rw [show -u+u=0 by grind only, φ.zero] at hneg
    rw [← ev, cu]
    grind only
  refine .inr ⟨u, hu, imag, ?_, ?_, ?_⟩
  · intro φ
    have hr := congrArg Complex.re (imag φ)
    change (φ.eval u).re = -(φ.eval u).re at hr
    have re0 : (φ.eval u).re = 0 := by grind only
    have imNe : (φ.eval u).im ≠ 0 := fun hi =>
      hu (φ.injective (by rw [φ.zero]; exact Complex.ext re0 hi))
    rw [φ.mul, Complex.mul_re, re0]
    have pos := OrderedRing.sq_pos imNe
    grind only
  · intro x
    let a := (x+c x)/2
    let b := (x-a)/u
    have ha : a*2 = x+c x := Field.div_mul_cancel hn2
    have hb : b*u = x-a := Field.div_mul_cancel hu
    have hac := congrArg c ha
    rw [mul, c2, add, inv] at hac
    have fixedA : c a = a := by grind only
    have hbc := congrArg c hb
    rw [mul, cu, csub, fixedA] at hbc
    have fixedB : c b = b := by grind only
    exact ⟨a,b,(creal _).mp fixedA,(creal _).mp fixedB, by grind only⟩
  · intro a b ra rb e
    have ce := congrArg c e
    rw [add,mul,cu,(creal _).mpr ra,(creal _).mpr rb,cz] at ce
    grind only

private def signFour (a : Int) : Complex :=
  if a = 1 then 1 else if a = 3 then -1 else 0

/-- The real primitive character of conductor four, evaluated on signed integers. -/
def chiFour : DirichletChar 4 where
  toFun a := signFour (a%4)
  map_one := by simp [signFour]
  map_mul a b := by
    have residues (x : Int) : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
    rw [Int.mul_emod]
    rcases residues a with ha|ha|ha|ha <;> rcases residues b with hb|hb|hb|hb <;>
      simp [ha,hb,signFour] <;> grind only
  periodic a k := by congr 1; omega
  zero_of_nonunit a h := by
    have hc := DirichletChar.coprime_periodic 4 (a%4) (a/4)
    change (a%4+a/4*4).natAbs.Coprime 4 ↔ _ at hc
    rw [show a%4+a/4*4 = a by omega] at hc
    have hn := fun H => h (hc.mpr H)
    by_cases h1 : a%4 = 1
    · exact False.elim (hn (by rw [h1]; decide))
    by_cases h3 : a%4 = 3
    · exact False.elim (hn (by rw [h3]; decide))
    simp [signFour,h1,h3]

/-- Euler denominator for a good quadratic fibre. The residue sign is +1
at a split place and -1 at an inert place. -/
def quadraticEuler (sign z : Complex) : Complex := (1-z)*(1-sign*z)

attribute [local ton_unfold] quadraticEuler

law quadraticEuler_inert (z : Complex) : quadraticEuler (-1) z = 1-z^2

law quadraticEuler_split (z : Complex) : quadraticEuler 1 z = (1-z)^2

/-- The local four-factor comparison for K=k(√−δ) and F=k(√δ).
The signs of −δ and δ differ by χ₄ at all retained places. -/
law chiFour_fiber (eps eta z : Complex) :
    quadraticEuler (eps*eta) z * (1-eps*z) =
      (1-z) * quadraticEuler eta (eps*z)

abbrev NormTwistFamily (Base : Type u) := (k : Base) → {q : Nat} → DirichletChar q → Complex → Complex

/-- A retained good place has odd norm and a sign for the residue of δ. -/
structure EulerPlace where
  norm : Nat
  odd : norm % 2 = 1
  positiveNorm : 1 < norm
  splitDelta : Bool

def EulerPlace.signDelta (v : EulerPlace) : Complex := if v.splitDelta then 1 else -1

noncomputable def EulerPlace.variableAt {q : Nat} (v : EulerPlace) (χ : DirichletChar q)
    (s : Complex) : Complex := χ v.norm * Complex.cpow v.norm (-s)

noncomputable def cmEulerDenom {q : Nat} (χ : DirichletChar q) (v : EulerPlace) (s : Complex) : Complex :=
  let z := v.variableAt χ s
  quadraticEuler ((chiFour v.norm)*v.signDelta) z * (1-(chiFour v.norm)*z)

noncomputable def realEulerDenom {q : Nat} (χ : DirichletChar q) (v : EulerPlace) (s : Complex) : Complex :=
  let z := v.variableAt χ s
  (1-z) * quadraticEuler v.signDelta ((chiFour v.norm)*z)

/-- Frobenius comparison on any finite Euler truncation, with identical deletions. -/
theorem partial_euler_comparison {q : Nat} (χ : DirichletChar q) (vs : List EulerPlace) (s : Complex) :
    (vs.map (fun v => cmEulerDenom χ v s)).prod = (vs.map (fun v => realEulerDenom χ v s)).prod :=
  congrArg List.prod (List.map_congr_left (fun v _ => chiFour_fiber (chiFour v.norm) v.signDelta (v.variableAt χ s)))

abbrev lifted {q : Nat} (χ : DirichletChar q) : DirichletChar (4*q) :=
  DirichletChar.changeLevel (Nat.dvd_mul_left ..) χ

abbrev twisted {q : Nat} (χ : DirichletChar q) : DirichletChar (4*q) :=
  DirichletChar.changeLevel (Nat.dvd_mul_right ..) chiFour * lifted χ

/-- Data supplied by Euler convergence, pole removal, and change of conductor.
The limits are needed only in Re(s)>1, where the underlying products converge.
Finite and pole corrections on both sides are allowed to differ. -/
structure CMNormComparison {Base : Type u} (L : NormTwistFamily Base) (K k F : Base)
    {q : Nat} (χ : DirichletChar q) where
  places : Nat → List EulerPlace
  (common correctionCM correctionReal levelCorrection : Complex → Complex)
  cmLimit : ∀ s : Complex, 1 < s.re → SeqLimit
    (fun n => common s / ((places n).map (fun v => cmEulerDenom (lifted χ) v s)).prod)
    (correctionCM s * L K (lifted χ) s * L k (twisted χ) s)
  realLimit : ∀ s : Complex, 1 < s.re → SeqLimit
    (fun n => common s / ((places n).map (fun v => realEulerDenom (lifted χ) v s)).prod)
    (correctionReal s * L k (lifted χ) s * L F (twisted χ) s)
  analytic : AnalyticOn (fun s => correctionCM s * L K (lifted χ) s * L k (twisted χ) s -
      correctionReal s * L k (lifted χ) s * L F (twisted χ) s) (fun s => 1/2 < s.re)
  realCorrectionUnit : ∀ s : Complex, 1/2 < s.re → s ≠ 1 → correctionReal s ≠ 0
  changeLevel : ∀ s, L K (lifted χ) s = L K χ s * levelCorrection s
  atOne : L K χ 1 ≠ 0

def totallyReal_normTwist {Base : Type u} (realBase : Base → Prop)
    (L : NormTwistFamily Base) (q : Nat) (s : Complex) : Prop :=
  ∀ k, realBase k → ∀ χ : DirichletChar q, L k χ s ≠ 0

/-- Continue the good-place comparison analytically, remove bad factors and
descend from level 4q. The principal pole at 1 has its own input. -/
theorem cm_normTwist {Base : Type u} {realBase : Base → Prop} {L : NormTwistFamily Base}
    {K k F : Base} {q : Nat} {χ : DirichletChar q} (D : CMNormComparison L K k F χ)
    (rk : realBase k) (rF : realBase F) {s : Complex} (hs : 1/2 < s.re)
    (tr : totallyReal_normTwist realBase L (4*q) s) : L K χ s ≠ 0 := by
  by_cases one : s = 1
  · exact one ▸ D.atOne
  have eq (z : Complex) (hz : 1 < z.re) := (D.cmLimit z hz).unique (by
    simpa only [partial_euler_comparison] using D.realLimit z hz)
  have center : (1/2:Real) < (2:Complex).re := by change (1/2:Real)<2; grind only
  have van := identity_on_halfPlane D.analytic center (by
    refine ⟨1, by grind only, fun z hz => ?_⟩
    have h := Complex.re_le_cNorm ((2:Complex)-z)
    rw [Complex.sub_re, show (2:Complex)-z = -(z-2) by grind only, Complex.cNorm_neg] at h
    have same := eq z (by change (2:Real)-z.re ≤ _ at h; grind only)
    change _ - _ = 0
    rw [same, AddCommGroup.sub_self]) s hs
  intro z
  have l0 := D.changeLevel s
  rw [z,Semiring.zero_mul] at l0
  have nz1 := D.realCorrectionUnit s hs one
  have nz2 := tr k rk (lifted χ)
  have nz3 := tr F rF (twisted χ)
  change _ - _ = 0 at van
  rw [l0, Semiring.mul_zero, Semiring.zero_mul] at van
  have prod0 : D.correctionReal s * L k (lifted χ) s * L F (twisted χ) s = 0 := by grind only
  exact (Field.of_mul_eq_zero prod0).elim (fun h => (Field.of_mul_eq_zero h).elim nz1 nz2) nz3

/-- The embedding-independent central conjugation hypothesis chooses which
Euler dictionary is needed. The real branch uses only change of conductor.
The CM branch asks for the two real comparison fields and their Euler data. -/
theorem centralConj_normTwist {Base : Type u} (model : Base → Type u) [∀ k, Field (model k)]
    (L : NormTwistFamily Base) (B : Base) (emb : Embedding (model B))
    (central : CentralConjugation (model B)) {q : Nat} (χ : DirichletChar q)
    (realChange : TotallyReal (model B) → ∀ s, ∃ e, L B (lifted χ) s = L B χ s * e)
    (cmData : ∀ u : model B, CMBasis u → ∃ k F, TotallyReal (model k) ∧
      TotallyReal (model F) ∧ Nonempty (CMNormComparison L B k F χ))
    {s : Complex} (hs : 1/2 < s.re)
    (tr : totallyReal_normTwist (fun k => TotallyReal (model k)) L (4*q) s) :
    L B χ s ≠ 0 := by
  rcases totallyReal_or_cm_of_centralConj emb central with real | ⟨u,basis⟩
  · obtain ⟨e,h⟩ := realChange real s
    intro zero
    apply tr B real (lifted χ)
    rw [h, zero, Semiring.zero_mul]
  · obtain ⟨k,F,rk,rF,⟨D⟩⟩ := cmData u basis
    exact cm_normTwist D rk rF hs tr

/-- The CM host and its parameter determine the quadratic character, degree
and both discriminants. Only the indexed heights vary with the geometric model. -/
structure ColmezHost where
  degree : Nat
  (absDiscCM absDiscReal : Nat)
  quadraticL : Complex → Complex
  Model : Type
  height : Model → Fin (2^degree) → Real

def AveragedColmez (P : ColmezHost) : Prop :=
  ∀ M : P.Model, (List.ofFn (P.height M)).sum / (2:Real)^P.degree =
    -(1/2:Real) * (deriv P.quadraticL 0 / P.quadraticL 0).re -
      (1/4:Real) * Real.log ((P.absDiscCM : Real) / P.absDiscReal)

/-- An odd Ribet datum specifies the smoothed integral group-ring word, sharp
involution, map to the minus ring, and zeroth Fitting ideal of the extended
full contragredient ray-class dual. The reference constructs these objects. -/
structure OddRibetLayer where
  (IntegralWord MinusRing : Type)
  smoothedWord : IntegralWord
  sharp : IntegralWord → IntegralWord
  toMinus : IntegralWord → MinusRing
  inFittingOfExtendedRayDual : MinusRing → Prop

def DasguptaKakde (D : OddRibetLayer) : Prop :=
  D.inFittingOfExtendedRayDual (D.toMinus (D.sharp D.smoothedWord))

/-- Number-field dictionary for one dyadic layer H=E(μ_(2^b)) over E⁺.
Normalized additive orders use none at zero. Inverse translates are taken
in the finite quotient Gal(H/E⁺), numbered by Fin order. -/
structure DyadicLayer where
  (BasePlace LayerPlace FieldUnit : Type)
  H : Type
  [fieldH : Field H]
  unitValue : FieldUnit → H
  degree : Nat
  residueChar : BasePlace → Nat
  below : LayerPlace → BasePlace
  order : Nat
  identity : Fin order
  compose : Fin order → Fin order → Fin order
  inverse : Fin order → Fin order
  act : Fin order → LayerPlace → LayerPlace
  ord : LayerPlace → H → Option Int
  ordUnit : LayerPlace → FieldUnit → Int
  ordUnit_eq : ∀ w u, ord w (unitValue u) = some (ordUnit w u)
  hasUnitSubStar : Prop
  eulerReading : BasePlace → (Fin order → Complex) → Complex

attribute [local instance] DyadicLayer.fieldH

/-- Specialization of DKSW Theorem 1.1. The auxiliary place is smooth, the
selected prime splits completely, and the same unit satisfies all readings. -/
def DKSWDyadicUnits (D : DyadicLayer) : Prop :=
  D.hasUnitSubStar → ∀ q, D.residueChar q ≠ 2 → D.degree + 1 < D.residueChar q →
  ∀ p, D.residueChar p ≠ 2 → p ≠ q →
  ∀ P, D.below P = p → (∀ g, D.act g P = P → g = D.identity) →
  ∃ u : D.FieldUnit,
    (∀ w, D.below w ≠ p → D.ordUnit w u = 0) ∧
    (∀ φ : Embedding D.H, Complex.cNorm (φ.eval (D.unitValue u)) = 1) ∧
    (∀ χ : Fin D.order → Complex, χ D.identity = 1 →
      (∀ g, χ g ≠ 0) → (∀ g h, χ (D.compose g h) = χ g * χ h) →
      (List.ofFn (fun g => χ g * ((D.ordUnit (D.act (D.inverse g) P) u : Int) : Complex))).sum =
        D.eulerReading q χ) ∧
    (∀ w, D.below w = q → D.ord w (D.unitValue u - 1) = none ∨
      ∃ n : Int, 0 < n ∧ D.ord w (D.unitValue u - 1) = some n)

/-- Typed indexes stand for actual fields and source data. In particular the
odd predicate is required only for layer Ribet data on a unit-substar CM host. -/
structure LiteratureDictionary where
  (RealField CMField : Type)
  Parameter : RealField → Type
  colmez : (k : RealField) → Parameter k → ColmezHost
  dyadic : CMField → Nat → DyadicLayer
  unitSubStar : CMField → Prop
  dyadicSubStar : ∀ E b, (dyadic E b).hasUnitSubStar ↔ unitSubStar E
  Ribet : CMField → Nat → Nat → Type
  odd : (E : CMField) → (p b : Nat) → Ribet E p b → OddRibetLayer

/-- The three inputs are explicit local hypotheses on a single dictionary. -/
structure ERHLiteratureInputs (I : LiteratureDictionary) : Prop where
  averagedColmez : ∀ k P, AveragedColmez (I.colmez k P)
  dasguptaKakde : ∀ E, I.unitSubStar E → ∀ p b, NatPrime p → p ≠ 2 →
    ∀ D, DasguptaKakde (I.odd E p b D)
  dkswDyadicUnits : ∀ E b, DKSWDyadicUnits (I.dyadic E b)

/-- Each base and parameter has its own family of admissible data and permitted
secondary cutoffs. All shifts keep the same primary data witness. -/
structure StarFamily (Base : Type u) where
  Param : Base → Type u
  Datum : (k : Base) → Param k → Type u
  admissible : ∀ {k P}, Datum k P → Real → Real → Prop
  allowed : ∀ {k P}, Datum k P → Real → Prop
  (m remainder budget : ∀ {k P}, Datum k P → Real → Real)

def ERHStarBound {Base : Type u} (S : StarFamily Base) (k : Base) (P : S.Param k) : Prop :=
  ∀ ε : Real, 0 < ε → ε < 1/100 → EventuallyAtTop fun x =>
    ∃ D : S.Datum k P, S.admissible D ε x ∧
      ∀ u, S.allowed D u → S.m D u * S.remainder D u ≤ S.budget D u

noncomputable def rationalFamily : StarFamily Unit where
  Param _ := Parameters
  Datum _ P := ScaleData Real P
  admissible D ε x := D.HasRealPrimeData ∧ D.Admissible ∧ D.logX = Real.log x ∧
    D.logB = x^ε ∧ D.logX₁ = x^(ε/6) ∧ (D.tops : Real)/D.logB ≤ D.thick
  allowed D u := D.SecondaryScale u
  m D _ := D.m
  remainder D u := (D.withSecondary u).remainder
  budget D u := (D.withSecondary u).logB^2 * (D.withSecondary u).budget

theorem rational_star_iff (P : Parameters) :
    ERHStarBound rationalFamily () P ↔ StarBound P := by
  constructor
  · intro h ε hp hε
    obtain ⟨X,H⟩ := h ε hp hε
    refine ⟨X, fun x hx => ?_⟩
    obtain ⟨D,⟨a,b,c,d,e,f⟩,w⟩ := H x hx
    exact ⟨D,a,b,c,d,e,f,w⟩
  · intro h ε hp hε
    obtain ⟨X,H⟩ := h ε hp hε
    refine ⟨X, fun x hx => ?_⟩
    obtain ⟨D,a,b,c,d,e,f,w⟩ := H x hx
    exact ⟨D,⟨a,b,c,d,e,f⟩,w⟩

/-- The signed remainder identity after clearing the base degree. The relative
degree and Euler totient occur separately in f = [k:kᵃᵇ] φ(q₀) #aPlaces. -/
structure RayDatum where
  (degree relativeDegree phi m a aPlaces bPlaces logB total ray ray₁ mixed₁ : Real)
  degree_pos : 0 < degree
  a_pos : 0 < a
  bPlaces_pos : 0 < bPlaces
  aPlaces_nn : 0 ≤ aPlaces
  m_pos : 0 < m
  relative_nn : 0 ≤ relativeDegree
  phi_nn : 0 ≤ phi
  logB_nn : 0 ≤ logB
  density : aPlaces ≤ bPlaces*logB
  balance : degree*total = a*(bPlaces*(ray-ray₁)+degree*aPlaces*mixed₁)

def RayDatum.star (D : RayDatum) : Prop :=
  D.m*D.total ≤ D.relativeDegree*D.phi*D.aPlaces*D.a*D.logB^5

/-- Specialize ERHStarBound to totally real data. The selector owns the actual
totally real field, its parameters, and its admissibility at x. -/
noncomputable def rayFamily {Base : Type u} (Param : Base → Type u)
    (Datum : (k : Base) → Param k → Type u)
    (select : ∀ {k P}, Datum k P → Real → Real → Prop)
    (read : ∀ {k P}, Datum k P → RayDatum) : StarFamily Base where
  Param := Param
  Datum := Datum
  admissible := @select
  allowed _ _ := True
  m D _ := (read D).m
  remainder D _ := (read D).total
  budget D _ := (read D).relativeDegree*(read D).phi*(read D).aPlaces*(read D).a*(read D).logB^5

/-- The signed remainder ledger and (⋆) give the one-sided estimate. A common
bound for the two tails at x₁ incurs the precise weight 1+[k:ℚ]log b. -/
theorem ray_bound_of_star (D : RayDatum) (star : D.star) {tail : Real}
    (h₁ : Real.abs D.ray₁ ≤ tail) (h₂ : Real.abs D.mixed₁ ≤ tail) :
    D.ray ≤ D.degree*D.relativeDegree*D.phi*D.logB^6/D.m +
      tail + D.degree*D.logB*tail := by
  have den := OrderedRing.mul_pos (OrderedRing.mul_pos D.m_pos D.a_pos) D.bPlaces_pos
  have main := OrderedRing.mul_le_mul_of_nonneg_left star (Preorder.le_of_lt D.degree_pos)
  have logpow : 0 ≤ D.logB^5 := by
    have four := OrderedRing.sq_nonneg (a := D.logB^2)
    have := OrderedRing.mul_nonneg four D.logB_nn
    grind only
  have budget_n := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (Preorder.le_of_lt D.degree_pos) D.relative_nn) D.phi_nn)
    (OrderedRing.mul_nonneg (Preorder.le_of_lt D.a_pos) logpow)
  have bounded := OrderedRing.mul_le_mul_of_nonneg_left D.density budget_n
  have tnn := IsPreorder.le_trans _ _ _ (Real.abs_nonneg _) h₂
  have t1 := ((Real.abs_le_iff _ _).mp h₁).2
  have t2 := ((Real.abs_le_iff _ _).mp h₂).1
  have tail1 := OrderedRing.mul_le_mul_of_nonneg_left t1 (Preorder.le_of_lt den)
  have wt := OrderedRing.mul_nonneg (Preorder.le_of_lt (OrderedRing.mul_pos
    (OrderedRing.mul_pos D.m_pos D.a_pos) D.degree_pos)) D.aPlaces_nn
  have tail2 := OrderedRing.mul_le_mul_of_nonneg_left t2 wt
  have densTail := OrderedRing.mul_le_mul_of_nonneg_left D.density
    (OrderedRing.mul_nonneg (Preorder.le_of_lt (OrderedRing.mul_pos
      (OrderedRing.mul_pos D.m_pos D.a_pos) D.degree_pos)) tnn)
  have cancel := Field.div_mul_cancel (x := D.degree*D.relativeDegree*D.phi*D.logB^6)
    (Preorder.ne_of_gt D.m_pos)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right D.m_pos).mp
  rw [Semiring.right_distrib, Semiring.right_distrib, cancel]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (OrderedRing.mul_pos D.a_pos D.bPlaces_pos)).mp
  have balance := congrArg (fun y => D.m*y) D.balance
  have mp := D.m_pos
  grind only

/-- Substitute a secondary cutoff exp(l) into a 1/33-power tail. The logarithmic
cutoff alone gives the arbitrary target exponent A once the PNT threshold holds. -/
law pnt_at_x₁ {x l A : Real} (hx : 0 < x) (cutoff : 33*A*Real.log x ≤ l) :
    (Real.exp l)^(-(1/33:Real)) ≤ x^(-A)

theorem ray_bound_at_x₁ (D : RayDatum) (star : D.star) {x l A : Real}
    (hx : 0 < x) (cutoff : 33*A*Real.log x ≤ l)
    (rayPNT : Real.abs D.ray₁ ≤ (Real.exp l)^(-(1/33:Real)))
    (mixedPNT : Real.abs D.mixed₁ ≤ (Real.exp l)^(-(1/33:Real))) :
    D.ray ≤ D.degree*D.relativeDegree*D.phi*D.logB^6/D.m +
      x^(-A) + D.degree*D.logB*x^(-A) :=
  ray_bound_of_star D star (IsPreorder.le_trans _ _ _ rayPNT (pnt_at_x₁ hx cutoff))
    (IsPreorder.le_trans _ _ _ mixedPNT (pnt_at_x₁ hx cutoff))

/-- From an eventual 1/33-power PNT bound for two remainder functions, deduce
the simultaneous power saving at every sufficiently large secondary cutoff. -/
theorem eventually_pnt_at_x₁ (ray mixed : Real → Real) {A : Real} (hA : 0 < A)
    (pnt : EventuallyAtTop fun y => Real.abs (ray y) ≤ y^(-(1/33:Real)) ∧
      Real.abs (mixed y) ≤ y^(-(1/33:Real))) :
    EventuallyAtTop fun x => ∀ l, 33*A*Real.log x ≤ l →
      Real.abs (ray (Real.exp l)) ≤ x^(-A) ∧ Real.abs (mixed (Real.exp l)) ≤ x^(-A) := by
  obtain ⟨Y,H⟩ := pnt
  let T := 1+Real.abs Y
  have pos : 0 < T := by dsimp [T]; have := Real.abs_nonneg Y; grind only
  have yt : Y ≤ T := by
    dsimp [T]; have := ((Real.abs_le_iff Y _).mp (show Real.abs Y ≤ Real.abs Y from le_refl _)).2
    grind only
  have a : 0 < 33*A := OrderedRing.mul_pos (by grind only) hA
  refine ⟨Real.exp (Real.log T/(33*A)), fun x hx l hl => ?_⟩
  have xpos := Preorder.lt_of_lt_of_le (Real.exp_pos _) hx
  have logh := Real.log_mono_positive (Real.exp_pos _) hx
  rw [Real.log_exp] at logh
  have m := OrderedRing.mul_le_mul_of_nonneg_right logh (Preorder.le_of_lt a)
  rw [Field.div_mul_cancel (Preorder.ne_of_gt a)] at m
  have hlarge := Real.exp_mono (show Real.log T ≤ l by grind only)
  rw [Real.exp_log pos] at hlarge
  obtain ⟨r,s⟩ := H (Real.exp l) (IsPreorder.le_trans _ _ _ yt hlarge)
  have small := pnt_at_x₁ xpos hl
  exact ⟨IsPreorder.le_trans _ _ _ r small, IsPreorder.le_trans _ _ _ s small⟩

open Kernel.Ledger in
/-- A funding posting and its inverse certify the signed (⋆) inequality by
closing a balanced two-entry portfolio, for either base-field geometry. -/
theorem star_of_ledger {Base : Type u} {S : StarFamily Base} {k : Base} {P : S.Param k}
    {T : Type} [Field T] (A : Account T Real)
    (funding : ∀ ε : Real, 0 < ε → ε < 1/100 → EventuallyAtTop fun x =>
      ∃ D : S.Datum k P, S.admissible D ε x ∧ ∀ u, S.allowed D u →
        ∃ t : T, LedgerBound A t (S.budget D u) ∧
          LedgerBound A t⁻¹ (-(S.m D u * S.remainder D u))) : ERHStarBound S k P := by
  intro ε hp hε
  obtain ⟨X,H⟩ := funding ε hp hε
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨D,adm,post⟩ := H x hx
  refine ⟨D,adm,fun u hu => ?_⟩
  obtain ⟨t,f,r⟩ := post u hu
  have closed := (f.mul r).closed (Field.mul_inv_cancel f.nonzero)
  grind only

#print axioms totallyReal_or_cm_of_centralConj
#print axioms partial_euler_comparison
#print axioms cm_normTwist
#print axioms centralConj_normTwist
#print axioms rational_star_iff
#print axioms ray_bound_at_x₁
#print axioms eventually_pnt_at_x₁
#print axioms star_of_ledger

end RH.ERH
