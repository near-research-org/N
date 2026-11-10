prelude
import NIR

set_option autoImplicit false

namespace FTM.CommutativeMonoids

open scoped FTM.Notation

inductive Two where
  | a | b

inductive Three where
  | a | b | c

private theorem two_ab : Two.a ≠ Two.b :=
  fun h => Eq.ndrec (motive := Two.rec (motive := fun _ => Prop) True False) True.intro h

private theorem three_ab : Three.a ≠ Three.b :=
  fun h => Eq.ndrec (motive := Three.rec (motive := fun _ => Prop) True False False) True.intro h

private theorem three_ac : Three.a ≠ Three.c :=
  fun h => Eq.ndrec (motive := Three.rec (motive := fun _ => Prop) True False False) True.intro h

private theorem three_bc : Three.b ≠ Three.c :=
  fun h => Eq.ndrec (motive := Three.rec (motive := fun _ => Prop) False True False) True.intro h

private instance : DecidableEq Two :=
  fun x y => match x, y with
  | .a, .a => .isTrue rfl
  | .a, .b => .isFalse two_ab
  | .b, .a => .isFalse (fun h => two_ab h.symm)
  | .b, .b => .isTrue rfl

private instance : DecidableEq Three :=
  fun x y => match x, y with
  | .a, .a => .isTrue rfl
  | .a, .b => .isFalse three_ab
  | .a, .c => .isFalse three_ac
  | .b, .a => .isFalse (fun h => three_ab h.symm)
  | .b, .b => .isTrue rfl
  | .b, .c => .isFalse three_bc
  | .c, .a => .isFalse (fun h => three_ac h.symm)
  | .c, .b => .isFalse (fun h => three_bc h.symm)
  | .c, .c => .isTrue rfl

private def two : Spin Two where
  forward := fun x => match x with | .a => .b | .b => .a
  backward := fun x => match x with | .a => .b | .b => .a
  backward_forward := by intro x; cases x <;> rfl
  forward_backward := by intro x; cases x <;> rfl

private def three : Spin Three where
  forward := fun x => match x with | .a => .b | .b => .c | .c => .a
  backward := fun x => match x with | .a => .c | .b => .a | .c => .b
  backward_forward := by intro x; cases x <;> rfl
  forward_backward := by intro x; cases x <;> rfl

private theorem two_axiom : Axioms two := by
  refine ⟨⟨Two.a⟩, ?_, ?_⟩
  case refine_1 =>
    intro x
    cases x with
    | a => exact fun h => two_ab h.symm
    | b => exact two_ab
  case refine_2 =>
    intro β other project represent inverse commutes
    let decide : DecidableEq β := fun x y =>
      match decEq (represent x) (represent y) with
      | .isTrue h => .isTrue ((inverse x).symm.trans ((congrArg project h).trans (inverse y)))
      | .isFalse h => .isFalse (fun e => h (congrArg represent e))
    cases decide (project Two.a) (project Two.b) with
    | isTrue same =>
      apply Or.inl
      have all : ∀ x, project x = project Two.a := by
        intro x
        cases x with
        | a => rfl
        | b => exact same.symm
      intro x y
      exact ((inverse x).symm.trans (all (represent x))).trans
        (((inverse y).symm.trans (all (represent y))).symm)
    | isFalse different =>
      apply Or.inr
      have injective : ∀ x y, project x = project y → x = y := by
        intro x y h
        cases x <;> cases y
        case a.a => rfl
        case a.b => exact False.elim (different h)
        case b.a => exact False.elim (different h.symm)
        case b.b => rfl
      exact ⟨{
        forward := project
        backward := represent
        backward_forward := fun x => injective _ _ (inverse (project x))
        forward_backward := inverse
        preserves_spin := commutes }, rfl, rfl⟩

private theorem three_axiom : Axioms three := by
  refine ⟨⟨Three.a⟩, ?_, ?_⟩
  case refine_1 =>
    intro x
    cases x with
    | a => exact fun h => three_ab h.symm
    | b => exact fun h => three_bc h.symm
    | c => exact three_ac
  case refine_2 =>
    intro β other project represent inverse commutes
    let decide : DecidableEq β := fun x y =>
      match decEq (represent x) (represent y) with
      | .isTrue h => .isTrue ((inverse x).symm.trans ((congrArg project h).trans (inverse y)))
      | .isFalse h => .isFalse (fun e => h (congrArg represent e))
    have advance {x y : Three} (h : project x = project y) :
        project (three.forward x) = project (three.forward y) :=
      (commutes x).trans ((congrArg other.forward h).trans (commutes y).symm)
    cases decide (project Three.a) (project Three.b) with
    | isTrue same =>
      apply Or.inl
      have shifted : project Three.b = project Three.c := advance same
      have all : ∀ x, project x = project Three.a := by
        intro x
        cases x with
        | a => rfl
        | b => exact same.symm
        | c => exact shifted.symm.trans same.symm
      intro x y
      exact ((inverse x).symm.trans (all (represent x))).trans
        (((inverse y).symm.trans (all (represent y))).symm)
    | isFalse different =>
      apply Or.inr
      have bc : project Three.b ≠ project Three.c := fun h => different (advance (advance h))
      have ca : project Three.c ≠ project Three.a := fun h => different (advance h)
      have injective : ∀ x y, project x = project y → x = y := by
        intro x y h
        cases x <;> cases y
        case a.a => rfl
        case a.b => exact False.elim (different h)
        case a.c => exact False.elim (ca h.symm)
        case b.a => exact False.elim (different h.symm)
        case b.b => rfl
        case b.c => exact False.elim (bc h)
        case c.a => exact False.elim (ca h)
        case c.b => exact False.elim (bc h.symm)
        case c.c => rfl
      exact ⟨{
        forward := project
        backward := represent
        backward_forward := fun x => injective _ _ (inverse (project x))
        forward_backward := inverse
        preserves_spin := commutes }, rfl, rfl⟩

structure Ring extends NIR.Construction.{0} where
  origin : Carrier
  decideEq : DecidableEq Carrier

private def pairDecidableEq {α β : Type}
    (a : DecidableEq α) (b : DecidableEq β) : DecidableEq (α × β) :=
  fun (x, y) (z, w) =>
    match a x z, b y w with
    | .isTrue hx, .isTrue hy => .isTrue (by cases hx; cases hy; rfl)
    | .isFalse hx, _ => .isFalse (fun h => hx (congrArg Prod.fst h))
    | _, .isFalse hy => .isFalse (fun h => hy (congrArg Prod.snd h))

def Ring.together (a b : Ring) : Ring where
  Carrier := a.Carrier × b.Carrier
  spin := @Spin.together _ _ a.decideEq a.spin b.spin a.origin
  generated := @Theorems.spin _ _ a.decideEq _ _ a.generated b.generated a.origin
  origin := (a.origin, b.origin)
  decideEq := pairDecidableEq a.decideEq b.decideEq

def p : Ring where
  Carrier := Two
  spin := two
  generated := .axioms two two_axiom
  origin := .a
  decideEq := inferInstance

def q : Ring where
  Carrier := Three
  spin := three
  generated := .axioms three three_axiom
  origin := .a
  decideEq := inferInstance

def swap : (p.together q).spin ≅ (q.together p).spin where
  forward := fun
    | (.a, .a) => (.a, .a)
    | (.b, .a) => (.b, .a)
    | (.a, .b) => (.c, .a)
    | (.b, .b) => (.a, .b)
    | (.a, .c) => (.b, .b)
    | (.b, .c) => (.c, .b)
  backward := fun
    | (.a, .a) => (.a, .a)
    | (.b, .a) => (.b, .a)
    | (.c, .a) => (.a, .b)
    | (.a, .b) => (.b, .b)
    | (.b, .b) => (.a, .c)
    | (.c, .b) => (.b, .c)
  backward_forward := by intro (x, y); cases x <;> cases y <;> rfl
  forward_backward := by intro (x, y); cases x <;> cases y <;> rfl
  preserves_spin := by intro (x, y); cases x <;> cases y <;> rfl

theorem unequal : ¬ Nonempty ((p.together p).spin ≅ (p.together q).spin) := by
  intro h
  cases h with
  | intro e =>
    have no_return : ∀ y : (p.together q).Carrier,
        (p.together q).spin.forward ((p.together q).spin.forward
          ((p.together q).spin.forward ((p.together q).spin.forward y))) ≠ y := by
      intro (x, y)
      cases x <;> cases y
      case a.a => exact fun h => three_ac (congrArg Prod.snd h).symm
      case a.b => exact fun h => three_ab (congrArg Prod.snd h)
      case a.c => exact fun h => three_bc (congrArg Prod.snd h)
      case b.a => exact fun h => three_ac (congrArg Prod.snd h).symm
      case b.b => exact fun h => three_ab (congrArg Prod.snd h)
      case b.c => exact fun h => three_bc (congrArg Prod.snd h)
    apply no_return (e.forward (Two.a, Two.a))
    have h₁ := e.preserves_spin (Two.a, Two.a)
    have h₂ := (e.preserves_spin ((p.together p).spin.forward (Two.a, Two.a))).trans
      (congrArg (p.together q).spin.forward h₁)
    have h₃ := (e.preserves_spin ((p.together p).spin.forward
      ((p.together p).spin.forward (Two.a, Two.a)))).trans
      (congrArg (p.together q).spin.forward h₂)
    have h₄ := (e.preserves_spin ((p.together p).spin.forward
      ((p.together p).spin.forward ((p.together p).spin.forward (Two.a, Two.a))))).trans
      (congrArg (p.together q).spin.forward h₃)
    exact h₄.symm

inductive Sample where
  | commutes | reversed | mismatch

inductive Product where
  | pp | pq | qp

def sampleTheory : NIR.Theory.{0} where
  Statement := Sample
  Axiom := PUnit
  axiomStatement := fun _ => .commutes
  Rule := PUnit
  Premise := fun _ => PUnit
  premiseStatement := fun _ _ => .commutes
  conclusion := fun _ => .reversed

def encoding : NIR.Encoding Sample (Product × Product) where
  encode := fun statement => match statement with
    | .commutes => (.pq, .qp)
    | .reversed => (.qp, .pq)
    | .mismatch => (.pp, .pq)
  decode := fun pair => match pair with
    | (.pq, .qp) => .commutes
    | (.qp, .pq) => .reversed
    | _ => .mismatch
  roundtrip := by intro statement; cases statement <;> rfl

def compiled := sampleTheory.compile encoding

private def inverse {α β : Type} {a : Spin α} {b : Spin β} (e : a ≅ b) : b ≅ a where
  forward := e.backward
  backward := e.forward
  backward_forward := e.forward_backward
  forward_backward := e.backward_forward
  preserves_spin := fun y => by
    have h := congrArg e.backward (e.preserves_spin (e.backward y))
    rw [e.backward_forward, e.forward_backward] at h
    exact h.symm

def bridge : NIR.Bridge sampleTheory where
  left := fun statement => match statement with
    | .commutes => (p.together q).toConstruction
    | .reversed => (q.together p).toConstruction
    | .mismatch => (p.together p).toConstruction
  right := fun statement => match statement with
    | .commutes => (q.together p).toConstruction
    | .reversed => (p.together q).toConstruction
    | .mismatch => (p.together q).toConstruction
  onAxiom := fun _ => swap
  onRule := fun _ premises => inverse (premises .unit)

def commutation : NIR.Derivation compiled (Product.pq, Product.qp) :=
  compiled.fromAxiom .unit

def reversal : NIR.Derivation compiled (Product.qp, Product.pq) :=
  compiled.applyRule .unit (fun _ => commutation)

def realized : (q.together p).spin ≅ (p.together q).spin :=
  bridge.realize encoding reversal

theorem reject_mismatch : ¬ Nonempty (NIR.Derivation compiled (Product.pp, Product.pq)) := by
  intro h
  cases h with
  | intro construction => exact unequal ⟨bridge.realize encoding construction⟩

theorem faithful : bridge.Faithful := by
  intro statement accepted
  cases statement with
  | commutes => exact ⟨sampleTheory.fromAxiom .unit⟩
  | reversed => exact ⟨sampleTheory.applyRule .unit (fun _ => sampleTheory.fromAxiom .unit)⟩
  | mismatch => exact False.elim (unequal accepted)

theorem sample_equivalence (statement : Sample) :
    Nonempty (NIR.Derivation compiled (encoding.encode statement)) ↔
      Nonempty ((bridge.left statement).spin ≅ (bridge.right statement).spin) :=
  (NIR.encoding_preserves_and_reflects (theory := sampleTheory) encoding statement).trans
    (bridge.equivalence faithful statement)

end FTM.CommutativeMonoids
