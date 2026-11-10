import ProofConstruction.PrimeFoundation

/-!
Certified isomorphisms of bare prime compositions.

The constructors below are proof data, not new native glyphs. `Iso` is generated
by explicit unit, association, exchange, and congruence rules. Equality of the
original prime-exponent normal forms is proved equivalent to this relation;
it is not used as the definition of the relation.

The empty prime composition is the multiplicative unit. Its normal point is
the origin of exponent space, which reads as the scalar one, not scalar zero.
-/
namespace PrimeFoundation

inductive Spin where
  | unit : Spin
  | axis : Nat → Spin
  | compose : Spin → Spin → Spin

namespace Spin

def normal : Spin → Point
  | .unit => Point.origin
  | .axis k => Point.axis k
  | .compose a b => Point.compose (normal a) (normal b)

/-- A derivation using only the commutative-monoid composition rules. -/
inductive Iso : Spin → Spin → Prop
  | refl (a) : Iso a a
  | symm {a b} : Iso a b → Iso b a
  | trans {a b c} : Iso a b → Iso b c → Iso a c
  | unit_left (a) : Iso (.compose .unit a) a
  | unit_right (a) : Iso (.compose a .unit) a
  | assoc (a b c) : Iso (.compose (.compose a b) c) (.compose a (.compose b c))
  | comm (a b) : Iso (.compose a b) (.compose b a)
  | congr {a a' b b'} : Iso a a' → Iso b b' → Iso (.compose a b) (.compose a' b')

theorem Iso.sound {a b : Spin} (h : Iso a b) : normal a = normal b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | unit_left => rfl
  | unit_right a => exact (Point.compose_comm (normal a) Point.origin).trans rfl
  | assoc a b c => exact Point.compose_assoc (normal a) (normal b) (normal c)
  | comm a b => exact Point.compose_comm (normal a) (normal b)
  | congr _ _ ih₁ ih₂ =>
    change Point.compose _ _ = Point.compose _ _
    rw [ih₁, ih₂]

/-- A canonical, right-associated tree for an ordered list of prime axes. -/
def ofSteps : List Nat → Spin
  | [] => .unit
  | k :: ks => .compose (.axis k) (ofSteps ks)

def quote (p : Point) : Spin := ofSteps p.steps

theorem normal_ofSteps : ∀ (ks : List Nat) (h : Rises 0 ks),
    normal (ofSteps ks) = (⟨ks, h⟩ : Point)
  | [], _ => rfl
  | k :: ks, h => by
    change Point.compose (Point.axis k) (normal (ofSteps ks)) = _
    rw [normal_ofSteps ks h.tail]
    exact (Point.split_first h).symm

theorem normal_quote (p : Point) : normal (quote p) = p :=
  normal_ofSteps p.steps p.rises

/-- An explicit exchange, constructed from association and commutativity. -/
theorem exchange (a b c : Spin) :
    Iso (.compose a (.compose b c)) (.compose b (.compose a c)) :=
  .trans (.symm (.assoc a b c))
    (.trans (.congr (.comm a b) (.refl c)) (.assoc b a c))

/-- Insert an axis in its sorted position by certified adjacent exchanges. -/
theorem insert_iso (k : Nat) : ∀ js : List Nat,
    Iso (.compose (.axis k) (ofSteps js)) (ofSteps (place k js))
  | [] => .refl _
  | j :: js => by
    change Iso (.compose (.axis k) (.compose (.axis j) (ofSteps js)))
      (ofSteps (bif Nat.ble k j then k :: j :: js else j :: place k js))
    cases h : Nat.ble k j with
    | true => exact .refl _
    | false =>
      exact .trans (exchange (.axis k) (.axis j) (ofSteps js))
        (.congr (.refl (.axis j)) (insert_iso k js))

/-- Merge two sorted forms by a derivation, retaining every occurrence. -/
theorem merge_iso : ∀ ks js : List Nat,
    Iso (.compose (ofSteps ks) (ofSteps js)) (ofSteps (merge ks js))
  | [], _js => .unit_left _
  | k :: ks, js =>
    .trans (.assoc (.axis k) (ofSteps ks) (ofSteps js))
      (.trans (.congr (.refl (.axis k)) (merge_iso ks js))
        (insert_iso k (merge ks js)))

/-- The normalization procedure returns an actual isomorphism derivation. -/
theorem normalization_iso : ∀ a : Spin, Iso a (quote (normal a))
  | .unit => .refl _
  | .axis _k => .symm (.unit_right _)
  | .compose a b =>
    .trans (.congr (normalization_iso a) (normalization_iso b))
      (merge_iso (normal a).steps (normal b).steps)

/-- Equality of normal forms constructs a derivation through that common form. -/
theorem Iso.complete {a b : Spin} (h : normal a = normal b) : Iso a b := by
  apply Iso.trans (normalization_iso a)
  rw [h]
  exact .symm (normalization_iso b)

theorem iso_iff_normal_eq (a b : Spin) : Iso a b ↔ normal a = normal b :=
  ⟨Iso.sound, Iso.complete⟩

/-- Every canonical prime-exponent point is represented by a composition tree. -/
theorem normal_surjective : ∀ p : Point, ∃ a : Spin, normal a = p :=
  fun p => ⟨quote p, normal_quote p⟩

/-- Fixed generators retain their identities; an isomorphism cannot replace one
prime axis by a different prime axis. -/
theorem axis_iso_iff (i j : Nat) : Iso (.axis i) (.axis j) ↔ i = j := by
  constructor
  · intro h
    exact (List.cons.inj (congrArg Point.steps h.sound)).1
  · intro h
    cases h
    exact .refl _

theorem Iso.axis_multiplicity {a b : Spin} (h : Iso a b) (k : Nat) :
    along k (normal a).steps = along k (normal b).steps :=
  congrArg (fun p : Point => along k p.steps) h.sound

theorem double_axis_not_single (k : Nat) :
    ¬ Iso (.compose (.axis k) (.axis k)) (.axis k) := by
  intro h
  have hs := congrArg Point.size h.sound
  change Point.size (Point.compose (Point.axis k) (Point.axis k)) = 1 at hs
  rw [Point.size_compose] at hs
  change 2 = 1 at hs
  exact Nat.noConfusion (Nat.succ.inj hs)

/-- The original one-rule theorem supplies a prime derivation for each nonunit
normal form. The empty product is deliberately outside this axiom derivation. -/
theorem normal_derives (a : Spin) (h : normal a ≠ Point.origin) :
    Point.Derives Point.IsAxis (normal a) := Point.axes_derive _ h

theorem derives_iff_not_iso_unit (a : Spin) :
    Point.Derives Point.IsAxis (normal a) ↔ ¬ Iso a .unit := by
  constructor
  · intro h hi
    have hs := h.size_pos (fun _ hx => hx.ne_origin)
    rw [hi.sound] at hs
    exact Nat.not_succ_le_zero 0 hs
  · intro h
    apply normal_derives a
    intro hn
    exact h (Iso.complete hn)

/-- Reading uses the original prime-index and factor-path bridge. -/
def ReadsNatural (a : Spin) (n : Nat) : Prop :=
  ∃ ps, Reads (normal a).steps ps ∧ Path n ps

theorem unit_reads_one : ReadsNatural .unit 1 := ⟨[], .nil, .root⟩

theorem reads_positive {a : Spin} {n : Nat} (h : ReadsNatural a n) : 1 ≤ n := by
  obtain ⟨_, _, hp⟩ := h
  exact hp.pos

theorem no_composition_reads_zero (a : Spin) : ¬ ReadsNatural a 0 :=
  fun h => Nat.not_succ_le_zero 0 (reads_positive h)

theorem unit_does_not_read_zero : ¬ ReadsNatural .unit 0 := no_composition_reads_zero _

/-- Renaming is a change of independent generators, not numerical equality
between the original fixed prime labels. -/
def rename (f : Nat → Nat) : Spin → Spin
  | .unit => .unit
  | .axis k => .axis (f k)
  | .compose a b => .compose (rename f a) (rename f b)

theorem Iso.rename {a b : Spin} (h : Iso a b) (f : Nat → Nat) :
    Iso (rename f a) (rename f b) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | unit_left => exact .unit_left _
  | unit_right => exact .unit_right _
  | assoc => exact .assoc _ _ _
  | comm => exact .comm _ _
  | congr _ _ ih₁ ih₂ => exact .congr ih₁ ih₂

theorem rename_inverse (f g : Nat → Nat) (h : ∀ k, g (f k) = k) :
    ∀ a : Spin, rename g (rename f a) = a
  | .unit => rfl
  | .axis k => congrArg Spin.axis (h k)
  | .compose a b => by
    change Spin.compose _ _ = Spin.compose _ _
    rw [rename_inverse f g h a, rename_inverse f g h b]

/-- A renaming with an explicit left inverse preserves and reflects certified
isomorphism. It is reversible on its image; surjectivity is not asserted here. -/
theorem rename_iso_iff (f g : Nat → Nat) (h : ∀ k, g (f k) = k) (a b : Spin) :
    Iso (rename f a) (rename f b) ↔ Iso a b := by
  constructor
  · intro hi
    have ht := hi.rename g
    rw [rename_inverse f g h a, rename_inverse f g h b] at ht
    exact ht
  · intro hi
    exact hi.rename f

/-- A bijective change of the whole prime alphabet induces inverse tree maps
and preserves and reflects isomorphism in both directions. -/
theorem rename_isomorphism (f g : Nat → Nat)
    (hgf : ∀ k, g (f k) = k) (hfg : ∀ k, f (g k) = k) :
    (∀ a : Spin, rename g (rename f a) = a) ∧
    (∀ a : Spin, rename f (rename g a) = a) ∧
    (∀ a b : Spin, Iso (rename f a) (rename f b) ↔ Iso a b) ∧
    (∀ a b : Spin, Iso (rename g a) (rename g b) ↔ Iso a b) :=
  ⟨rename_inverse f g hgf, rename_inverse g f hfg,
    rename_iso_iff f g hgf, rename_iso_iff g f hfg⟩

/-- Collapsing distinct generators creates a false identification, so a
noninjective relabeling is not a reversible change of prime coordinates. -/
theorem collapsed_axes (f : Nat → Nat) {i j : Nat} (hij : i ≠ j) (hf : f i = f j) :
    Iso (rename f (.axis i)) (rename f (.axis j)) ∧ ¬ Iso (.axis i) (.axis j) :=
  ⟨(axis_iso_iff (f i) (f j)).2 hf, fun h => hij ((axis_iso_iff i j).1 h)⟩

#print axioms Iso.sound
#print axioms normalization_iso
#print axioms Iso.complete
#print axioms iso_iff_normal_eq
#print axioms axis_iso_iff
#print axioms double_axis_not_single
#print axioms derives_iff_not_iso_unit
#print axioms unit_reads_one
#print axioms unit_does_not_read_zero
#print axioms rename_iso_iff
#print axioms rename_isomorphism
#print axioms collapsed_axes

end Spin
end PrimeFoundation
