prelude
import Foundations.ToN.Kernel

/-!
# Deductions among the ZFC principles

Work inside a single domain U with an arbitrary membership relation.
Each conclusion says that a witness belongs to U. The hypotheses name
the exact instances of Replacement, Separation and classical decisions
used in the deduction. No global choice of witnesses is required.

The four projections give Empty Set, Pairing, Separation and bounded
Union, in that order. The last deduction isolates the remaining task
for Union in U, namely finding a set containing every point of every row.
-/
proof dependencies {U : Type u} (mem : U → U → Prop) :=
  let someSet (P : U → Prop) := ∀ Q : Prop, (∀ x, P x → Q) → Q
  let iff (P Q : Prop) := And (P → Q) (Q → P)
  let decide (P : Prop) := Or P (Not P)
  let represents (P : U → Prop) := someSet fun a => ∀ x, iff (mem x a) (P x)
  let empty (e : U) := ∀ x, Not (mem x e)
  let successor (x y : U) := ∀ z, iff (mem z y) (Or (mem z x) (Eq z x))
  let infinity := someSet fun i =>
    And (someSet fun e => And (mem e i) (empty e))
        (∀ x, mem x i → someSet fun y => And (mem y i) (successor x y))
  have emptySet (inf : infinity) : someSet empty :=
    fun Q give => inf Q fun _ step => step.left Q fun e h => give e h.right

  -- An exact image under a single functional formula.
  let functional (R : U → U → Prop) :=
    ∀ x, someSet fun y => And (R x y) (∀ z, R x z → Eq z y)
  let replacement (R : U → U → Prop) :=
    functional R → ∀ a, represents fun y => someSet fun x => And (mem x a) (R x y)
  let branch (P : U → Prop) (f : U → U) (b x y : U) :=
    Or (And (P x) (Eq y (f x))) (And (Not (P x)) (Eq y b))
  have single (P : U → Prop) (f : U → U) (b : U) (d : ∀ x, decide (P x)) :
      functional (branch P f b) :=
    fun x _ give => Or.rec
      (fun p => give (f x) ⟨Or.inl ⟨p,rfl⟩, fun _ =>
         Or.rec (fun h => h.right) (fun h => False.elim (h.left p))⟩)
      (fun np => give b ⟨Or.inr ⟨np,rfl⟩, fun _ =>
         Or.rec (fun h => False.elim (np h.left)) (fun h => h.right)⟩) (d x)

  -- The empty member e and its successor are distinct inputs. Map them
  -- to a and b. Every other input also maps to b.
  have pairing (inf : infinity) (a b : U)
      (eq : ∀ x e : U, decide (Eq x e))
      (replace : ∀ e, replacement (branch (fun x => Eq x e) (fun _ => a) b)) :
      represents (fun y => Or (Eq y a) (Eq y b)) :=
    fun Q give => inf Q fun i step => step.left Q fun e start =>
      step.right e start.left Q fun s next =>
        have ne : Ne s e :=
          fun h => start.right e (Eq.subst (motive := mem e) h ((next.right e).right (Or.inr rfl)))
        replace e (single _ _ _ (fun x => eq x e)) i Q fun pair spec =>
          give pair fun y =>
            ⟨fun h => (spec y).left h _ fun _ u =>
               Or.rec (fun v => Or.inl v.right) (fun v => Or.inr v.right) u.right,
             fun h => (spec y).right fun _ witness => Or.rec
               (fun v => witness e ⟨start.left, Or.inl ⟨rfl,v⟩⟩)
               (fun v => witness s ⟨next.left, Or.inr ⟨ne,v⟩⟩) h⟩

  -- Keep each match. If there is one, it can absorb all nonmatches.
  let separate (a : U) (P : U → Prop) := represents (fun x => And (mem x a) (P x))
  have separation (zero : someSet empty) (a : U) (P : U → Prop)
      (point : ∀ x, decide (P x)) (hit : decide (someSet fun x => And (mem x a) (P x)))
      (replace : ∀ b, replacement (branch P id b)) : separate a P :=
    fun Q give => Or.rec
      (fun yes => yes Q fun b hb =>
        replace b (single P id b point) a Q fun result spec =>
          let good (x : U) := And (mem x a) (P x)
          give result fun y =>
            ⟨fun h => (spec y).left h _ fun _ u => Or.rec
              (fun v => Eq.subst (motive := good) v.right.symm ⟨u.left,v.left⟩)
              (fun v => Eq.subst (motive := good) v.right.symm hb) u.right,
             fun h => (spec y).right fun _ witness => witness y ⟨h.left, Or.inl ⟨h.right,rfl⟩⟩⟩)
      (fun no => zero Q fun e he => give e fun y =>
        ⟨fun h => False.elim (he y h), fun h => False.elim (no fun _ witness => witness y h)⟩) hit

  let inside (a x : U) := someSet fun row => And (mem row a) (mem x row)
  have boundedUnion (a b : U) (upper : ∀ x, inside a x → mem x b)
      (cut : separate b (inside a)) : represents (inside a) :=
    fun Q give => cut Q fun u spec => give u fun x =>
      ⟨fun h => ((spec x).left h).right, fun h => (spec x).right ⟨upper x h,h⟩⟩
  And.intro emptySet (And.intro pairing (And.intro separation boundedUnion))
