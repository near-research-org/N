prelude
import CommutativeMonoids
import Init.Data.Nat.Basic

set_option autoImplicit false

/-! Reversible state-dependent updates in native N spins.  The low spin moves first;
the high update is indexed by the low state before that move.  No commutativity
is assumed.  An ordered circuit, rather than its individual updates, is the return map.
-/
namespace FTM.SpinHolonomy

universe u v

def unit {β : Type v} : Spin β where
  forward := fun y => y
  backward := fun y => y
  backward_forward := fun _ => rfl
  forward_backward := fun _ => rfl

/-- Perform `b` and then `c`.  The reverse order in the inverse is essential. -/
def follow {β : Type v} (b c : Spin β) : Spin β where
  forward := fun y => c.forward (b.forward y)
  backward := fun y => b.backward (c.backward y)
  backward_forward := by intro y; rw [c.backward_forward, b.backward_forward]
  forward_backward := by intro y; rw [b.forward_backward, c.forward_backward]

def reverse {β : Type v} (b : Spin β) : Spin β where
  forward := b.backward
  backward := b.forward
  backward_forward := b.forward_backward
  forward_backward := b.backward_forward

/-- A reversible skew product, built directly as a native spin. -/
def skew {α : Type u} {β : Type v} (a : Spin α) (b : α → Spin β) : Spin (α × β) where
  forward := fun (x,y) => (a.forward x, (b x).forward y)
  backward := fun (x,y) => (a.backward x, (b (a.backward x)).backward y)
  backward_forward := by
    intro (x,y)
    change (a.backward (a.forward x),
      (b (a.backward (a.forward x))).backward ((b x).forward y)) = (x,y)
    rw [a.backward_forward, (b x).backward_forward]
  forward_backward := by
    intro (x,y)
    change (a.forward (a.backward x),
      (b (a.backward x)).forward ((b (a.backward x)).backward y)) = (x,y)
    rw [a.forward_backward, (b (a.backward x)).forward_backward]

/-- Change the high coordinate separately above every low state. -/
def gaugeUpdate {α : Type u} {β : Type v}
    (a : Spin α) (b g : α → Spin β) (x : α) : Spin β :=
  follow (follow (reverse (g x)) (b x)) (g (a.forward x))

/-- Local coordinate changes give an actual native N isomorphism. -/
def gauge {α : Type u} {β : Type v} (a : Spin α) (b g : α → Spin β) :
    Isomorphism (skew a b) (skew a (gaugeUpdate a b g)) where
  forward := fun (x,y) => (x,(g x).forward y)
  backward := fun (x,y) => (x,(g x).backward y)
  backward_forward := by
    intro (x,y)
    change (x,(g x).backward ((g x).forward y)) = (x,y)
    rw [(g x).backward_forward]
  forward_backward := by
    intro (x,y)
    change (x,(g x).forward ((g x).backward y)) = (x,y)
    rw [(g x).forward_backward]
  preserves_spin := by
    intro (x,y)
    change (a.forward x, (g (a.forward x)).forward ((b x).forward y)) =
      (a.forward x, (g (a.forward x)).forward
        ((b x).forward ((g x).backward ((g x).forward y))))
    rw [(g x).backward_forward]

/-- Iterate in chronological order. -/
def run {α : Type u} (a : Spin α) : Nat → α → α
  | 0, x => x
  | n+1, x => run a n (a.forward x)

theorem run_add {α : Type u} (a : Spin α) (m n : Nat) (x : α) :
    run a (m + n) x = run a n (run a m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (a.forward x)

/-- The ordered product along a low orbit.  This definition retains order. -/
def transport {α : Type u} {β : Type v} (a : Spin α) (b : α → Spin β) :
    Nat → α → Spin β
  | 0, _ => unit
  | n+1, x => follow (b x) (transport a b n (a.forward x))

/-- Every iterate separates into the low iterate and the ordered fiber transport. -/
theorem run_skew {α : Type u} {β : Type v} (a : Spin α) (b : α → Spin β)
    (n : Nat) (x : α) (y : β) :
    run (skew a b) n (x,y) = (run a n x, (transport a b n x).forward y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => exact ih (a.forward x) ((b x).forward y)

/-- Exact return criterion: both the low dial and its ordered update must return. -/
theorem return_iff {α : Type u} {β : Type v} (a : Spin α) (b : α → Spin β)
    (n : Nat) (x : α) (y : β) :
    run (skew a b) n (x,y) = (x,y) ↔
      run a n x = x ∧ (transport a b n x).forward y = y := by
  rw [run_skew]
  constructor
  case mp => intro h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  case mpr => intro h; rw [h.1, h.2]

/-- Repeated low circuits are exactly repeated applications of one holonomy.
There is no accumulation error and no assumption that the updates commute. -/
theorem repeated_circuit {α : Type u} {β : Type v}
    (a : Spin α) (b : α → Spin β) (n k : Nat) (x : α) (y : β)
    (closed : run a n x = x) :
    run (skew a b) (n * k) (x,y) = (x, run (transport a b n x) k y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    have h1 : n * (k + 1) = n + n * k := by
      rw [Nat.mul_succ, Nat.add_comm]
    rw [h1, run_add, run_skew a b n x y, closed]
    exact ih ((transport a b n x).forward y)

theorem gauge_transport {α : Type u} {β : Type v}
    (a : Spin α) (b g : α → Spin β) (n : Nat) (x : α) (y : β) :
    (transport a (gaugeUpdate a b g) n x).forward ((g x).forward y) =
      (g (run a n x)).forward ((transport a b n x).forward y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    change (transport a (gaugeUpdate a b g) n (a.forward x)).forward
      ((g (a.forward x)).forward ((b x).forward
        ((g x).backward ((g x).forward y)))) = _
    rw [(g x).backward_forward]
    exact ih (a.forward x) ((b x).forward y)

/-- After any closed low circuit, coordinate changes conjugate the holonomy. -/
def holonomyIso {α : Type u} {β : Type v}
    (a : Spin α) (b g : α → Spin β) (n : Nat) (x : α)
    (closed : run a n x = x) :
    Isomorphism (transport a b n x) (transport a (gaugeUpdate a b g) n x) where
  forward := (g x).forward
  backward := (g x).backward
  backward_forward := (g x).backward_forward
  forward_backward := (g x).forward_backward
  preserves_spin := by
    intro y
    have h := gauge_transport a b g n x y
    rw [closed] at h
    exact h.symm

open CommutativeMonoids

/-- Three arbitrary high updates distributed over the native prime three-ring. -/
def updates {β : Type v} (A B C : Spin β) : Three → Spin β
  | .a => A
  | .b => B
  | .c => C

def three {β : Type v} (A B C : Spin β) : Spin (Three × β) :=
  skew q.spin (updates A B C)

/-- All three updates can be moved to the carry edge.  The inverse prefix is
exactly the change of high coordinate needed above each low state. -/
def threeNormalForm {β : Type v} (A B C : Spin β) :
    Isomorphism (three A B C)
      (@Spin.together Three β q.decideEq q.spin (follow (follow A B) C) Three.a) where
  forward := fun (x,y) => match x with
    | .a => (.a,y)
    | .b => (.b,A.backward y)
    | .c => (.c,A.backward (B.backward y))
  backward := fun (x,y) => match x with
    | .a => (.a,y)
    | .b => (.b,A.forward y)
    | .c => (.c,B.forward (A.forward y))
  backward_forward := by
    intro (x,y); cases x
    case a => rfl
    case b =>
      change (Three.b,A.forward (A.backward y)) = _; rw [A.forward_backward]
    case c =>
      change (Three.c,B.forward (A.forward (A.backward (B.backward y)))) = _
      rw [A.forward_backward, B.forward_backward]
  forward_backward := by
    intro (x,y); cases x
    case a => rfl
    case b =>
      change (Three.b,A.backward (A.forward y)) = _; rw [A.backward_forward]
    case c =>
      change (Three.c,A.backward (B.backward (B.forward (A.forward y)))) = _
      rw [B.backward_forward, A.backward_forward]
  preserves_spin := by
    intro (x,y); cases x
    case a =>
      change (Three.b,A.backward (A.forward y)) = (Three.b,y)
      rw [A.backward_forward]
    case b =>
      change (Three.c,A.backward (B.backward (B.forward y))) = (Three.c,A.backward y)
      rw [B.backward_forward]
    case c =>
      change (Three.a,C.forward y) =
        (Three.a,C.forward (B.forward (A.forward (A.backward (B.backward y)))))
      rw [A.forward_backward, B.forward_backward]

def inverseIso {α : Type u} {β : Type v} {a : Spin α} {b : Spin β}
    (e : Isomorphism a b) : Isomorphism b a where
  forward := e.backward
  backward := e.forward
  backward_forward := e.forward_backward
  forward_backward := e.backward_forward
  preserves_spin := by
    intro y
    have h := congrArg e.backward (e.preserves_spin (e.backward y))
    rw [e.backward_forward, e.forward_backward] at h
    exact h.symm

/-- Distributed updates are generated by N's rules whenever their holonomy is.
The local updates individually need not be prime rings or generated spins. -/
theorem three_generated {β : Type} (A B C : Spin β)
    (h : Theorems (follow (follow A B) C)) : Theorems (three A B C) :=
  .isomorphism (inverseIso (threeNormalForm A B C))
    (@Theorems.spin Three β q.decideEq q.spin (follow (follow A B) C)
      q.generated h Three.a)

/-- Adjacent transpositions on the high native three-state carrier. -/
def swapAB : Spin Three where
  forward := fun x => match x with | .a => .b | .b => .a | .c => .c
  backward := fun x => match x with | .a => .b | .b => .a | .c => .c
  backward_forward := by intro x; cases x <;> rfl
  forward_backward := by intro x; cases x <;> rfl

def swapBC : Spin Three where
  forward := fun x => match x with | .a => .a | .b => .c | .c => .b
  backward := fun x => match x with | .a => .a | .b => .c | .c => .b
  backward_forward := by intro x; cases x <;> rfl
  forward_backward := by intro x; cases x <;> rfl

/-- Closing the original word is not the same as closing a reordered word. -/
def closing : Spin Three := reverse (follow swapAB swapBC)
def closedWord : Spin (Three × Three) := three swapAB swapBC closing
def reorderedWord : Spin (Three × Three) := three swapBC swapAB closing

theorem closedWord_returns (x : Three × Three) : run closedWord 3 x = x := by
  cases x with
  | mk x y => cases x <;> cases y <;> rfl

theorem reorderedWord_never_returns (x : Three × Three) : run reorderedWord 3 x ≠ x := by
  cases x with
  | mk x y => cases x <;> cases y <;> intro h <;> cases h

theorem isomorphism_run {α : Type u} {β : Type v} {a : Spin α} {b : Spin β}
    (e : Isomorphism a b) (n : Nat) (x : α) :
    e.forward (run a n x) = run b n (e.forward x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change e.forward (run a n (a.forward x)) = run b n (b.forward (e.forward x))
    rw [ih, e.preserves_spin]

/-- Negative control: unordered update inventories do not classify native spins.
The same three updates in different order give nonisomorphic dynamics. -/
theorem reordering_not_isomorphic : ¬ Nonempty (Isomorphism closedWord reorderedWord) := by
  intro ⟨e⟩
  have h := isomorphism_run e 3 (Three.a,Three.a)
  rw [closedWord_returns] at h
  exact reorderedWord_never_returns (e.forward (Three.a,Three.a)) h.symm

#print axioms skew
#print axioms gauge
#print axioms run_skew
#print axioms return_iff
#print axioms repeated_circuit
#print axioms holonomyIso
#print axioms threeNormalForm
#print axioms three_generated
#print axioms reordering_not_isomorphic
end FTM.SpinHolonomy
