prelude
import Langlands.Primes.Time.«1»
import Langlands.Primes.Time.«2»
import Langlands.Primes.Time.«3»
import Langlands.Primes.Time.i
import Langlands.Primes.Time.«5»
import Langlands.Primes.Time.ζ
import Langlands.Primes.Time.«7»

-- Each time prime is read forward once, starting at the written phase.
-- Position k has order k+1. Extend this rule to all finite lengths.
-- The union of those traversals has order type ω.
proof ordinals :=
  let tick := Nat.succ
  let position (t : Nat) := t.casesOn (motive := fun _ => Nat) 0 id
  -- Zero is outside the range of tick, so a missing symbol cannot match.
  let order (p : Category) : Nat :=
    let symbol := (Category.row (p.headD .nil)).headD 0
    (Category.order symbol).casesOn 0 id
  let indexed (p : Category) (n : Nat) :=
    ∀ k : Fin n, Eq (order (p.phase k.val)) (tick k.val)
  let realizes (p : Category) (n : Nat) :=
    And (Eq p.period n) (And (Eq (p.phase n) p) (And (indexed p n)
      (And (∀ a b : Fin n, Eq (p.phase a.val) (p.phase b.val) → Eq a b)
           (∀ a b : Fin n, Eq ((order (p.phase a.val)).blt (order (p.phase b.val)))
                               (a.val.blt b.val)))))
  have traversal (p : Category) (n : Nat) (period : Eq p.period n)
      (returns : Eq (p.phase n) p) (ticks : indexed p n) : realizes p n :=
    have unique (a b : Fin n) (e : Eq (p.phase a.val) (p.phase b.val)) : Eq a b :=
      have same : Eq a.val b.val := congrArg position
        ((ticks a).symm.trans ((congrArg order e).trans (ticks b)))
      match a, b, same with
      | ⟨_,_⟩, ⟨_,_⟩, .refl _ => rfl
    have ordered (a b : Fin n) :
        Eq ((order (p.phase a.val)).blt (order (p.phase b.val))) (a.val.succ.blt b.val.succ) :=
      congr (congrArg Nat.blt (ticks a)) (ticks b)
    ⟨period, returns, ticks, unique, ordered⟩

  -- A traversal of length zero has no positions. Each further tick
  -- accounts for the first position and shifts the rest by one.
  let empty {P : Fin 0 → Prop} (k : Fin 0) : P k :=
    let absurd (h : Eq false true) : False :=
      @Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h
    match k with
    | ⟨.zero,h⟩ => False.elim (absurd h)
    | ⟨.succ _,h⟩ => False.elim (absurd h)
  let step {n : Nat} {P : Fin n.succ → Prop} (first : P ⟨0,rfl⟩)
      (rest : ∀ k : Fin n, P ⟨k.val.succ,k.isLt⟩) : ∀ k, P k :=
    fun k => match k with
      | ⟨.zero,_⟩ => first
      | ⟨.succ j,h⟩ => rest ⟨j,h⟩
  -- Ordinal zero describes the empty prefix before the first tick.
  have finite : And (realizes [] 0)
    (And (realizes 1 1)
    (And (realizes 2 2)
    (And (realizes 3 3)
    (And (realizes i 4)
    (And (realizes 5 5)
    (And (realizes ζ 6)
         (realizes 7 7))))))) :=
    ⟨traversal [] 0 rfl rfl empty,
     traversal 1 1 rfl rfl (step rfl empty),
     traversal 2 2 rfl rfl (step rfl (step rfl empty)),
     traversal 3 3 rfl rfl (step rfl (step rfl (step rfl empty))),
     traversal i 4 rfl rfl (step rfl (step rfl (step rfl (step rfl empty)))),
     traversal 5 5 rfl rfl (step rfl (step rfl (step rfl (step rfl (step rfl empty))))),
     traversal ζ 6 rfl rfl (step rfl (step rfl (step rfl (step rfl (step rfl (step rfl empty)))))),
     traversal 7 7 rfl rfl (step rfl (step rfl (step rfl (step rfl (step rfl (step rfl (step rfl empty)))))))⟩

  -- A tick belongs to the union if it occurs in some finite traversal.
  -- The wrap back to the first phase is never an additional position.
  let lt (i j : Nat) := Eq (i.blt j) true
  let occurs (n t : Nat) := ∀ Q : Prop, (∀ k : Fin n, Eq (tick k.val) t → Q) → Q
  let time (t : Nat) := ∀ Q : Prop, (∀ n, occurs n t → Q) → Q
  have next (i : Nat) : lt i i.succ :=
    i.recOn (motive := fun k => lt k k.succ) rfl (fun _ ih => ih)
  have extend (i n : Nat) : lt i n → lt i n.succ :=
    i.recOn (motive := fun k => ∀ m, lt k m → lt k m.succ)
      (fun _ _ => rfl) (fun k ih m h => match m with
        | .zero => empty (P := fun _ => lt k.succ 1) ⟨k.succ,h⟩
        | .succ j => ih j h) n
  have initial (n i : Nat) : And (occurs n (tick i) → lt i n) (lt i n → occurs n (tick i)) :=
    ⟨fun h => h _ fun k e => Eq.subst (motive := fun j => lt j n) (congrArg position e) k.isLt,
     fun h _ give => give ⟨i,h⟩ rfl⟩
  have inTime (i : Nat) : time (tick i) :=
    fun _ give => give i.succ ((initial i.succ i).right (next i))
  have inverse (t : Nat) (h : time t) : Eq (tick (position t)) t :=
    h _ fun _ seen => seen _ fun _ e =>
      Eq.subst (motive := fun u => Eq (tick (position u)) u) e rfl

  -- Compare two ticks inside a common finite traversal. The comparison
  -- agrees in every longer traversal, and every ordered pair occurs.
  let earlier (s t : Nat) :=
    ∀ Q : Prop, (∀ n (a b : Fin n), Eq (tick a.val) s → Eq (tick b.val) t → lt a.val b.val → Q) → Q
  have ordered (i j : Nat) :
      And (earlier (tick i) (tick j) → lt i j) (lt i j → earlier (tick i) (tick j)) :=
    ⟨fun h => h _ fun _ _ b e f ab =>
        Eq.subst (motive := fun k => lt i k) (congrArg position f)
          (Eq.subst (motive := fun k => lt k b.val) (congrArg position e) ab),
     fun h _ give => give j.succ ⟨i,extend i j h⟩ ⟨j,next j⟩ rfl rfl h⟩
  -- Every tick has a later tick. The union has no final phase.
  have noLast (t : Nat) (h : time t) : And (time t.succ) (earlier t t.succ) :=
    ⟨inTime t, Eq.subst (motive := fun s => earlier s s.succ) (inverse t h)
      ((ordered (position t) (position t).succ).right (next (position t)))⟩
  have omega : And (∀ i, And (time (tick i)) (Eq (position (tick i)) i))
    (And (∀ t, time t → Eq (tick (position t)) t)
         (∀ i j, And (earlier (tick i) (tick j) → lt i j) (lt i j → earlier (tick i) (tick j)))) :=
    ⟨fun i => ⟨inTime i,rfl⟩, inverse, ordered⟩
  And.intro finite (And.intro initial (And.intro omega noLast))
