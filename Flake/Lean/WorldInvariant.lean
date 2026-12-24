import World

/-! Once two opposite-parity rays are adjacent, every supported push or pivot
keeps them one lattice edge apart. Until then only one ray can move at a time. -/

namespace N.World

-- Use the defining equations for integer subtraction. The standard general
-- cancellation and order lemmas for Int here depend on propositional extensionality.
private theorem shrink (m n : Nat) :
    Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n := by
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

private theorem rightZero (n : Nat) : Int.subNatNat n 0 = Int.ofNat n := by
  unfold Int.subNatNat
  rw [Nat.zero_sub]
  rfl

private theorem absDiff : ∀ m n : Nat,
    (Int.subNatNat m n).natAbs = (Int.subNatNat n m).natAbs ∧
    ((Int.subNatNat m n).natAbs = 0 → m = n)
  | 0, 0 => ⟨rfl, fun _ => rfl⟩
  | 0, n + 1 => by rw [rightZero]; exact ⟨rfl, fun h => nomatch h⟩
  | m + 1, 0 => by rw [rightZero]; exact ⟨rfl, fun h => nomatch h⟩
  | m + 1, n + 1 => by
    rw [shrink, shrink]
    exact ⟨(absDiff m n).1, fun h => congrArg Nat.succ ((absDiff m n).2 h)⟩

private theorem diff (a b : Int) :
    (a - b).natAbs = (b - a).natAbs ∧ ((a - b).natAbs = 0 → a = b) := by
  have nat (m n : Nat) : Int.ofNat m - Int.ofNat n = Int.subNatNat m n := by
    cases n
    · exact (rightZero m).symm
    · rfl
  have across (m n : Nat) : (Int.negSucc m - Int.ofNat n).natAbs = (m + n).succ := by
    cases n <;> rfl
  cases a <;> cases b
  case ofNat.ofNat m n =>
    rw [nat, nat]
    exact ⟨(absDiff m n).1, fun h => congrArg Int.ofNat ((absDiff m n).2 h)⟩
  case negSucc.negSucc m n =>
    exact ⟨(absDiff (n + 1) (m + 1)).1, fun h =>
      congrArg Int.negSucc (Nat.succ.inj ((absDiff (n + 1) (m + 1)).2 h)).symm⟩
  case ofNat.negSucc m n =>
    rw [across, Nat.add_comm n m]
    exact ⟨rfl, fun h => nomatch h⟩
  case negSucc.ofNat m n =>
    rw [across, Nat.add_comm m n]
    exact ⟨rfl, fun h => nomatch h⟩

private theorem distComm (a b : Site) : distance a b = distance b a := by
  unfold distance
  rw [(diff a.1 b.1).1, (diff a.2.1 b.2.1).1, (diff a.2.2 b.2.2).1]

private theorem coincide (a b : Site) (h : distance a b = 0) : a = b :=
  let hxy := Nat.eq_zero_of_add_eq_zero_right h
  Prod.ext ((diff _ _).2 (Nat.eq_zero_of_add_eq_zero_right hxy))
    (Prod.ext ((diff _ _).2 (Nat.eq_zero_of_add_eq_zero_left hxy))
      ((diff _ _).2 (Nat.eq_zero_of_add_eq_zero_left h)))

private theorem stay (x : Int) : (x + 0 - x).natAbs = 0 := by
  rw [Int.add_zero]
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact congrArg Int.natAbs (Int.subNatNat_self (n + 1))
  | negSucc n => exact congrArg Int.natAbs (Int.subNatNat_self (n + 1))

private theorem up (x : Int) : (x + 1 - x).natAbs = 1 := by
  let rec h : ∀ n : Nat, Int.subNatNat (n + 1) n = 1
    | 0 => rfl
    | n + 1 => (shrink (n + 1) n).trans (h n)
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact congrArg Int.natAbs (h (n + 1))
  | negSucc n =>
    change (Int.subNatNat 1 (n + 1) + Int.ofNat (n + 1)).natAbs = 1
    rw [shrink]
    cases n with
    | zero => rfl
    | succ n => exact congrArg Int.natAbs (h (n + 1))

private theorem down (x : Int) : (x + -1 - x).natAbs = 1 := by
  let rec h : ∀ n : Nat, Int.subNatNat n (n + 1) = -1
    | 0 => rfl
    | n + 1 => (shrink n (n + 1)).trans (h n)
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change (Int.subNatNat (n + 1) 1 - Int.ofNat (n + 1)).natAbs = 1
      rw [shrink, rightZero]
      exact congrArg Int.natAbs (h n)
  | negSucc n => exact congrArg Int.natAbs (h (n + 1))

-- A moving phase always takes exactly one edge, regardless of the base color.
private theorem unit (p : Site) (a : Ray) (h : a.phase.moves = true) :
    distance (plus p a.velocity) p = 1 := by
  obtain ⟨c, q, _⟩ := a
  cases q <;> cases c <;> first | contradiction | dsimp only [distance, plus, Ray.velocity]
  all_goals repeat first | rw [stay] | rw [up] | rw [down]

private theorem andTrue (x y : Bool) : (x && y) = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> decide

private theorem siteEq (x y : Site) (h : (x == y) = true) : x = y := by
  obtain ⟨hx, hyz⟩ := (andTrue (x.1 == y.1) (x.2 == y.2)).mp h
  obtain ⟨hy, hz⟩ := (andTrue (x.2.1 == y.2.1) (x.2.2 == y.2.2)).mp hyz
  exact Prod.ext (of_decide_eq_true hx) (Prod.ext (of_decide_eq_true hy) (of_decide_eq_true hz))

-- A push uses one of two unit velocities. A pivot occupies the vacated site.
private theorem contact (a b : Ray) (ha : a.phase.moves = true) (hb : b.phase.moves = false) :
    distance (free a).pos (partner a b).pos = 1 := by
  have next : (turn b b.pos).phase.moves = true := by
    change b.phase.next.moves = true
    revert hb
    cases b.phase <;> decide
  unfold partner
  dsimp only [free, turn]
  split
  next h =>
    rw [siteEq _ _ h, distComm]
    split
    · exact unit b.pos a ha
    · exact unit b.pos _ next
  next => exact unit a.pos a ha

-- A free mover can only reach a stationary partner from distance one.
private theorem apart (a b : Ray) (ha : a.phase.moves = true) (hb : b.phase.moves = false)
    (hd : distance a.pos b.pos ≠ 1) : distance (free a).pos (free b).pos ≠ 0 := by
  have stationary : (free b).pos = b.pos := by
    obtain ⟨c, q, p⟩ := b
    cases q <;> first | contradiction | dsimp only [free, turn, Ray.velocity, plus]
    all_goals rw [Int.add_zero, Int.add_zero, Int.add_zero]
  intro h
  rw [stationary] at h
  apply hd
  rw [distComm, ← coincide _ _ h]
  exact unit _ a ha

private theorem alternating (a b : Ray) (h : (a.phase.moves != b.phase.moves) = true) :
    (a.phase.next.moves != b.phase.next.moves) = true := by
  revert h
  cases a.phase <;> cases b.phase <;> decide

private theorem partner_phase (a b : Ray) : (partner a b).phase = b.phase.next := by
  unfold partner
  dsimp only
  split <;> rfl

private theorem positive {n : Nat} (h : n ≠ 0) : (n != 0) = true := by
  cases n <;> first | rfl | contradiction

/-- A closed step preserves opposite parity and distinct positions, and cannot break contact. -/
theorem step_preserves (s : Scene) (h : s.valid = true) :
    (step s).valid = true ∧ (s.gap = some 1 → (step s).gap = some 1) := by
  cases s with
  | single _ => exact ⟨rfl, fun h => h⟩
  | pair a b =>
    have parity := ((andTrue _ _).mp h).2
    have alt := alternating a b parity
    have moving : (a.phase.moves = true ∧ b.phase.moves = false) ∨
        (b.phase.moves = true ∧ a.phase.moves = false) := by
      revert parity
      cases a.phase.moves <;> cases b.phase.moves <;> decide
    dsimp only [step, Scene.gap]
    split
    · cases moving with
      | inl ab =>
        rw [if_pos ab.1]
        dsimp only [Scene.valid, Scene.gap]
        rw [contact a b ab.1 ab.2, partner_phase]
        exact ⟨alt, fun _ => rfl⟩
      | inr ba =>
        rw [if_neg (Bool.eq_false_iff.mp ba.2)]
        dsimp only [Scene.valid, Scene.gap]
        rw [distComm, contact b a ba.1 ba.2, partner_phase]
        exact ⟨alt, fun _ => rfl⟩
    next hd =>
      have far : distance a.pos b.pos ≠ 1 := fun eq => hd (decide_eq_true eq)
      have d : distance (free a).pos (free b).pos ≠ 0 := by
        cases moving with
        | inl ab => exact apart a b ab.1 ab.2 far
        | inr ba =>
          rw [distComm]
          exact apart b a ba.1 ba.2 (fun h => far ((distComm _ _).trans h))
      exact ⟨(andTrue _ _).mpr ⟨positive d, alt⟩, fun e => False.elim (far (Option.some.inj e))⟩

/-- The initial validity check suffices for arbitrarily many ticks. -/
theorem Seed.frame_valid (seed : Seed) (t : Nat) : (seed.frame t).valid = true := by
  induction t with
  | zero => exact seed.checked
  | succ t ih => exact (step_preserves _ ih).1

/-- Contact at any tick persists at every subsequent tick. -/
theorem Seed.stay_adjacent (seed : Seed) (t : Nat) (h : (seed.frame t).gap = some 1)
    (n : Nat) : (seed.frame (t + n)).gap = some 1 := by
  induction n with
  | zero => exact h
  | succ n ih => exact (step_preserves _ (seed.frame_valid (t + n))).2 ih

end N.World
