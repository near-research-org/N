-- Welcome to real Lean 4! Tap any line to inspect the live Goal Infoview below.

-- 1. Pure computation: Lean reduces `2 + 2` to `4`, so `rfl` ("reflexivity") proves it!
example : 2 + 2 = 4 := rfl

-- 2. Same proof in tactic mode — put your cursor on `rfl` to see the goal `⊢ 2 + 2 = 4`:
example : 2 + 2 = 4 := by
  rfl

-- 3. Why `rfl` is subtle: in Lean, `Nat.add` recurses on the RIGHT argument.
--    So `n + 0 = n` is true by definition (`rfl`)...
theorem add_zero_right (n : Nat) : n + 0 = n := rfl

--    ...but `0 + n = n` is NOT `rfl`! Tap lines inside `by` to watch Lean's goals change:
theorem add_zero_left (n : Nat) : 0 + n = n := by
  induction n with
  | zero =>
    rfl
  | succ k ih =>
    simp [ih]

-- 4. Evaluate and inspect types live:
#eval 2 + 2
#check @rfl

-- 5. Try breaking it! Change `4` to `5` above, or uncomment the line below:
-- example : 2 + 2 = 5 := rfl
