import Mathlib

/-! The rule of N.lean, run by Lean itself. `localArrow`, `classArrow`, `bornBy` are the same
definitions as N.lean (decidable, so `#eval` can run them); `step` is `Isomorphism.next`'s
appended isomorph with the spin as an integer and the phase left to the page (χ is the clock's
reading, a choice of the viewer, not of the universe). The output is the movie's data. -/

def localArrow (p n : ℕ) : ℤ :=
  if p ^ 2 ∣ n then 0 else if p ∣ n then -1 else 1

def bornBy (t : ℕ) : List ℕ := (List.range (t + 1)).filter Nat.Prime

def classArrow (t : ℕ) : ℤ := ((bornBy t).map (fun p => localArrow p t)).foldl (· * ·) 1

/-- one tick of `next`: (time, spin, force) -/
def step (acc : List (ℕ × ℤ × ℤ)) : List (ℕ × ℤ × ℤ) :=
  let t := acc.length + 1
  let s := classArrow t
  let f := (acc.getLastD (0, 0, 0)).2.2 + s
  acc ++ [(t, s, f)]

def run : ℕ → List (ℕ × ℤ × ℤ)
  | 0 => []
  | n + 1 => step (run n)

/-- the gears home at `t`, once and deep -/
def home (t : ℕ) : List ℕ := (bornBy t).filter (fun p => p ∣ t ∧ ¬ p ^ 2 ∣ t)
def deep (t : ℕ) : List ℕ := (bornBy t).filter (fun p => p ^ 2 ∣ t)

/-! ## Which way each ball sets off, and the vector it carries

A spin is a sign; the arithmetic never reads a direction, so directions are a convention. This is
the one the movie uses: ball 1 sets off along red, and each birth turns a quarter turn about green
from the one before, `next = green × previous`. Proved below: every direction is a unit vector at
right angles to green; consecutive births are at right angles and right-handed with green; every
second birth points the opposite way. A ball's vector at a tick is its direction times its local
arrow (+1 away, −1 home once, 0 home deep). Ball 1 is the 1 the spin's product starts from, so it
always carries +1. These are the birth directions; how the spins then move is the spin force, below. -/

abbrev V3 := ℤ × ℤ × ℤ

def green : V3 := (0, 1, 0)

def cross (a b : V3) : V3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

def dot (a b : V3) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def smul (k : ℤ) (a : V3) : V3 := (k * a.1, k * a.2.1, k * a.2.2)

/-- the direction of the k-th ball to set off (ball 1 is the 0th) -/
def dirOfIndex : ℕ → V3
  | 0 => (1, 0, 0)
  | k + 1 => cross green (dirOfIndex k)

/-- ball 1 is the 0th; gear p is the (number of gears born by p)-th -/
def dir (p : ℕ) : V3 := dirOfIndex (bornBy p).length

theorem dirOfIndex_add_four (k : ℕ) : dirOfIndex (k + 4) = dirOfIndex k := by
  induction k with
  | zero => rfl
  | succ k ih => show cross green (dirOfIndex (k + 4)) = cross green (dirOfIndex k); rw [ih]

theorem dirOfIndex_mod (k : ℕ) : dirOfIndex k = dirOfIndex (k % 4) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k < 4
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      rw [dirOfIndex_add_four, ih j (by omega)]
      congr 1
      omega

/-- the laws of the directions: unit, at right angles to green, consecutive births at right
angles and right-handed with green, and every second birth reversed -/
theorem dirOfIndex_laws (k : ℕ) :
    dot (dirOfIndex k) (dirOfIndex k) = 1 ∧ dot (dirOfIndex k) green = 0 ∧
    dot (dirOfIndex k) (dirOfIndex (k + 1)) = 0 ∧
    cross (dirOfIndex k) (dirOfIndex (k + 1)) = green ∧
    dirOfIndex (k + 2) = smul (-1) (dirOfIndex k) := by
  rw [dirOfIndex_mod (k + 1), dirOfIndex_mod (k + 2), dirOfIndex_mod k]
  have hk : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h1 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
  have h2 : (k + 2) % 4 = (k % 4 + 2) % 4 := by omega
  rw [h1, h2]
  interval_cases (k % 4) <;> decide

theorem dir_one : dir 1 = (1, 0, 0) := by decide

/-- the spin is the sign the vectors carry: the particle's +1 times every gear's local arrow -/
theorem classArrow_eq_signs (t : ℕ) :
    classArrow t = ((bornBy t).map (fun p => localArrow p t)).foldl (· * ·) 1 := rfl

def v3s (v : V3) : String := toString v.1 ++ "," ++ toString v.2.1 ++ "," ++ toString v.2.2

/-! ## The spin force: how the balls move

From the physics record (theories/physics MODEL.md §3, THEORY.md O4, force/README F2a/F2b): a spin
is a unit vector and it is momentum, so a ball rolls along its spin at unit speed; the force on a
spin is the pull of every other spin, and it turns the spin without dragging the ball; a clock is a
circle in one plane about one axis, and the axis is the force's. Here, at each tick: the force on
ball p is the sum of every other ball's spin, each carrying its local arrow at that tick (ball 1
always +1); through the tick ball p's spin turns about that force at its own clock rate 2π/p (so
its total turn is its phase, 2πτ/p) and the ball rolls along it. No force, or a force along the
spin, gives no turning axis: the ball rolls straight. Born balls start at the origin with their
birth direction. Float numerics run by Lean; the arithmetic (home, spin, walk) does not use them. -/

structure P3 where
  x : Float
  y : Float
  z : Float
deriving Inhabited

namespace P3
def zero : P3 := ⟨0, 0, 0⟩
def add (a b : P3) : P3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def sub (a b : P3) : P3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
def scale (k : Float) (a : P3) : P3 := ⟨k * a.x, k * a.y, k * a.z⟩
def dot (a b : P3) : Float := a.x * b.x + a.y * b.y + a.z * b.z
def cross (a b : P3) : P3 := ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def norm (a : P3) : Float := Float.sqrt (dot a a)
def ofV3 (v : V3) : P3 := ⟨Float.ofInt v.1, Float.ofInt v.2.1, Float.ofInt v.2.2⟩
def str (a : P3) : String := toString a.x ++ "," ++ toString a.y ++ "," ++ toString a.z
end P3

def twoPi : Float := 6.283185307179586

/-- rolling for time d with spin s turning about the unit axis k at rate w (k = 0: straight):
the displacement and the new spin -/
def arc (s k : P3) (w d : Float) : P3 × P3 :=
  if P3.norm k == 0 then (P3.scale d s, s) else
    let par := P3.scale (P3.dot k s) k
    let perp := P3.sub s par
    let kp := P3.cross k perp
    let c := Float.cos (w * d)
    let sn := Float.sin (w * d)
    (P3.add (P3.scale d par) (P3.add (P3.scale (sn / w) perp) (P3.scale ((1 - c) / w) kp)),
     P3.add par (P3.add (P3.scale c perp) (P3.scale sn kp)))

/-- a ball's sign at tick t: its local arrow; ball 1 is the product's starting 1 -/
def sign (p t : ℕ) : ℤ := if p = 1 then 1 else localArrow p t

/-- one ball at the start of a tick: who, its sign, where, its spin, and the axis it turns about
through the tick (0 = none) -/
structure Row where
  p : ℕ
  a : ℤ
  pos : P3
  spin : P3
  axis : P3

/-- the force on ball p: every other ball's spin, carrying its sign -/
def force (balls : Array (ℕ × P3 × P3)) (p t : ℕ) : P3 :=
  balls.foldl (fun acc b => if b.1 = p then acc else P3.add acc (P3.scale (Float.ofInt (sign b.1 t)) b.2.2)) P3.zero

def motion (M : ℕ) : Array (Array Row) := Id.run do
  let mut balls : Array (ℕ × P3 × P3) := #[]
  let mut out : Array (Array Row) := #[]
  for t in [1:M+1] do
    if t = 1 then balls := balls.push (1, P3.zero, P3.ofV3 (dir 1))
    else if Nat.Prime t then balls := balls.push (t, P3.zero, P3.ofV3 (dir t))
    let rows := balls.map (fun b =>
      let F := force balls b.1 t
      let k := if P3.norm (P3.cross b.2.2 F) < 1e-9 then P3.zero else P3.scale (1 / P3.norm F) F
      (⟨b.1, sign b.1 t, b.2.1, b.2.2, k⟩ : Row))
    out := out.push rows
    balls := rows.map (fun r =>
      let d := arc r.spin r.axis (twoPi / r.p.toFloat) 1
      (r.p, P3.add r.pos d.1, d.2))
  return out

def emitMotion (M : ℕ) : String :=
  ",".intercalate ((motion M).toList.map (fun rows =>
    "[" ++ ",".intercalate (rows.toList.map (fun r =>
      "[" ++ toString r.p ++ "," ++ toString r.a ++ "," ++ r.pos.str ++ "," ++ r.spin.str ++ "," ++ r.axis.str ++ "]")) ++ "]"))




def emit (T M : ℕ) : String :=
  let rows := (run T).map (fun ⟨t, s, f⟩ =>
    s!"[{s},{f},{(home t)},{(deep t)}]")
  let dirs := ",".intercalate ((1 :: bornBy T).map (fun p => "[" ++ toString p ++ "," ++ v3s (dir p) ++ "]"))
  "{\"T\":" ++ toString T ++ ",\"primes\":" ++ toString (bornBy T) ++ ",\"dirs\":[" ++ dirs ++
    "],\"ticks\":[" ++ ",".intercalate rows ++ "],\"M\":" ++ toString M ++ ",\"motion\":[" ++ emitMotion M ++ "]}"

-- `lean --run Run.lean movie 600 60` prints the movie data (ticks, home, deep; each ball's position, spin and
-- turning axis at every tick to 60); the page draws it.
#eval (emit 12 6).length

/-! ## The ledger: the rule run on its own birth test

For the page's flat panels (the staircase, the cone) and its ledger. Here a gear is born at `t`
exactly when no gear already born is home at `t` — no gear's lap divides `t` — the rule's own
test, not `Nat.Prime`. Everything below is computed by Lean from that rule alone; the page then
sets it beside the classical objects (primes, μ, Λ, M, ψ) and marks what the rule does not compute
(ζ, its zeros, the explicit formula). Logs and square roots are Lean `Float`s. -/

/-- a gear whose lap does not divide `t` reads 1, so a tick's spin is the product over the gears
home at `t` alone (the product over all born gears, unchanged) -/
theorem localArrow_of_not_dvd {p t : ℕ} (h : ¬ p ∣ t) : localArrow p t = 1 := by
  have h2 : ¬ p ^ 2 ∣ t := fun h2 => h ((dvd_pow_self p two_ne_zero).trans h2)
  simp [localArrow, h, h2]

/-- one tick of the rule: who is home, whether a gear is born, the spin, and the staircase's lift
(the one gear home when exactly one is — a birth, or a rebirth pᵏ — else 1, which lifts by log 1 = 0) -/
structure Tick where
  t : ℕ
  born : Bool
  spin : ℤ
  lift : ℕ

def tick (gears : Array ℕ) (t : ℕ) : Array ℕ × Tick :=
  let home := gears.filter (· ∣ t)
  let born := decide (2 ≤ t) && home.isEmpty
  let gears' := if born then gears.push t else gears
  let home' := if born then #[t] else home
  let spin := home'.foldl (fun acc p => acc * localArrow p t) 1
  let lift := if home'.size = 1 then home'[0]! else 1
  (gears', ⟨t, born, spin, lift⟩)

def ruleRun (T : ℕ) : Array Tick := Id.run do
  let mut gears : Array ℕ := #[]
  let mut out : Array Tick := #[]
  for t in [1:T+1] do
    let (g, k) := tick gears t
    gears := g
    out := out.push k
  return out

def ledger (T : ℕ) : String := Id.run do
  let ticks := ruleRun T
  let mut walk : ℤ := 0
  let mut psi : Float := 0
  let mut births : Array String := #[]
  let mut spins : String := ""
  let mut walks : Array String := #[]
  let mut lifts : Array String := #[]
  let mut wall : Float := 0
  let mut wallAt : ℕ := 0
  let mut breaches : ℕ := 0
  for k in ticks do
    walk := walk + k.spin
    if k.born then births := births.push (toString k.t)
    spins := spins.push (if k.spin = 1 then '+' else if k.spin = -1 then '-' else '0')
    walks := walks.push (toString walk)
    if k.lift > 1 then
      psi := psi + Float.log k.lift.toFloat
      lifts := lifts.push s!"[{k.t},{k.lift},{psi}]"
    if k.t ≥ 2 then
      let r := (Float.ofInt walk).abs / Float.sqrt k.t.toFloat
      if r > wall then
        wall := r
        wallAt := k.t
      if r > 1 then breaches := breaches + 1
  return "{\"T\":" ++ toString T ++ ",\"births\":[" ++ ",".intercalate births.toList ++
    "],\"spins\":\"" ++ spins ++ "\",\"walk\":[" ++ ",".intercalate walks.toList ++
    "],\"lifts\":[" ++ ",".intercalate lifts.toList ++ "],\"psi\":" ++ toString psi ++
    ",\"wall\":" ++ toString wall ++ ",\"wallAt\":" ++ toString wallAt ++
    ",\"breaches\":" ++ toString breaches ++ "}"

-- `lean --run Run.lean 10000` prints the ledger data for ticks 1‥10000; `lean --run Run.lean movie 600`
-- prints the movie's. lean_data.py puts both in the page.
def main (args : List String) : IO Unit :=
  match args with
  | "movie" :: T :: M :: _ => IO.println (emit (T.toNat?.getD 600) (M.toNat?.getD 60))
  | "movie" :: rest => IO.println (emit ((rest.head? >>= String.toNat?).getD 600) 60)
  | _ => IO.println (ledger ((args.head? >>= String.toNat?).getD 10000))
