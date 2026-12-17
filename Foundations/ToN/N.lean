prelude

namespace N

noncomputable section

universe «0»

inductive Order : Type «0» where
  | «0»
  | «1»
  | «2»
  | «3»
  | i
  | «5»
  | ζ
  | «7»

inductive Memory : Type «0» where
  | nil
  | cons (point : Order.{«0»}) (rest : Memory)

inductive Frame : Type «0» where
  | nil
  | cons (row : Memory.{«0»}) (rest : Frame)

inductive Category : Type «0» where
  | nil
  | cons (tick : Frame.{«0»}) (rest : Category)

inductive Count : Type 0 where
  | zero
  | succ (previous : Count)

inductive Bool : Type 0 where
  | false
  | true

export Bool (false true)

def Bool.choose {α : Type «0»} (test : Bool) (yes no : α) : α :=
  test.rec no yes

def Bool.and (a b : Bool) := a.choose b false

def Count.le : Count → Count → Bool :=
  Count.rec (motive := fun _ => Count → Bool)
    (fun _ => true)
    (fun _ le n => n.recOn (motive := fun _ => Bool) false (fun k _ => le k))

def Count.equal (a b : Count) := (a.le b).and (b.le a)

def Category.order : Order.{«0»} → Count :=
  let first := Count.zero.succ
  let second := first.succ
  let third := second.succ
  let fourth := third.succ
  let fifth := fourth.succ
  let sixth := fifth.succ
  Order.rec .zero first second third fourth fifth sixth sixth.succ

def Category.period : Category.{«0»} → Count :=
  Category.rec .zero (fun _ _ rest => rest.succ)

def Category.row : Frame.{«0»} → Memory.{«0»} :=
  Frame.rec .nil (fun row _ _ => row)

def Memory.length : Memory.{«0»} → Count :=
  Memory.rec .zero (fun _ _ rest => rest.succ)

def Category.widest : Category.{«0»} → Memory.{«0»} :=
  Category.rec (motive := fun _ => Memory) .nil fun frame _ rest =>
    let here := Category.row frame
    (rest.length.le here.length).choose here rest

def Category.width (c : Category.{«0»}) := c.widest.length

private def identityFrom : Memory.{«0»} → Count → Bool :=
  Memory.rec (motive := fun _ => Count → Bool) (fun _ => true)
    (fun x _ tail expected => ((Category.order x).equal expected).and (tail expected.succ))

def Category.primeOrders (xs : Memory.{«0»}) : Bool :=
  (Count.zero.succ.le xs.length).and (identityFrom xs Count.zero.succ)

private def ordered : Memory.{«0»} → Count → Bool :=
  Memory.rec (motive := fun _ => Count → Bool) (fun _ => true)
    (fun x _ tail lower =>
      let n := Category.order x
      (lower.le n).and (tail n))

private def singleRow : Frame.{«0»} → Bool :=
  Frame.rec false fun xs rest _ =>
    rest.recOn (motive := fun _ => Bool) (ordered xs .zero) (fun _ _ _ => false)

def Category.monotone : Category.{«0»} → Bool :=
  Category.rec true fun frame _ rest => (singleRow frame).and rest

private def rotate (c : Category.{«0»}) : Category.{«0»} :=
  c.recOn (motive := fun _ => Category) .nil fun f fs _ =>
    fs.recOn (motive := fun _ => Category) (.cons f .nil) (fun head _ tail => .cons head tail)

def Category.phase (c : Category.{«0»}) (n : Count) : Category.{«0»} :=
  n.recOn (motive := fun _ => Category) c (fun _ current => rotate current)

private def reverseOnto : Category.{«0»} → Category.{«0»} → Category.{«0»} :=
  Category.rec (motive := fun _ => Category → Category)
    (fun tail => tail) (fun f _ reverse tail => reverse (.cons f tail))

def Category.backward : Category.{«0»} → Category.{«0»} :=
  Category.rec .nil (fun f fs _ => .cons f (reverseOnto fs .nil))

private def sameMemory : Memory.{«0»} → Memory.{«0»} → Bool :=
  Memory.rec (motive := fun _ => Memory → Bool)
    (fun ys => ys.recOn (motive := fun _ => Bool) true (fun _ _ _ => false))
    (fun x _ same ys => ys.recOn (motive := fun _ => Bool) false
      (fun y rest _ => ((Category.order x).equal (Category.order y)).and (same rest)))

private def sameFrame : Frame.{«0»} → Frame.{«0»} → Bool :=
  Frame.rec (motive := fun _ => Frame → Bool)
    (fun ys => ys.recOn (motive := fun _ => Bool) true (fun _ _ _ => false))
    (fun x _ same ys => ys.recOn (motive := fun _ => Bool) false
      (fun y rest _ => (sameMemory x y).and (same rest)))

private def sameCategory : Category.{«0»} → Category.{«0»} → Bool :=
  Category.rec (motive := fun _ => Category → Bool)
    (fun ys => ys.recOn (motive := fun _ => Bool) true (fun _ _ _ => false))
    (fun x _ same ys => ys.recOn (motive := fun _ => Bool) false
      (fun y rest _ => (sameFrame x y).and (same rest)))

private def distinctRotations (c : Category.{«0»}) : Category.{«0»} → Category.{«0»} → Bool :=
  Category.rec (motive := fun _ => Category → Bool) (fun _ => true) fun _ _ rest current =>
    let shifted := rotate current
    (sameCategory c shifted).choose false (rest shifted)

def Category.antiperiodic (c : Category.{«0»}) : Bool :=
  c.recOn (motive := fun _ => Bool) false (fun _ fs _ => distinctRotations c fs c)

def Category.valid (c : Category.{«0»}) := c.monotone.and c.antiperiodic

inductive Transpose : Type «0» where
  | none
  | some (columns : Category.{«0»})

private def prependRow : Memory.{«0»} → Category.{«0»} → Transpose.{«0»} :=
  Memory.rec (motive := fun _ => Category → Transpose)
    (fun cs => cs.recOn (motive := fun _ => Transpose) (.some .nil) (fun _ _ _ => .none))
    (fun x _ prepend cs =>
      let add (ys : Memory) (tail : Category) :=
        (prepend tail).recOn (motive := fun _ => Transpose) .none
          (fun cols => .some (.cons (.cons (.cons x ys) .nil) cols))
      cs.recOn (motive := fun _ => Transpose) (add .nil .nil)
        (fun col cols _ => add (Category.row col) cols))

private def columns : Category.{«0»} → Transpose.{«0»} :=
  Category.rec (motive := fun _ => Transpose) (.some .nil) fun f _ rest =>
    let row := Category.row f
    row.recOn (motive := fun _ => Transpose) .none fun _ _ _ =>
      rest.recOn (motive := fun _ => Transpose) .none (prependRow row)

def Category.transpose (c : Category.{«0»}) : Transpose.{«0»} :=
  (columns c).recOn (motive := fun _ => Transpose) .none fun t =>
    (c.valid.and t.valid).choose (.some t) .none

end

end N
