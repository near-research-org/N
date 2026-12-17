prelude
import Init.Prelude

namespace N

noncomputable section

abbrev Frame := List (List Char)

abbrev Category := List Frame

def Category.period (c : Category) : Nat := List.length c

def Category.row (frame : Frame) : List Char := frame.casesOn .nil (fun xs _ => xs)

def Category.widest : Category → List Char :=
  List.rec (motive := fun _ => List Char) .nil fun f _ rest =>
    let here := Category.row f
    cond (here.length.succ.ble rest.length) rest here

def Category.width (c : Category) := c.widest.length

def Category.order : Char → Option Nat
  | '0' => some 0
  | '1' => some 1
  | '2' => some 2
  | '3' => some 3
  | 'i' => some 4
  | '5' => some 5
  | 'ζ' => some 6
  | '7' => some 7
  | _ => none

private def identityFrom (n : Nat) : List Char → Bool :=
  fun xs => List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ tail expected => match Category.order x with
      | some k => (k.beq expected).and (tail expected.succ)
      | none => false) xs n

def Category.primeOrders (xs : List Char) : Bool := (Nat.ble 1 xs.length).and (identityFrom 1 xs)

private def ordered (previous : Nat) : List Char → Bool :=
  fun xs => List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ tail lower => match Category.order x with
      | none => false
      | some n => (lower.ble n).and (tail n)) xs previous

def Category.monotone : Category → Bool :=
  List.rec true fun frame _ rest => match frame with
    | .cons xs .nil => (ordered 0 xs).and rest
    | _ => false

private def rotate : Category → Category
  | .nil => .nil
  | .cons f fs => fs.append (.cons f .nil)

def Category.phase (c : Category) (n : Nat) : Category :=
  Nat.rec c (fun _ current => rotate current) n

private def reverseOnto : Category → Category → Category :=
  List.rec (motive := fun _ => Category → Category)
    id (fun f _ reverse tail => reverse (.cons f tail))

def Category.backward : Category → Category
  | .nil => .nil
  | .cons f fs => .cons f (reverseOnto fs .nil)

private def distinctRotations (c : Category) : Category → Category → Bool :=
  List.rec (motive := fun _ => Category → Bool) (fun _ => true) fun _ _ rest current =>
    let shifted := rotate current
    let same := List.beq c shifted
    same.not.and (rest shifted)

def Category.antiperiodic : Category → Bool
  | .nil => false
  | .cons f fs => distinctRotations (.cons f fs) fs (.cons f fs)

def Category.valid (c : Category) := c.monotone.and c.antiperiodic

private def prependRow : List Char → Category → Option Category :=
  List.rec (motive := fun _ => Category → Option Category)
    (fun cs => cs.casesOn (some .nil) (fun _ _ => none))
    (fun x _ prepend cs =>
      let add (ys : List Char) (tail : Category) :=
        (prepend tail).map (fun cols => .cons (.cons (.cons x ys) .nil) cols)
      cs.casesOn (add .nil .nil) (fun col cols => add (Category.row col) cols))

private def columns : Category → Option Category :=
  List.rec (motive := fun _ => Option Category) (some .nil) fun f _ rest =>
    match f, rest with
    | .cons .nil .nil, _ => none
    | _, none => none
    | _, some cs => prependRow (Category.row f) cs

def Category.transpose (c : Category) : Option Category :=
  match columns c with
  | none => none
  | some t => cond (c.valid.and t.valid) (some t) none

end

end N
