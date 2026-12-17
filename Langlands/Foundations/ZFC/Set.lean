prelude
import Primes.Memory.«1»
import Primes.Memory.«2»
import Primes.Memory.«3»
import Primes.Memory.i
import Primes.Memory.«5»
import Primes.Memory.ζ
import Primes.Memory.«7»

/-!
# Sets

The reference for this folder is ZFC. We follow the Stanford Encyclopedia
of Philosophy's [axiom list](https://plato.stanford.edu/entries/set-theory/zf.html)
with the [axiom of choice](https://plato.stanford.edu/entries/set-theory/).
These axioms are the subjects of the correspondences. The proofs in N
must establish their results without importing them.

## Which ZFC principles need separate correspondences?

One sufficient list is Extensionality, Infinity, Replacement, Power Set,
Union, Regularity and Choice. Three other entries follow in classical ZFC.

- **Empty Set follows from Infinity.** Expand Infinity in membership
  language. Some set I contains a member e with no members, and for each
  x ∈ I there is a y ∈ I with z ∈ y iff z ∈ x or z = x, for every z.
  This already supplies e without assuming Pairing or Union.
- **Pairing follows from Infinity and Replacement.** Send e to a and
  every other member of I to b. The successor of e contains e and so
  differs from e. The image is exactly {a, b}.
- **Separation follows from Empty Set and Replacement.** If no member
  of A satisfies the formula, use e. Otherwise fix one satisfying member.
  Keep each satisfying member and send every other member to the fixed
  one. The image is exactly the requested subset.

Both image arguments use the reference's exact-image Replacement schema
with parameters. Neither needs Choice.
-/

-- Extend the identity rule in orders, independently of the seven written
-- symbols. Width zero is the empty starting row. Memory primes start at one.
value memoryOrders (width : Nat) : List Nat :=
  Nat.rec .nil (fun n row => row.append (.cons n.succ .nil)) width

proof memorySets :=
  let member {A : Type} (xs : List A) (x : A) :=
    xs.recOn (motive := fun _ => Prop) False (fun y _ rest => Or (Eq y x) rest)
  let existsIndex {n : Nat} (P : Fin n → Prop) :=
    ∀ Q : Prop, (∀ j, P j → Q) → Q
  let bijective (xs : List Char) :=
    And (∀ i : Fin xs.length, member xs (xs.get i))
      (And (∀ x, member xs x → existsIndex (fun i => Eq (xs.get i) x))
           (∀ i j, Eq (xs.get i) (xs.get j) → Eq i j))
  let ranked (xs : List Char) :=
    ∀ i : Fin xs.length, Eq (Form.order (xs.get i)) (some i.val.succ)
  let represents (p : Form) (n : Nat) :=
    let xs := Form.row (p.headD .nil)
    And (Eq p (.cons (.cons xs .nil) .nil))
      (And (Eq (xs.map Form.order) ((memoryOrders n).map some))
        (And (Eq xs.length n) (And (ranked xs) (bijective xs))))
  let noIndex (i : Fin 0) : False :=
    match i with
    | ⟨.zero,h⟩ => @Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h
    | ⟨.succ _,h⟩ => @Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h
  let next {n : Nat} (i : Fin n) : Fin n.succ := ⟨i.val.succ, i.isLt⟩
  let step {n : Nat} {P : Fin n.succ → Prop} (head : P ⟨0,rfl⟩)
      (tail : ∀ i : Fin n, P (next i)) : ∀ i, P i :=
    fun i => match i with
      | ⟨.zero,_⟩ => head
      | ⟨.succ k,h⟩ => tail ⟨k,h⟩
  have inside (xs : List Char) : ∀ i : Fin xs.length, member xs (xs.get i) :=
    xs.recOn (motive := fun ys => ∀ i, member ys (ys.get i))
      (fun i => False.elim (noIndex i))
      (fun _ _ ih => step (Or.inl rfl) (fun i => Or.inr (ih i)))
  have cover (xs : List Char) (x : Char) :
      member xs x → existsIndex (fun i => Eq (xs.get i) x) :=
    xs.recOn (motive := fun ys => member ys x → existsIndex (fun i => Eq (ys.get i) x))
      (fun h => False.elim h)
      (fun _ _ ih h Q give => Or.rec (fun e => give ⟨0,rfl⟩ e)
        (fun t => ih t Q (fun i e => give (next i) e)) h)
  have unique (xs : List Char) (h : ranked xs) (i j : Fin xs.length)
      (e : Eq (xs.get i) (xs.get j)) : Eq i j :=
    let recover (v : Option Nat) := v.casesOn (motive := fun _ => Nat) 0 fun n => n.casesOn (motive := fun _ => Nat) 0 id
    have indices : Eq i.val j.val := congrArg recover
      ((h i).symm.trans ((congrArg Form.order e).trans (h j)))
    match i, j, indices with
    | ⟨_,_⟩, ⟨_,_⟩, .refl _ => rfl
  let finite (xs : List Char) (h : ranked xs) :=
    And.intro (inside xs) (And.intro (cover xs) (unique xs h))
  let prime (p : Form) (n : Nat)
      (shape : Eq p (.cons (.cons (Form.row (p.headD .nil)) .nil) .nil))
      (orders : Eq ((Form.row (p.headD .nil)).map Form.order) ((memoryOrders n).map some))
      (width : Eq (Form.row (p.headD .nil)).length n)
      (h : ranked (Form.row (p.headD .nil))) : represents p n :=
    ⟨shape, orders, width, h, finite _ h⟩
  let endRow {P : Fin 0 → Prop} (i : Fin 0) : P i := False.elim (noIndex i)
  have written : And (represents Primes.Memory.«1» 1)
    (And (represents Primes.Memory.«2» 2)
    (And (represents Primes.Memory.«3» 3)
    (And (represents Primes.Memory.i 4)
    (And (represents Primes.Memory.«5» 5)
    (And (represents Primes.Memory.ζ 6)
         (represents Primes.Memory.«7» 7)))))) :=
    ⟨prime Primes.Memory.«1» 1 rfl rfl rfl (step rfl endRow),
     prime Primes.Memory.«2» 2 rfl rfl rfl (step rfl (step rfl endRow)),
     prime Primes.Memory.«3» 3 rfl rfl rfl (step rfl (step rfl (step rfl endRow))),
     prime Primes.Memory.i 4 rfl rfl rfl (step rfl (step rfl (step rfl (step rfl endRow)))),
     prime Primes.Memory.«5» 5 rfl rfl rfl (step rfl (step rfl (step rfl (step rfl (step rfl endRow))))),
     prime Primes.Memory.ζ 6 rfl rfl rfl (step rfl (step rfl (step rfl (step rfl (step rfl (step rfl endRow)))))),
     prime Primes.Memory.«7» 7 rfl rfl rfl (step rfl (step rfl (step rfl (step rfl (step rfl (step rfl (step rfl endRow)))))))⟩

  -- The width recovers the prime. Its last order is the point it contributes.
  have extend (xs : List Nat) (n : Nat) :
      And (Eq (xs.append (.cons n .nil)).length xs.length.succ)
          (∀ x, member (xs.append (.cons n .nil)) x → Or (member xs x) (Eq n x)) :=
    xs.recOn (motive := fun ys =>
      And (Eq (ys.append (.cons n .nil)).length ys.length.succ)
          (∀ x, member (ys.append (.cons n .nil)) x → Or (member ys x) (Eq n x)))
      ⟨rfl, fun _ h => Or.rec Or.inr Or.inl h⟩
      (fun _ _ ih => ⟨congrArg Nat.succ ih.left, fun x h =>
        Or.rec (fun e => Or.inl (Or.inl e))
          (fun t => Or.rec (fun m => Or.inl (Or.inr m)) Or.inr (ih.right x t)) h⟩)
  have last (n : Nat) (xs : List Nat) : member (xs.append (.cons n .nil)) n :=
    xs.recOn (motive := fun ys => member (ys.append (.cons n .nil)) n)
      (Or.inl rfl) (fun _ _ ih => Or.inr ih)
  let positive (x : Nat) := Eq (Nat.blt 0 x) true
  have rows (n : Nat) : And (Eq (memoryOrders n).length n)
      (∀ x, member (memoryOrders n) x → positive x) :=
    n.recOn (motive := fun k => And (Eq (memoryOrders k).length k)
      (∀ x, member (memoryOrders k) x → positive x))
      ⟨rfl, fun _ h => False.elim h⟩
      (fun k ih =>
        let e := extend (memoryOrders k) k.succ
        ⟨e.left.trans (congrArg Nat.succ ih.left), fun x h =>
          Or.rec (ih.right x) (fun eq => Eq.subst (motive := positive) eq rfl) (e.right x h)⟩)

  -- Space is the union of all nonempty rows. Each positive order first
  -- appears at its own width, giving the correspondence in both directions.
  let space (x : Nat) := ∀ Q : Prop, (∀ n : Nat, member (memoryOrders n.succ) x → Q) → Q
  have union (x : Nat) : And (space x → positive x) (positive x → space x) :=
    ⟨fun h => h _ (fun n => (rows n.succ).right x),
     fun h => match x with
       | .zero => False.elim (noIndex ⟨0,h⟩)
       | .succ n => fun _ give => give n (last n.succ (memoryOrders n))⟩
  let memoryPrime (p : List Nat) :=
    ∀ Q : Prop, (∀ n : Nat, Eq (memoryOrders n.succ) p → Q) → Q
  have atOrder (n : Nat) : memoryPrime (memoryOrders n.succ) := fun _ give => give n rfl
  have toSpace (p : List Nat) (h : memoryPrime p) :
      And (space p.length) (Eq (memoryOrders p.length) p) :=
    h _ fun n e =>
      have width := (congrArg List.length e.symm).trans (rows n.succ).left
      ⟨(union _).right (Eq.subst (motive := positive) width.symm rfl),
       (congrArg memoryOrders width).trans e⟩
  have fromSpace (x : Nat) (h : space x) :
      And (memoryPrime (memoryOrders x)) (Eq (memoryOrders x).length x) :=
    ⟨match x with
     | .zero => False.elim (noIndex ⟨0,(union 0).left h⟩)
     | .succ n => atOrder n, (rows x).left⟩

  -- Every finite list misses a prime and a point. One plus the sum of
  -- the listed widths is strictly larger than each listed width.
  have raise (i b : Nat) : Eq (i.blt b) true → Eq (i.blt b.succ) true :=
    i.recOn (motive := fun j => ∀ k, Eq (j.blt k) true → Eq (j.blt k.succ) true)
      (fun _ _ => rfl) (fun _ ih k h => match k with
        | .zero => False.elim (noIndex ⟨0,h⟩)
        | .succ m => ih m h) b
  have pad (b x : Nat) : Eq (x.blt (b.add x).succ) true :=
    x.recOn (motive := fun y => Eq (y.blt (b.add y).succ) true) rfl (fun _ ih => ih)
  have strict (n : Nat) : Not (Eq (n.blt n) true) :=
    n.recOn (motive := fun i => Not (Eq (i.blt i) true))
      (fun h => noIndex ⟨0,h⟩) (fun _ ih => ih)
  let infinite {A : Type} (s : A → Prop) := ∀ xs : List A, Not (∀ x, s x → member xs x)
  have unbounded {A : Type} (s : A → Prop) (size : A → Nat) (stage : Nat → A)
      (includes : ∀ n : Nat, s (stage n)) (width : ∀ n : Nat, Eq (size (stage n)) n.succ) :
      infinite s :=
    let total (xs : List A) := xs.recOn (motive := fun _ => Nat) 0 (fun x _ b => b.add (size x))
    have bound (xs : List A) : ∀ x, member xs x → Eq ((size x).blt (total xs).succ) true :=
      xs.recOn (motive := fun ys => ∀ x, member ys x → Eq ((size x).blt (total ys).succ) true)
        (fun _ h => False.elim h)
        (fun y ys ih x h =>
          Or.rec (fun e => Eq.subst (motive := fun z => Eq ((size z).blt (total (.cons y ys)).succ) true)
              e (pad (total ys) (size y)))
            (fun t => (size y).recOn
              (motive := fun k => Eq ((size x).blt ((total ys).add k).succ) true)
              (ih x t) (fun _ prev => raise _ _ prev)) h)
    fun xs all =>
      let n := total xs
      have lt := bound xs (stage n) (all _ (includes n))
      strict n.succ (Eq.subst (motive := fun k : Nat => Eq (k.blt n.succ) true) (width n) lt)
  show And (type_of% written)
    (And (∀ x, And (space x → positive x) (positive x → space x))
    (And (∀ p, memoryPrime p → And (space p.length) (Eq (memoryOrders p.length) p))
    (And (∀ x, space x → And (memoryPrime (memoryOrders x)) (Eq (memoryOrders x).length x))
    (And (infinite memoryPrime) (infinite space))))) from
    ⟨written, union, toSpace, fromSpace,
     unbounded memoryPrime List.length (fun n => memoryOrders n.succ) atOrder (fun n => (rows n.succ).left),
     unbounded space id Nat.succ (fun n => (union n.succ).right rfl) (fun _ => rfl)⟩
