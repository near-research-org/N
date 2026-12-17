prelude

noncomputable section

set_option genCtorIdx false

-- The equation compiler uses PUnit at every Sort, including Prop.
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PUnit : Sort u where
  | unit : PUnit

def lcErased : Type := PUnit
def lcAny : Type := PUnit
def lcVoid : Type := PUnit

def Unit : Type := PUnit
@[match_pattern] def Unit.unit : Unit := PUnit.unit

@[inline, implicit_reducible] def id.{u} {alpha : Sort u} (a : alpha) : alpha := a

inductive Eq : alpha -> alpha -> Prop where
  | refl (a : alpha) : Eq a a

def Eq.ndrec.{u1, u2} {alpha : Sort u2} {a : alpha} {motive : alpha -> Sort u1} (m : motive a) {b : alpha} (h : Eq a b) : motive b :=
  h.rec m

def Eq.subst.{u} {alpha : Sort u} {motive : alpha -> Prop} {a b : alpha} (h1 : Eq a b) (h2 : motive a) : motive b :=
  Eq.ndrec h2 h1

def cast.{u} {alpha beta : Sort u} (h : Eq alpha beta) (a : alpha) : beta :=
  @Eq.ndrec (Sort u) alpha (fun x => x) a beta h

def Eq.symm.{u} {alpha : Sort u} {a b : alpha} (h : Eq a b) : Eq b a :=
  h.rec (Eq.refl a)

def Eq.trans.{u} {alpha : Sort u} {a b c : alpha} (h1 : Eq a b) (h2 : Eq b c) : Eq a c :=
  h2.rec h1

def congrArg.{u, v} {alpha : Sort u} {beta : Sort v} {a1 a2 : alpha} (f : alpha -> beta) (h : Eq a1 a2) : Eq (f a1) (f a2) :=
  h.rec (Eq.refl (f a1))

def congr.{u, v} {alpha : Sort u} {beta : Sort v} {f1 f2 : alpha -> beta} {a1 a2 : alpha} (h1 : Eq f1 f2) (h2 : Eq a1 a2) : Eq (f1 a1) (f2 a2) :=
  h1.rec (h2.rec (Eq.refl (f1 a1)))

inductive HEq.{u} : {alpha : Sort u} -> alpha -> {beta : Sort u} -> beta -> Prop where
  | refl (a : alpha) : HEq a a

def eq_of_heq.{u} {alpha : Sort u} {a a' : alpha} (h : HEq a a') : Eq a a' :=
  have : (alpha beta : Sort u) -> (a : alpha) -> (b : beta) -> HEq a b -> (h : Eq alpha beta) -> Eq (cast h a) b :=
    fun _ _ _ _ h1 => h1.rec (fun _ => Eq.refl _)
  this alpha alpha a a' h (Eq.refl _)

def heq_of_eq.{u} {alpha : Sort u} {a a' : alpha} (h : Eq a a') : HEq a a' :=
  Eq.subst h (HEq.refl a)

inductive True : Prop where
  | intro : True

inductive False : Prop where

def False.elim.{u} {C : Sort u} (h : False) : C :=
  h.rec

structure And (a b : Prop) : Prop where
  intro ::
  left : a
  right : b

inductive Or (a b : Prop) : Prop where
  | inl (h : a) : Or a b
  | inr (h : b) : Or a b

def Not (a : Prop) : Prop := a -> False

def Ne.{u} {alpha : Sort u} (a b : alpha) : Prop := Not (Eq a b)

-- The first coordinate determines the type of the second. In an ordinary
-- product it is constant. In Fin it is the proof of the index bound.
structure Sigma (α : Type u) (β : α → Sort v) where
  fst : α
  snd : β fst

def Prod (α : Type u) (β : Type v) := Sigma α (fun _ => β)
@[match_pattern] def Prod.mk {α : Type u} {β : Type v} (x : α) (y : β) : Prod α β := ⟨x, y⟩

structure PProd.{u, v} (alpha : Sort u) (beta : Sort v) where
  fst : alpha
  snd : beta

inductive Nat where
  | zero
  | succ (n : Nat)

inductive Bool where
  | false
  | true

export Bool (true false)

inductive List (α : Type u) where
  | nil
  | cons (head : α) (tail : List α)

inductive Option (α : Type u) where
  | none
  | some (val : α)
export Option (none some)

structure Array (α : Type) where
  toList : List α

attribute [extern "lean_array_mk"] Array.mk
attribute [extern "lean_array_to_list"] Array.toList

structure Char where
  val : Nat

def Char.ofNat (n : Nat) : Char := ⟨n⟩

structure String where
  data : List Char

@[extern "lean_string_mk"] def String.ofList (l : List Char) : String := ⟨l⟩
@[extern "lean_string_data"] def String.toList (s : @& String) : List Char := s.data

-- The parser exchanges syntax trees and macro callbacks with the Lean executable.
namespace Lean

inductive Name where
  | anonymous
  | str (pre : Name) (str : String)
  | num (pre : Name) (i : Nat)

attribute [extern "lean_name_mk_string"] Name.str
attribute [extern "lean_name_mk_numeral"] Name.num

inductive ParserDescr where
  | const (name : Name)
  | unary (name : Name) (p : ParserDescr)
  | binary (name : Name) (p q : ParserDescr)
  | node (kind : Name) (prec : Nat) (p : ParserDescr)
  | trailingNode (kind : Name) (prec lhsPrec : Nat) (p : ParserDescr)
  | symbol (val : String)
  | nonReservedSymbol (val : String) (includeIdent : Bool)
  | cat (catName : Name) (rbp : Nat)
  | parser (declName : Name)
  | nodeWithAntiquot (name : String) (kind : Name) (p : ParserDescr)
  | sepBy (p : ParserDescr) (sep : String) (psep : ParserDescr) (allowTrailingSep : Bool)
  | sepBy1 (p : ParserDescr) (sep : String) (psep : ParserDescr) (allowTrailingSep : Bool)
  | unicodeSymbol (val asciiVal : String) (preserveForPP : Bool)
end Lean
namespace Lean.Name
def append (p : Name) : Name → Name
  | .anonymous => p
  | .str n s => .str (append p n) s
  | .num n i => .num (append p n) i
def mkStr1 (a : String) := Name.str .anonymous a
def mkStr2 (a b : String) := Name.str (mkStr1 a) b
def mkStr3 (a b c : String) := Name.str (mkStr2 a b) c
def mkStr4 (a b c d : String) := Name.str (mkStr3 a b c) d
end Lean.Name

-- Resolve the kernel’s own private identifiers in quotations expanded by other modules.
def Lean.mkPrivateNameCore (mod id : Lean.Name) : Lean.Name :=
  (Lean.Name.num ((Lean.Name.mkStr1 "_private").append mod) Nat.zero).append id

class OfNat (α : Type u) (n : Nat) where
  ofNat : α
@[default_instance] instance instOfNatNat (n : Nat) : OfNat Nat n where
  ofNat := n

structure String.Pos.Raw where
  byteIdx : Nat

structure Substring.Raw where
  str : String
  startPos : String.Pos.Raw
  stopPos : String.Pos.Raw

namespace Lean

inductive SourceInfo where
  | original (leading : Substring.Raw) (pos : String.Pos.Raw) (trailing : Substring.Raw) (endPos : String.Pos.Raw)
  | synthetic (pos endPos : String.Pos.Raw) (canonical : Bool)
  | none

inductive Syntax.Preresolved where
  | namespace (ns : Name)
  | decl (n : Name) (fields : List String)

inductive Syntax where
  | missing
  | node (info : SourceInfo) (kind : Name) (args : Array Syntax)
  | atom (info : SourceInfo) (val : String)
  | ident (info : SourceInfo) (rawVal : Substring.Raw) (val : Name) (preresolved : List Syntax.Preresolved)

namespace Macro

structure ContextView (α : Type) where
  methods : α
  quotContext : Name
  currMacroScope : Nat
  currRecDepth : Nat
  maxRecDepth : Nat
  ref : Syntax

inductive Exception where
  | error (ref : Syntax) (message : String)
  | unsupportedSyntax

structure State where
  macroScope : Nat
  traceMsgs : List (Prod Name String)
  expandedMacroDecls : List Name

inductive Result (α : Type) where
  | ok (value : α) (state : State)
  | error (err : Exception) (state : State)

-- The parser closes over the current namespace. Its callbacks do not need
-- access to the callback table itself.
abbrev Callback (α : Type) := ContextView Unit → State → Result α

structure Methods where
  expandMacro? : Syntax → Callback (Option Syntax)
  getCurrNamespace : Callback Name
  hasDecl : Name → Callback Bool
  resolveNamespace : Name → Callback (List Name)
  resolveGlobalName : Name → Callback (List (Prod Name (List String)))

abbrev Context := ContextView Methods

end Macro

abbrev MacroM (α : Type) := Macro.Context → Macro.State → Macro.Result α
abbrev Macro := Syntax → MacroM Syntax

end Lean

namespace Lean

structure TSyntax (k : List Name) where wrap ::
  raw : Syntax
def TSyntax.mk (k : Name) (s : Syntax) : TSyntax (.cons k .nil) := ⟨s⟩

end Lean
open Lean
@[macro_inline] def Bind.bind {α β : Type} (m : MacroM α) (f : α → MacroM β) : MacroM β :=
  fun c s => (m c s).casesOn (motive := fun _ => Macro.Result β)
    (fun a s' => f a c s')
    (fun e s' => .error e s')

@[macro_inline] def Pure.pure {α : Type} (x : α) : MacroM α :=
  fun _ s => .ok x s

namespace Lean
@[macro_inline] def MonadRef.mkInfoFromRefPos : MacroM SourceInfo :=
  Pure.pure .none

@[macro_inline] def MonadQuotation.getCurrMacroScope : MacroM Nat :=
  fun c s => .ok c.currMacroScope s

@[macro_inline] def MonadQuotation.getContext : MacroM Name :=
  fun c s => .ok c.quotContext s

end Lean

namespace Lean
def Syntax.node1 (info : SourceInfo) (k : Name) (x1 : Syntax) : Syntax :=
  .node info k ⟨(.cons x1 .nil)⟩

def Syntax.node2 (info : SourceInfo) (k : Name) (x1 x2 : Syntax) : Syntax :=
  .node info k ⟨(.cons x1 (.cons x2 .nil))⟩

def Syntax.node3 (info : SourceInfo) (k : Name) (x1 x2 x3 : Syntax) : Syntax :=
  .node info k ⟨(.cons x1 (.cons x2 (.cons x3 .nil)))⟩

def Syntax.node4 (info : SourceInfo) (k : Name) (x1 x2 x3 x4 : Syntax) : Syntax :=
  .node info k ⟨(.cons x1 (.cons x2 (.cons x3 (.cons x4 .nil))))⟩

def Syntax.node5 (info : SourceInfo) (k : Name) (x1 x2 x3 x4 x5 : Syntax) : Syntax :=
  .node info k ⟨(.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 .nil)))))⟩

def Syntax.node6 (info : SourceInfo) (k : Name) (x1 x2 x3 x4 x5 x6 : Syntax) : Syntax :=
  .node info k ⟨(.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil))))))⟩

def Syntax.node7 (info : SourceInfo) (k : Name) (x1 x2 x3 x4 x5 x6 x7 : Syntax) : Syntax :=
  .node info k ⟨(.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 (.cons x7 .nil)))))))⟩

def Syntax.node8 (info : SourceInfo) (k : Name) (x1 x2 x3 x4 x5 x6 x7 x8 : Syntax) : Syntax :=
  .node info k ⟨(.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 (.cons x7 (.cons x8 .nil))))))))⟩
end Lean
def List.toArray {α : Type} (xs : List α) : Array α := ⟨xs⟩
def Array.mkArray0 {α : Type} : Array α := ⟨.nil⟩

@[extern "lean_string_utf8_byte_size"]
def String.utf8ByteSize (s : @& String) : Nat :=
  List.rec (motive := fun _ => Nat) .zero (fun _ _ n => n.succ) s.data

def String.toRawSubstring' (s : String) : Substring.Raw :=
  ⟨s, ⟨0⟩, ⟨s.utf8ByteSize⟩⟩

class Inhabited (α : Type) where
  default : α

@[extern "lean_array_get"]
def Array.get!Internal {α : Type} [d : @& Inhabited α] (args : @& Array α) (i : @& Nat) : α :=
  (i.recOn (motive := fun _ => List α → α)
    (fun xs => xs.casesOn d.default (fun x _ => x))
    (fun _ next xs => xs.casesOn d.default (fun _ rest => next rest))) args.toList

@[extern "lean_array_get_borrowed"]
def Array.get!InternalBorrowed {α : Type} [d : @& Inhabited α] (args : @& Array α) (i : @& Nat) : α :=
  @Array.get!Internal α d args i

namespace Lean.Syntax

def arg (s : Syntax) (i : Nat) : Syntax :=
  s.casesOn (motive_1 := fun _ => Syntax) .missing
    (fun _ _ args => @Array.get!Internal Syntax ⟨.missing⟩ args i)
    (fun _ _ => .missing) (fun _ _ _ _ => .missing)

end Lean.Syntax

@[extern "lean_nat_dec_eq"] def Nat.beq (a b : Nat) : Bool :=
  a.recOn (motive := fun _ => Nat → Bool)
    (fun m => m.casesOn true (fun _ => false))
    (fun _ eq m => m.casesOn false eq) b

private def sameText (a b : String) : Bool :=
  a.data.recOn (motive := fun _ => List Char → Bool)
    (fun ys => ys.casesOn true (fun _ _ => false))
    (fun x _ eq ys => ys.casesOn false (fun y rest => (Nat.beq x.val y.val).casesOn false (eq rest))) b.data

@[extern "lean_name_eq"]
def Lean.Name.beq (a b : @& Lean.Name) : Bool :=
  a.recOn (motive := fun _ => Lean.Name → Bool)
    (fun n => n.casesOn true (fun _ _ => false) (fun _ _ => false))
    (fun _ x eq n => n.casesOn false (fun p y => (eq p).casesOn false (sameText x y)) (fun _ _ => false))
    (fun _ x eq n => n.casesOn false (fun _ _ => false) (fun p y => (eq p).casesOn false (Nat.beq x y))) b

def Lean.Syntax.tokenName (s : Lean.Syntax) : Lean.Name :=
  s.casesOn (motive_1 := fun _ => Lean.Name) .anonymous
    (fun _ _ _ => .anonymous) (fun _ text => .mkStr1 text) (fun _ _ n _ => n)

def cond {α : Sort u} (b : Bool) (yes no : α) : α := b.casesOn no yes

def rfl {α : Sort u} {x : α} : Eq x x := Eq.refl x

def Option.map {α : Type u} {β : Type v} (f : α → β) : Option α → Option β
  | .none => .none
  | .some a => .some (f a)

def Option.isNone {α : Type u} : Option α → Bool
  | .none => true
  | .some _ => false

def List.map {α : Type u} {β : Type v} (f : α → β) : List α → List β
  | .nil => .nil
  | .cons x xs => .cons (f x) (List.map f xs)

def Function.comp {α : Type u} {β : Type v} {γ : Type w} (f : β → γ) (g : α → β) (a : α) := f (g a)

@[extern "lean_nat_add"] def Nat.add (n m : Nat) : Nat := Nat.rec n (fun _ k => k.succ) m

def List.length {α : Type u} : List α → Nat
  | .nil => 0
  | .cons _ xs => (List.length xs).succ

def Bool.and (a b : Bool) : Bool := a.casesOn false b
def Bool.not (a : Bool) : Bool := a.casesOn true false

inductive List.Mem {α : Type u} (x : α) : List α → Prop where
  | head (xs : List α) : Mem x (.cons x xs)
  | tail (y : α) {xs : List α} (h : Mem x xs) : Mem x (.cons y xs)

def List.append {α : Type u} : List α → List α → List α
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (List.append xs ys)
def Array.mkEmpty {α : Type} (_ : Nat) : Array α := ⟨.nil⟩
def Array.push {α : Type} (a : Array α) (x : α) : Array α := ⟨a.toList.append (.cons x .nil)⟩
def List.flatten {α : Type u} : List (List α) → List α
  | .nil => .nil
  | .cons x xs => x.append (List.flatten xs)
def List.headD {α : Type u} (xs : List α) (d : α) : α := xs.casesOn d (fun x _ => x)
def List.tail {α : Type u} (xs : List α) : List α := xs.casesOn .nil (fun _ rest => rest)
def List.rotate {α : Type u} (xs : List α) : List α := xs.casesOn .nil (fun x rest => rest.append (.cons x .nil))
def List.rotateLeft {α : Type u} (xs : List α) (n : Nat) := n.recOn (motive := fun _ => List α) xs (fun _ rest => rest.rotate)
def List.equalBy {α : Type u} (eq : α → α → Bool) : List α → List α → Bool
  | .nil, .nil => true
  | .cons a xs, .cons b ys => (eq a b).and (equalBy eq xs ys)
  | _, _ => false

def Char.beq (x y : Char) : Bool := x.val.beq y.val
-- Only single digits are labels.
instance : OfNat Char 0 := ⟨⟨48⟩⟩
instance : OfNat Char 1 := ⟨⟨49⟩⟩
instance : OfNat Char 2 := ⟨⟨50⟩⟩
instance : OfNat Char 3 := ⟨⟨51⟩⟩
instance : OfNat Char 4 := ⟨⟨52⟩⟩
instance : OfNat Char 5 := ⟨⟨53⟩⟩
instance : OfNat Char 6 := ⟨⟨54⟩⟩
instance : OfNat Char 7 := ⟨⟨55⟩⟩
instance : OfNat Char 8 := ⟨⟨56⟩⟩
instance : OfNat Char 9 := ⟨⟨57⟩⟩

def Function.LeftInverse {A B : Type} (g : B → A) (f : A → B) := ∀ x, Eq (g (f x)) x
def Function.RightInverse {A B : Type} (g : B → A) (f : A → B) := Function.LeftInverse f g

@[reducible] def outParam (α : Sort u) := α
class CoeFun (α : Sort u) (γ : outParam (α → Sort v)) where
  coe : (a : α) → γ a

@[extern "lean_nat_dec_lt"] def Nat.blt : Nat → Nat → Bool
  | _, .zero => false
  | .zero, .succ _ => true
  | .succ x, .succ y => x.blt y

-- Local grammar for the compiler's built-in tactics used by the result
-- check. It stays in this file, outside the language of N.
namespace Lean.Parser
syntax equalS := " =ₛ "
syntax equal := equalS
namespace Tactic
scoped syntax (name := intro) "intro" optional(ident) : tactic
scoped syntax (name := exact) "exact " term : tactic
scoped syntax (name := failIfSuccess) "fail_if_success " tacticSeq : tactic
scoped syntax (name := repeat') "repeat' " tacticSeq : tactic
scoped syntax (name := apply) "apply " term : tactic
scoped syntax (name := revert) "revert " optional(ident) : tactic
scoped syntax (name := «show») "show " term : tactic
scoped syntax (name := guardTarget) "guard_target " equal term : tactic
end Tactic
end Lean.Parser

namespace N

abbrev Frame := List (List Char)
abbrev Cycle := List Frame

namespace Cycle
def period (c : Cycle) : Nat := List.length c

-- Spaces separate symbols and consume no memory.
private def occupied : List Char → List Char
  | .nil => .nil
  | .cons x xs =>
    let rest := occupied xs
    cond (x.val.beq 32) rest (.cons x rest)

def positions (c : Cycle) := occupied (c.headD .nil).flatten
def width (c : Cycle) : Nat := c.positions.length

def tick (c : Cycle) (n : Nat) : Frame := (List.rotateLeft c n).headD .nil
def advanceBy (f : Char → Char) (c : Cycle) : Cycle :=
  List.map (List.map (List.map f)) c

private def follow (x : Char) : List Char → List Char → Char
  | .cons a xs, .cons b ys => cond (x.beq a) b (follow x xs ys)
  | _, _ => x

def labels (c : Cycle) : List Char := occupied (List.flatten (List.flatten c))
def symbols : Cycle → Option (List Char)
  | .nil => some .nil
  | .cons (.cons (.cons x .nil) .nil) rest => Option.map (.cons x) (symbols rest)
  | _ => none

def next (c : Cycle) : Cycle := List.rotate c

-- A label can stand for its tick only when every occurrence has the same
-- successor. Otherwise read the diagram at the tick, e.g. 1, 1, 2.
private def relabel (c : Cycle) := advanceBy (fun x => follow x c.labels c.next.labels) c
private def same := List.equalBy (List.equalBy (List.equalBy Char.beq))
def uniform (c : Cycle) : Bool := same c.relabel c.next

private def indexOf (x : Char) : List Char → Option Nat
  | .nil => none
  | .cons y ys => cond (x.beq y) (some 0) (Option.map Nat.succ (indexOf x ys))

-- The order of the prime symbols differs from their Unicode order.
def order (x : Char) := indexOf x "0123i5ζ7ξη".toList

class Uniform (c : Cycle) : Prop where
  transition : Eq c.relabel c.next

def step (c : Cycle) [Uniform c] (x : Char) := follow x c.labels c.next.labels
def inverse (c : Cycle) [Uniform c] (x : Char) := follow x c.next.labels c.labels
instance : CoeFun Cycle (fun c => [Uniform c] → Char → Char) := ⟨step⟩
def advance (c : Cycle) [Uniform c] := advanceBy c.step c

private def ordered (previous : Nat) : List Char → Bool
  | .nil => true
  | .cons x xs =>
    match order x with
    | none => false
    | some n => (n.blt previous).not.and (ordered n xs)

-- Compare every pair of corresponding positions, not just the first.
private def advances : List Char → List Char → Bool
  | .nil, .nil => true
  | .cons x xs, .cons y ys =>
    match order x, order y with
    | some a, some b => (b.blt a).not.and (advances xs ys)
    | _, _ => false
  | _, _ => false

def monotone : Cycle → Bool
  | .nil => true
  | .cons f fs =>
    let row := occupied f.flatten
    (ordered 0 row).and (match fs with
      | .nil => true
      | .cons g _ => (advances row (occupied g.flatten)).and (monotone fs))

private def layout (f : Frame) := List.map (List.map (fun c : Char => c.val.beq 32)) f

private def fits (first : Frame) : Cycle → Bool
  | .nil => true
  | .cons f fs =>
    let eq := fun a b : Bool => a.casesOn b.not b
    (List.equalBy (List.equalBy eq) (layout first) (layout f)).and (fits first fs)

-- With fixed positions and nondecreasing histories, a shorter period
-- would force every tick to equal the first. The final wrap is implicit.
def valid : Cycle → Bool
  | .nil => true
  | .cons f fs =>
    let c : Cycle := .cons f fs
    (fits f fs).and (c.monotone.and (match fs with
      | .nil => true
      | .cons _ _ => (same c c.next).not))

private theorem soundNat : ∀ (x y : Nat), Eq (x.beq y) true → Eq x y
  | .zero, .zero, _ => rfl
  | .succ n, .succ m, h => congrArg Nat.succ (soundNat n m h)
  | .zero, .succ _, h | .succ _, .zero, h =>
    False.elim (@Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h)

private theorem sound : ∀ (x y : Char), Eq (x.beq y) true → Eq x y
  | ⟨n⟩, ⟨m⟩, h => congrArg Char.mk (soundNat n m h)

-- Outside its source labels every diagram acts as the identity.
private theorem lookupCases (x : Char) :
    ∀ (xs ys : List Char), Or (Eq (follow x xs ys) x) (List.Mem x xs)
  | .nil, _ => .inl rfl
  | .cons _ _, .nil => .inl rfl
  | .cons a xs, .cons b ys =>
    let split : ∀ t : Bool, Eq (x.beq a) t →
        Or (Eq (cond t b (follow x xs ys)) x) (List.Mem x (.cons a xs))
      | true, e => .inr (Eq.subst (motive := fun y => List.Mem x (.cons y xs)) (sound x a e) (.head xs))
      | false, _ =>
        match lookupCases x xs ys with
        | .inl h => .inl h
        | .inr h => .inr (.tail a h)
    split (x.beq a) rfl

theorem step_of_not_mem (c : Cycle) [Uniform c] {x : Char} (h : Not (List.Mem x c.labels)) : Eq (c.step x) x :=
  match lookupCases x c.labels c.next.labels with
  | .inl e => e
  | .inr m => False.elim (h m)

private theorem onList {x : Char} (f : Char → Char) :
    ∀ {xs : List Char}, Eq (List.map f xs) xs → List.Mem x xs → Eq (f x) x
  | _, h, .head _ => congrArg (fun l : List Char => l.headD x) h
  | _, h, .tail _ m => onList f (congrArg List.tail h) m

theorem cancel (xs ys : List Char)
    (hx : Eq (List.map (fun x => follow (follow x xs ys) ys xs) xs) xs)
    (hy : Eq (List.map (fun x => follow (follow x xs ys) ys xs) ys) ys) :
    Function.LeftInverse (fun x => follow x ys xs) (fun x => follow x xs ys) :=
  fun x =>
    let f := fun a => follow (follow a xs ys) ys xs
    match lookupCases x xs ys with
    | .inr m => onList f hx m
    | .inl h =>
      match lookupCases x ys xs with
      | .inr m => onList f hy m
      | .inl e => Eq.trans (congrArg (fun a => follow a ys xs) h) e

def Permutation (c : Cycle) [Uniform c] :=
  And (Function.LeftInverse c.inverse c.step) (Function.RightInverse c.inverse c.step)

end Cycle
end N

def Fin (n : Nat) := Sigma Nat (fun i => Eq (i.blt n) true)
def Fin.val {n : Nat} (i : Fin n) : Nat := i.1
theorem Fin.isLt {n : Nat} (i : Fin n) : Eq (i.val.blt n) true := i.2

def List.get {α : Type u} : (xs : List α) → Fin xs.length → α
  | .cons x _, ⟨.zero, _⟩ => x
  | .cons _ xs, ⟨.succ n, h⟩ => xs.get ⟨n, h⟩
  | .nil, ⟨.zero, h⟩ | .nil, ⟨.succ _, h⟩ => False.elim (@Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h)

def Option.get {α : Type u} : (o : Option α) → Eq o.isNone false → α
  | .some a, _ => a
  | .none, h => False.elim (@Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h.symm)

def N.Frame.pair : N.Frame → Option (Prod Char Char)
  | .cons (.cons a (.cons b .nil)) .nil => some (a, b)
  | _ => none

def Option.or {α : Type u} (a b : Option α) : Option α := a.casesOn b (fun _ => a)
class Add.{u} (A : Type u) where
  add : A → A → A

class HAdd.{u, v, w} (A : Type u) (B : Type v) (C : Type w) where
  hAdd : A → B → C

instance instHAdd.{u} {A : Type u} [inst : Add A] : HAdd A A A where
  hAdd := inst.add

instance instAddNat : Add Nat where
  add := Nat.add

end

namespace N.Notation
open Lean
syntax (name := diagram) (priority := 1) many1(orelse(ident, num)) : command

private meta def moduleName (ctx : Macro.Context) : Name :=
  let n := ctx.quotContext
  n.casesOn n (fun p _ => p.casesOn n (fun _ _ => n) (fun q _ => q)) (fun _ _ => n)

private meta def identOf (n : Name) : TSyntax (.cons `ident .nil) :=
  ⟨.ident .none ("".toRawSubstring') n .nil⟩

private meta def source (s : Syntax) : SourceInfo :=
  s.casesOn (motive_1 := fun _ => SourceInfo) .none (fun i _ _ => i)
    (fun i _ => i) (fun i _ _ _ => i)

private meta def literal (s : String) : TSyntax (.cons `term .nil) :=
  let quote := Char.ofNat 34
  let text := String.ofList (.cons quote (s.toList.append (.cons quote .nil)))
  ⟨.node1 .none `str (.atom .none text)⟩

-- Token positions delimit simultaneous columns and successive ticks.
private meta def atom (t : Syntax) : Syntax :=
  t.casesOn (motive_1 := fun _ => Syntax) t (fun _ _ _ => t.arg 0) (fun _ _ => t) (fun _ _ _ _ => t)

private meta def token (t : Syntax) : String :=
  (atom t).tokenName.casesOn "" (fun _ s => s) (fun _ _ => "")

private meta def argsOf (t : Syntax) : List Syntax :=
  t.casesOn (motive_1 := fun _ => List Syntax) .nil (fun _ _ xs => xs.toList)
    (fun _ _ => .nil) (fun _ _ _ _ => .nil)

-- Source positions count UTF-8 bytes. Keep horizontal gaps in their row,
-- and let an empty row separate ticks.
private meta def width (c : Char) : Nat :=
  cond (c.val.blt 128) 1 (cond (c.val.blt 2048) 2 (cond (c.val.blt 65536) 3 4))

private meta def slice (start stop : Nat) : List Char → Nat → List Char
  | .nil, _ => .nil
  | .cons c cs, i =>
    match i.blt stop with
    | false => .nil
    | true =>
      let rest := slice start stop cs (i.add (width c))
      cond (i.blt start) rest (.cons c rest)

private meta def trailing (t : Syntax) : List Char :=
  (source (atom t)).casesOn
    (fun _ _ gap _ => slice gap.startPos.byteIdx gap.stopPos.byteIdx gap.str.toList 0)
    (fun _ _ _ => .nil) .nil

private meta def gaps : List Char → Nat → List Char → Option (Prod Nat (List Char))
  | .nil, n, spaces => some (n, spaces)
  | .cons c cs, n, spaces =>
    match c.val.beq 10, c.val.beq 13, c.val.beq 32 with
    | true, _, _ => gaps cs n.succ .nil
    | _, true, _ => gaps cs n spaces
    | _, _, true => gaps cs n (.cons c spaces)
    | _, _, _ => none

private meta def rows : List Syntax → List Char → Frame → Cycle → Option Cycle
  | .nil, _, _, ticks => some ticks
  | .cons t ts, word, frame, ticks =>
    let row := word.append (token t).toList
    let tick : Frame := frame.append (.cons row .nil)
    match ts with
    | .nil => some (ticks.append (.cons tick .nil))
    | .cons _ _ =>
      match gaps (trailing t) 0 .nil with
      | none => none
      | some (n, spaces) =>
        match n.beq 0, n.beq 1 with
        | true, _ => rows ts (row.append spaces) frame ticks
        | _, true => rows ts spaces tick ticks
        | _, _ => rows ts spaces .nil (ticks.append (.cons tick .nil))

set_option hygiene false in
private meta def frameTerm : Frame → MacroM (TSyntax (.cons `term .nil))
  | .nil => `(.nil)
  | .cons line rest =>
    let word := literal (String.ofList line)
    Bind.bind (frameTerm rest) fun tail => `(.cons (_root_.String.data $word) $tail)

set_option hygiene false in
private meta def diagramTerm : Cycle → MacroM (TSyntax (.cons `term .nil))
  | .nil => `(.nil)
  | .cons tick rest =>
    Bind.bind (frameTerm tick) fun frame =>
    Bind.bind (diagramTerm rest) fun tail => `(.cons $frame $tail)

private meta def suffix (n : Name) (s : String) : Name :=
  match n with
  | .str .anonymous a => .mkStr2 a s
  | .str (.str .anonymous a) b => .mkStr3 a b s
  | .str (.str (.str .anonymous a) b) c => .mkStr4 a b c s
  | _ => .str n s

set_option hygiene false in
private meta def defineDiagram (n : Name) (body : TSyntax (.cons `term .nil)) (uniform : Bool) : MacroM Syntax :=
  let id := identOf n
  let ref := TSyntax.mk `term id.raw
  let valid := identOf (suffix n "valid")
  let inst := identOf (suffix n "uniformAction")
  let action := identOf (suffix n "transition")
  let perm := identOf (suffix n "permutation")
  Bind.bind `(noncomputable def $id:ident : _root_.N.Cycle := $body) fun decl =>
  Bind.bind `(theorem $valid:ident : Eq (N.Cycle.valid $ref) true := rfl) fun check =>
  match uniform with
  | false => Pure.pure (.node2 .none `null decl.raw check.raw)
  | true =>
    Bind.bind `(instance $inst:ident : N.Cycle.Uniform $ref := ⟨rfl⟩) fun witness =>
    Bind.bind `(theorem $action:ident : Eq (N.Cycle.advance $ref) (N.Cycle.next $ref) := rfl) fun step =>
    Bind.bind `(theorem $perm:ident : N.Cycle.Permutation $ref :=
      ⟨N.Cycle.cancel (N.Cycle.labels $ref) (N.Cycle.labels (N.Cycle.next $ref)) rfl rfl,
       N.Cycle.cancel (N.Cycle.labels (N.Cycle.next $ref)) (N.Cycle.labels $ref) rfl rfl⟩) fun proof =>
    Pure.pure (.node5 .none `null decl.raw check.raw witness.raw step.raw proof.raw)

private meta def last (n : Name) : String :=
  n.casesOn "" (fun _ sym => sym) (fun _ _ => "")

private meta def digit (s : String) : Bool :=
  match s.toList with
  | .cons ch .nil => (Nat.blt ch.val 48).not.and (Nat.blt ch.val 58)
  | _ => false

private meta def withContext {α : Type} (f : Macro.Methods → Macro.Callback α) : MacroM α :=
  fun c => f c.methods ⟨Unit.unit, c.quotContext, c.currMacroScope, c.currRecDepth, c.maxRecDepth, c.ref⟩

-- One mark per position or tick gives a lookup key independent of the labels.
private meta def bySize {α : Type} (axis : Name) (xs : List α) : Name :=
  suffix axis (String.ofList (xs.map fun _ => '·'))

set_option hygiene false in
private meta def exportValid (axis n : Name) (cmds : Syntax) : MacroM Syntax :=
  let ns := identOf axis
  let id := identOf n
  Bind.bind `(namespace $ns:ident) fun start =>
  Bind.bind `(export $id:ident (valid)) fun names =>
  Bind.bind `(end $ns:ident) fun stop =>
    Pure.pure (.node4 .none `null cmds start.raw names.raw stop.raw)

-- Register the prime under its axis and its size. Only a composite requires
-- a unique prime per axis, so proofs can still use several at once.
private meta def exportPrime {α : Type} (stx : Syntax) (axis n : Name) (xs : List α)
    (other : Nat) (cmds : Syntax) : MacroM Syntax :=
  match other.beq 1, (last n).toList with
  | true, .cons x .nil =>
    match (Cycle.order x).map (Nat.beq xs.length) with
    | some true => Bind.bind (exportValid axis n cmds) (exportValid (bySize axis xs) n)
    | _ => fun _ s => .error (.error stx "prime size must match its symbol") s
  | _, _ => fun _ s => .error (.error stx "a time prime has one position and a memory prime has one tick") s

private meta def importedPrime {α : Type} (stx : Syntax) (axis : Name) (xs : List α) (msg : String) : MacroM Name :=
  Bind.bind (withContext (fun m => m.resolveGlobalName (suffix axis "valid"))) fun names =>
  Bind.bind (withContext (fun m => m.resolveGlobalName (suffix (bySize axis xs) "valid"))) fun matches =>
    match names, matches with
    | .cons ⟨.str prime _, .nil⟩ .nil, .cons _ .nil => Pure.pure prime
    | _, _ => fun _ s => .error (.error stx msg) s

set_option hygiene false in
private meta def checkDimensions (stx : Syntax) (n : Name) (group : String) (c : Cycle) (cmds : Syntax) : MacroM Syntax :=
  Bind.bind (importedPrime stx `Primes.Memory c.positions
    "import exactly one memory prime matching the number of positions in each tick") fun memory =>
  Bind.bind (importedPrime stx `Primes.Time c
    "import exactly one time prime matching the number of ticks") fun time =>
    match memory.beq (Name.mkStr3 "Primes" "Memory" group) with
    | false => fun _ s => .error (.error stx "the memory prime must match the composite folder") s
    | true =>
      let ref := TSyntax.mk `term (identOf n).raw
      let m := TSyntax.mk `term (identOf memory).raw
      let t := TSyntax.mk `term (identOf time).raw
      let w := identOf (suffix n "memory")
      let p := identOf (suffix n "time")
      Bind.bind `(theorem $w:ident : Eq (N.Cycle.width $ref) (N.Cycle.width $m) := rfl) fun mw =>
      Bind.bind `(theorem $p:ident : Eq (N.Cycle.period $ref) (N.Cycle.period $t) := rfl) fun tp =>
        Pure.pure (.node3 .none `null cmds mw.raw tp.raw)

set_option hygiene false in
private meta def install (n : Name) (uniform : Bool) (defns : Syntax) : MacroM Syntax :=
  let id := identOf n
  let ref := TSyntax.mk `term id.raw
  let symbol := last n
  match digit symbol with
  | true =>
    let inst := identOf (suffix n "ofNat")
    let num := TSyntax.mk `term (.node1 .none `num (.atom .none symbol))
    Bind.bind `(noncomputable instance $inst:ident : OfNat N.Cycle $num := ⟨$ref⟩) fun numeral =>
      Pure.pure (.node2 .none `null defns numeral.raw)
  | false =>
    let short := identOf (.mkStr1 symbol)
    Bind.bind `(@[reducible] noncomputable def $short:ident : N.Cycle := $ref) fun aliasCmd =>
    Bind.bind `(namespace $short:ident) fun start =>
    Bind.bind (match uniform with
      | true => `(export $id:ident (valid transition permutation))
      | false => `(export $id:ident (valid))) fun names =>
    Bind.bind `(end $short:ident) fun stop =>
      Pure.pure (.node5 .none `null defns aliasCmd.raw start.raw names.raw stop.raw)

@[macro diagram] meta def expandDiagram : Macro := fun stx ctx =>
  let name := moduleName ctx
  let tokens := argsOf (stx.arg 0)
  match rows tokens .nil .nil .nil with
  | none | some .nil => fun s => .error (.error stx "invalid diagram spacing") s
  | some (.cons f fs) =>
    let c : Cycle := .cons f fs
    match c.valid with
    | false =>
      match Cycle.fits f fs, c.monotone with
      | false, _ => fun s => .error (.error stx "ticks must have the same rows, columns and spaces") s
      | _, false => fun s => .error (.error stx "orders must be nondecreasing in memory and time") s
      | _, _ => fun s => .error (.error stx "repeated cycle has a shorter time period") s
    | true =>
      let uniform := c.uniform
      (Bind.bind (diagramTerm c) fun body =>
        Bind.bind (defineDiagram name body uniform) fun cmds =>
          match name with
          | .str (.str (.str .anonymous family) group) _ =>
            let axis := Name.mkStr2 family group
            match (Name.mkStr1 family).beq `Composites, axis.beq `Primes.Time, axis.beq `Primes.Memory with
            | true, _, _ => Bind.bind (checkDimensions stx name group c cmds) (install name uniform)
            | _, true, _ => Bind.bind (exportPrime stx axis name c c.width cmds) (install name uniform)
            | _, _, true => exportPrime stx axis name c.positions c.period cmds
            | _, _, _ => Pure.pure cmds
          | _ => Pure.pure cmds) ctx

private meta def kind (s : Syntax) : Name :=
  s.casesOn (motive_1 := fun _ => Name) .anonymous (fun _ k _ => k)
    (fun _ _ => .anonymous) (fun _ _ _ _ => .anonymous)

private meta def unsupported : MacroM Syntax := fun _ s => .error .unsupportedSyntax s

@[macro Lean.Parser.Term.app] meta def applyPrime : Macro := fun stx =>
  let fn := stx.arg 0
  match (kind fn).beq `num with
  | true =>
    let name := Name.mkStr3 "Primes" "Time" (token fn)
    Bind.bind (withContext (fun m => m.hasDecl (suffix name "permutation"))) fun found =>
      cond found (Pure.pure (.node2 .none `Lean.Parser.Term.app (identOf name).raw (stx.arg 1))) unsupported
  | false => unsupported

syntax (name := emptyList) "[" "]" : term
set_option hygiene false in
@[macro emptyList] meta def expandEmpty : Macro := fun _ =>
  Bind.bind `(_root_.List.nil) fun t => Pure.pure t.raw

private meta def original (s : Syntax) : Bool :=
  (source s).casesOn (fun _ _ _ _ => true) (fun _ _ _ => false) false

set_option hygiene false in
private meta def inheritScope (cmd : Syntax) (inside : MacroM Syntax) : MacroM Syntax :=
  Bind.bind (withContext Macro.Methods.getCurrNamespace) fun ns =>
    match ns with
    | .anonymous =>
      Bind.bind `(noncomputable section) fun sec =>
      Bind.bind `(namespace N) fun scope =>
        Pure.pure (.node3 .none `null sec.raw scope.raw cmd)
    | _ => inside

syntax (name := valueDecl) lookahead(ident) &"value" declId optDeclSig declVal : command
syntax (name := typeDecl) lookahead(ident) &"type" declId optDeclSig declVal : command
syntax (name := propositionDecl) lookahead(ident) &"proposition" declId optDeclSig declVal : command
syntax (name := oldDecl) lookahead(ident) orelse(&"function", &"family") declId optDeclSig declVal : command
syntax (name := oldPredicate) lookahead(ident) &"predicate" declId optDeclSig declVal : command
syntax (name := proofDecl)
  lookahead(ident) optional(&"conditional") &"proof" declId optDeclSig declVal : command

-- A theorem needs its statement before Lean checks its proof. For a
-- direct proof term without a written statement, infer the term's type.
set_option hygiene false in
private meta def proofSignature (sig body : Syntax) : MacroM Syntax :=
  let signature (t : Syntax) := Syntax.node2 .none `Lean.Parser.Command.declSig (sig.arg 0) t
  match argsOf (sig.arg 1) with
  | .nil =>
    match (kind body).beq `Lean.Parser.Command.declValSimple with
    | false => fun _ s => .error (.error sig "give this proof an explicit proposition") s
    | true =>
      let rhs := TSyntax.mk `term (body.arg 1)
      Bind.bind `(type_of% ($rhs)) fun ty =>
        Pure.pure (signature (.node2 .none `Lean.Parser.Term.typeSpec (.atom .none ":") ty.raw))
  | .cons spec _ => Pure.pure (signature spec)

private meta def nameChars : Name → List Char
  | .str .anonymous s => s.toList
  | .str p s => (nameChars p).append (.cons '.' s.toList)
  | _ => .nil

-- Require positive confirmation from the elaborator, including when the
-- import-free environment cannot recover from an error with a placeholder.
private meta def expectInfo (id : Syntax) (msg : String) (cmd : Syntax) : Syntax :=
  let doc := Syntax.node2 .none `Lean.Parser.Command.docComment (.atom .none "/--") (.atom .none msg)
  Syntax.node5 .none `Lean.guardMsgsCmd (.node1 .none `null doc)
    (.atom (source id) "#guard_msgs") (.node .none `null ⟨.nil⟩) (.atom .none "in") cmd

open scoped Lean.Parser.Tactic in
-- Inspect the declared type after elaboration, including implicit binders
-- and arrows hidden behind definitions. Never re-elaborate the body.
-- A test term must inhabit the result at every argument. PUnit works at
-- every sort. Only a result in Type can pass through the data identity.
set_option hygiene false in
private meta def resultCheck (kw id : Syntax) : MacroM Syntax :=
  let ref := TSyntax.mk `ident id
  Bind.bind (match (kind kw).beq `N.Notation.valueDecl, (kind kw).beq `N.Notation.typeDecl with
    | true, _ => `(by
        repeat' intro arg
        fail_if_success exact PUnit
        apply (fun {A : Type _} (a : A) => a)
        repeat' revert arg
        exact @$ref:ident)
    | _, true => `(by
        repeat' intro
        show Sort _
        fail_if_success guard_target =ₛ Prop
        exact PUnit)
    | _, _ => `(by
        repeat' intro
        show Sort _
        guard_target =ₛ Prop
        exact True)) fun check =>
      Bind.bind `(#check type_of% ((fun (_ : type_of% (@$ref:ident)) => True.intro) $check)) fun cmd =>
        Pure.pure cmd.raw

-- The import-free macro has no elaborated environment. Ask the compiler
-- for the transitive axiom set after elaboration and require the exact
-- empty-set diagnostic. The guard consumes success and fails closed.
set_option hygiene false in
private meta def checked (id cmd : Syntax) (result : Option Syntax) : MacroM Syntax :=
  Bind.bind (withContext Macro.Methods.getCurrNamespace) fun ns =>
    let scope := match ns with
      | .anonymous => `N
      | _ => ns
    let name := (nameChars scope).append (.cons '.' (nameChars id.tokenName))
    -- A second #guard_msgs can clear an earlier diagnostic. Require the
    -- axiom audit and result check in one response, in this order.
    let expected := match result with
      | none => "' does not depend on any axioms -/"
      | some _ => "' does not depend on any axioms\n---\ninfo: True : Prop -/"
    let msg := String.ofList ("info: '".toList.append (name.append expected.toList))
    let ref := TSyntax.mk `ident id
    Bind.bind `(#print axioms $ref:ident) fun audit =>
      let checks := match result with
        | none => audit.raw
        | some check => Syntax.node2 .none `null audit.raw check
      let guard := expectInfo id msg checks
      -- The quoted keyword is synthetic. Anchor the declaration range
      -- at its original name so that editor navigation survives expansion.
      let located := match cmd.arg 0 with
        | .node _ k args => Syntax.node2 .none (kind cmd) (.node (source id) k args) (cmd.arg 1)
        | _ => cmd
      -- Finish a proof before the audit consumes its diagnostics.
      let decl := TSyntax.mk `command located
      Bind.bind (match (kind (cmd.arg 1)).beq `Lean.Parser.Command.theorem with
        | true => `(set_option Elab.async false in $decl:command)
        | false => Pure.pure decl) fun ready =>
          let both := Syntax.node2 .none `null ready.raw guard
          inheritScope both (Pure.pure both)

private meta def any {α : Type} (p : α → Bool) : List α → Bool
  | .nil => false
  | .cons x xs => cond (p x) true (any p xs)

private instance : Inhabited Bool := ⟨false⟩

-- A conjecture names a proposition. A conditional proof names a derivation
-- from it. Neither name is evidence, and aliases retain the same index.
private inductive Pending {A : Sort u} (a : A) : Type where
  | named

private def statementOf {P : Prop} (_ : Pending P) := P

private def assuming {P : Prop} (_ : Pending P) {Q : P → Prop} (f : ∀ h : P, Q h) : Pending f :=
  .named

-- Only a derivation is callable. Its argument must prove the premise.
instance {P : Prop} {Q : P → Prop} {f : ∀ h : P, Q h} :
    CoeFun (Pending f) (fun _ => ∀ h : P, Q h) := ⟨fun _ h => f h⟩

syntax (name := conjectureDecl) lookahead(ident) &"conjecture" ident declSig : command

private meta def tagged (tag : Name) : Name → Name
  | .str p s => suffix (tagged tag p) s
  | _ => tag

private meta def taggedId (tag : Name) (raw : Syntax) : TSyntax (.cons `ident .nil) :=
  TSyntax.mk `ident (.ident (source raw) ("".toRawSubstring') (tagged tag raw.tokenName) .nil)

set_option hygiene false in
private meta def publish (tag : Name) (raw id cmd : Syntax) : MacroM Syntax :=
  let ns := identOf tag
  let short := TSyntax.mk `ident raw
  Bind.bind (checked id cmd none) fun decl =>
  Bind.bind `(export $ns:ident ($short:ident)) fun names =>
    Pure.pure (.node2 .none `null decl names.raw)

private meta def parameters (bs : Syntax) :=
  TSyntax.mk `Lean.Parser.Command.optDeclSig
    (.node2 .none `Lean.Parser.Command.optDeclSig bs (.node .none `null ⟨.nil⟩))

set_option hygiene false in
@[macro conjectureDecl] meta def expandConjecture : Macro := fun stx =>
  let raw := stx.arg 1
  let id := taggedId `Conjectures raw
  let sig := stx.arg 2
  let params := parameters (sig.arg 0)
  let claim := TSyntax.mk `term ((sig.arg 1).arg 1)
  let wrap := identOf (mkPrivateNameCore `Kernel `N.Notation.Pending.named)
  Bind.bind `(def $id:ident $params:optDeclSig := @$wrap:ident Prop ($claim : Prop)) fun cmd =>
    publish `Conjectures raw id.raw cmd.raw

private meta def hasTag (tag : Name) : Name → Bool
  | .str p s => cond ((Name.mkStr1 s).beq tag) true (hasTag tag p)
  | _ => false

private meta def resolves (ctx : Macro.Context) (state : Macro.State) (tag n : Name) : Bool :=
  match withContext (fun m => m.resolveGlobalName n) ctx state with
  | .ok names _ => any (fun pair => hasTag tag pair.1) names
  | .error _ _ => false

private instance : Inhabited Name := ⟨.anonymous⟩

private meta partial def headName (s : Syntax) : Name :=
  match (kind s).beq `Lean.Parser.Term.paren, (kind s).beq `Lean.Parser.Term.explicit with
  | true, _ | _, true => headName (s.arg 1)
  | _, _ => s.tokenName

-- Only the goal of a proof can open a named question. Its premises are
-- ordinary Lean types. A question in any of those positions is ill-typed.
private meta def goalTerm (t : Syntax) : MacroM Syntax := fun ctx state =>
  let head := cond ((kind t).beq `Lean.Parser.Term.app) (t.arg 0) t
  match headName head with
  | .anonymous => .ok t state
  | n =>
    let project := identOf (mkPrivateNameCore `Kernel `N.Notation.statementOf)
    let opened := Syntax.node2 .none `Lean.Parser.Term.app project.raw (.node1 .none `null t)
    .ok (cond (resolves ctx state `Conjectures n) opened t) state

set_option hygiene false in
@[macro valueDecl, macro typeDecl, macro propositionDecl] meta def expandNamed : Macro := fun stx =>
  let id := TSyntax.mk `Lean.Parser.Command.declId (stx.arg 1)
  let sig := TSyntax.mk `Lean.Parser.Command.optDeclSig (stx.arg 2)
  let body := TSyntax.mk `Lean.Parser.Command.declVal (stx.arg 3)
  Bind.bind `(def $id:declId $sig:optDeclSig $body:declVal) fun cmd =>
    Bind.bind (resultCheck stx (id.raw.arg 0)) fun check =>
      checked (id.raw.arg 0) cmd.raw (some check)

-- Parameters precede the conjecture so partial application still returns
-- Pending. Only the final argument discharges the conjecture.
private meta def splitLast : List Syntax → Prod (List Syntax) Syntax
  | .nil => ⟨.nil, .missing⟩
  | .cons b .nil => ⟨.nil, b⟩
  | .cons b bs => let rest := splitLast bs; ⟨.cons b rest.1, rest.2⟩

set_option hygiene false in
private meta def conditionalProof (raw sig body : Syntax) : MacroM Syntax :=
  let bs := splitLast (argsOf (sig.arg 0))
  let b := bs.2
  let fail := fun (_ : Macro.Context) (s : Macro.State) =>
    Macro.Result.error (α := Syntax) (.error sig "conditional proof requires a final parameter (h : C) where C is a conjecture") s
  match (kind b).beq `Lean.Parser.Term.explicitBinder, (kind b).beq `Lean.Parser.Term.implicitBinder with
  | false, false => fail
  | _, _ =>
    match argsOf (b.arg 1), argsOf (b.arg 2), (kind body).beq `Lean.Parser.Command.declValSimple with
    | .cons binder .nil, .cons _ (.cons claim .nil), true =>
      let params := parameters (.node .none `null ⟨bs.1⟩)
      let premise := TSyntax.mk `term claim
      let h := TSyntax.mk `ident binder
      let rhs := TSyntax.mk `term (body.arg 1)
      let hold := identOf (mkPrivateNameCore `Kernel `N.Notation.assuming)
      let full := taggedId `Conditional raw
      Bind.bind (match argsOf (sig.arg 1) with
        | .nil => Pure.pure rhs
        | .cons spec _ => Bind.bind (goalTerm (spec.arg 1)) fun t =>
          let ty := TSyntax.mk `term t
          `(($rhs : $ty))) fun term =>
        Bind.bind `(def $full:ident $params:optDeclSig := $hold:ident $premise (fun $h:ident => $term)) fun cmd =>
          publish `Conditional raw full.raw cmd.raw
    | _, _, _ => fail

set_option hygiene false in
@[macro proofDecl] meta def expandProof : Macro := fun stx =>
  let id := TSyntax.mk `Lean.Parser.Command.declId (stx.arg 2)
  let sig := stx.arg 3
  let body := TSyntax.mk `Lean.Parser.Command.declVal (stx.arg 4)
  match argsOf (stx.arg 0) with
  | .cons _ _ => conditionalProof (id.raw.arg 0) sig body.raw
  | .nil =>
    Bind.bind (proofSignature sig body.raw) fun signature =>
    Bind.bind (goalTerm ((signature.arg 1).arg 1)) fun goal =>
      let spec := Syntax.node2 .none `Lean.Parser.Term.typeSpec (.atom .none ":") goal
      let statement := TSyntax.mk `Lean.Parser.Command.declSig
        (.node2 .none `Lean.Parser.Command.declSig (sig.arg 0) spec)
      Bind.bind `(theorem $id:declId $statement:declSig $body:declVal) fun cmd =>
        checked (id.raw.arg 0) cmd.raw none

private meta def rooted : Name → Bool
  | .anonymous => false
  | .str .anonymous s => (Name.mkStr1 s).beq `_root_
  | .str p _ | .num p _ => rooted p

-- Check declarations and references, leaving the kernel's own quotations intact.
private meta partial def hasSourceToken (test : Syntax → Bool) (s : Syntax) : Bool :=
  match s with
  | .node _ _ _ => any (hasSourceToken test) (argsOf s)
  | _ => cond (original s) (test s) false

private meta def explicitLevels : Syntax → Bool
  | .atom _ token => (Name.mkStr1 token).beq (.mkStr1 ".{")
  | _ => false

private meta partial def hasModifier (name : Name) (s : Syntax) : Bool :=
  let k := kind s
  match k.beq `Lean.Parser.Attr.simple with
  | true => (s.arg 0).tokenName.beq name
  | false => cond (k.beq name) true (any (hasModifier name) (argsOf s))

private meta def reject (s : Syntax) (msg : String) : MacroM Syntax :=
  fun _ state => .error (.error s msg) state

@[macro oldDecl] meta def rejectOldDecl : Macro := fun cmd =>
  reject cmd "use value, type, proposition or proof according to the result"

@[macro oldPredicate] meta def rejectPredicate : Macro := fun cmd =>
  reject cmd "predicate declarations are disabled in N. Use proposition"

private meta def checkModifiers (cmd attrs : Syntax) (next : MacroM Syntax) : MacroM Syntax :=
  match hasModifier `Lean.Parser.Attr.class attrs, hasModifier `Lean.Parser.Attr.instance attrs with
  | true, _ => reject cmd "class declarations are disabled in N"
  | _, true => reject cmd "instance declarations are disabled in N"
  | _, _ =>
    match hasModifier `Lean.Parser.Command.private attrs, hasModifier `elab_as_elim attrs,
          hasModifier `match_pattern attrs with
    | true, _, _ => reject cmd "private declarations are disabled in N"
    | _, true, _ => reject cmd "elab_as_elim is disabled in N"
    | _, _, true => reject cmd "match_pattern is disabled in N"
    | _, _, _ => next

@[macro Lean.Parser.Command.mutual] meta def rejectMutual : Macro := fun cmd =>
  reject cmd "mutual declarations are disabled in N"

@[macro Lean.Parser.Command.attribute] meta def checkAttribute : Macro := fun cmd =>
  checkModifiers cmd (cmd.arg 2) unsupported

@[macro Lean.Parser.Command.deriving] meta def checkDeriving : Macro := fun cmd =>
  cond ((cmd.arg 2).tokenName.beq `instance) (reject cmd "instance declarations are disabled in N") unsupported

@[macro Lean.Parser.Command.declaration] meta def declarations : Macro := fun cmd =>
  let d := cmd.arg 1
  let k := kind d
  let first := d.arg 0
  let tk := kind first
  let check := match k.beq `Lean.Parser.Command.abbrev, k.beq `Lean.Parser.Command.instance with
    | true, _ => reject cmd "abbrev declarations are disabled in N"
    -- Generated diagram numerals have no source keyword and keep their OfNat instances.
    | _, true => cond (original (d.arg 1)) (reject cmd "instance declarations are disabled in N") unsupported
    | _, _ =>
      match tk.beq `Lean.Parser.Command.structureTk, tk.beq `Lean.Parser.Command.classTk,
            k.beq `Lean.Parser.Command.classInductive with
      | true, _, _ => reject cmd "structure declarations are disabled in N"
      | _, true, _ | _, _, true => reject cmd "class declarations are disabled in N"
      | _, _, _ =>
        match k.beq `Lean.Parser.Command.axiom, original first with
        | true, _ => reject cmd "axioms are disabled in N"
        | _, false => unsupported
        | _, true =>
          match k.beq `Lean.Parser.Command.definition, k.beq `Lean.Parser.Command.theorem with
          | true, _ => reject cmd "replace def with value, type, proposition, conjecture or proof in N"
          | _, true => reject cmd "use proof instead of theorem in N"
          | _, _ => inheritScope cmd unsupported
  match hasSourceToken explicitLevels cmd, hasSourceToken (fun t => rooted t.tokenName) cmd with
  | true, _ => reject cmd "explicit universe parameters and arguments are disabled in N"
  | _, true => reject cmd "_root_ is disabled in N"
  | _, _ => checkModifiers cmd (cmd.arg 0) check
end N.Notation
