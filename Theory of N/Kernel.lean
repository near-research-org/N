prelude

noncomputable section

set_option genCtorIdx false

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

structure Prod.{u, v} (alpha : Type u) (beta : Type v) where
  fst : alpha
  snd : beta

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
def mkStr1 (a : String) := Name.str .anonymous a
def mkStr2 (a b : String) := Name.str (mkStr1 a) b
def mkStr3 (a b c : String) := Name.str (mkStr2 a b) c
def mkStr4 (a b c d : String) := Name.str (mkStr3 a b c) d
end Lean.Name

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

def List.length {α : Type u} : List α → Nat
  | .nil => 0
  | .cons _ xs => (List.length xs).succ

def Function.comp {α : Type u} {β : Type v} {γ : Type w} (f : β → γ) (g : α → β) (a : α) := f (g a)

@[extern "lean_nat_add"] def Nat.add (n m : Nat) : Nat := Nat.rec n (fun _ k => k.succ) m

def Bool.and (a b : Bool) : Bool := a.casesOn false b
def Bool.not (a : Bool) : Bool := a.casesOn true false

def List.append {α : Type u} : List α → List α → List α
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (List.append xs ys)
def List.flatten {α : Type u} (xs : List (List α)) := xs.recOn (motive := fun _ => List α) .nil (fun x _ rest => x.append rest)
def List.headD {α : Type u} (xs : List α) (d : α) : α := xs.casesOn d (fun x _ => x)
def List.tail {α : Type u} (xs : List α) : List α := xs.casesOn .nil (fun _ rest => rest)
def List.rotate {α : Type u} (xs : List α) : List α := xs.casesOn .nil (fun x rest => rest.append (.cons x .nil))
def List.rotateLeft {α : Type u} (xs : List α) (n : Nat) := n.recOn (motive := fun _ => List α) xs (fun _ rest => rest.rotate)
def List.equalBy {α : Type u} (eq : α → α → Bool) : List α → List α → Bool
  | .nil, .nil => true
  | .cons a xs, .cons b ys => (eq a b).and (equalBy eq xs ys)
  | _, _ => false

def Char.beq (x y : Char) : Bool := x.val.beq y.val
instance (n : Nat) : OfNat Char n where
  ofNat := ⟨Nat.add 48 n⟩

def Function.LeftInverse {A B : Type} (g : B → A) (f : A → B) := ∀ x, Eq (g (f x)) x
def Function.RightInverse {A B : Type} (g : B → A) (f : A → B) := Function.LeftInverse f g

@[reducible] def outParam (α : Sort u) := α
class CoeFun (α : Sort u) (γ : outParam (α → Sort v)) where
  coe : (a : α) → γ a

namespace N

abbrev Frame := List (List Char)
abbrev Cycle := List Frame

namespace Cycle
def period (c : Cycle) : Nat := List.length c
def tick (c : Cycle) (n : Nat) : Frame := (List.rotateLeft c n).headD .nil
def advanceBy (f : Char → Char) (c : Cycle) : Cycle :=
  List.map (List.map (List.map f)) c

private def follow (x : Char) : List Char → List Char → Char
  | .cons a xs, .cons b ys => cond (x.beq a) b (follow x xs ys)
  | _, _ => x

def labels (c : Cycle) : List Char := List.flatten (List.flatten c)
def next (c : Cycle) : Cycle := List.rotate c
def step (c : Cycle) (x : Char) := follow x c.labels c.next.labels
def inverse (c : Cycle) (x : Char) := follow x c.next.labels c.labels
instance : CoeFun Cycle (fun _ => Char → Char) := ⟨step⟩
def advance (c : Cycle) := advanceBy c.step c

private def fresh (f : Frame) : List Frame → Bool
  | .nil => true
  | .cons a xs => (List.equalBy (List.equalBy Char.beq) f a).not.and (fresh f xs)

def distinct : List Frame → Bool
  | .nil => true
  | .cons a xs => (fresh a xs).and (distinct xs)


private theorem soundNat : ∀ (x y : Nat), Eq (x.beq y) true → Eq x y
  | .zero, .zero, _ => rfl
  | .succ n, .succ m, h => congrArg Nat.succ (soundNat n m h)
  | .zero, .succ _, h | .succ _, .zero, h =>
    False.elim (@Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h)

private theorem sound : ∀ (x y : Char), Eq (x.beq y) true → Eq x y
  | ⟨n⟩, ⟨m⟩, h => congrArg Char.mk (soundNat n m h)

-- Either a lookup fixes the symbol, or it occurs in the finite list on which f was checked.
private theorem lookupCases (x : Char) (f : Char → Char) :
    ∀ (xs ys : List Char), Eq (List.map f xs) xs → Or (Eq (follow x xs ys) x) (Eq (f x) x)
  | .nil, _, _ => .inl rfl
  | .cons _ _, .nil, _ => .inl rfl
  | .cons a xs, .cons b ys, h =>
    have head : Eq (f a) a := congrArg (fun l : List Char => l.headD a) h
    have rest := lookupCases x f xs ys (congrArg List.tail h)
    let split : ∀ t : Bool, Eq (x.beq a) t →
        Or (Eq (cond t b (follow x xs ys)) x) (Eq (f x) x)
      | false, _ => rest
      | true, e => .inr (Eq.subst (motive := fun y => Eq (f y) y) (Eq.symm (sound x a e)) head)
    split (x.beq a) rfl

theorem cancel (xs ys : List Char)
    (hx : Eq (List.map (fun x => follow (follow x xs ys) ys xs) xs) xs)
    (hy : Eq (List.map (fun x => follow (follow x xs ys) ys xs) ys) ys) :
    Function.LeftInverse (fun x => follow x ys xs) (fun x => follow x xs ys) :=
  fun x =>
    let f := fun a => follow (follow a xs ys) ys xs
    match lookupCases x f xs ys hx with
    | .inr h => h
    | .inl h =>
      match lookupCases x f ys xs hy with
      | .inr e => e
      | .inl e => Eq.trans (congrArg (fun a => follow a ys xs) h) e

def Permutation (c : Cycle) :=
  And (Function.LeftInverse c.inverse c.step) (Function.RightInverse c.inverse c.step)

end Cycle
end N

@[extern "lean_nat_dec_lt"] def Nat.blt : Nat → Nat → Bool
  | _, .zero => false
  | .zero, .succ _ => true
  | .succ x, .succ y => x.blt y

structure Fin (n : Nat) where
  val : Nat
  isLt : Eq (Nat.blt val n) true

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

private meta def atBoundary (t : Syntax) : Bool :=
  (source (atom t)).casesOn
    (fun _ _ trailing _ => (trailing.startPos.byteIdx.beq trailing.stopPos.byteIdx).not)
    (fun _ _ _ => false) false

private meta def rows : List Syntax → List Char → List String
  | .nil, .nil => .nil
  | .nil, word => .cons (String.ofList word) .nil
  | .cons t ts, word =>
    let current := word.append (token t).toList
    match atBoundary t with
    | true => .cons (String.ofList current) (rows ts .nil)
    | false => rows ts current

set_option hygiene false in
private meta def diagramTerm : List String → MacroM (TSyntax (.cons `term .nil))
  | .nil => `(.nil)
  | .cons line rest =>
    let word := literal line
    Bind.bind (diagramTerm rest) fun tail =>
      `(.cons (.cons (_root_.String.data $word) .nil) $tail)

private meta def suffix (n : Name) (s : String) : Name :=
  match n with
  | .str (.str .anonymous a) b => .mkStr3 a b s
  | .str (.str (.str .anonymous a) b) c => .mkStr4 a b c s
  | _ => .str n s

set_option hygiene false in
private meta def defineDiagram (n : Name) (body : TSyntax (.cons `term .nil)) : MacroM Syntax :=
  let id := identOf n
  let ref := TSyntax.mk `term id.raw
  let valid := identOf (suffix n "valid")
  let action := identOf (suffix n "transition")
  let perm := identOf (suffix n "permutation")
  Bind.bind `(noncomputable def $id:ident : _root_.N.Cycle := $body) fun decl =>
  Bind.bind `(theorem $valid:ident : Eq (N.Cycle.distinct $ref) true := rfl) fun check =>
  Bind.bind `(theorem $action:ident : Eq (N.Cycle.advance $ref) (N.Cycle.next $ref) := rfl) fun step =>
  Bind.bind `(theorem $perm:ident : N.Cycle.Permutation $ref :=
    ⟨N.Cycle.cancel (N.Cycle.labels $ref) (N.Cycle.labels (N.Cycle.next $ref)) rfl rfl,
     N.Cycle.cancel (N.Cycle.labels (N.Cycle.next $ref)) (N.Cycle.labels $ref) rfl rfl⟩) fun proof =>
  Pure.pure (.node4 .none `null decl.raw check.raw step.raw proof.raw)

private meta def last (n : Name) : String :=
  n.casesOn "" (fun _ sym => sym) (fun _ _ => "")

private meta def digit (s : String) : Bool :=
  match s.toList with
  | .cons ch .nil => (Nat.blt ch.val 48).not.and (Nat.blt ch.val 58)
  | _ => false

set_option hygiene false in
private meta def install (n : Name) (defns : Syntax) : MacroM Syntax :=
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
    Bind.bind `(noncomputable def $short:ident : N.Cycle := $ref) fun aliasCmd =>
      Pure.pure (.node2 .none `null defns aliasCmd.raw)

@[macro diagram] meta def expandDiagram : Macro := fun stx ctx =>
  let name := moduleName ctx
  let lines := rows (argsOf (stx.arg 0)) .nil
  (Bind.bind (diagramTerm lines) fun body =>
    Bind.bind (defineDiagram name body) (install name)) ctx

private meta def kind (s : Syntax) : Name :=
  s.casesOn (motive_1 := fun _ => Name) .anonymous (fun _ k _ => k)
    (fun _ _ => .anonymous) (fun _ _ _ _ => .anonymous)

private meta def unsupported : MacroM Syntax := fun _ s => .error .unsupportedSyntax s

@[macro Lean.Parser.Term.app] meta def applyPrime : Macro := fun stx =>
  let fn := stx.arg 0
  match (kind fn).beq `num with
  | true => Pure.pure (.node2 .none `Lean.Parser.Term.app (identOf (.mkStr2 "Primes" (token fn))).raw (stx.arg 1))
  | false => unsupported

syntax (name := emptyList) "[" "]" : term
set_option hygiene false in
@[macro emptyList] meta def expandEmpty : Macro := fun _ =>
  Bind.bind `(_root_.List.nil) fun t => Pure.pure t.raw

private meta def currentNamespace : MacroM Name := fun c =>
  c.methods.getCurrNamespace ⟨Unit.unit, c.quotContext, c.currMacroScope, c.currRecDepth, c.maxRecDepth, c.ref⟩

private meta def original (s : Syntax) : Bool :=
  (source s).casesOn (fun _ _ _ _ => true) (fun _ _ _ => false) false

set_option hygiene false in
private meta def inheritScope (cmd : Syntax) : MacroM Syntax :=
  Bind.bind currentNamespace fun ns =>
    match ns with
    | .anonymous =>
      Bind.bind `(noncomputable section) fun sec =>
      Bind.bind `(namespace N) fun scope =>
        Pure.pure (.node3 .none `null sec.raw scope.raw cmd)
    | _ => unsupported

-- Inspect only declaration headers and attributes. Generated diagram
-- numerals have no source keyword and keep their OfNat instances.
private meta def any (p : Syntax → Bool) : List Syntax → Bool
  | .nil => false
  | .cons x xs => cond (p x) true (any p xs)

private instance : Inhabited Bool := ⟨false⟩

private meta partial def hasKind (k : Name) : Syntax → Bool
  | s => cond ((kind s).beq k) true (any (hasKind k) (argsOf s))

private meta def reject (s : Syntax) (msg : String) : MacroM Syntax :=
  fun _ state => .error (.error s msg) state

@[macro Lean.Parser.Command.declaration, macro Lean.Parser.Command.mutual,
  macro Lean.Parser.Command.attribute,
  macro Lean.Parser.Command.deriving]
meta def declarations : Macro := fun cmd ctx =>
  let k := kind cmd
  let d := cmd.arg 1
  let first := match (kind d).beq `Lean.Parser.Command.instance with
    | true => d.arg 1
    | false => d.arg 0
  let attrs := match k.beq `Lean.Parser.Command.attribute with
    | true => cmd.arg 2
    | false => cmd.arg 0
  let noClass := reject cmd "class declarations are disabled in N"
  let noInstance := reject cmd "instance declarations are disabled in N"
  let isClass := (kind first).beq `Lean.Parser.Command.classTk
  let policy :=
    match k.beq `Lean.Parser.Command.mutual, (kind d).beq `Lean.Parser.Command.abbrev,
          (kind first).beq `Lean.Parser.Command.structureTk, isClass,
          k.beq `Lean.Parser.Command.classAbbrev, (kind d).beq `Lean.Parser.Command.classInductive with
    | true, _, _, _, _, _ => reject cmd "mutual declarations are disabled in N"
    | _, true, _, _, _, _ => reject cmd "abbrev declarations are disabled in N"
    | _, _, true, _, _, _ => reject cmd "structure declarations are disabled in N"
    | _, _, _, true, _, _ | _, _, _, _, true, _ | _, _, _, _, _, true => noClass
    | _, _, _, _, _, _ =>
      match hasKind `Lean.Parser.Attr.class attrs, hasKind `Lean.Parser.Attr.instance attrs with
      | true, _ => noClass
      | _, true => noInstance
      | _, _ =>
        match k.beq `Lean.Parser.Command.deriving, k.beq `Lean.Parser.Command.declaration, original first with
        | true, _, _ => cond ((cmd.arg 2).tokenName.beq `instance) noInstance unsupported
        | _, true, true => cond ((kind d).beq `Lean.Parser.Command.instance) noInstance (inheritScope cmd)
        | _, _, _ => unsupported
  policy ctx
end N.Notation
