prelude

noncomputable section

set_option genCtorIdx false

set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PUnit : Sort u where
  | unit : PUnit

def lcErased : Type := PUnit
def lcAny : Type := PUnit
def lcVoid : Type := PUnit

inductive Nat where
  | zero
  | succ (n : Nat)

inductive Bool where
  | false
  | true

export Bool (true false)

inductive List (α : Type) where
  | nil
  | cons (head : α) (tail : List α)

structure Array (α : Type) where
  toList : List α

attribute [extern "lean_array_mk"] Array.mk
attribute [extern "lean_array_to_list"] Array.toList

structure String where
  data : List Nat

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
instance instOfNatNat (n : Nat) : OfNat Nat n where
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

structure Context where
  methods : Array Syntax
  quotContext : Name
  currMacroScope : Nat
  currRecDepth : Nat
  maxRecDepth : Nat
  ref : Syntax

inductive Exception where
  | error (ref : Syntax) (message : String)
  | unsupportedSyntax

structure TraceMessage where
  cls : Name
  msg : String

structure State where
  macroScope : Nat
  traceMsgs : List TraceMessage
  expandedMacroDecls : List Name

inductive Result (α : Type) where
  | ok (value : α) (state : State)
  | error (err : Exception) (state : State)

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

private def sameNat (a b : Nat) : Bool :=
  a.recOn (motive := fun _ => Nat → Bool)
    (fun m => m.casesOn true (fun _ => false))
    (fun _ eq m => m.casesOn false eq) b

private def sameText (a b : String) : Bool :=
  a.data.recOn (motive := fun _ => List Nat → Bool)
    (fun ys => ys.casesOn true (fun _ _ => false))
    (fun x _ eq ys => ys.casesOn false (fun y rest => (sameNat x y).casesOn false (eq rest))) b.data

@[extern "lean_name_eq"]
def Lean.Name.beq (a b : @& Lean.Name) : Bool :=
  a.recOn (motive := fun _ => Lean.Name → Bool)
    (fun n => n.casesOn true (fun _ _ => false) (fun _ _ => false))
    (fun _ x eq n => n.casesOn false (fun p y => (eq p).casesOn false (sameText x y)) (fun _ _ => false))
    (fun _ x eq n => n.casesOn false (fun _ _ => false) (fun p y => (eq p).casesOn false (sameNat x y))) b

def Lean.Syntax.tokenName (s : Lean.Syntax) : Lean.Name :=
  s.casesOn (motive_1 := fun _ => Lean.Name) .anonymous
    (fun _ _ _ => .anonymous) (fun _ text => .mkStr1 text) (fun _ _ n _ => n)
