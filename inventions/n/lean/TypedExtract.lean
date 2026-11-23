/- Export elaborated terms for the typed N scope reader. -/
open Lean Meta Elab Command

namespace NTypedExtract

private abbrev Tokens := Array String

private def textToken (text : String) : String :=
  "s" ++ String.intercalate "," (text.toList.map fun c => toString c.toNat)

private def numberToken (n : Nat) : String := "n" ++ toString n

private def pushName (tokens : Tokens) : Name → Tokens
  | .anonymous => tokens.push "A"
  | .str parent value => ((pushName tokens parent).push (textToken value)).push "B"
  | .num parent value => ((pushName tokens parent).push (numberToken value)).push "C"

private def pushLevel (tokens : Tokens) : Level → Tokens
  | .zero => tokens.push "D"
  | .succ level => (pushLevel tokens level).push "E"
  | .max left right => (pushLevel (pushLevel tokens left) right).push "F"
  | .imax left right => (pushLevel (pushLevel tokens left) right).push "G"
  | .param name => (pushName tokens name).push "H"
  | .mvar _ => tokens.push "unsupported"

private def pushList (pushItem : Tokens → α → Tokens) (tokens : Tokens) : List α → Tokens
  | [] => tokens.push "I"
  | item :: rest => (pushList pushItem (pushItem tokens item) rest).push "J"

private def binderToken : BinderInfo → String
  | .default => "K"
  | .implicit => "L"
  | .strictImplicit => "M"
  | .instImplicit => "N"

private partial def pushExpr (tokens : Tokens) : Expr → Tokens
  | .bvar index => (tokens.push (numberToken index)).push "Q"
  | .sort level => (pushLevel tokens level).push "R"
  | .const name levels => (pushList pushLevel (pushName tokens name) levels).push "S"
  | .app fn arg => (pushExpr (pushExpr tokens fn) arg).push "T"
  | .lam name type body info =>
    ((pushExpr (pushExpr (pushName tokens name) type) body).push (binderToken info)).push "V"
  | .forallE name type body info =>
    ((pushExpr (pushExpr (pushName tokens name) type) body).push (binderToken info)).push "W"
  | .letE name type value body nonDep =>
    ((pushExpr (pushExpr (pushExpr (pushName tokens name) type) value) body).push
      (if nonDep then "O" else "P")).push "X"
  | .lit (.natVal n) => (tokens.push (numberToken n)).push "Y"
  | .lit (.strVal value) => (tokens.push (textToken value)).push "Z"
  | .mdata _ expr => pushExpr tokens expr
  | .proj type index value =>
    (pushExpr ((pushName tokens type).push (numberToken index)) value).push "["
  | .fvar _ | .mvar _ => tokens.push "unsupported"

private def caption (side : Expr) (fallback : String) : String :=
  match side.getAppFn with
  | .const (.str _ name) _ =>
    match name.toList with
    | first :: rest =>
      if first.isAscii && first.isAlpha &&
          rest.all (fun c => c.isAscii && (c.isAlphanum || c == '_')) then name ++ "_" ++ fallback
      else fallback
    | [] => fallback
  | _ => fallback

private partial def pushComparison (tokens : Tokens) (type : Expr) : Tokens :=
  match type with
  | .forallE name domain body info =>
    ((pushComparison (pushExpr (pushName tokens name) domain) body).push
      (binderToken info)).push "W"
  | .mdata _ inner => pushComparison tokens inner
  | _ =>
    let args := type.getAppArgs
    match type.getAppFn with
    | .const ``Iff [] => (args.foldl pushExpr tokens).push "i"
    | .const ``And [] => (args.foldl pushComparison tokens).push "j"
    | .const ``Or [] => (args.foldl pushComparison tokens).push "k"
    | .const ``Eq [level] =>
      if args.size == 3 then
        (args.foldl pushExpr (pushLevel tokens level)).push "U"
      else tokens.push "unsupported"
    | _ => tokens.push "unsupported"

private def conclusion (type : Expr) : Expr :=
  type.getForallBody.consumeMData

def addressable (name : Name) : Bool :=
  let label := name.toString
  label.toName == name && !label.toList.any (fun c => c.toNat < 32 || c.toNat == 127)

private partial def knownFormula (e : Expr) : Bool :=
  let result := e.consumeMData
  if result.isAppOfArity ``And 2 || result.isAppOfArity ``Or 2 then
    result.getAppArgs.all knownFormula
  else result.isAppOfArity ``Eq 3 || result.isAppOfArity ``Iff 2

private def relationSupported (type : Expr) : Bool := knownFormula (conclusion type)

private partial def leafCaptions (e : Expr) (path : String) : List String :=
  let e := e.consumeMData
  let args := e.getAppArgs
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 then
    leafCaptions args[0]! (path ++ "L") ++ leafCaptions args[1]! (path ++ "R")
  else [String.intercalate "," [if e.isAppOfArity ``Iff 2 then "i" else "e",
    caption args[args.size - 2]! (path ++ "lhs"), caption args.back! (path ++ "rhs")]]

private def captions (e : Expr) : String × String :=
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 then
    (String.intercalate ";" (leafCaptions e ""), if e.isAppOfArity ``And 2 then "and" else "or")
  else
    let args := e.getAppArgs
    (caption args[args.size-2]! "lhs", caption args.back! "rhs")

def supports (info : ConstantInfo) : Bool :=
  relationSupported info.type && !info.type.hasFVar && !info.type.hasMVar

-- Coarse keys select candidates. The complete elaborated type checks each application.
private def headKey (e : Expr) : String :=
  match e.consumeMData.getAppFn with
  | .const name _ => "c" ++ toString (hash name)
  | .bvar _ => "*"
  | _ => "-"

private partial def pattern (out : Array String) (e : Expr) : Array String :=
  match e with
  | .mdata _ body => pattern out body
  | .app fn arg => (pattern (pattern out fn) arg).push "@"
  | .bvar n => out.push ("v" ++ toString n)
  | .const name _ => out.push ("c" ++ toString (hash name))
  | .lit lit => out.push ("l" ++ toString (hash lit))
  | .sort _ => out.push "sort"
  | .lam .. => out.push "lambda"
  | .forallE .. => out.push "pi"
  | .letE .. => out.push "let"
  | .proj name index arg => ((pattern out arg).push ("p" ++ toString (hash (name, index)))).push "@"
  | _ => out.push "open"

private def patternText (e : Expr) := String.intercalate " " (pattern #[] e).toList

private partial def binderDomains (type : Expr) : List Expr :=
  match type.consumeMData with
  | .forallE _ domain body _ => domain :: binderDomains body
  | _ => []

def searchFields (name : Name) (type : Expr) : String := Id.run do
  let args := (conclusion type).getAppArgs
  let left := args[args.size - 2]!
  let right := args.back!
  let domains := binderDomains type
  let result := conclusion type
  let tag := if result.isAppOfArity ``Iff 2 then "iff " else if result.isAppOfArity ``And 2 then "and "
             else if result.isAppOfArity ``Or 2 then "or " else ""
  let wrap := fun e => if tag.isEmpty then patternText e else tag ++ patternText e ++ " @"
  let givens := domains.zipIdx.map fun (dom, i) =>
    patternText (dom.liftLooseBVars 0 (domains.length - i))
  return String.intercalate "\t" [headKey left, headKey right, wrap left,
    wrap right, String.intercalate ";" givens, textToken name.toString]

elab "#n_search_value" name:str origin:str : command => liftTermElabM do
  let info ← getConstInfo name.getString.toName
  let some value := info.value? | throwError "expected a reconstructed typed scope"
  IO.println ("NSEARCH\t" ++ searchFields origin.getString.toName value)

def exportType (name : Name) (params : List Name) (type : Expr) : Option String := do
  guard (relationSupported type)
  let tokens := pushComparison (pushList pushName (pushName #[] name) params) type
  guard (!tokens.contains "unsupported")
  let (left, right) := captions (conclusion type)
  return String.intercalate "\t" [name.toString, "typed", left, right,
    String.intercalate " " tokens.toList, searchFields name type]

-- The bulk library interns repeated subterms. Expanding each reference gives
-- the same postfix program used for individual N scope files.
private structure Packed where
  seen : Std.HashMap Expr Nat := {}
  nodes : Array String := #[]

private partial def packExpr (e : Expr) : StateM Packed String := do
  if let some id := (← get).seen[e]? then return "#" ++ toString id
  let words ← match e with
    | .mdata _ inner => return ← packExpr inner
    | .app f a => pure #[← packExpr f, ← packExpr a, "T"]
    | .lam n d b i => pure (((pushName #[] n).push (← packExpr d)).push (← packExpr b) ++ #[binderToken i, "V"])
    | .forallE n d b i => pure (((pushName #[] n).push (← packExpr d)).push (← packExpr b) ++ #[binderToken i, "W"])
    | .letE n d v b dep => pure (pushName #[] n ++ #[← packExpr d, ← packExpr v, ← packExpr b, if dep then "O" else "P", "X"])
    | .proj n idx v => pure (pushName #[] n ++ #[numberToken idx, ← packExpr v, "["])
    | _ => pure (pushExpr #[] e)
  let id := (← get).nodes.size
  modify fun st => { seen := st.seen.insert e id, nodes := st.nodes.push (String.intercalate " " words.toList) }
  return "#" ++ toString id

private partial def packComparison (e : Expr) : StateM Packed (Array String) := do
  match e.consumeMData with
  | .forallE name domain body info =>
    let d ← packExpr domain
    let b ← packComparison body
    return pushName #[] name ++ #[d] ++ b ++ #[binderToken info, "W"]
  | goal =>
    if goal.isAppOfArity ``And 2 || goal.isAppOfArity ``Or 2 then
      let args := goal.getAppArgs
      let lhs ← packComparison args[0]!
      let rhs ← packComparison args[1]!
      return (lhs ++ rhs).push (if goal.isAppOfArity ``And 2 then "j" else "k")
    let args ← goal.getAppArgs.mapM packExpr
    if goal.isAppOfArity ``Iff 2 then return args.push "i"
    let .const _ [level] := goal.getAppFn | return #[]
    return pushLevel #[] level ++ args ++ #["U"]

-- A transparent abbreviation can expose a scope that already has an N
-- interpretation. Preserve every binder and check definitional equality on export.
private partial def reduceScope (type : Expr) : MetaM (Option Expr) := do
  if relationSupported type then return some type
  match type.consumeMData with
  | .forallE name domain body info =>
    withLocalDecl name info domain fun x => do
      let some result ← reduceScope (body.instantiate1 x) | return none
      return some (.forallE name domain (result.abstract #[x]) info)
  | e =>
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 then
      let some lhs ← reduceScope e.getAppArgs[0]! | return none
      let some rhs ← reduceScope e.getAppArgs[1]! | return none
      let combined := mkApp2 e.getAppFn lhs rhs
      return if knownFormula combined then some combined else none
    let .const name _ := e.getAppFn | return none
    let some (.defnInfo _) := (← getEnv).find? name | return none
    let reduced ← whnf e
    if reduced == e then return none
    reduceScope reduced

def representedType (type : Expr) : MetaM (Option Expr) := do
  if type.hasMVar || type.hasFVar then return none
  if relationSupported type then return some type
  let head := (conclusion type).getAppFn
  let .const name _ := head | return none
  unless name == ``And || name == ``Or || ((← getEnv).find? name).any (fun
    | .defnInfo _ => true | _ => false) do return none
  try
    withOptions (fun opts => maxHeartbeats.set opts 50000) do
      withCurrHeartbeats (reduceScope type)
  catch _ => return none

def packedRow (info : ConstantInfo) (type : Expr) : String := Id.run do
  let (body, state) := (packComparison type).run {}
  let preamble := pushList pushName (pushName #[] info.name) info.levelParams
  let root := String.intercalate " " (preamble ++ body).toList
  let program := "~" ++ String.intercalate "|" (state.nodes.push root).toList
  let (left, right) := captions (conclusion type)
  return String.intercalate "\t" [info.name.toString, "typed", left, right, program, searchFields info.name type]

def exportDecl (info : ConstantInfo) : MetaM (Option String) := do
  let input := if info.type == mkSort .zero then info.value?.getD info.type else info.type
  let some type ← representedType input | return none
  return exportType info.name info.levelParams type

end NTypedExtract
