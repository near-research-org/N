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

private partial def pushEquality (tokens : Tokens) (type : Expr) : Tokens :=
  match type with
  | .forallE name domain body info =>
    ((pushEquality (pushExpr (pushName tokens name) domain) body).push
      (binderToken info)).push "W"
  | .mdata _ inner => pushEquality tokens inner
  | _ =>
    let args := type.getAppArgs
    match type.getAppFn with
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

def supports (info : ConstantInfo) : Bool :=
  (conclusion info.type).isAppOfArity ``Eq 3 && !info.type.hasFVar && !info.type.hasMVar

def exportDecl (info : ConstantInfo) : Option String := do
  guard (supports info)
  let args := (conclusion info.type).getAppArgs
  let tokens := pushEquality (pushList pushName (pushName #[] info.name) info.levelParams) info.type
  guard (!tokens.contains "unsupported")
  let left := caption args[1]! "lhs"
  let right := caption args[2]! "rhs"
  return String.intercalate "\t" [info.name.toString, "typed", left, right,
    String.intercalate " " tokens.toList]

end NTypedExtract
