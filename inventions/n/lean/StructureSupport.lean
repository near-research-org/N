namespace NStructure
open Lean Meta

private def labelChar (c : Char) : Char :=
  if '₀' ≤ c && c ≤ '₉' then Char.ofNat ('0'.toNat + c.toNat - '₀'.toNat)
  else if c.isAscii && (c.isAlphanum || c == '_') then c else '_'

private def label (name : Name) (fallback : String) : String :=
  let raw := match name with | .str _ s => s | _ => ""
  let result := raw.map labelChar
  if result.toList.head?.any (fun c => c.isAscii && c.isAlpha) then result else fallback

private def binder (info : BinderInfo) : String :=
  match info with
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instance"

private def printedType (type : Expr) : MetaM String :=
  withOptions (fun o => pp.fullNames.set (pp.universes.set o true) true) do
    return (← ppExpr type).pretty

private def slot (x : Expr) (nLabel : String) (parameter : Option String := none) : MetaM Json := do
  let d ← x.fvarId!.getDecl
  return Json.mkObj [
    ("label", toJson nLabel), ("name", toJson d.userName.toString),
    ("binder", toJson (binder d.binderInfo)), ("type", toJson (← printedType d.type)),
    ("parameter", toJson parameter)]

private def aliases (names : Array Name) (fallback : String) : Array String :=
  names.mapIdx fun i n => label n (fallback ++ toString (i+1))

private def distinct (names : Array String) : Bool :=
  names.toList.eraseDups.length == names.size

private def withRecord (name : Name)
    (k : List Name → Name → Array Name → Array Expr → Array Expr → Expr → MetaM α) : MetaM α := do
  let env ← getEnv
  let some structureInfo := getStructureInfo? env name
    | throwError "{name} is not a Lean structure"
  unless structureInfo.parentInfo.isEmpty do
    throwError "N structure import does not yet support inherited fields in {name}"
  let .inductInfo ind ← getConstInfo name | throwError "Expected a structure type"
  let [ctor] := ind.ctors | throwError "Expected one structure constructor"
  let .ctorInfo ci ← getConstInfo ctor | throwError "Expected a structure constructor"
  unless ind.numIndices == 0 && ci.numFields == structureInfo.fieldNames.size do
    throwError "N structure import requires an unindexed record with direct fields"
  let projections ← structureInfo.fieldNames.mapM fun field => do
    let some projection := getProjFnForField? env name field | throwError "Missing projection {field}"
    pure projection
  forallBoundedTelescope ci.type (some ci.numParams) fun params rest =>
    forallTelescope rest fun fields carrier => do
      unless fields.size == projections.size do throwError "Unexpected constructor telescope"
      if ← isProp carrier then throwError "N structure import requires a data record"
      for field in fields do
        let type ← inferType field
        if fields.any (fun prior => type.containsFVar prior.fvarId!) then
          throwError "N structure import does not yet support dependent fields in {name}"
      k ci.levelParams ctor projections params fields carrier

def describe (name : Name) : MetaM Json := do
  let recordType := (← getConstInfo name).type
  let (paramRows, paramLabels) ← forallTelescope recordType fun params _ => do
    let paramNames ← params.mapM fun x => do pure (← x.fvarId!.getDecl).userName
    let labels := aliases paramNames "parameter"
    let rows ← params.mapIdxM fun i x => slot x labels[i]!
    return (rows, labels)
  withRecord name fun levels ctor projections params fields _ => do
    let env ← getEnv
    let some idx := env.getModuleIdxFor? name
      | throwError "Import the structure from its compiled Lean module first"
    let mod := env.header.moduleNames[idx.toNat]!
    unless params.size == paramLabels.size do throwError "Constructor parameters differ from the record parameters"
    let fieldNames := projections.map fun n => match n with | .str _ s => Name.mkSimple s | _ => n
    let fieldLabels := aliases fieldNames "field"
    unless distinct paramLabels && distinct fieldLabels do
      throwError "N structure labels for {name} collide"
    let constructorRows ← params.mapIdxM fun i x => slot x paramLabels[i]!
    let fieldRows ← fields.mapIdxM fun i x => do
      let type ← inferType x
      let parameter := (params.toList.zip paramLabels.toList).findSome? fun (p, nLabel) =>
        if p == type then some nLabel else none
      let row ← slot x fieldLabels[i]! parameter
      pure (Json.mkObj [("slot", row), ("projection", toJson projections[i]!.toString)])
    return Json.mkObj [
      ("origin", toJson name.toString), ("module", toJson mod.toString),
      ("label", toJson (label name "Record")), ("constructor", toJson ctor.toString),
      ("universes", toJson (levels.map Name.toString)),
      ("parameters", toJson paramRows), ("constructorParameters", toJson constructorRows),
      ("fields", toJson fieldRows)]

private def aliasDecl (name target : Name) : MetaM Unit := do
  let original ← getConstInfo target
  let levels := original.levelParams
  addDecl (.defnDecl {
    name, levelParams := levels, type := original.type, value := mkConst target (levels.map Level.param),
    hints := .abbrev, safety := .safe
  })

private def typeDecl (name : Name) (levels : List Name) (params : Array Expr) (value : Expr) : MetaM Unit := do
  addDecl (.defnDecl {
    name, levelParams := levels, type := ← mkForallFVars params (← inferType value),
    value := ← mkLambdaFVars params value, hints := .abbrev, safety := .safe
  })

private def equality (name : Name) (levels : List Name) (xs : Array Expr) (lhs rhs : Expr) : MetaM Unit := do
  let type ← mkForallFVars xs (← mkEq lhs rhs)
  let value ← mkLambdaFVars xs (← mkEqRefl rhs)
  addDecl (.thmDecl { name, levelParams := levels, type, value })

def replay (ns origin : Name) (expected : String) : MetaM Unit := do
  unless (← describe origin).compress == expected do
    throwError "The N structure signature differs from {origin}"
  let scope := ns ++ `Scope1
  forallTelescope (← getConstInfo origin).type fun params _ => do
    let names ← params.mapM fun x => do pure (← x.fvarId!.getDecl).userName
    let labels := aliases names "parameter"
    for i in [:params.size] do
      typeDecl (scope ++ `ParameterTypes ++ Name.mkSimple labels[i]!) (← getConstInfo origin).levelParams
        (params.extract 0 i) (← inferType params[i]!)
  withRecord origin fun levels ctor projections params fields carrier => do
    let universes := levels.map Level.param
    let fieldNames := projections.map fun n => match n with | .str _ s => Name.mkSimple s | _ => n
    let fieldLabels := aliases fieldNames "field"
    aliasDecl (scope ++ `Carrier) origin
    aliasDecl (scope ++ `construct) ctor
    let built := mkAppN (mkConst (scope ++ `construct) universes) (params ++ fields)
    for i in [:projections.size] do
      let field := Name.mkSimple fieldLabels[i]!
      let projection := scope ++ `Fields ++ field
      aliasDecl projection projections[i]!
      typeDecl (scope ++ `FieldTypes ++ field) levels params (← inferType fields[i]!)
      let recovered := mkApp (mkAppN (mkConst projection universes) params) built
      equality (scope ++ `recovers ++ field) levels (params ++ fields) recovered fields[i]!
    withLocalDeclD `record carrier fun record => do
      let values := fieldLabels.map fun field =>
        mkApp (mkAppN (mkConst (scope ++ `Fields ++ Name.mkSimple field) universes) params) record
      let rebuilt := mkAppN (mkConst (scope ++ `construct) universes) (params ++ values)
      let inputs := params.push record
      addDecl (.defnDecl {
        name := scope ++ `rebuild, levelParams := levels, type := ← mkForallFVars inputs carrier,
        value := ← mkLambdaFVars inputs rebuilt, hints := .abbrev, safety := .safe
      })
      equality (scope ++ `rebuilds) levels inputs (mkAppN (mkConst (scope ++ `rebuild) universes) inputs) record

end NStructure
