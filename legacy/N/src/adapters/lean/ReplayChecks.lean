import Replay

open Lean N1LeanArchive N1LeanReplay

namespace N1LeanReplayChecks

private def identityInfo : ConstantInfo := .thmInfo {
  name := `replayedIdentity, levelParams := [],
  type := .forallE `p (.sort .zero)
    (.forallE `hp (.bvar 0) (.bvar 1) .default) .default,
  value := .lam `p (.sort .zero)
    (.lam `hp (.bvar 0) (.bvar 0) .default) .default }

private def archive (root : Name) (infos : Array ConstantInfo) : Archive := {
  modules := #[], roots := #[root], names := #[], levels := #[], expressions := #[], declarations := infos,
  dependencyEdges := infos.map fun i => (i.name, expressionNames i, structuralNames i) }

private def rejects (label : String) (a : Archive) : IO Unit := do
  let accepted ← try let _ ← replay a; pure true catch _ => pure false
  if accepted then throw (IO.userError s!"Negative control unexpectedly accepted: {label}")
  IO.println s!"PASS rejection: {label}"

private def recursiveFunction (name next : Name) (safety : DefinitionSafety)
    (all : List Name) : ConstantInfo := .defnInfo {
  name, levelParams := [], safety, all, hints := .opaque,
  type := .forallE `α (.sort (.succ .zero))
    (.forallE `x (.bvar 0) (.bvar 1) .default) .default,
  value := .lam `α (.sort (.succ .zero))
    (.lam `x (.bvar 0) (mkApp2 (.const next []) (.bvar 1) (.bvar 0)) .default) .default }

private def annotated (stx : Syntax) : Expr :=
  .mdata ⟨[(`source, .ofSyntax stx)]⟩ (.sort .zero)

private def metadataFidelityChecks : IO Unit := do
  let raw : Substring.Raw := ⟨"x!", ⟨0⟩, ⟨1⟩⟩
  let shifted : Substring.Raw := ⟨"!x", ⟨1⟩, ⟨2⟩⟩
  let backing : Substring.Raw := ⟨"x?", ⟨0⟩, ⟨1⟩⟩
  let original := SourceInfo.original raw ⟨4⟩ raw ⟨5⟩
  let synthetic := SourceInfo.synthetic ⟨4⟩ ⟨5⟩ true
  let syntaxPairs : Array (String × Syntax × Syntax) := #[
    ("atom source constructor", .atom .none "x", .atom synthetic "x"),
    ("synthetic position", .atom synthetic "x", .atom (.synthetic ⟨6⟩ ⟨5⟩ true) "x"),
    ("synthetic end", .atom synthetic "x", .atom (.synthetic ⟨4⟩ ⟨6⟩ true) "x"),
    ("synthetic canonical flag", .atom synthetic "x", .atom (.synthetic ⟨4⟩ ⟨5⟩ false) "x"),
    ("original leading raw", .atom original "x", .atom (.original shifted ⟨4⟩ raw ⟨5⟩) "x"),
    ("original trailing raw", .atom original "x", .atom (.original raw ⟨4⟩ backing ⟨5⟩) "x"),
    ("original position", .atom original "x", .atom (.original raw ⟨6⟩ raw ⟨5⟩) "x"),
    ("original end", .atom original "x", .atom (.original raw ⟨4⟩ raw ⟨6⟩) "x"),
    ("node source", .node .none `kind #[.missing], .node synthetic `kind #[.missing]),
    ("identifier source", .ident .none raw `x [], .ident synthetic raw `x []),
    ("identifier raw offset", .ident .none raw `x [], .ident .none shifted `x []),
    ("identifier raw backing", .ident .none raw `x [], .ident .none backing `x [])]
  for (label, left, right) in syntaxPairs do
    let a := annotated left
    let b := annotated right
    if !a.equal b then throw (IO.userError s!"Fidelity fixture no longer demonstrates ordinary equality: {label}")
    if sameExpr a b || sameExpr (.app a a) (.app b b) then
      throw (IO.userError s!"Fidelity comparison accepted forged metadata: {label}")
    let leftInfo : ConstantInfo := .axiomInfo {name := `fidelity, levelParams := [], type := a, isUnsafe := false}
    let rightInfo : ConstantInfo := .axiomInfo {name := `fidelity, levelParams := [], type := b, isUnsafe := false}
    if sameConstant leftInfo rightInfo then
      throw (IO.userError s!"Constant comparison accepted forged metadata: {label}")
    IO.println s!"PASS fidelity distinguishes {label} despite Expr.equal"
  let entries : List (Name × DataValue) := [(`a, .ofNat 1), (`b, .ofBool true)]
  if sameMetadata ⟨entries⟩ ⟨entries.reverse⟩ ||
      sameMetadata ⟨entries⟩ ⟨entries ++ [(`a, .ofNat 1)]⟩ then
    throw (IO.userError "Metadata order or duplicate keys were lost")
  IO.println "PASS fidelity preserves metadata entry order and duplicates"
  -- Two independent DAGs representing exponentially large trees. Every child pair
  -- must be visited only once. A mismatch must not poison a subsequent comparison.
  let left := (List.range 32).foldl (fun e _ => Expr.app e e) (.sort .zero)
  let mut rows := #[Json.arr #[toJson (3 : Nat), toJson (0 : Nat)]]
  for i in [:32] do
    rows := rows.push (.arr #[toJson (5 : Nat), toJson i, toJson i])
  let .ok decoded := readExpressions #[] #[.zero] (.arr rows)
    | throw (IO.userError "Cannot decode shared DAG fixture")
  let right := decoded.back!
  if Lean.Meta.Sym.isSameExpr left right then
    throw (IO.userError "Shared DAG fixture did not allocate independent expressions")
  if !sameExpr left right || sameExpr left (.app right (.sort .zero)) || !sameExpr left right then
    throw (IO.userError "Shared DAG fidelity comparison failed")
  IO.println "PASS fidelity compares shared DAGs without tree expansion"

#eval do
  metadataFidelityChecks
  let result ← replay (archive identityInfo.name #[identityInfo])
  if (result.getObjValAs? Bool "complete").toOption != some true then
    throw (IO.userError "Identity proof did not replay")
  if (result.getObjValAs? (Array (String × Array String)) "theorem_axioms").toOption !=
      some #[("replayedIdentity", #[])] then
    throw (IO.userError "Identity proof reported incorrect axiom dependencies")
  IO.println "PASS valid proof replay from empty environment"
  let .thmInfo identity := identityInfo | throw (IO.userError "bad fixture")
  let dependent : ConstantInfo := .thmInfo {
    identity with name := `dependentIdentity, value := .const identity.name [], all := [`dependentIdentity] }
  let reordered ← replay (archive dependent.name #[dependent, identityInfo])
  if (reordered.getObjValAs? Nat "declarations_checked").toOption != some 2 then
    throw (IO.userError "Dependency ordering did not replay both declarations")
  IO.println "PASS dependency replay with dependent declared first in archive"
  rejects "forged proof term" (archive identity.name #[.thmInfo {identity with value := .sort .zero}])
  let assumption : ConstantInfo := .axiomInfo {
    name := `sourceAssumption, levelParams := [], type := identity.type, isUnsafe := false }
  let usesAssumption : ConstantInfo := .thmInfo {
    identity with name := `usesAssumption, value := .const assumption.name [], all := [`usesAssumption] }
  let assumed ← replay (archive usesAssumption.name #[usesAssumption, assumption])
  if (assumed.getObjValAs? (Array String) "axioms").toOption != some #["sourceAssumption"] then
    throw (IO.userError "Source assumption was not cataloged")
  if (assumed.getObjValAs? (Array (String × Array String)) "theorem_axioms").toOption !=
      some #[("usesAssumption", #["sourceAssumption"])] then
    throw (IO.userError "Source assumption dependency was not preserved")
  if (assumed.getObjValAs? Bool "contains_sorryAx").toOption != some false then
    throw (IO.userError "Unexpected sorryAx dependency")
  IO.println "PASS arbitrary source axiom preserved and official theorem dependencies collected"
  let sorryAssumption : ConstantInfo := .axiomInfo {
    name := ``sorryAx, levelParams := [], type := identity.type, isUnsafe := false }
  let usesSorry : ConstantInfo := .thmInfo {
    identity with name := `usesSorry, value := .const sorryAssumption.name [], all := [`usesSorry] }
  let admitted ← replay (archive usesSorry.name #[usesSorry, sorryAssumption])
  if (admitted.getObjValAs? Bool "contains_sorryAx").toOption != some true then
    throw (IO.userError "sorryAx was not reported")
  if (admitted.getObjValAs? (Array (String × Array String)) "theorem_axioms").toOption !=
      some #[("usesSorry", #["sorryAx"])] then
    throw (IO.userError "sorryAx theorem dependency was not reported")
  IO.println "PASS sorryAx explicitly reported as an assumption"
  let unsafeDecl : ConstantInfo := .defnInfo {
    name := `unsafeDecl, levelParams := [], type := .sort (.succ .zero),
    value := .sort .zero, hints := .abbrev, safety := .unsafe }
  let unsafeResult ← replay (archive unsafeDecl.name #[unsafeDecl])
  let some unsafeRows := (unsafeResult.getObjValAs? (Array Json) "declarations").toOption
    | throw (IO.userError "Missing unsafe metadata rows")
  if (unsafeRows[0]!.getObjValAs? Bool "unsafe").toOption != some true then
    throw (IO.userError "Unsafe definition safety was not preserved")
  IO.println "PASS unsafe definition and safety metadata preserved"
  let .defnInfo unsafeInfo := unsafeDecl | throw (IO.userError "bad fixture")
  let partialDecl : ConstantInfo := .defnInfo {
    unsafeInfo with name := `partialDecl, safety := .partial, all := [`partialDecl] }
  let partialResult ← replay (archive partialDecl.name #[partialDecl])
  let some partialRows := (partialResult.getObjValAs? (Array Json) "declarations").toOption
    | throw (IO.userError "Missing partial metadata rows")
  if (partialRows[0]!.getObjValAs? Bool "partial").toOption != some true then
    throw (IO.userError "Partial definition safety was not preserved")
  IO.println "PASS partial definition and safety metadata preserved"
  for safety in [DefinitionSafety.unsafe, DefinitionSafety.partial] do
    let left := recursiveFunction `mutualLeft `mutualRight safety [`mutualLeft, `mutualRight]
    let right := recursiveFunction `mutualRight `mutualLeft safety [`mutualLeft, `mutualRight]
    let mutualResult ← replay (archive left.name #[right, left])
    if (mutualResult.getObjValAs? Nat "declarations_checked").toOption != some 2 ||
        (mutualResult.getObjValAs? Nat "kernel_groups_checked").toOption != some 1 then
      throw (IO.userError s!"Mutually recursive {reprStr safety} definitions did not replay together")
    IO.println s!"PASS two-member {reprStr safety} recursion replayed with exact metadata"
    let self := recursiveFunction `recursiveSelf `recursiveSelf safety [`recursiveSelf]
    let selfResult ← replay (archive self.name #[self])
    if (selfResult.getObjValAs? Nat "declarations_checked").toOption != some 1 then
      throw (IO.userError s!"Self-recursive {reprStr safety} definition did not replay")
    IO.println s!"PASS singleton {reprStr safety} recursion replayed with exact metadata"
  let safeLeft : ConstantInfo := .defnInfo {
    unsafeInfo with name := `safeLeft, safety := .safe, all := [`safeLeft, `safeRight] }
  let safeRight : ConstantInfo := .defnInfo {
    unsafeInfo with name := `safeRight, safety := .safe, all := [`safeLeft, `safeRight] }
  let safeMetadata ← replay (archive safeLeft.name #[safeRight, safeLeft])
  if (safeMetadata.getObjValAs? Nat "kernel_groups_checked").toOption != some 2 then
    throw (IO.userError "Safe metadata-only group was incorrectly replayed as mutual recursion")
  IO.println "PASS safe metadata-only group remains individual declarations"
  -- An axiom reachable only through a constructor's type still counts for the inductive type.
  let axProp : ConstantInfo := .axiomInfo {
    name := `axProp, levelParams := [], type := .sort .zero, isUnsafe := false }
  let wrap : ConstantInfo := .inductInfo {
    name := `Wrap, levelParams := [], type := .sort .zero, numParams := 0, numIndices := 0,
    all := [`Wrap], ctors := [`Wrap.mk], numNested := 0, isRec := false, isUnsafe := false,
    isReflexive := false }
  let wrapMk : ConstantInfo := .ctorInfo {
    name := `Wrap.mk, levelParams := [], type := .forallE `h (.const `axProp []) (.const `Wrap []) .default,
    induct := `Wrap, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false }
  let useWrap : ConstantInfo := .thmInfo {
    name := `useWrap, levelParams := [], all := [`useWrap],
    type := .forallE `w (.const `Wrap []) (.const `Wrap []) .default,
    value := .lam `w (.const `Wrap []) (.bvar 0) .default }
  let wrapped ← replay (archive useWrap.name #[useWrap, wrapMk, wrap, axProp])
  if (wrapped.getObjValAs? (Array (String × Array String)) "theorem_axioms").toOption !=
      some #[("useWrap", #["axProp"])] then
    throw (IO.userError "An axiom reached through a constructor's type was not collected")
  IO.println "PASS axiom reached through an inductive type's constructor collected"
  let missing : ConstantInfo := .thmInfo {identity with value := .const `missingProof []}
  rejects "missing dependency" (archive missing.name #[missing])
  let cycle : ConstantInfo := .thmInfo {identity with value := .const identity.name []}
  rejects "circular proof" (archive cycle.name #[cycle])
  let surplus : ConstantInfo := .thmInfo {identity with name := `surplus, all := [`surplus]}
  rejects "surplus outside exact closure" (archive identity.name #[identityInfo, surplus])
  let multi := {archive identity.name #[identityInfo, surplus] with roots := #[identity.name, surplus.name]}
  let result ← replay multi
  if (result.getObjValAs? Nat "declarations_checked").toOption != some 2 then
    throw (IO.userError "Multiple roots did not both replay")
  IO.println "PASS two-root union replay from empty environment"
  rejects "missing root" {multi with roots := #[identity.name, `absentRoot]}

end N1LeanReplayChecks
