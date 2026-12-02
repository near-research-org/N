import Lean

namespace TonCli

open Lean

structure Diagnostic where
  fileName : String
  line : Nat
  column : Nat
  severity : String
  message : String
  deriving Repr

def diagToJson (d : Diagnostic) : Json :=
  Json.mkObj [
    ("fileName", Json.str d.fileName),
    ("line", Json.num d.line),
    ("column", Json.num d.column),
    ("severity", Json.str d.severity),
    ("message", Json.str d.message)
  ]

def fmtDiag (d : Diagnostic) : String :=
  if d.line > 0 then
    s!"{d.fileName}:{d.line}:{d.column}: {d.severity}: {d.message}"
  else
    s!"{d.fileName}: {d.severity}: {d.message}"

def isWS (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

def trimWS (s : String) : String :=
  let rec dropLeading : List Char → List Char
    | c :: cs => if isWS c then dropLeading cs else c :: cs
    | [] => []
  String.ofList (dropLeading (dropLeading s.toList).reverse).reverse

def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

def dedupSortedStrings (arr : Array String) : Array String :=
  let sorted := arr.qsort (· < ·)
  sorted.foldl (init := #[]) fun acc x =>
    if acc.back? == some x then acc else acc.push x

def joinWith (sep : String) (arr : Array String) : String :=
  String.intercalate sep arr.toList

def runProcessWithStdin (cmd : String) (args : Array String) (input : String) : IO IO.Process.Output := do
  let child ← IO.Process.spawn {
    cmd := cmd
    args := args
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let child ← do
    let (stdinH, child') ← child.takeStdin
    stdinH.putStr input
    stdinH.flush
    pure child'
  let stdoutTask ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let stderrTask ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  let exitCode ← child.wait
  let stdout ← IO.ofExcept stdoutTask.get
  let stderr ← IO.ofExcept stderrTask.get
  pure { exitCode, stdout, stderr }

structure Stage1Result where
  ok : Bool
  diagnostics : Array Diagnostic
  errorText : String

def parseStage1JsonLines (fallbackFile : String) (stdout : String) : Array Diagnostic × Array String :=
  let lines := stdout.splitOn "\n"
  lines.foldl (init := (#[], #[])) fun (diags, rawLines) raw =>
    let line := trimWS raw
    if line.isEmpty then
      (diags, rawLines)
    else
      match Json.parse line with
      | .ok j =>
        let sev := match j.getObjValAs? String "severity" with | .ok s => s | .error _ => ""
        if sev == "error" || sev == "warning" then
          let data := match j.getObjValAs? String "data" with | .ok s => s | .error _ => line
          let fn := match j.getObjValAs? String "fileName" with | .ok s => s | .error _ => fallbackFile
          let (ln, col) := match j.getObjVal? "pos" with
            | .ok pos =>
              let l := match pos.getObjValAs? Nat "line" with | .ok n => n | .error _ => 0
              let c := match pos.getObjValAs? Nat "column" with | .ok n => n | .error _ => 0
              (l, c)
            | .error _ => (0, 0)
          (diags.push { fileName := fn, line := ln, column := col, severity := sev, message := data }, rawLines)
        else
          (diags, rawLines)
      | .error _ =>
        (diags, rawLines.push line)

def safeLeanStdinFile (displayFile : String) : String :=
  if displayFile.startsWith "-" then "./" ++ displayFile else displayFile

def runStage1 (displayFile : String) (content : String) : IO Stage1Result := do
  let out ← runProcessWithStdin "lean" #["-j1", "-DwarningAsError=true", "--json", "--stdin", safeLeanStdinFile displayFile] content
  let (diags, rawLines) := parseStage1JsonLines displayFile out.stdout
  if out.exitCode == 0 && diags.isEmpty then
    pure { ok := true, diagnostics := #[], errorText := "" }
  else
    let errText :=
      if !diags.isEmpty then
        joinWith "\n" (diags.map fmtDiag)
      else
        let combined := trimWS (out.stderr ++ "\n" ++ joinWith "\n" rawLines)
        if combined.isEmpty then s!"lean exited with code {out.exitCode}" else combined
    let finalDiags :=
      if !diags.isEmpty then diags
      else #[{ fileName := displayFile, line := 0, column := 0, severity := "error", message := errText }]
    pure { ok := false, diagnostics := finalDiags, errorText := errText }

partial def syntaxHasAtom (stx : Syntax) (atom : String) : Bool :=
  match stx with
  | .atom _ val => val == atom
  | .node _ _ args => args.any (syntaxHasAtom · atom)
  | _ => false

partial def syntaxContainsKind (stx : Syntax) (target : Name) : Bool :=
  match stx with
  | .node _ kind args => kind == target || args.any (syntaxContainsKind · target)
  | _ => false

partial def syntaxFindKind? (stx : Syntax) (target : Name) : Option Syntax :=
  match stx with
  | .node _ kind args =>
    if kind == target then some stx
    else args.findSome? (syntaxFindKind? · target)
  | _ => none

def anonTonCommandKinds : Array Name := #[
  `ToN.Elab.«command_=_»,
  `ToN.Elab.«command_≤_»,
  `ToN.Elab.«command_≥_»,
  `ToN.Elab.«command_<_»,
  `ToN.Elab.«command_>_»,
  `ToN.Elab.«command_≠_»,
  `ToN.Elab.«command_≰_»,
  `ToN.Elab.«command_≱_»,
  `ToN.Elab.«command_∣_»
]

inductive AuditEditKind where
  | replaceExample (hasVis hasNoncomp : Bool)
  | insertText (text : String)
  | replaceText (text : String)
  | prependAnonName
  deriving BEq

structure AuditEdit where
  startPos : String.Pos.Raw
  endPos : String.Pos.Raw
  kind : AuditEditKind
  deriving BEq

partial def collectAuditEdits (rewriteAnon : Bool) (stx : Syntax) (acc : Array AuditEdit) : Array AuditEdit :=
  match stx with
  | .node _ kind args =>
    if kind == `choice then
      if rewriteAnon && args.any (fun a => anonTonCommandKinds.contains a.getKind) then
        match stx.getPos? with
        | some p => acc.push { startPos := p, endPos := p, kind := .prependAnonName }
        | none => acc
      else if let some first := args[0]? then
        collectAuditEdits rewriteAnon first acc
      else
        acc
    else if rewriteAnon && anonTonCommandKinds.contains kind then
      match stx.getPos? with
      | some p => acc.push { startPos := p, endPos := p, kind := .prependAnonName }
      | none => acc
    else if kind == ``Lean.Parser.Command.declaration && args.size >= 2 then
      let mods := args[0]!
      let decl := args[1]!
      if decl.isOfKind ``Lean.Parser.Command.example && decl.getNumArgs >= 1 then
        let exKw := decl.getArg 0
        let isPrivate := syntaxContainsKind mods ``Lean.Parser.Command.private
        let protNode? := syntaxFindKind? mods ``Lean.Parser.Command.protected
        let hasVis := isPrivate || protNode?.isSome
        let hasNoncomp := syntaxContainsKind mods ``Lean.Parser.Command.noncomputable
        match exKw.getPos?, exKw.getTailPos? with
        | some p, some q =>
          if hasVis then
            let acc' := match protNode? with
              | some protNode =>
                match protNode.getPos?, protNode.getTailPos? with
                | some pp, some pq => acc.push { startPos := pp, endPos := pq, kind := .replaceText "private" }
                | _, _ => acc
              | none => acc
            acc'.push { startPos := p, endPos := q, kind := .replaceExample true hasNoncomp }
          else if hasNoncomp then
            let np? := if mods.getNumArgs >= 5 then (mods.getArg 4).getPos? else none
            match np? with
            | some np =>
              let acc' := acc.push { startPos := np, endPos := np, kind := .insertText "private " }
              acc'.push { startPos := p, endPos := q, kind := .replaceExample true true }
            | none =>
              acc.push { startPos := p, endPos := q, kind := .replaceExample false true }
          else
            let nrp? := if mods.getNumArgs >= 7 then (mods.getArg 6).getPos? else none
            match nrp? with
            | some nrp =>
              let acc' := acc.push { startPos := nrp, endPos := nrp, kind := .insertText "private noncomputable " }
              acc'.push { startPos := p, endPos := q, kind := .replaceExample true true }
            | none =>
              acc.push { startPos := p, endPos := q, kind := .replaceExample false false }
        | _, _ => acc
      else
        args.foldl (fun a c => collectAuditEdits rewriteAnon c a) acc
    else if kind == ``Lean.Parser.Command.example && args.size >= 1 then
      let exKw := args[0]!
      match exKw.getPos?, exKw.getTailPos? with
      | some p, some q => acc.push { startPos := p, endPos := q, kind := .replaceExample false false }
      | _, _ => acc
    else
      args.foldl (fun a c => collectAuditEdits rewriteAnon c a) acc
  | _ => acc

def makeUniquePrefix (source base : String) : String := Id.run do
  let mut p := base
  while hasSubstr source p do
    p := p ++ "x_"
  pure p

def applyAuditEdits (source : String) (edits : Array AuditEdit) : String :=
  if edits.isEmpty then
    source
  else
    let exPrefix := makeUniquePrefix source "_ton_audit_ex_"
    let anonPrefix := makeUniquePrefix source "_ton_audit_anon_"
    let sorted := edits.qsort fun a b =>
      if a.startPos.byteIdx != b.startPos.byteIdx then
        a.startPos.byteIdx > b.startPos.byteIdx
      else
        a.endPos.byteIdx > b.endPos.byteIdx
    Id.run do
      let mut out := source
      let mut exIdx := sorted.foldl (fun n e => match e.kind with | .replaceExample _ _ => n + 1 | _ => n) 0
      let mut anonIdx := sorted.foldl (fun n e => match e.kind with | .prependAnonName => n + 1 | _ => n) 0
      for e in sorted do
        let pre := String.Pos.Raw.extract out ⟨0⟩ e.startPos
        let post := String.Pos.Raw.extract out e.endPos out.rawEndPos
        let repl ← match e.kind with
          | .replaceExample hasVis hasNoncomp =>
            exIdx := exIdx - 1
            pure <| if hasVis then
              if hasNoncomp then s!"def {exPrefix}{exIdx}" else s!"noncomputable def {exPrefix}{exIdx}"
            else
              if hasNoncomp then s!"private def {exPrefix}{exIdx}" else s!"private noncomputable def {exPrefix}{exIdx}"
          | .insertText text =>
            pure text
          | .replaceText text =>
            pure text
          | .prependAnonName =>
            anonIdx := anonIdx - 1
            pure s!"{anonPrefix}{anonIdx} : "
        out := pre ++ repl ++ post
      pure out

def isToNElabName (n : Name) : Bool :=
  let comps := n.components
  let rec afterNum : List Name → Bool
    | c :: `ToN :: `Elab :: _ => c.isNum
    | c :: `ToN :: `Engine :: _ => c.isNum
    | _ :: xs => afterNum xs
    | [] => false
  match comps with
  | `ToN :: `Elab :: _ => true
  | `ToN :: `Engine :: _ => true
  | `_private :: xs => afterNum xs
  | _ => false

def forbiddenAxioms : Array Name := #[``sorryAx, ``Lean.ofReduceBool, ``Lean.trustCompiler]
def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def allowedCommandKinds : Array Name := #[
  -- ToN bare and named commands
  `ToN.Elab.«command_=_», `ToN.Elab.«command_≤_», `ToN.Elab.«command_≥_»,
  `ToN.Elab.«command_<_», `ToN.Elab.«command_>_», `ToN.Elab.«command_≠_»,
  `ToN.Elab.«command_≰_», `ToN.Elab.«command_≱_», `ToN.Elab.«command_∣_»,
  `ToN.Elab.«command_:_=_», `ToN.Elab.«command_:_≤_», `ToN.Elab.«command_:_≥_»,
  `ToN.Elab.«command_:_<_», `ToN.Elab.«command_:_>_», `ToN.Elab.«command_:_≠_»,
  `ToN.Elab.«command_:_≰_», `ToN.Elab.«command_:_≱_», `ToN.Elab.«command_:_∣_»,
  `ToN.Engine.«command_Claim__:_», `ToN.Engine.«command_Rule__:_»,
  -- Core declarations, mutual blocks & deriving
  ``Lean.Parser.Command.declaration,
  ``Lean.Parser.Command.mutual,
  ``Lean.Parser.Command.classAbbrev,
  ``Lean.Parser.Command.deriving,
  -- Scoping, variables, universes & docs
  ``Lean.Parser.Command.namespace,
  ``Lean.Parser.Command.section,
  ``Lean.Parser.Command.end,
  ``Lean.Parser.Command.open,
  ``Lean.Parser.Command.export,
  ``Lean.Parser.Command.variable,
  ``Lean.Parser.Command.universe,
  ``Lean.Parser.Command.include,
  ``Lean.Parser.Command.omit,
  ``Lean.Parser.Command.in,
  ``Lean.Parser.Command.withWeakNamespace,
  ``Lean.Parser.Command.moduleDoc,
  ``Lean.Parser.Command.eoi,
  -- Read-only inspection
  ``Lean.Parser.Command.print,
  ``Lean.Parser.Command.printAxioms,
  ``Lean.Parser.Command.printEqns,
  ``Lean.Parser.Command.printSig,
  ``Lean.Parser.Command.check,
  ``Lean.Parser.Command.synth,
  ``Lean.Parser.Command.version,
  -- Controlled attribute & option commands (validated by sub-checks)
  ``Lean.Parser.Command.attribute,
  ``Lean.Parser.Command.set_option
]

def allowedAttrKinds : Array Name := #[
  ``Lean.Parser.Attr.simple,
  ``Lean.Parser.Attr.class,
  ``Lean.Parser.Attr.instance,
  `Lean.Parser.Attr.default_instance,
  ``Lean.Parser.Attr.simp,
  ``Lean.Parser.Attr.ext,
  ``Lean.Attr.coe,
  ``Lean.Parser.Attr.recursor,
  ``Lean.Parser.Attr.specialize,
  ``Lean.Parser.Attr.norm_cast,
  ``Lean.Parser.Attr.grind,
  `Lean.Parser.Attr.grind?,
  `Lean.Parser.Attr.grind!,
  `Lean.Parser.Attr.grind!?,
  ``Lean.Parser.Attr.lia,
  `Lean.Parser.Attr.lia?,
  `Lean.Parser.Attr.lia!,
  `Lean.Parser.Attr.lia!?,
  `Lean.deprecated,
  `Lean.deprecated_arg,
  `Lean.suggest_for,
  `Lean.univ_out_params
]

def allowedSimpleAttrNames : Array Name := #[
  `reducible, `semireducible, `irreducible, `implicit_reducible, `instance_reducible,
  `match_pattern, `expose, `no_expose, `inherit_doc, `pp_nodot, `pp_using_anonymous_constructor,
  `elab_as_elim, `elab_without_expected_type,
  `inline, `noinline, `always_inline, `inline_if_reduce, `macro_inline, `nospecialize, `weak_specialize,
  `simp, `congr, `refl, `symm, `defeq, `backward_defeq, `ext,
  `cases_eliminator, `induction_eliminator, `partial_fixpoint_monotone,
  `push_cast, `norm_cast, `bv_normalize, `seval, `sym_simp,
  `class, `instance, `coe, `univ_out_params, `ton
]

def isAllowedOptionName (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "pp." ||
  s.startsWith "linter." ||
  s.startsWith "trace." ||
  s == "autoImplicit" ||
  s == "relaxedAutoImplicit" ||
  s == "maxRecDepth" ||
  s == "maxHeartbeats"

def mkNameSet (names : List Name) : NameSet :=
  names.foldl (fun s n => s.insert n) {}

def forbiddenSubKinds : NameSet := mkNameSet [
  -- Command modifiers & sub-nodes
  ``Lean.Parser.Command.meta,
  ``Lean.Parser.Command.unsafe,
  ``Lean.Parser.Command.openScoped,
  ``Lean.Parser.Command.quot,
  ``Lean.Parser.Command.withExporting,
  -- Term: compile-time elab, IO, debug, trace, panic, unsafe, parser, quot, MetaM macros
  `Lean.byElab,
  `Lean.includeStr,
  `Lean.includeBin,
  ``Lean.Parser.Term.unsafe,
  ``Lean.Parser.Term.panic,
  ``Lean.Parser.Term.unreachable,
  ``Lean.Parser.Term.assert,
  ``Lean.Parser.Term.dbgTrace,
  ``Lean.Parser.Term.idbg,
  ``Lean.Parser.Term.debugAssert,
  `termPrintln!__,
  `Lean.«termMacro.trace[_]_»,
  `Lean.termThrowError__,
  `Lean.termThrowErrorAt____,
  `Lean.termM!_,
  `Std.termF!_,
  `Lean.Json.«termJson%_»,
  ``Lean.Parser.Term.logNamedErrorMacro,
  ``Lean.Parser.Term.logNamedErrorAtMacro,
  ``Lean.Parser.Term.logNamedWarningMacro,
  ``Lean.Parser.Term.logNamedWarningAtMacro,
  ``Lean.Parser.Term.throwNamedErrorMacro,
  ``Lean.Parser.Term.throwNamedErrorAtMacro,
  ``Lean.Parser.Term.letExpr,
  ``Lean.Parser.Term.matchExpr,
  ``Lean.Parser.Term.letMVar,
  ``Lean.Parser.Term.waitForExpectedType,
  ``Lean.Parser.Term.waitIfContainsMVar,
  ``Lean.Parser.Term.waitIfTypeContainsMVar,
  ``Lean.Parser.Term.waitIfTypeMVar,
  ``Lean.Parser.Term.withDeclName,
  ``Lean.Parser.Term.valueOf,
  ``Lean.Parser.Term.typeOf,
  ``Lean.Parser.Term.showTermElabImpl,
  `Lean.Parser.Tactic.showTermElab,
  `Lean.Parser.Tactic.by?,
  `Lean.Parser.Syntax.exact?,
  ``Lean.Parser.Term.quot,
  ``Lean.Parser.Term.dynamicQuot,
  ``Lean.Parser.Term.precheckedQuot,
  ``Lean.Parser.Term.elabToSyntax,
  ``Lean.Parser.Term.leading_parser,
  ``Lean.Parser.Term.trailing_parser,
  `Lean.termEval_prec_,
  `Lean.termEval_prio_,
  `Lean.«termRegister_parser_alias(Kind:=_)______»,
  -- DoElem: IO/debug/trace/assert/MetaM expr match
  ``Lean.Parser.Term.doDbgTrace,
  ``Lean.Parser.Term.doDebugAssert,
  ``Lean.Parser.Term.doIdbg,
  ``Lean.Parser.Term.doAssert,
  ``Lean.Parser.Term.doAssertion,
  ``Lean.Parser.Term.doLetExpr,
  ``Lean.Parser.Term.doLetMetaExpr,
  ``Lean.Parser.Term.doMatchExpr,
  `Lean.«doElemTrace[_]__»,
  -- Tactic: native, meta, IO, debug, trace, bv*
  ``Lean.Parser.Tactic.nativeDecide,
  ``Lean.Parser.Tactic.runTac,
  ``Lean.Parser.Tactic.sleep,
  ``Lean.Parser.Tactic.dbgTrace,
  ``Lean.Parser.Tactic.bvDecide,
  ``Lean.Parser.Tactic.bvCheck,
  ``Lean.Parser.Tactic.bvTrace,
  ``Lean.Parser.Tactic.bvNormalize,
  ``Lean.Parser.Tactic.traceMessage,
  ``Lean.Parser.Tactic.traceState,
  ``Lean.Parser.Tactic.simpTrace,
  ``Lean.Parser.Tactic.simpAllTrace,
  ``Lean.Parser.Tactic.dsimpTrace,
  ``Lean.Parser.Tactic.grindTrace,
  `Lean.Parser.Tactic.tacticSimp?!_,
  `Lean.Parser.Tactic.tacticSimp_all?!_,
  `Lean.Parser.Tactic.tacticDsimp?!_,
  `Lean.Parser.Tactic.tacticSimpa?_,
  `Lean.Parser.Tactic.tacticSimpa?!_,
  `Lean.Parser.Tactic.tacticSimpa?__1,
  `Lean.Parser.Tactic.tacticSimpa?!__1,
  `Lean.Parser.Tactic.tacticStop_,
  ``Lean.Parser.Tactic.quot,
  ``Lean.Parser.Tactic.quotSeq,
  -- Conv: trace
  ``Lean.Parser.Tactic.Conv.convTrace_state,
  ``Lean.Parser.Tactic.Conv.simpTrace,
  ``Lean.Parser.Tactic.Conv.dsimpTrace,
  -- Grind: setOption, bv*, trace, admit/sorry
  ``Lean.Parser.Tactic.Grind.setOption,
  ``Lean.Parser.Tactic.Grind.bvDecide,
  ``Lean.Parser.Tactic.Grind.bvCheck,
  ``Lean.Parser.Tactic.Grind.bvTrace,
  ``Lean.Parser.Tactic.Grind.bvNormalize,
  ``Lean.Parser.Tactic.Grind.finishTrace,
  ``Lean.Parser.Tactic.Grind.casesTrace,
  ``Lean.Parser.Tactic.Grind.grindAdmit,
  ``Lean.Parser.Tactic.Grind.sorry
]

def allowedTermKinds : NameSet := mkNameSet [
  `Array.«term__[:_]», `Array.«term__[_:]», `Array.«term__[_:_]»,
  `BitVec.«term__#__», `Bool.«term_^^_»,
  `Lean.Parser.Term.anonymousCtor, `Lean.Parser.Term.app, `Lean.Parser.Term.arrow,
  `Lean.Parser.Term.binop, `Lean.Parser.Term.binop_lazy, `Lean.Parser.Term.binrel,
  `Lean.Parser.Term.binrel_no_prop, `Lean.Parser.Term.borrowed, `Lean.Parser.Term.byTactic,
  `Lean.Parser.Term.cdot, `Lean.Parser.Term.char, `Lean.Parser.Term.clear,
  `Lean.Parser.Term.completion, `Lean.Parser.Term.declName, `Lean.Parser.Term.defaultOrOfNonempty,
  `Lean.Parser.Term.depArrow, `Lean.Parser.Term.do, `Lean.Parser.Term.doForward,
  `Lean.Parser.Term.dotIdent, `Lean.Parser.Term.doubleQuotedName, `Lean.Parser.Term.ensureExpectedType,
  `Lean.Parser.Term.ensureTypeOf, `Lean.Parser.Term.explicit, `Lean.Parser.Term.explicitUniv,
  `Lean.Parser.Term.forInMacro, `Lean.Parser.Term.forInMacro', `Lean.Parser.Term.forall,
  `Lean.Parser.Term.fun, `Lean.Parser.Term.have, `Lean.Parser.Term.haveI,
  `Lean.Parser.Term.hole, `Lean.Parser.Term.ident, `Lean.Parser.Term.inaccessible,
  `Lean.Parser.Term.inferInstanceAs, `Lean.Parser.Term.leftact, `Lean.Parser.Term.let,
  `Lean.Parser.Term.letI, `Lean.Parser.Term.let_delayed, `Lean.Parser.Term.let_fun,
  `Lean.Parser.Term.let_tmp, `Lean.Parser.Term.letrec, `Lean.Parser.Term.match,
  `Lean.Parser.Term.namedPattern, `Lean.Parser.Term.nestedAction, `Lean.Parser.Term.noErrorIfUnused,
  `Lean.Parser.Term.noImplicitLambda, `Lean.Parser.Term.nofun, `Lean.Parser.Term.noindex,
  `Lean.Parser.Term.nomatch, `Lean.Parser.Term.num, `Lean.Parser.Term.omission,
  `Lean.Parser.Term.open, `Lean.Parser.Term.paren, `Lean.Parser.Term.pipeCompletion,
  `Lean.Parser.Term.pipeProj, `Lean.Parser.Term.privateDecl, `Lean.Parser.Term.proj,
  `Lean.Parser.Term.prop, `Lean.Parser.Term.quotedName, `Lean.Parser.Term.rightact,
  `Lean.Parser.Term.scientific, `Lean.Parser.Term.set_option, `Lean.Parser.Term.show,
  `Lean.Parser.Term.sorry, `Lean.Parser.Term.sort, `Lean.Parser.Term.stateRefT,
  `Lean.Parser.Term.str, `Lean.Parser.Term.structInst, `Lean.Parser.Term.structInstDefault,
  `Lean.Parser.Term.subst, `Lean.Parser.Term.suffices, `Lean.Parser.Term.syntheticHole,
  `Lean.Parser.Term.termFor, `Lean.Parser.Term.termReturn, `Lean.Parser.Term.termTry,
  `Lean.Parser.Term.termUnless, `Lean.Parser.Term.tuple, `Lean.Parser.Term.type,
  `Lean.Parser.Term.typeAscription, `Lean.Parser.Term.unop,
  `Lean.calc, `Lean.modCast,
  `Lean.«termSatisfies_binder_pred%__», `Lean.«term_Matches_|»,
  `Lean.«term∀__,_», `Lean.«term∃__,_»,
  `List.«term_<+:_», `List.«term_<:+:_», `List.«term_<:+_»,
  `Std.Legacy.Range.«term[:_:_]», `Std.Legacy.Range.«term[:_]»,
  `Std.Legacy.Range.«term[_:_:_]», `Std.Legacy.Range.«term[_:_]»,
  `Std.«term*...*», `Std.«term*...<_», `Std.«term*...=_», `Std.«term*..._»,
  `Std.«term_...*», `Std.«term_...<_», `Std.«term_...=_», `Std.«term_..._»,
  `Std.«term_<...*», `Std.«term_<...<_», `Std.«term_<...=_», `Std.«term_<..._»,
  `Vector.«term#v[_,]»,
  `boolIfThenElse, `coeFunNotation, `coeNotation, `coeSortNotation, `rawNatLit,
  `term!_, `termDepIfThenElse, `termIfLet, `termIfThenElse, `termMax_prec, `termS!_,
  `termWithout_expected_type_,
  `«term#[_,]», `«term%[_|_]», `«term-__1», `«term-_», `«termExists_,_», `«term[_]»,
  `«term_!=_», `«term_$__», `«term_%_», `«term_&&&_», `«term_&&_», `«term_*>_»,
  `«term_*__1», `«term_*_», `«term_++_», `«term_+__1», `«term_+_», `«term_-__1»,
  `«term_-_», `«term_/_», `«term_::_», `«term_<$>_», `«term_<&&>_», `«term_<&>_»,
  `«term_<*>_», `«term_<*_», `«term_<->_», `«term_<<<_», `«term_<=<_», `«term_<=_»,
  `«term_<__1», `«term_<_», `«term_<|>_», `«term_<|_», `«term_<||>_», `«term_=<<_»,
  `«term_==_», `«term_=__1», `«term_=_», `«term_>=>_», `«term_>=_», `«term_>>=_»,
  `«term_>>>_», `«term_>>_», `«term_>__1», `«term_>_», `«term_\_», `«term_^^^_»,
  `«term_^_», `«term__[_]'_», `«term__[_]_!», `«term__[_]_?», `«term__[_]»,
  `«term_|>_», `«term_||_», `«term_|||_», `«term_×'__1», `«term_×'_», `«term_×__1»,
  `«term_×_», `«term_•_», `«term_⁻¹», `«term_↔_», `«term_∈_», `«term_∉_»,
  `«term_∘_», `«term_∣__1», `«term_∣_», `«term_∧_», `«term_∨_», `«term_∩_»,
  `«term_∪_», `«term_≈_», `«term_≍_», `«term_≠__1», `«term_≠_», `«term_≤__1»,
  `«term_≤_», `«term_≥__1», `«term_≥_», `«term_≰_», `«term_≱_», `«term_⊂_»,
  `«term_⊃_», `«term_⊆_», `«term_⊇_», `«term_⊕'_», `«term_⊕_»,
  `«term{_:_//_}», `«term{_}», `«term{}», `«term~~~_», `«term¬_»,
  `«termΣ'_,_», `«termΣ_,_», `«term‹_›», `«term∃_,_», `«term∅»,
  `ToN.Engine.termTon!
]

def allowedDoElemKinds : NameSet := mkNameSet [
  `Lean.Parser.Term.doBreak, `Lean.Parser.Term.doContinue, `Lean.Parser.Term.doExpr,
  `Lean.Parser.Term.doFor, `Lean.Parser.Term.doHave, `Lean.Parser.Term.doIf,
  `Lean.Parser.Term.doLet, `Lean.Parser.Term.doLetArrow, `Lean.Parser.Term.doLetElse,
  `Lean.Parser.Term.doLetRec, `Lean.Parser.Term.doMatch, `Lean.Parser.Term.doNested,
  `Lean.Parser.Term.doReassign, `Lean.Parser.Term.doReassignArrow, `Lean.Parser.Term.doRepeat,
  `Lean.Parser.Term.doRepeatUntil, `Lean.Parser.Term.doReturn, `Lean.Parser.Term.doTry,
  `Lean.Parser.Term.doUnless, `Lean.Parser.Term.doWhile
]

def allowedTacticKinds : NameSet := mkNameSet [
  `Array.tacticArray_get_dec, `Array.tacticArray_mem_dec,
  `DerivingHelpers.tacticDeriving_ReflEq_tactic,
  `Lean.Elab.Tactic.Ext.applyExtTheorem, `Lean.Elab.Tactic.Ext.ext,
  `Lean.Elab.Tactic.Ext.tacticExt1___,
  `Lean.Parser.Tactic.Conv.conv, `Lean.Parser.Tactic.Conv.convTactic,
  `Lean.Parser.Tactic.acNf0, `Lean.Parser.Tactic.acRfl,
  `Lean.Parser.Tactic.allGoals, `Lean.Parser.Tactic.anyGoals,
  `Lean.Parser.Tactic.apply, `Lean.Parser.Tactic.apply?,
  `Lean.Parser.Tactic.applyAssumption, `Lean.Parser.Tactic.applyRfl,
  `Lean.Parser.Tactic.applyRules, `Lean.Parser.Tactic.as_aux_lemma,
  `Lean.Parser.Tactic.assumption, `Lean.Parser.Tactic.case,
  `Lean.Parser.Tactic.case', `Lean.Parser.Tactic.cases,
  `Lean.Parser.Tactic.cbv, `Lean.Parser.Tactic.change,
  `Lean.Parser.Tactic.classical, `Lean.Parser.Tactic.clear,
  `Lean.Parser.Tactic.clearValue, `Lean.Parser.Tactic.congr,
  `Lean.Parser.Tactic.constructor, `Lean.Parser.Tactic.contradiction,
  `Lean.Parser.Tactic.cutsat, `Lean.Parser.Tactic.decide,
  `Lean.Parser.Tactic.decide_cbv, `Lean.Parser.Tactic.delta,
  `Lean.Parser.Tactic.done, `Lean.Parser.Tactic.dsimp,
  `Lean.Parser.Tactic.dsimpAutoUnfold, `Lean.Parser.Tactic.eqRefl,
  `Lean.Parser.Tactic.exact, `Lean.Parser.Tactic.exact?,
  `Lean.Parser.Tactic.exposeNames, `Lean.Parser.Tactic.extractLets,
  `Lean.Parser.Tactic.fail, `Lean.Parser.Tactic.failIfSuccess,
  `Lean.Parser.Tactic.falseOrByContra, `Lean.Parser.Tactic.first,
  `Lean.Parser.Tactic.focus, `Lean.Parser.Tactic.funCases,
  `Lean.Parser.Tactic.funInduction, `Lean.Parser.Tactic.generalize,
  `Lean.Parser.Tactic.grind, `Lean.Parser.Tactic.grind_linarith,
  `Lean.Parser.Tactic.grind_order, `Lean.Parser.Tactic.grobner,
  `Lean.Parser.Tactic.impossible, `Lean.Parser.Tactic.induction,
  `Lean.Parser.Tactic.injection, `Lean.Parser.Tactic.injections,
  `Lean.Parser.Tactic.intro, `Lean.Parser.Tactic.introMatch,
  `Lean.Parser.Tactic.intros, `Lean.Parser.Tactic.left,
  `Lean.Parser.Tactic.letToHave, `Lean.Parser.Tactic.letrec,
  `Lean.Parser.Tactic.lia, `Lean.Parser.Tactic.liftLets,
  `Lean.Parser.Tactic.massumptionMacro, `Lean.Parser.Tactic.match,
  `Lean.Parser.Tactic.mcasesMacro, `Lean.Parser.Tactic.mclearMacro,
  `Lean.Parser.Tactic.mconstructorMacro, `Lean.Parser.Tactic.mexactMacro,
  `Lean.Parser.Tactic.mexfalsoMacro, `Lean.Parser.Tactic.mexistsMacro,
  `Lean.Parser.Tactic.mframeMacro, `Lean.Parser.Tactic.mhaveMacro,
  `Lean.Parser.Tactic.mintroMacro, `Lean.Parser.Tactic.mleaveMacro,
  `Lean.Parser.Tactic.mleftMacro, `Lean.Parser.Tactic.mpureIntroMacro,
  `Lean.Parser.Tactic.mpureMacro, `Lean.Parser.Tactic.mrefineMacro,
  `Lean.Parser.Tactic.mrenameIMacro, `Lean.Parser.Tactic.mreplaceMacro,
  `Lean.Parser.Tactic.mrevertMacro, `Lean.Parser.Tactic.mrightMacro,
  `Lean.Parser.Tactic.mspecMacro, `Lean.Parser.Tactic.mspecializeMacro,
  `Lean.Parser.Tactic.mspecializePureMacro, `Lean.Parser.Tactic.mstartMacro,
  `Lean.Parser.Tactic.mstopMacro, `Lean.Parser.Tactic.mvcgenMacro,
  `Lean.Parser.Tactic.nestedTactic, `Lean.Parser.Tactic.normCast0,
  `Lean.Parser.Tactic.obtain, `Lean.Parser.Tactic.omega,
  `Lean.Parser.Tactic.open, `Lean.Parser.Tactic.paren,
  `Lean.Parser.Tactic.pushCast, `Lean.Parser.Tactic.rcases,
  `Lean.Parser.Tactic.refine, `Lean.Parser.Tactic.refine',
  `Lean.Parser.Tactic.rename, `Lean.Parser.Tactic.renameI,
  `Lean.Parser.Tactic.repeat', `Lean.Parser.Tactic.repeat1',
  `Lean.Parser.Tactic.replace, `Lean.Parser.Tactic.revert,
  `Lean.Parser.Tactic.rewriteSeq, `Lean.Parser.Tactic.rewrites?,
  `Lean.Parser.Tactic.right, `Lean.Parser.Tactic.rintro,
  `Lean.Parser.Tactic.rotateLeft, `Lean.Parser.Tactic.rotateRight,
  `Lean.Parser.Tactic.rwSeq, `Lean.Parser.Tactic.set_option,
  `Lean.Parser.Tactic.show, `Lean.Parser.Tactic.showTerm,
  `Lean.Parser.Tactic.simp, `Lean.Parser.Tactic.simpAll,
  `Lean.Parser.Tactic.simpAllArith, `Lean.Parser.Tactic.simpAllArithBang,
  `Lean.Parser.Tactic.simpAllAutoUnfold, `Lean.Parser.Tactic.simpArith,
  `Lean.Parser.Tactic.simpArithBang, `Lean.Parser.Tactic.simpAutoUnfold,
  `Lean.Parser.Tactic.simpa, `Lean.Parser.Tactic.simpaUsingBang,
  `Lean.Parser.Tactic.skip, `Lean.Parser.Tactic.solveByElim,
  `Lean.Parser.Tactic.specialize, `Lean.Parser.Tactic.split,
  `Lean.Parser.Tactic.subst, `Lean.Parser.Tactic.substEqs,
  `Lean.Parser.Tactic.substVars, `Lean.Parser.Tactic.suggestions,
  `Lean.Parser.Tactic.sym, `Lean.Parser.Tactic.symm,
  `Lean.Parser.Tactic.symmSaturate, `Lean.Parser.Tactic.tacDepIfThenElse,
  `Lean.Parser.Tactic.tacIfThenElse, `Lean.Parser.Tactic.tacticAc_nf_,
  `Lean.Parser.Tactic.tacticAdmit, `Lean.Parser.Tactic.tacticAnd_intros,
  `Lean.Parser.Tactic.tacticApply_mod_cast_, `Lean.Parser.Tactic.tacticAssumption_mod_cast_,
  `Lean.Parser.Tactic.tacticBv_omega, `Lean.Parser.Tactic.tacticErw___,
  `Lean.Parser.Tactic.tacticExact_mod_cast_, `Lean.Parser.Tactic.tacticExfalso,
  `Lean.Parser.Tactic.tacticHave', `Lean.Parser.Tactic.tacticHaveI__,
  `Lean.Parser.Tactic.tacticHave__, `Lean.Parser.Tactic.tacticInfer_instance,
  `Lean.Parser.Tactic.tacticIterate____, `Lean.Parser.Tactic.tacticLet'__,
  `Lean.Parser.Tactic.tacticLetI__, `Lean.Parser.Tactic.tacticLet__,
  `Lean.Parser.Tactic.tacticNofun, `Lean.Parser.Tactic.tacticNorm_cast__,
  `Lean.Parser.Tactic.tacticRefine_lift'_, `Lean.Parser.Tactic.tacticRefine_lift_,
  `Lean.Parser.Tactic.tacticRepeat_, `Lean.Parser.Tactic.tacticRfl,
  `Lean.Parser.Tactic.tacticRfl', `Lean.Parser.Tactic.tacticRw_mod_cast___,
  `Lean.Parser.Tactic.tacticRwa__, `Lean.Parser.Tactic.tacticSimpa!_,
  `Lean.Parser.Tactic.tacticSimpa!__1, `Lean.Parser.Tactic.tacticSorry,
  `Lean.Parser.Tactic.tacticSuffices_, `Lean.Parser.Tactic.tacticTrivial,
  `Lean.Parser.Tactic.tacticTry_, `Lean.Parser.Tactic.tacticUnhygienic_,
  `Lean.Parser.Tactic.unfold, `Lean.Parser.Tactic.unknown,
  `Lean.Parser.Tactic.vcgenMacro, `Lean.Parser.Tactic.withImplicit,
  `Lean.Parser.Tactic.withReducible, `Lean.Parser.Tactic.withReducibleAndInstances,
  `Lean.Parser.Tactic.withUnfoldingAll, `Lean.Parser.Tactic.withUnfoldingNone,
  `Lean.Parser.Tactic.«tacticExists_,,», `Lean.Parser.Tactic.«tacticNext_=>_»,
  `Lean.Parser.Tactic.«tacticNomatch_,,», `Lean.Parser.Tactic.«tactic_<;>_»,
  `Lean.calcTactic, `Lean.cdot, `Lean.solveTactic,
  `List.tacticSizeOf_list_dec, `tacticClean_wf, `tacticDecreasing_tactic,
  `tacticDecreasing_trivial, `tacticDecreasing_trivial_pre_omega, `tacticDecreasing_with_,
  `tacticDeriving_LawfulEq_tactic, `tacticDeriving_LawfulEq_tactic_step,
  `tacticFunext___, `tacticGet_elem_tactic, `tacticGet_elem_tactic_extensible,
  `tacticGet_elem_tactic_trivial, `tacticSimp_wf, `«tacticBy_cases_:_»
]

def allowedConvKinds : NameSet := mkNameSet [
  `Lean.Parser.Tactic.Conv.allGoals, `Lean.Parser.Tactic.Conv.anyGoals,
  `Lean.Parser.Tactic.Conv.arg, `Lean.Parser.Tactic.Conv.case,
  `Lean.Parser.Tactic.Conv.case', `Lean.Parser.Tactic.Conv.cbv,
  `Lean.Parser.Tactic.Conv.change, `Lean.Parser.Tactic.Conv.clear,
  `Lean.Parser.Tactic.Conv.congr, `Lean.Parser.Tactic.Conv.convApply_,
  `Lean.Parser.Tactic.Conv.convArgs, `Lean.Parser.Tactic.Conv.convConvSeq,
  `Lean.Parser.Tactic.Conv.convDone, `Lean.Parser.Tactic.Conv.convErw__,
  `Lean.Parser.Tactic.Conv.convIntro___, `Lean.Parser.Tactic.Conv.convLeft,
  `Lean.Parser.Tactic.Conv.convRepeat_, `Lean.Parser.Tactic.Conv.convRfl,
  `Lean.Parser.Tactic.Conv.convRight, `Lean.Parser.Tactic.Conv.convRw__,
  `Lean.Parser.Tactic.Conv.convTry_, `Lean.Parser.Tactic.Conv.delta,
  `Lean.Parser.Tactic.Conv.dsimp, `Lean.Parser.Tactic.Conv.enter,
  `Lean.Parser.Tactic.Conv.ext, `Lean.Parser.Tactic.Conv.extractLets,
  `Lean.Parser.Tactic.Conv.failIfSuccess, `Lean.Parser.Tactic.Conv.first,
  `Lean.Parser.Tactic.Conv.focus, `Lean.Parser.Tactic.Conv.fun,
  `Lean.Parser.Tactic.Conv.letToHave, `Lean.Parser.Tactic.Conv.lhs,
  `Lean.Parser.Tactic.Conv.liftLets, `Lean.Parser.Tactic.Conv.nestedConv,
  `Lean.Parser.Tactic.Conv.nestedTactic, `Lean.Parser.Tactic.Conv.nestedTacticCore,
  `Lean.Parser.Tactic.Conv.normCast, `Lean.Parser.Tactic.Conv.paren,
  `Lean.Parser.Tactic.Conv.pattern, `Lean.Parser.Tactic.Conv.reduce,
  `Lean.Parser.Tactic.Conv.rewrite, `Lean.Parser.Tactic.Conv.rhs,
  `Lean.Parser.Tactic.Conv.simp, `Lean.Parser.Tactic.Conv.simpMatch,
  `Lean.Parser.Tactic.Conv.skip, `Lean.Parser.Tactic.Conv.unfold,
  `Lean.Parser.Tactic.Conv.whnf, `Lean.Parser.Tactic.Conv.zeta,
  `Lean.Parser.Tactic.Conv.«convNext__=>_», `Lean.Parser.Tactic.Conv.«conv_<;>_»,
  `Lean.Parser.Tactic.Conv.«conv·_», `Lean.convCalc_
]

def allowedGrindKinds : NameSet := mkNameSet [
  `Lean.Parser.Tactic.Grind.ac, `Lean.Parser.Tactic.Grind.allGoals,
  `Lean.Parser.Tactic.Grind.anyGoals, `Lean.Parser.Tactic.Grind.cases,
  `Lean.Parser.Tactic.Grind.casesNext, `Lean.Parser.Tactic.Grind.case,
  `Lean.Parser.Tactic.Grind.done, `Lean.Parser.Tactic.Grind.exposeNames,
  `Lean.Parser.Tactic.Grind.fail, `Lean.Parser.Tactic.Grind.failIfSuccess,
  `Lean.Parser.Tactic.Grind.finish, `Lean.Parser.Tactic.Grind.first,
  `Lean.Parser.Tactic.Grind.focus, `Lean.Parser.Tactic.Grind.grindExact_,
  `Lean.Parser.Tactic.Grind.grindRepeat_, `Lean.Parser.Tactic.Grind.grindTry_,
  `Lean.Parser.Tactic.Grind.have, `Lean.Parser.Tactic.Grind.haveSilent,
  `Lean.Parser.Tactic.Grind.instantiate, `Lean.Parser.Tactic.Grind.lia,
  `Lean.Parser.Tactic.Grind.linarith, `Lean.Parser.Tactic.Grind.mbtc,
  `Lean.Parser.Tactic.Grind.nestedTacticCore, `Lean.Parser.Tactic.Grind.next,
  `Lean.Parser.Tactic.Grind.paren, `Lean.Parser.Tactic.Grind.renameI,
  `Lean.Parser.Tactic.Grind.ring, `Lean.Parser.Tactic.Grind.setConfig,
  `Lean.Parser.Tactic.Grind.showAsserted, `Lean.Parser.Tactic.Grind.showCases,
  `Lean.Parser.Tactic.Grind.showEqcs, `Lean.Parser.Tactic.Grind.showFalse,
  `Lean.Parser.Tactic.Grind.showGoals, `Lean.Parser.Tactic.Grind.showLocalThms,
  `Lean.Parser.Tactic.Grind.showState, `Lean.Parser.Tactic.Grind.showTerm,
  `Lean.Parser.Tactic.Grind.showTrue, `Lean.Parser.Tactic.Grind.skip,
  `Lean.Parser.Tactic.Grind.symApply, `Lean.Parser.Tactic.Grind.symByContra,
  `Lean.Parser.Tactic.Grind.symCbv, `Lean.Parser.Tactic.Grind.symDSimp,
  `Lean.Parser.Tactic.Grind.symInternalize, `Lean.Parser.Tactic.Grind.symInternalizeAll,
  `Lean.Parser.Tactic.Grind.symIntro, `Lean.Parser.Tactic.Grind.symIntroLight,
  `Lean.Parser.Tactic.Grind.symIntros, `Lean.Parser.Tactic.Grind.symIntrosLight,
  `Lean.Parser.Tactic.Grind.symRw, `Lean.Parser.Tactic.Grind.symSimp,
  `Lean.Parser.Tactic.Grind.use, `Lean.Parser.Tactic.Grind.«grind_<;>_»,
  `Lean.Parser.Tactic.Grind.«grind·_»
]

def catContainsKind (cats : Lean.Parser.ParserCategories) (catName kind : Name) : Bool :=
  match cats.find? catName with
  | some cat => (cat.kinds.find? kind).isSome
  | none => false

def isPathUnsafeComp (s : String) : Bool :=
  s.isEmpty || s == "." || s == ".." || hasSubstr s "/" || hasSubstr s "\\"

def isAllowlistedSysrootOrTonImport (modName : Name) : Bool :=
  modName == `Kernel ||
  modName == `ToN ||
  ((`ToN).isPrefixOf modName && modName != `ToN.TonCli && !(`ToN.TonCli).isPrefixOf modName) ||
  modName == `Init.Core ||
  modName == `Init.Prelude ||
  modName == `Init.Logic ||
  modName == `Init.Classical ||
  modName == `Init.Data ||
  (`Init.Data).isPrefixOf modName

def isExplicitlyBlockedImport (modName : Name) : Bool :=
  let root := modName.getRoot
  modName.isAnonymous ||
  root == `Lean || root == `Std || root == `Lake ||
  root == `LeanChecker || root == `LeanIR || root == `Leanc || root == `LakeMain ||
  root == `Init ||
  modName == `TonCli || (`TonCli).isPrefixOf modName ||
  modName == `ToN.TonCli || (`ToN.TonCli).isPrefixOf modName

def isAllowedImportName (sysrootLibDir : System.FilePath) (modName : Name) : IO Bool := do
  if modName.isAnonymous then
    return false
  for comp in modName.components do
    if isPathUnsafeComp comp.toString then
      return false
  if isAllowlistedSysrootOrTonImport modName then
    return true
  if isExplicitlyBlockedImport modName then
    return false
  let oleanPath := Lean.modToFilePath sysrootLibDir modName "olean"
  if ← oleanPath.pathExists then
    return false
  let dirPath := modName.components.foldl (fun p c => p / c.toString) sysrootLibDir
  if ← dirPath.pathExists then
    return false
  return true

def validateImportStx? (sysrootLibDir : System.FilePath) (imp : Syntax) : IO (Option String) := do
  if imp.getKind != ``Lean.Parser.Module.import then
    return some s!"Unexpected import syntax '{imp.getKind}'"
  if syntaxContainsKind imp ``Lean.Parser.Module.public then
    return some "Public imports ('public import') are forbidden in user files"
  if syntaxContainsKind imp ``Lean.Parser.Module.meta then
    return some "Meta imports ('meta import') are forbidden in user files"
  if syntaxContainsKind imp ``Lean.Parser.Module.all then
    return some "All-scope imports ('import all') are forbidden in user files"
  for arg in imp.getArgs do
    match arg with
    | .node _ `null sub =>
      if !sub.isEmpty then
        return some "Import modifiers are forbidden in user files"
    | .ident _ _ _ _ => pure ()
    | .atom _ _ => pure ()
    | .node _ k _ => return some s!"Unexpected import modifier '{k}'"
    | _ => pure ()
  let modName? := imp.getArgs.findSome? fun arg =>
    match arg with
    | .ident _ _ val _ => some val
    | _ => none
  match modName? with
  | none => return some "Malformed import statement: missing module name"
  | some modName =>
    if ← isAllowedImportName sysrootLibDir modName then
      return none
    else
      return some s!"Import '{modName}' is forbidden in user files"

def validateHeader? (sysrootLibDir : System.FilePath) (header : Syntax) : IO (Option String) := do
  if header.getKind != ``Lean.Parser.Module.header then
    return some s!"Unexpected header syntax '{header.getKind}'"
  if syntaxContainsKind header ``Lean.Parser.Module.moduleTk then
    return some "Module headers ('module') are forbidden in user files"
  if syntaxContainsKind header ``Lean.Parser.Module.public then
    return some "Public imports ('public import') are forbidden in user files"
  if syntaxContainsKind header ``Lean.Parser.Module.meta then
    return some "Meta imports ('meta import') are forbidden in user files"
  if syntaxContainsKind header ``Lean.Parser.Module.all then
    return some "All-scope imports ('import all') are forbidden in user files"
  let args := header.getArgs
  if args.size < 3 then
    return some "Malformed module header"
  for imp in args[2]!.getArgs do
    if let some err ← validateImportStx? sysrootLibDir imp then
      return some err
  return none

def validateSetOption? (stx : Syntax) : Option String :=
  if stx.getNumArgs < 2 then
    some "Malformed set_option syntax"
  else
    match stx.getArg 1 with
    | .ident _ _ optName _ =>
      if isAllowedOptionName optName then none
      else some s!"Option 'set_option {optName}' is forbidden in user files"
    | _ => some "Malformed set_option option name"

partial def validateSubSyntax? (parserCats : Lean.Parser.ParserCategories) (stx : Syntax) : Option String :=
  match stx with
  | .node _ kind args =>
    if kind == Lean.strLitKind then
      none
    else if kind == ``Lean.Parser.Term.attrInstance then
      if stx.getNumArgs < 2 then
        some s!"Unexpected attribute syntax node '{kind}'"
      else
        let attrNode := stx.getArg 1
        let akind := attrNode.getKind
        if !allowedAttrKinds.contains akind then
          some s!"Attribute kind '{akind}' is forbidden in user files"
        else if akind == ``Lean.Parser.Attr.simple then
          if attrNode.getNumArgs < 1 then
            some "Malformed simple attribute"
          else
            match attrNode.getArg 0 with
            | .ident _ _ attrName _ =>
              if !allowedSimpleAttrNames.contains attrName then
                some s!"Attribute '@[{attrName}]' is forbidden in user files"
              else
                attrNode.getArgs.findSome? (validateSubSyntax? parserCats)
            | _ => some "Malformed simple attribute name"
        else
          attrNode.getArgs.findSome? (validateSubSyntax? parserCats)
    else if kind == ``Lean.Parser.Term.set_option || kind == ``Lean.Parser.Tactic.set_option then
      match validateSetOption? stx with
      | some err => some err
      | none => args.findSome? (validateSubSyntax? parserCats)
    else if kind == ``Lean.Parser.Command.sectionHeader then
      if syntaxHasAtom stx "meta" || syntaxHasAtom stx "public" then
        some "Meta/public section modifiers are forbidden in user files"
      else
        args.findSome? (validateSubSyntax? parserCats)
    else if kind == ``Lean.Parser.Command.public ||
            (kind == ``Lean.Parser.Command.visibility && syntaxHasAtom stx "public") then
      some "Public visibility modifier is forbidden in user files"
    else if forbiddenSubKinds.contains kind ||
            kind.toString.endsWith ".quot" ||
            kind.toString.startsWith "Lean.Server.Test." then
      some s!"Syntax construct '{kind}' is forbidden in user files"
    else if (catContainsKind parserCats `term kind && !allowedTermKinds.contains kind) ||
            (catContainsKind parserCats `tactic kind && !allowedTacticKinds.contains kind) ||
            (catContainsKind parserCats `doElem kind && !allowedDoElemKinds.contains kind) ||
            (catContainsKind parserCats `conv kind && !allowedConvKinds.contains kind) ||
            (catContainsKind parserCats `grind kind && !allowedGrindKinds.contains kind) ||
            catContainsKind parserCats `json kind then
      some s!"Syntax construct '{kind}' is not in the TonCli allowlist"
    else
      args.findSome? (validateSubSyntax? parserCats)
  | _ => none

partial def validateCommandSyntax? (parserCats : Lean.Parser.ParserCategories) (stx : Syntax) : Option String :=
  match stx with
  | .node _ kind args =>
    if kind == `choice then
      if args.isEmpty then some "Empty choice syntax"
      else args.findSome? (validateCommandSyntax? parserCats)
    else if !allowedCommandKinds.contains kind then
      some s!"Command '{kind}' is forbidden in user files"
    else if kind == ``Lean.Parser.Command.in then
      if args.size < 3 then some "Malformed 'in' command"
      else
        match validateCommandSyntax? parserCats args[0]! with
        | some err => some err
        | none => validateCommandSyntax? parserCats args[2]!
    else if kind == ``Lean.Parser.Command.withWeakNamespace then
      if args.size < 3 then some "Malformed 'with_weak_namespace' command"
      else validateCommandSyntax? parserCats args[2]!
    else if kind == ``Lean.Parser.Command.mutual then
      if args.size < 2 then some "Malformed 'mutual' command"
      else args[1]!.getArgs.findSome? (validateCommandSyntax? parserCats)
    else if kind == ``Lean.Parser.Command.set_option then
      match validateSetOption? stx with
      | some err => some err
      | none => validateSubSyntax? parserCats stx
    else
      validateSubSyntax? parserCats stx
  | _ => some "Unexpected non-node command syntax"

def msgLogToDiagnostics (fileName : String) (log : MessageLog) : IO (Array Diagnostic) := do
  let mut out := #[]
  for m in log.toArray do
    if m.severity == .error || m.severity == .warning then
      let sev := match m.severity with | .error => "error" | .warning => "warning" | .information => "information"
      let txt ← m.data.toString
      out := out.push {
        fileName := fileName
        line := m.pos.line
        column := m.pos.column
        severity := sev
        message := trimWS txt
      }
  pure out

initialize cstSysrootRef : IO.Ref (Option System.FilePath) ← IO.mkRef none

def ensureSearchPathInitialized : IO System.FilePath := do
  match ← cstSysrootRef.get with
  | some sysroot => pure sysroot
  | none =>
    let sysroot ← Lean.findSysroot
    Lean.initSearchPath sysroot
    cstSysrootRef.set (some sysroot)
    pure sysroot

def precheckUserCST (displayFile : String) (source : String) : IO (Except (String × Array Diagnostic) Unit) := do
  let sysroot ← ensureSearchPathInitialized
  let sysrootLibDir := sysroot / "lib" / "lean"
  unsafe Lean.enableInitializersExecution
  let inputCtx := Lean.Parser.mkInputContext source displayFile
  let (header, parserState, headerMsgs) ← Lean.Parser.parseHeader inputCtx
  let headerDiags ← msgLogToDiagnostics displayFile headerMsgs
  if headerMsgs.hasErrors || !headerDiags.isEmpty then
    let msg := if headerDiags.isEmpty then "Header parse error" else joinWith "\n" (headerDiags.map fmtDiag)
    let diags := if headerDiags.isEmpty then #[{ fileName := displayFile, line := 1, column := 0, severity := "error", message := msg }] else headerDiags
    return Except.error (msg, diags)
  if let some reason ← validateHeader? sysrootLibDir header.raw then
    let (ln, col) := match header.raw.getPos? with
      | some p =>
        let pos := inputCtx.fileMap.toPosition p
        (pos.line, pos.column)
      | none => (1, 0)
    let diag : Diagnostic := {
      fileName := displayFile
      line := ln
      column := col
      severity := "error"
      message := reason
    }
    return Except.error (fmtDiag diag, #[diag])
  let opts := Lean.warningAsError.set {} true
  let (env, procMsgs) ← Lean.Elab.processHeader header opts headerMsgs inputCtx
  let procDiags ← msgLogToDiagnostics displayFile procMsgs
  if procMsgs.hasErrors || !procDiags.isEmpty then
    let msg := if procDiags.isEmpty then "Header processing error" else joinWith "\n" (procDiags.map fmtDiag)
    let diags := if procDiags.isEmpty then #[{ fileName := displayFile, line := 1, column := 0, severity := "error", message := msg }] else procDiags
    return Except.error (msg, diags)
  let parserCats := (Lean.Parser.parserExtension.getState env).categories
  let pmctx : Lean.Parser.ParserModuleContext := { env := env, options := opts }
  let mut mps := parserState
  let mut parseMsgs := procMsgs
  let mut stalled := false
  repeat
    let prevByte := mps.pos.byteIdx
    let (stx, nextMps, nextMsgs) := Lean.Parser.parseCommand inputCtx pmctx mps parseMsgs
    mps := nextMps
    parseMsgs := nextMsgs
    if stx.isOfKind ``Lean.Parser.Command.eoi then
      break
    if let some reason := validateCommandSyntax? parserCats stx then
      let (ln, col) := match stx.getPos? with
        | some p =>
          let pos := inputCtx.fileMap.toPosition p
          (pos.line, pos.column)
        | none => (0, 0)
      let diag : Diagnostic := {
        fileName := displayFile
        line := ln
        column := col
        severity := "error"
        message := reason
      }
      return Except.error (fmtDiag diag, #[diag])
    if mps.pos.byteIdx == prevByte then
      stalled := true
      break
  let parseDiags ← msgLogToDiagnostics displayFile parseMsgs
  if stalled || parseMsgs.hasErrors || !parseDiags.isEmpty then
    let msg := if parseDiags.isEmpty then "Syntax parse error" else joinWith "\n" (parseDiags.map fmtDiag)
    let diags := if parseDiags.isEmpty then #[{ fileName := displayFile, line := 1, column := 0, severity := "error", message := msg }] else parseDiags
    return Except.error (msg, diags)
  pure (Except.ok ())

def emitWorkerErr (msg : String) (diags : Array Diagnostic := #[]) : IO UInt32 := do
  let j := Json.mkObj [
    ("ok", Json.bool false),
    ("error", Json.str msg),
    ("diagnostics", Json.arr (diags.map diagToJson))
  ]
  IO.println j.compress
  pure 1

def runAuditWorker (filePath : String) (allowStandardAxioms : Bool) (kernelMode : Bool) : IO UInt32 := do
  try
    unsafe Lean.enableInitializersExecution
    let sysroot ← Lean.findSysroot
    let sysrootLibDir := sysroot / "lib" / "lean"
    Lean.initSearchPath sysroot
    let source ← IO.FS.readFile (System.FilePath.mk filePath)
    let (_, res) ← IO.FS.withIsolatedStreams (isolateStderr := true) do
      let inputCtx := Lean.Parser.mkInputContext source filePath
      let (header, parserState, headerMsgs) ← Lean.Parser.parseHeader inputCtx
      let headerDiags ← msgLogToDiagnostics filePath headerMsgs
      if headerMsgs.hasErrors || !headerDiags.isEmpty then
        pure (Except.error (joinWith "\n" (headerDiags.map fmtDiag), headerDiags))
      else
        let headerValidationErr? ←
          if kernelMode then pure none else validateHeader? sysrootLibDir header.raw
        if let some reason := headerValidationErr? then
          let (ln, col) := match header.raw.getPos? with
            | some p =>
              let pos := inputCtx.fileMap.toPosition p
              (pos.line, pos.column)
            | none => (1, 0)
          let diag : Diagnostic := {
            fileName := filePath, line := ln, column := col, severity := "error", message := reason
          }
          pure (Except.error (fmtDiag diag, #[diag]))
        else
        let opts := Lean.warningAsError.set {} true
        let (env, procMsgs) ← Lean.Elab.processHeader header opts headerMsgs inputCtx
        let procDiags ← msgLogToDiagnostics filePath procMsgs
        if procMsgs.hasErrors || !procDiags.isEmpty then
          pure (Except.error (joinWith "\n" (procDiags.map fmtDiag), procDiags))
        else
          let parserCats := (Lean.Parser.parserExtension.getState env).categories
          let pmctx : Lean.Parser.ParserModuleContext := { env := env, options := opts }
          let mut mps := parserState
          let mut parseMsgs := procMsgs
          let mut edits : Array AuditEdit := #[]
          let mut forbiddenErr : Option (String × Array Diagnostic) := none
          let mut stalled := false
          repeat
            let prevByte := mps.pos.byteIdx
            let (stx, nextMps, nextMsgs) := Lean.Parser.parseCommand inputCtx pmctx mps parseMsgs
            mps := nextMps
            parseMsgs := nextMsgs
            if stx.isOfKind ``Lean.Parser.Command.eoi then
              break
            if !kernelMode then
              if let some reason := validateCommandSyntax? parserCats stx then
                let (ln, col) := match stx.getPos? with
                  | some p =>
                    let pos := inputCtx.fileMap.toPosition p
                    (pos.line, pos.column)
                  | none => (0, 0)
                let diag : Diagnostic := {
                  fileName := filePath
                  line := ln
                  column := col
                  severity := "error"
                  message := reason
                }
                forbiddenErr := some (fmtDiag diag, #[diag])
                break
            edits := collectAuditEdits (!kernelMode) stx edits
            if mps.pos.byteIdx == prevByte then
              stalled := true
              break
          if let some err := forbiddenErr then
            pure (Except.error err)
          else
          let parseDiags ← msgLogToDiagnostics filePath parseMsgs
          if !kernelMode && (stalled || parseMsgs.hasErrors || !parseDiags.isEmpty) then
            let msg := if parseDiags.isEmpty then "Syntax parse error" else joinWith "\n" (parseDiags.map fmtDiag)
            let diags := if parseDiags.isEmpty then #[{ fileName := filePath, line := 1, column := 0, severity := "error", message := msg }] else parseDiags
            pure (Except.error (msg, diags))
          else
          let (finalInputCtx, fst) ←
            if edits.isEmpty then
              let st ← Lean.Elab.IO.processCommands inputCtx parserState (Lean.Elab.Command.mkState env procMsgs opts)
              pure (inputCtx, st)
            else
              let rewritten := applyAuditEdits source edits
              let rwCtx := Lean.Parser.mkInputContext rewritten filePath
              let (_, rwPs, rwHdrMsgs) ← Lean.Parser.parseHeader rwCtx
              let rwOpts := (opts.setBool `linter.defProp false).setBool `linter.missingDocs false
              let st ← Lean.Elab.IO.processCommands rwCtx rwPs (Lean.Elab.Command.mkState env rwHdrMsgs rwOpts)
              pure (rwCtx, st)
          let cmdDiags ← msgLogToDiagnostics filePath fst.commandState.messages
          if fst.commandState.messages.hasErrors || !cmdDiags.isEmpty then
            pure (Except.error (joinWith "\n" (cmdDiags.map fmtDiag), cmdDiags))
          else
            let finalEnv := fst.commandState.env
            let kenv := finalEnv.checked.get
            let stage2Decls : Array (Name × ConstantInfo) :=
              kenv.constants.foldStage2 (fun acc n ci => acc.push (n, ci)) #[]
            let sortedDecls := stage2Decls.qsort (fun a b => a.1.toString < b.1.toString)
            let mut violations : Array String := #[]
            let mut observedAxioms : Array String := #[]
            for (name, cinfo) in sortedDecls do
              if cinfo.isUnsafe then
                violations := violations.push s!"Unsafe declaration '{name}' is forbidden"
              match cinfo with
              | .axiomInfo _ =>
                violations := violations.push s!"Custom axiom declaration '{name}' is forbidden"
              | .opaqueInfo _ =>
                violations := violations.push s!"Opaque declaration '{name}' is forbidden"
              | _ => pure ()
              if (Lean.getExternAttrData? finalEnv name).isSome then
                violations := violations.push s!"External declaration '@[extern]' on '{name}' is forbidden"
              if (Lean.Compiler.getImplementedBy? finalEnv name).isSome then
                violations := violations.push s!"Implemented-by override '@[implemented_by]' on '{name}' is forbidden"
              let (axs, _) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO
                { fileName := filePath, fileMap := finalInputCtx.fileMap }
                { env := finalEnv }
              for ax in axs do
                if forbiddenAxioms.contains ax then
                  violations := violations.push s!"Forbidden axiom '{ax}' used by '{name}'"
              if kernelMode then
                if isToNElabName name then
                  for ax in axs do
                    if !forbiddenAxioms.contains ax && !standardAxioms.contains ax then
                      violations := violations.push s!"Non-standard axiom '{ax}' used by ToN.Elab constant '{name}'"
                else
                  let isAutoInjEq :=
                    name.getString! == "injEq" &&
                    match kenv.constants.find? name.getPrefix with
                    | some (.ctorInfo _) => true
                    | _ => false
                  if isAutoInjEq then
                    for ax in axs do
                      if ax != ``propext then
                        violations := violations.push s!"Unexpected axiom '{ax}' in constructor injEq theorem '{name}'"
                  else
                    for ax in axs do
                      violations := violations.push s!"Non-zero axiom '{ax}' used by kernel mathematical constant '{name}'"
              else if allowStandardAxioms then
                for ax in axs do
                  if !forbiddenAxioms.contains ax then
                    if standardAxioms.contains ax then
                      observedAxioms := observedAxioms.push ax.toString
                    else
                      violations := violations.push s!"Disallowed non-standard axiom '{ax}' used by '{name}'"
              else
                for ax in axs do
                  if !forbiddenAxioms.contains ax then
                    violations := violations.push s!"Disallowed axiom '{ax}' used by '{name}' (strict 0-axiom mode)"
            if !violations.isEmpty then
              let vDiags := violations.map fun v =>
                { fileName := filePath, line := 0, column := 0, severity := "error", message := v }
              pure (Except.error (joinWith "\n" violations, vDiags))
            else
              pure (Except.ok (sortedDecls.size, dedupSortedStrings observedAxioms))
    match res with
    | .ok (count, axioms) =>
      let j := Json.mkObj [
        ("ok", Json.bool true),
        ("constants", Json.num count),
        ("axioms", Json.arr (axioms.map Json.str))
      ]
      IO.println j.compress
      pure 0
    | .error (msg, diags) =>
      emitWorkerErr msg diags
  catch e =>
    emitWorkerErr e.toString

structure Stage2Result where
  ok : Bool
  constants : Nat
  axioms : Array String
  diagnostics : Array Diagnostic
  errorText : String

def runStage2Worker (stagedFilePath : System.FilePath) (displayFile : String)
    (allowStandardAxioms : Bool) (kernelMode : Bool) : IO Stage2Result := do
  let appPath ← IO.appPath
  let mut args : Array String := #["--audit-worker"]
  if allowStandardAxioms then args := args.push "--allow-standard-axioms"
  if kernelMode then args := args.push "--kernel-mode"
  args := args.push "--"
  args := args.push stagedFilePath.toString
  let out ← IO.Process.output { cmd := appPath.toString, args := args }
  let raw := trimWS out.stdout
  match Json.parse raw with
  | .ok j =>
    let ok := match j.getObjValAs? Bool "ok" with | .ok b => b | .error _ => false
    if ok && out.exitCode == 0 then
      let count := match j.getObjValAs? Nat "constants" with | .ok n => n | .error _ => 0
      let axs := match j.getObjValAs? (Array String) "axioms" with | .ok a => a | .error _ => #[]
      pure { ok := true, constants := count, axioms := axs, diagnostics := #[], errorText := "" }
    else
      let errMsg := match j.getObjValAs? String "error" with
        | .ok s => s
        | .error _ => if raw.isEmpty then trimWS out.stderr else raw
      let diags := match j.getObjVal? "diagnostics" with
        | .ok (.arr arr) =>
          arr.filterMap fun item =>
            let msg := match item.getObjValAs? String "message" with | .ok s => s | .error _ => ""
            if msg.isEmpty then none
            else
              let sev := match item.getObjValAs? String "severity" with | .ok s => s | .error _ => "error"
              let ln := match item.getObjValAs? Nat "line" with | .ok n => n | .error _ => 0
              let col := match item.getObjValAs? Nat "column" with | .ok n => n | .error _ => 0
              some { fileName := displayFile, line := ln, column := col, severity := sev, message := msg }
        | _ => #[]
      let finalDiags :=
        if !diags.isEmpty then diags
        else #[{ fileName := displayFile, line := 0, column := 0, severity := "error", message := errMsg }]
      let finalErrText :=
        if !diags.isEmpty then
          joinWith "\n" (diags.map fun d => if d.line > 0 then fmtDiag d else d.message)
        else errMsg
      pure { ok := false, constants := 0, axioms := #[], diagnostics := finalDiags, errorText := finalErrText }
  | .error _ =>
    let errText :=
      let combined := trimWS (out.stderr ++ "\n" ++ raw)
      if combined.isEmpty then s!"audit worker exited with code {out.exitCode}" else combined
    pure {
      ok := false
      constants := 0
      axioms := #[]
      diagnostics := #[{ fileName := displayFile, line := 0, column := 0, severity := "error", message := errText }]
      errorText := errText
    }

def formatVerifiedSummary (axioms : Array String) : String :=
  if axioms.isEmpty then
    "VERIFIED (0 axioms)"
  else
    s!"VERIFIED (standard axioms: {joinWith ", " axioms})"

def isFileNonEmpty (p : System.FilePath) : IO Bool := do
  if !(← p.pathExists) then
    pure false
  else
    let md ← p.metadata
    if md.type == .dir then
      throw <| IO.userError s!"Target path '{p}' is a directory"
    if md.byteSize == 0 then
      pure false
    else
      let content ← IO.FS.readFile p
      pure !(trimWS content).isEmpty

def cmdInit (fileStr : String) (jsonOut : Bool) : IO UInt32 := do
  let filePath := System.FilePath.mk fileStr
  try
    if ← isFileNonEmpty filePath then
      let msg := s!"Refusing to overwrite non-empty file: {fileStr}"
      if jsonOut then
        IO.println (Json.mkObj [
          ("ok", Json.bool false),
          ("command", Json.str "init"),
          ("file", Json.str fileStr),
          ("error", Json.str msg)
        ]).compress
      else
        IO.eprintln s!"error: {msg}"
      return 1
    if let some parent := filePath.parent then
      if !parent.toString.isEmpty then
        IO.FS.createDirAll parent
    IO.FS.writeFile filePath "prelude\nimport Kernel\n"
    let msg := s!"Initialized {fileStr} with prelude + import Kernel"
    if jsonOut then
      IO.println (Json.mkObj [
        ("ok", Json.bool true),
        ("command", Json.str "init"),
        ("file", Json.str fileStr),
        ("message", Json.str msg)
      ]).compress
    else
      IO.println msg
    pure 0
  catch e =>
    let msg := e.toString
    if jsonOut then
      IO.println (Json.mkObj [
        ("ok", Json.bool false),
        ("command", Json.str "init"),
        ("file", Json.str fileStr),
        ("error", Json.str msg)
      ]).compress
    else
      IO.eprintln s!"error: {msg}"
    pure 1

def buildStagedContent (original stmt : String) : String :=
  let base :=
    if original.isEmpty || original.endsWith "\n" then original
    else original ++ "\n"
  let tail :=
    if stmt.endsWith "\n" then stmt
    else stmt ++ "\n"
  base ++ tail

def atomicReplacePreservingPerms (filePath : System.FilePath) (expectedOriginal newContent : String) : IO Unit := do
  let resolvedPath ← IO.FS.realPath filePath
  let md ← resolvedPath.metadata
  if md.type != .file then
    throw <| IO.userError s!"Resolved target '{resolvedPath}' is not a regular file"
  let parentDir := match resolvedPath.parent with
    | some p => if p.toString.isEmpty then System.FilePath.mk "." else p
    | none => System.FilePath.mk "."
  let baseName := resolvedPath.fileName.getD "target.lean"
  let nonce ← IO.monoNanosNow
  let tmpDest := parentDir / s!".{baseName}.ton.{nonce}.tmp"
  try
    let cpOut ← IO.Process.output { cmd := "cp", args := #["-p", "--", resolvedPath.toString, tmpDest.toString] }
    if cpOut.exitCode != 0 then
      throw <| IO.userError s!"Failed to preserve file permissions: {trimWS cpOut.stderr}"
    IO.FS.writeFile tmpDest newContent
    let lockH ← IO.FS.Handle.mk resolvedPath .read
    lockH.lock (exclusive := true)
    try
      let current ← IO.FS.readFile resolvedPath
      if current != expectedOriginal then
        throw <| IO.userError s!"Target file '{resolvedPath}' was modified concurrently; aborting write"
      IO.FS.rename tmpDest resolvedPath
    finally
      lockH.unlock
  finally
    try
      if ← tmpDest.pathExists then
        IO.FS.removeFile tmpDest
    catch _ =>
      pure ()

def emitAddFail (fileStr stage msg : String) (jsonOut : Bool) (diags : Array Diagnostic := #[]) : IO UInt32 := do
  if jsonOut then
    IO.println (Json.mkObj [
      ("ok", Json.bool false),
      ("command", Json.str "add"),
      ("file", Json.str fileStr),
      ("verified", Json.bool false),
      ("stage", Json.str stage),
      ("error", Json.str msg),
      ("diagnostics", Json.arr (diags.map diagToJson))
    ]).compress
  else
    IO.eprintln msg
  pure 1

def cmdAddInner (fileStr stmt : String) (allowStandardAxioms jsonOut : Bool) : IO UInt32 := do
  let filePath := System.FilePath.mk fileStr
  if !(← filePath.pathExists) then
    return ← emitAddFail fileStr "validation" s!"File does not exist: {fileStr}" jsonOut
  let md ← filePath.metadata
  if md.type != .file then
    return ← emitAddFail fileStr "validation" s!"Target is not a regular file: {fileStr}" jsonOut
  if (trimWS stmt).isEmpty then
    return ← emitAddFail fileStr "validation" "Statement must not be empty" jsonOut
  let original ← IO.FS.readFile filePath
  let staged := buildStagedContent original stmt
  let verifResult ← IO.FS.withTempDir (fun tmpDir => do
    match ← precheckUserCST fileStr staged with
    | .error (msg, diags) =>
      return Except.error ("stage2", msg, diags)
    | .ok () => pure ()
    let s1 ← runStage1 fileStr staged
    if !s1.ok then
      return Except.error ("stage1", s1.errorText, s1.diagnostics)
    let stagedFile := tmpDir / "staged.lean"
    IO.FS.writeFile stagedFile staged
    let s2 ← runStage2Worker stagedFile fileStr allowStandardAxioms false
    if !s2.ok then
      return Except.error ("stage2", s2.errorText, s2.diagnostics)
    pure (Except.ok s2))
  match verifResult with
  | .error (stage, msg, diags) =>
    emitAddFail fileStr stage msg jsonOut diags
  | .ok s2 =>
    try
      atomicReplacePreservingPerms filePath original staged
      let summary := formatVerifiedSummary s2.axioms
      let modeStr := if allowStandardAxioms then "standard" else "strict"
      if jsonOut then
        IO.println (Json.mkObj [
          ("ok", Json.bool true),
          ("command", Json.str "add"),
          ("file", Json.str fileStr),
          ("verified", Json.bool true),
          ("axiomMode", Json.str modeStr),
          ("axioms", Json.arr (s2.axioms.map Json.str)),
          ("constants", Json.num s2.constants),
          ("summary", Json.str summary)
        ]).compress
      else
        IO.println s!"{fileStr}: {summary}"
      pure 0
    catch e =>
      emitAddFail fileStr "commit" e.toString jsonOut

def cmdAdd (fileStr stmt : String) (allowStandardAxioms jsonOut : Bool) : IO UInt32 := do
  try
    cmdAddInner fileStr stmt allowStandardAxioms jsonOut
  catch e =>
    emitAddFail fileStr "validation" e.toString jsonOut

structure FileAuditRecord where
  file : String
  ok : Bool
  axioms : Array String
  constants : Nat
  summary : String
  error : String
  diagnostics : Array Diagnostic

def fileAuditToJson (r : FileAuditRecord) : Json :=
  if r.ok then
    Json.mkObj [
      ("file", Json.str r.file),
      ("ok", Json.bool true),
      ("axiomCount", Json.num r.axioms.size),
      ("axioms", Json.arr (r.axioms.map Json.str)),
      ("constants", Json.num r.constants),
      ("summary", Json.str r.summary)
    ]
  else
    Json.mkObj [
      ("file", Json.str r.file),
      ("ok", Json.bool false),
      ("error", Json.str r.error),
      ("diagnostics", Json.arr (r.diagnostics.map diagToJson))
    ]

def auditExistingFile (fileStr : String) (allowStandardAxioms kernelMode : Bool) : IO FileAuditRecord := do
  let filePath := System.FilePath.mk fileStr
  try
    if !(← filePath.pathExists) then
      let msg := s!"File does not exist: {fileStr}"
      return {
        file := fileStr, ok := false, axioms := #[], constants := 0, summary := "",
        error := msg, diagnostics := #[{ fileName := fileStr, line := 0, column := 0, severity := "error", message := msg }]
      }
    let md ← filePath.metadata
    if md.type != .file then
      let msg := s!"Path is not a regular file: {fileStr}"
      return {
        file := fileStr, ok := false, axioms := #[], constants := 0, summary := "",
        error := msg, diagnostics := #[{ fileName := fileStr, line := 0, column := 0, severity := "error", message := msg }]
      }
    let content ← IO.FS.readFile filePath
    if !kernelMode then
      match ← precheckUserCST fileStr content with
      | .error (msg, diags) =>
        return {
          file := fileStr, ok := false, axioms := #[], constants := 0, summary := "",
          error := msg, diagnostics := diags
        }
      | .ok () => pure ()
    let s1 ← runStage1 fileStr content
    if !s1.ok then
      return {
        file := fileStr, ok := false, axioms := #[], constants := 0, summary := "",
        error := s1.errorText, diagnostics := s1.diagnostics
      }
    let s2 ← runStage2Worker filePath fileStr allowStandardAxioms kernelMode
    if !s2.ok then
      return {
        file := fileStr, ok := false, axioms := #[], constants := 0, summary := "",
        error := s2.errorText, diagnostics := s2.diagnostics
      }
    let summary :=
      if kernelMode then s!"VERIFIED (kernel mode: 0 math axioms, {s2.constants} constants)"
      else formatVerifiedSummary s2.axioms
    pure {
      file := fileStr, ok := true, axioms := s2.axioms, constants := s2.constants,
      summary := summary, error := "", diagnostics := #[]
    }
  catch e =>
    let msg := e.toString
    pure {
      file := fileStr, ok := false, axioms := #[], constants := 0, summary := "",
      error := msg, diagnostics := #[{ fileName := fileStr, line := 0, column := 0, severity := "error", message := msg }]
    }

def cmdCheck (files : Array String) (allowStandardAxioms jsonOut : Bool) : IO UInt32 := do
  let mut records : Array FileAuditRecord := #[]
  let mut passed : Nat := 0
  let mut failed : Nat := 0
  for f in files do
    let r ← auditExistingFile f allowStandardAxioms false
    records := records.push r
    if r.ok then passed := passed + 1 else failed := failed + 1
  let allOk := failed == 0
  let modeStr := if allowStandardAxioms then "standard" else "strict"
  if jsonOut then
    let mut fields : List (String × Json) := [
      ("ok", Json.bool allOk),
      ("command", Json.str "check"),
      ("axiomMode", Json.str modeStr),
      ("files", Json.arr (records.map fileAuditToJson)),
      ("passed", Json.num passed),
      ("failed", Json.num failed)
    ]
    if !allOk then
      let errs := records.filterMap fun r => if r.ok then none else some s!"{r.file}: {r.error}"
      fields := fields ++ [("error", Json.str (joinWith "\n" errs))]
    IO.println (Json.mkObj fields).compress
  else
    for r in records do
      if r.ok then
        IO.println s!"{r.file}: {r.summary}"
      else
        IO.eprintln s!"{r.file}: FAILED\n{r.error}"
  pure (if allOk then 0 else 1)

def hasKernelAt (dir : System.FilePath) : IO Bool :=
  (dir / "ToN" / "Kernel.lean").pathExists

def resolveRepoRoot : IO (Option System.FilePath) := do
  let gitOut ← try
    IO.Process.output { cmd := "git", args := #["rev-parse", "--show-toplevel"] }
  catch _ =>
    pure { exitCode := 1, stdout := "", stderr := "" }
  if gitOut.exitCode == 0 then
    let cand := System.FilePath.mk (trimWS gitOut.stdout)
    if ← hasKernelAt cand then
      return some cand
  match ← IO.getEnv "N_REPO_ROOT" with
  | some envRoot =>
    let cand := System.FilePath.mk (trimWS envRoot)
    if ← hasKernelAt cand then
      return some cand
  | none => pure ()
  let cwd ← IO.currentDir
  if ← hasKernelAt cwd then
    return some cwd
  pure none

partial def collectLeanFilesRec (dir : System.FilePath) (acc : Array System.FilePath) : IO (Array System.FilePath) := do
  if !(← dir.pathExists) then
    return acc
  let md ← dir.metadata
  if md.type != .dir then
    return acc
  let entries ← dir.readDir
  let sortedEntries := entries.qsort (fun a b => a.fileName < b.fileName)
  let mut out := acc
  for entry in sortedEntries do
    let name := entry.fileName
    if name == ".git" || name == ".lake" || name == "build" then
      continue
    let p := entry.path
    let emd ← p.metadata
    if emd.type == .dir then
      out ← collectLeanFilesRec p out
    else if emd.type == .file && name.endsWith ".lean" then
      out := out.push p
  pure out

def millenniumDirs : Array String :=
  #["riemann", "pnp", "navier_stokes", "yang_mills", "hodge", "bsd", "poincare"]

def cmdStatus (jsonOut : Bool) : IO UInt32 := do
  let some repoRoot ← resolveRepoRoot
    | do
      let msg := "Could not locate N repository root (ToN/Kernel.lean not found)"
      if jsonOut then
        IO.println (Json.mkObj [
          ("ok", Json.bool false),
          ("command", Json.str "status"),
          ("error", Json.str msg)
        ]).compress
      else
        IO.eprintln s!"error: {msg}"
      return 1
  let mut targets : Array (String × Bool) := #[
    ((repoRoot / "ToN" / "Kernel.lean").toString, true),
    ((repoRoot / "ToN" / "Demo.lean").toString, false)
  ]
  let umbrella := repoRoot / "ToN.lean"
  if ← umbrella.pathExists then
    targets := targets.push (umbrella.toString, false)
  let mut millFiles : Array System.FilePath := #[]
  for d in millenniumDirs do
    millFiles ← collectLeanFilesRec (repoRoot / d) millFiles
  let sortedMill := (millFiles.map (·.toString)).qsort (· < ·)
  for mf in sortedMill do
    targets := targets.push (mf, false)
  let mut records : Array FileAuditRecord := #[]
  let mut passed : Nat := 0
  let mut failed : Nat := 0
  for (path, isKernel) in targets do
    let r ← auditExistingFile path false isKernel
    records := records.push r
    if r.ok then passed := passed + 1 else failed := failed + 1
  let allOk := failed == 0
  if jsonOut then
    let mut fields : List (String × Json) := [
      ("ok", Json.bool allOk),
      ("command", Json.str "status"),
      ("repoRoot", Json.str repoRoot.toString),
      ("files", Json.arr (records.map fileAuditToJson)),
      ("passed", Json.num passed),
      ("failed", Json.num failed)
    ]
    if !allOk then
      let errs := records.filterMap fun r => if r.ok then none else some s!"{r.file}: {r.error}"
      fields := fields ++ [("error", Json.str (joinWith "\n" errs))]
    IO.println (Json.mkObj fields).compress
  else
    IO.println s!"Theory of N status ({repoRoot}): {passed} passed, {failed} failed"
    for r in records do
      if r.ok then
        IO.println s!"  PASS {r.file} — {r.summary}"
      else
        IO.eprintln s!"  FAIL {r.file}\n{r.error}"
  pure (if allOk then 0 else 1)

def usageText : String :=
  "Usage:\n" ++
  "  ton init <file.lean> [--json]\n" ++
  "  ton add <file.lean> \"<statement>\" [--allow-standard-axioms] [--json]\n" ++
  "  ton check <file.lean>... [--allow-standard-axioms] [--json]\n" ++
  "  ton status [--json]\n" ++
  "  ton --help | -h\n"

def usageError (msg : String) (jsonOut : Bool) : IO UInt32 := do
  if jsonOut then
    IO.println (Json.mkObj [
      ("ok", Json.bool false),
      ("error", Json.str msg)
    ]).compress
  else
    IO.eprintln s!"error: {msg}"
    IO.eprint usageText
  pure 2

structure ParsedCli where
  help : Bool := false
  json : Bool := false
  allowStandardAxioms : Bool := false
  kernelMode : Bool := false
  auditWorker : Bool := false
  subcommand : Option String := none
  positionals : Array String := #[]
  error? : Option String := none

def parseArgs (args : List String) : ParsedCli := Id.run do
  let mut st : ParsedCli := {}
  let mut endOfFlags := false
  for arg in args do
    if st.error?.isSome then
      continue
    if !endOfFlags && arg == "--" then
      endOfFlags := true
    else if !endOfFlags && (arg == "--help" || arg == "-h") then
      st := { st with help := true }
    else if !endOfFlags && arg == "--json" then
      st := { st with json := true }
    else if !endOfFlags && arg == "--allow-standard-axioms" then
      st := { st with allowStandardAxioms := true }
    else if !endOfFlags && arg == "--kernel-mode" then
      st := { st with kernelMode := true }
    else if !endOfFlags && arg == "--audit-worker" && st.subcommand.isNone && !st.auditWorker then
      st := { st with auditWorker := true }
    else if !endOfFlags && (arg.startsWith "--" || arg.startsWith "-") then
      -- Allow negative expressions ("-3 + 5 = 2") and Lean comments ("-- comment\n2 + 2 = 4")
      -- as the <statement> argument of `ton add`.
      if st.subcommand == some "add" && st.positionals.size == 1 then
        st := { st with positionals := st.positionals.push arg }
      else
        st := { st with error? := some s!"Unknown flag: {arg}" }
    else if st.auditWorker then
      st := { st with positionals := st.positionals.push arg }
    else if st.subcommand.isNone then
      st := { st with subcommand := some arg }
    else
      st := { st with positionals := st.positionals.push arg }
  pure st

end TonCli

def main (args : List String) : IO UInt32 := do
  let parsed := TonCli.parseArgs args
  if parsed.help then
    IO.print TonCli.usageText
    return 0
  if let some err := parsed.error? then
    return ← TonCli.usageError err parsed.json
  if parsed.auditWorker then
    if parsed.positionals.size != 1 then
      return ← TonCli.usageError "--audit-worker requires exactly 1 file argument" parsed.json
    return ← TonCli.runAuditWorker parsed.positionals[0]! parsed.allowStandardAxioms parsed.kernelMode
  if parsed.kernelMode then
    return ← TonCli.usageError "--kernel-mode is only valid with --audit-worker" parsed.json
  match parsed.subcommand with
  | none =>
    TonCli.usageError "Missing subcommand" parsed.json
  | some "init" =>
    if parsed.allowStandardAxioms then
      TonCli.usageError "--allow-standard-axioms is not valid for 'init'" parsed.json
    else if parsed.positionals.size != 1 then
      TonCli.usageError "'init' requires exactly 1 file argument: ton init <file.lean>" parsed.json
    else
      TonCli.cmdInit parsed.positionals[0]! parsed.json
  | some "add" =>
    if parsed.positionals.size != 2 then
      TonCli.usageError "'add' requires <file.lean> and \"<statement>\"" parsed.json
    else
      TonCli.cmdAdd parsed.positionals[0]! parsed.positionals[1]! parsed.allowStandardAxioms parsed.json
  | some "check" =>
    if parsed.positionals.isEmpty then
      TonCli.usageError "'check' requires at least 1 <file.lean> argument" parsed.json
    else
      TonCli.cmdCheck parsed.positionals parsed.allowStandardAxioms parsed.json
  | some "status" =>
    if parsed.allowStandardAxioms then
      TonCli.usageError "--allow-standard-axioms is not valid for 'status'" parsed.json
    else if !parsed.positionals.isEmpty then
      TonCli.usageError "'status' takes no positional arguments" parsed.json
    else
      TonCli.cmdStatus parsed.json
  | some other =>
    TonCli.usageError s!"Unknown subcommand: {other}" parsed.json
