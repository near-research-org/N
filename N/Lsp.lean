module
public import Lean.Data.Json
import Parser
import Lean.Data.Json.Elab
import Lean.Data.Lsp.Communication
import Lean.Data.Lsp.Utf16
import Std.Data.HashMap

/-! Full document sync, semantic highlighting and playback for N. Document URIs are opaque keys. -/

namespace N.Lsp

open Lean JsonRpc

def legend := #["keyword", "type", "property", "enumMember", "variable", "comment", "number", "operator"]

def capabilities := json% {
  capabilities: {
    positionEncoding: "utf-16",
    textDocumentSync: 1,
    executeCommandProvider: { commands: ["n.playback"] },
    semanticTokensProvider: {
      legend: { tokenTypes: $legend, tokenModifiers: [] },
      full: true
    }
  }
}

-- Highlight one row at a time, even when the document cannot yet be parsed.
def classify (block head word : String) (slot : Nat) (meeting shorthand : Bool) : Option String := do
  if slot == 0 && ["import", "define", "dynamize", "with", "and", "at", "cycle"].contains word then return "keyword"
  if head == "cycle" && slot == 1 && word.toNat?.isSome then return "number"
  -- The result alias in "dynamize Zero as 0" is a symbol. Coordinates stay numbers.
  if head == "dynamize" && slot == 3 && word == "0" then return "variable"
  let bareSymbol := shorthand && slot == 1
  if (slot == 3 || bareSymbol) && word == "?" then return "operator"
  if meeting then
    if word == "+" then return "operator"
    if slot % 2 == 0 && (word == "and" || word == "at") then return "keyword"
  else if slot == 2 && (word == "as" || word == "at") then return "keyword"
  if slot >= 3 || bareSymbol || meeting || head == "at" then
    let signed := word.startsWith "+" || word.startsWith "-"
    let value := if signed then (word.drop 1).toString else word
    if signed && (particleSymbol word || (direction? word).isSome) then return "variable"
    if !value.isEmpty && value.toList.all Char.isDigit then return "number"
  if head == "dynamize" && slot == 3 && compositeSymbol word then return "variable"
  guard (if meeting then particleSymbol word else identifier word)
  if slot == 1 && !bareSymbol then
    if head == "import" || head == "define" || head == "dynamize" then return "type"
    if head == "and" then return "property"
    if head == "with" && !meeting then
      if word == "Direction" || word == "Position" then return "property"
      return if block == "dynamize" then "enumMember" else "property"
  return "variable"

-- LSP offsets are relative to the preceding token's start, in UTF-16 code units.
def tokens (source : String) : Array Nat := Id.run do
  let mut data := #[]
  let mut block := ""
  let mut previousLine := 0
  for (raw, line) in (source.splitOn "\n").zipIdx do
    let text := (raw.dropSuffix "\r").toString
    let code := (text.splitOn "--").headD ""
    let mut start := 0
    let mut previousStart := 0
    let mut head := ""
    let mut slot := 0
    let words := code.splitToList (fun c => c.isWhitespace || c == ',' || c == '(' || c == ')')
    let (shorthand, meeting) := match words.filter (!·.isEmpty) with
      | ["dynamize", _] => (true, false)
      | "with" :: "Direction" :: "as" :: _ => (false, false)
      | "with" :: _ :: "and" :: _ => (false, block == "dynamize")
      | "with" :: _ => (false, block == "dynamize" && code.contains '+')
      | _ => (false, false)
    let mut summing := meeting
    for rawWord in words do
      -- Allow sums with or without spaces, retaining signed coordinates as single tokens.
      let pieces := if summing && rawWord.contains '+' then
        rawWord.splitOn "+" |>.intersperse "+"
      else [rawWord]
      for word in pieces do
        if word.isEmpty then continue
        if slot == 0 then
          head := word
          if ["import", "define", "dynamize"].contains word then block := word
        let width := word.utf16Length
        if let some kind := classify block head word slot summing shorthand then
          if kind == "keyword" && word == "at" then summing := false
          data := data ++ #[line - previousLine, start - previousStart, width, legend.idxOf kind, 0]
          previousLine := line
          previousStart := start
        slot := slot + 1
        start := start + width
      start := start + 1
    if text != code then
      let col := code.utf16Length
      data := data ++ #[line - previousLine, col - previousStart, text.utf16Length - col, legend.idxOf "comment", 0]
      previousLine := line
  return data

def uri? (params : Json) : Option String := do
  let doc ← (params.getObjVal? "textDocument").toOption
  (doc.getObjValAs? String "uri").toOption

abbrev Documents := Std.HashMap String String

def update (docs : Documents) (method : String) (params : Json) : Documents := Id.run do
  let some uri := uri? params | return docs
  match method with
  | "textDocument/didOpen" =>
    let .ok doc := params.getObjVal? "textDocument" | return docs
    let .ok text := doc.getObjValAs? String "text" | return docs
    return docs.insert uri text
  | "textDocument/didChange" =>
    unless docs.contains uri do return docs
    let .ok changes := params.getObjValAs? (Array Json) "contentChanges" | return docs
    let some change := changes.back? | return docs
    if (change.getObjVal? "range").isOk then return docs
    let .ok text := change.getObjValAs? String "text" | return docs
    return docs.insert uri text
  | "textDocument/didClose" => return docs.erase uri
  | _ => return docs

-- Both inputs must be live document snapshots. Never resolve a URI on disk.
def playbackInputs (docs : Documents) (params : Json) : Except String (String × Option String) := do
  let command ← params.getObjValAs? String "command"
  unless command == "n.playback" do throw "Unknown command"
  let [arg] ← params.getObjValAs? (List Json) "arguments" | throw "Expected one document"
  let uri ← arg.getObjValAs? String "uri"
  let some text := docs[uri]? | throw "Document is not open"
  if let .ok base := arg.getObjVal? "baseUri" then
    let baseUri ← base.getStr?
    let some baseText := docs[baseUri]? | throw "Base document is not open"
    return (text, some baseText)
  return (text, none)

/-- Serve a single LSP client over standard input and output. -/
public def serve (playback : String → Option String → IO Json) : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut docs : Documents := {}
  let mut initialized := false
  let mut shutdown := false
  repeat
    let raw ← try input.readLspMessageAsString catch e =>
      -- Some clients close stdin directly after receiving the shutdown response.
      if shutdown then return 0
      throw e
    let .ok json := Json.parse raw | do
      output.writeLspMessage (.responseError .null .parseError "Invalid JSON" none)
      continue
    let .ok msg := fromJson? (α := JsonRpc.Message) json | do
      output.writeLspMessage (.responseError .null .invalidRequest "Invalid JSON-RPC message" none)
      continue
    match msg with
    | .notification "exit" _ => return if shutdown then 0 else 1
    | .notification method params =>
      if initialized && !shutdown then docs := update docs method (toJson params)
    | .request id method params =>
      let respond := fun result => output.writeLspMessage (.response id result)
      let reject := fun code reason => output.writeLspMessage (.responseError id code reason none)
      if shutdown then reject .invalidRequest "Server shut down"
      else if method == "initialize" then
        if initialized then reject .invalidRequest "Already initialized"
        else
          initialized := true
          respond capabilities
      else if !initialized then reject .serverNotInitialized "Expected initialize"
      else if method == "shutdown" then
        shutdown := true
        respond .null
      else if method == "textDocument/semanticTokens/full" then
        let some uri := uri? (toJson params) | reject .invalidParams "Missing URI"
        let some text := docs[uri]? | reject .invalidParams "Document is not open"
        respond (json% { data: $(tokens text) })
      else if method == "workspace/executeCommand" then
        match playbackInputs docs (toJson params) with
        | .error reason => reject .invalidParams reason
        | .ok (text, base) =>
          try respond (← playback text base)
          catch e => reject .invalidParams e.toString
      else reject .methodNotFound "Unknown method"
    | _ => pure ()
  return 0

end N.Lsp
