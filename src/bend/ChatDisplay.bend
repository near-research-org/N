import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./SourceIO.bend as FileIO
import ./Canonical.bend as C
import ./CanonicalWords.bend as Words
import ./ConjectureMarker.bend as Marker
import ./ModuleHeader.bend as Header

# Display uses the authored scopes, before imported definitions are expanded.
type Authored is Data:
  Authored{scopes: List<&2, C.Scope>, goals: Marker.Goals, imports: String}

def parsed_document(parsed: C.Compilation, goals: Marker.Goals, rows: String) -> IO(Authored):
  match parsed:
    case C.Rejected{message}: IO.die(Authored, 1, message)
    case C.Compiled{scopes, _, _}: IO.pure(Authored, Authored{scopes, goals, rows})

def parse_body(+body: String, path: String, rows: String) -> IO(Authored):
  parsed_document(Words.compile(Marker.normalize(C.UTF{True{}, 0, 0, 0, String.reverse(body)})),
    Marker.goals(Marker.legacy_file(path), body), rows)

def parse_parts(parts: Header.Parts, path: String) -> IO(Authored):
  match parts:
    case Header.Error{}: IO.die(Authored, 1, "expected from Module import declaration at the start of the file")
    case Header.Parts{rows, lines}: parse_body(String.join(lines, "\n"), path, rows)

def parse_decoded(decoded: C.UTFState, path: String) -> IO(Authored):
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}:
      parse_parts(Header.separate(String.split(String.reverse(reversed), '\n')), path)
    case _: IO.die(Authored, 1, "input is not valid UTF-8")

def read_document(+source: String) -> IO(Authored):
  do IO<Authored>:
    bytes : Bytes.Bytes <- FileIO.read_all_bytes(source)
    parse_decoded(C.utf_go(Bytes.to_string(bytes), C.UTF{True{}, 0, 0, 0, ""}), source)

# Keep the structured frontend entry point available for tools that consume IR.
def write_display(document: Authored, +output: String) -> IO(Unit):
  match document:
    case Authored{scopes, goals, rows}:
      do IO<Unit>:
        _ : Unit <- FileIO.write_all(output ++ ".imports", rows)
        FileIO.write_all(output, Marker.ir(goals, C.document_json(scopes)))

def display(source: String, output: String) -> IO(Unit):
  do IO<Unit>:
    document : Authored <- read_document(source)
    write_display(document, output)

# Format the parsed, authored document without expanding package imports.
def script_letter(+letter: Char, available: String, scripts: String) -> Maybe<&2, Char>:
  match available scripts:
    case SCon{from, others} SCon{to, lowered}:
      Bool.pick(Maybe<&2, Char>, Char.is_eq(letter, from), Some{to}, script_letter(letter, others, lowered))
    case _ _: None{}

def script_prepend(letter: Maybe<&2, Char>, result: Maybe<&2, String>) -> Maybe<&2, String>:
  match letter result:
    case Some{head} Some{tail}: Some{SCon{head, tail}}
    case _ _: None{}

def script_amount(+available: String, +scripts: String, amount: String) -> Maybe<&2, String>:
  match amount:
    case SNil{}: Some{""}
    case SCon{letter, tail}:
      script_prepend(script_letter(letter, available, scripts), script_amount(available, scripts, tail))

def show_script(result: Maybe<&2, String>, forward: Bool, amount: String) -> String:
  match result:
    case Some{script}: script
    case None{}: Bool.pick(String, forward, "^{", "_{") ++ amount ++ "}"

def spin_script(+forward: Bool, +amount: String) -> String:
  match forward:
    case True{}:
      show_script(script_amount(
        "ABDEGHIJKLMNOPRTUVWabcdefghijklmnopqrstuvwxyz0123456789βγδθφχ",
        "ᴬᴮᴰᴱᴳᴴᴵᴶᴷᴸᴹᴺᴼᴾᴿᵀᵁⱽᵂᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖ𐞥ʳˢᵗᵘᵛʷˣʸᶻ⁰¹²³⁴⁵⁶⁷⁸⁹ᵝᵞᵟᶿᵠᵡ", amount),
        True{}, amount)
    case False{}:
      show_script(script_amount(
        "aehijklmnoprstuvx0123456789βγρφχ",
        "ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ₀₁₂₃₄₅₆₇₈₉ᵦᵧᵨᵩᵪ", amount),
        False{}, amount)

def spin_text(term: C.Term) -> String:
  match term:
    case C.Spin{base, forward, +amount, unit}:
      base ++ spin_script(forward, Bool.pick(String, unit, "(" ++ amount ++ "·τ)", amount))

def expression_text(terms: List<&2, C.Term>) -> String:
  match terms:
    case Nil{}: ""
    case Con{term, remaining}: C.join(" ", spin_text(term), expression_text(remaining))

type ScopeText is Data:
  ScopeText{found_comparison: Bool, text: String}

def prepend_statement(statement: C.Statement, rendered: ScopeText, goal: Bool) -> ScopeText:
  match statement rendered:
    case C.Statement{_, left, Nil{}} ScopeText{found, text}:
      ScopeText{found, C.join("\n", expression_text(left), text)}
    case C.Statement{_, left, right} ScopeText{found, text}:
      relation = Bool.pick(String, {goal && Bool.not(found) : Bool}, " ≅? ", " ≅ ")
      ScopeText{True{}, C.join("\n", expression_text(left) ++ relation ++ expression_text(right), text)}

def render_statements(statements: List<&2, C.Statement>, +goal: Bool) -> ScopeText:
  match statements:
    case Nil{}: ScopeText{False{}, ""}
    case Con{statement, remaining}: prepend_statement(statement, render_statements(remaining, goal), goal)

def scope_text(rendered: ScopeText) -> String:
  match rendered:
    case ScopeText{_, text}: text

def render_scopes(scopes: List<&2, C.Scope>, +goals: Marker.Goals, +index: Nat) -> String:
  match scopes:
    case Nil{}: ""
    case Con{C.Scope{statements}, remaining}:
      C.join("\n\n", scope_text(render_statements(statements, Marker.includes(goals, index))),
        render_scopes(remaining, goals, 1n+index))

def import_text(fields: List<&2, String>) -> String:
  match fields:
    case Con{modname, Con{declaration, Nil{}}}: "from " ++ modname ++ " import " ++ declaration ++ "\n"
    case _: ""

def render_imports(lines: List<&2, String>) -> String:
  match lines:
    case Nil{}: ""
    case Con{line, remaining}: import_text(String.split(line, '\t')) ++ render_imports(remaining)

def render_document(document: Authored) -> String:
  match document:
    case Authored{scopes, goals, rows}:
      render_imports(String.lines(rows)) ++ render_scopes(scopes, goals, 1n) ++ "\n"

def render(source: String) -> IO(String):
  do IO<String>:
    document : Authored <- read_document(source)
    return render_document(document)

def write_chat(source: String) -> IO(Unit):
  do IO<Unit>:
    text : String <- render(source)
    IO.write(text)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{"chat", Con{source, Nil{}}}: write_chat(source)
    case Con{source, Con{output, Nil{}}}: display(source, output)
    case _: IO.die(Unit, 2, "expected SOURCE.n OUTPUT.json")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)

# Format the parsed, authored document without expanding package imports.
def script_letter(+letter: Char, available: String, scripts: String) -> Maybe<&2, Char>:
  match available scripts:
    case SCon{from, others} SCon{to, lowered}:
      Bool.pick(Maybe<&2, Char>, Char.is_eq(letter, from), Some{to}, script_letter(letter, others, lowered))
    case _ _: None{}

def script_prepend(letter: Maybe<&2, Char>, result: Maybe<&2, String>) -> Maybe<&2, String>:
  match letter result:
    case Some{head} Some{tail}: Some{SCon{head, tail}}
    case _ _: None{}

def script_amount(+available: String, +scripts: String, amount: String) -> Maybe<&2, String>:
  match amount:
    case SNil{}: Some{""}
    case SCon{letter, tail}:
      script_prepend(script_letter(letter, available, scripts), script_amount(available, scripts, tail))

def show_script(result: Maybe<&2, String>, forward: Bool, amount: String) -> String:
  match result:
    case Some{script}: script
    case None{}: Bool.pick(String, forward, "^{", "_{") ++ amount ++ "}"

def spin_script(+forward: Bool, +amount: String) -> String:
  match forward:
    case True{}:
      show_script(script_amount(
        "ABDEGHIJKLMNOPRTUVWabcdefghijklmnopqrstuvwxyz0123456789βγδθφχ",
        "ᴬᴮᴰᴱᴳᴴᴵᴶᴷᴸᴹᴺᴼᴾᴿᵀᵁⱽᵂᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖ𐞥ʳˢᵗᵘᵛʷˣʸᶻ⁰¹²³⁴⁵⁶⁷⁸⁹ᵝᵞᵟᶿᵠᵡ", amount),
        True{}, amount)
    case False{}:
      show_script(script_amount(
        "aehijklmnoprstuvx0123456789βγρφχ",
        "ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ₀₁₂₃₄₅₆₇₈₉ᵦᵧᵨᵩᵪ", amount),
        False{}, amount)

def spin_text(term: C.Term) -> String:
  match term:
    case C.Spin{base, forward, +amount, unit}:
      base ++ spin_script(forward, Bool.pick(String, unit, "(" ++ amount ++ "·τ)", amount))

def expression_text(terms: List<&2, C.Term>) -> String:
  match terms:
    case Nil{}: ""
    case Con{term, remaining}: C.join(" ", spin_text(term), expression_text(remaining))

type ScopeText is Data:
  ScopeText{found_comparison: Bool, text: String}

def prepend_statement(statement: C.Statement, rendered: ScopeText, goal: Bool) -> ScopeText:
  match statement rendered:
    case C.Statement{_, left, Nil{}} ScopeText{found, text}:
      ScopeText{found, C.join("\n", expression_text(left), text)}
    case C.Statement{_, left, right} ScopeText{found, text}:
      relation = Bool.pick(String, {goal && Bool.not(found) : Bool}, " ≅? ", " ≅ ")
      ScopeText{True{}, C.join("\n", expression_text(left) ++ relation ++ expression_text(right), text)}

def render_statements(statements: List<&2, C.Statement>, +goal: Bool) -> ScopeText:
  match statements:
    case Nil{}: ScopeText{False{}, ""}
    case Con{statement, remaining}: prepend_statement(statement, render_statements(remaining, goal), goal)

def scope_text(rendered: ScopeText) -> String:
  match rendered:
    case ScopeText{_, text}: text

def render_scopes(scopes: List<&2, C.Scope>, +goals: Marker.Goals, +index: Nat) -> String:
  match scopes:
    case Nil{}: ""
    case Con{C.Scope{statements}, remaining}:
      C.join("\n\n", scope_text(render_statements(statements, Marker.includes(goals, index))),
        render_scopes(remaining, goals, 1n+index))

def import_text(fields: List<&2, String>) -> String:
  match fields:
    case Con{modname, Con{declaration, Nil{}}}: "from " ++ modname ++ " import " ++ declaration ++ "\n"
    case _: ""

def render_imports(lines: List<&2, String>) -> String:
  match lines:
    case Nil{}: ""
    case Con{line, remaining}: import_text(String.split(line, '\t')) ++ render_imports(remaining)

def render_document(document: Authored) -> String:
  match document:
    case Authored{scopes, goals, rows}:
      render_imports(String.lines(rows)) ++ render_scopes(scopes, goals, 1n) ++ "\n"

def render(source: String) -> IO(String):
  do IO<String>:
    document : Authored <- read_document(source)
    return render_document(document)
