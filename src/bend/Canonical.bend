# Canonical scoped text N: syntax validation and lossless structural JSON IR.
# No mathematical truth claim is made by successful parsing.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./UnicodeLetters.bend as Letters

type UTFState is Data:
  UTF{ok: Bool, rem: U32, acc: U32, minimum: U32, reversed: String}

def utf_finish(ok: Bool, +cp: U32, out: String) -> UTFState:
  match ok:
    case False{}:
      UTF{False{}, 0, 0, 0, out}
    case True{}:
      UTF{True{}, 0, 0, 0, SCon{Chr{cp}, out}}

def utf_cont_finish(last: Bool, +rem: U32, +cp: U32, +minimum: U32, out: String) -> UTFState:
  match last:
    case False{}:
      UTF{True{}, (rem - 1 : U32), cp, minimum, out}
    case True{}:
      +scalar = {U32.is_le(cp, 1114111) && Bool.not(U32.is_ge(cp, 55296) && U32.is_le(cp, 57343)) : Bool}
      utf_finish({U32.is_ge(cp, minimum) && scalar : Bool}, cp, out)

def utf_cont(ok: Bool, +b: U32, +rem: U32, +acc: U32, minimum: U32, out: String) -> UTFState:
  match ok:
    case False{}:
      UTF{False{}, 0, 0, 0, out}
    case True{}:
      utf_cont_finish(U32.is_eq(rem, 1), rem, ((acc * 64) + (b - 128) : U32), minimum, out)

def utf_lead_four(ok: Bool, +b: U32, out: String) -> UTFState:
  match ok:
    case True{}:
      UTF{True{}, 3, (b - 240 : U32), 65536, out}
    case False{}:
      UTF{False{}, 0, 0, 0, out}

def utf_lead_three(ok: Bool, +b: U32, out: String) -> UTFState:
  match ok:
    case True{}:
      UTF{True{}, 2, (b - 224 : U32), 2048, out}
    case False{}:
      utf_lead_four({U32.is_ge(b, 240) && U32.is_le(b, 244) : Bool}, b, out)

def utf_lead_two(ok: Bool, +b: U32, out: String) -> UTFState:
  match ok:
    case True{}:
      UTF{True{}, 1, (b - 192 : U32), 128, out}
    case False{}:
      utf_lead_three({U32.is_ge(b, 224) && U32.is_le(b, 239) : Bool}, b, out)

def utf_lead_ascii(ok: Bool, +b: U32, out: String) -> UTFState:
  match ok:
    case True{}:
      UTF{True{}, 0, 0, 0, SCon{Chr{b}, out}}
    case False{}:
      utf_lead_two({U32.is_ge(b, 194) && U32.is_le(b, 223) : Bool}, b, out)

def utf_choose(leading: Bool, +b: U32, rem: U32, acc: U32, minimum: U32, out: String) -> UTFState:
  match leading:
    case True{}:
      utf_lead_ascii(U32.is_lt(b, 128), b, out)
    case False{}:
      utf_cont({U32.is_ge(b, 128) && U32.is_le(b, 191) : Bool}, b, rem, acc, minimum, out)

def utf_step(+b: U32, st: UTFState) -> UTFState:
  match st:
    case UTF{False{}, _, _, _, out}:
      UTF{False{}, 0, 0, 0, out}
    case UTF{True{}, +rem, acc, minimum, out}:
      utf_choose(U32.is_eq(rem, 0), b, rem, acc, minimum, out)

def utf_go(bytes: String, st: UTFState) -> UTFState:
  match bytes:
    case SNil{}:
      st
    case SCon{Chr{b}, tail}:
      utf_go(tail, utf_step(b, st))

type LineState is Data:
  LS{ok: Bool, phase: U32, base: String, forward: Bool, amount: String,
     left: String, right: String, compared: Bool, count: Nat}

def join_nonempty(empty: Bool, before: String, after: String) -> String:
  match empty:
    case True{}:
      after
    case False{}:
      before ++ "," ++ after

def join(+before: String, after: String) -> String:
  join_nonempty(String.is_empty(before), before, after)

def append_term(compared: Bool, term: String, left: String, right: String, count: Nat) -> LineState:
  match compared:
    case False{}:
      LS{True{}, 0, "", True{}, "", join(left, term), right, False{}, 1n+count}
    case True{}:
      LS{True{}, 0, "", True{}, "", left, join(right, term), True{}, 1n+count}

def term_json(base: String, forward: Bool, amount: String, unit: Bool) -> String:
  "{\"base\":\"" ++ base ++ "\",\"direction\":" ++
  Bool.pick(String, forward, "1", "-1") ++ ",\"amount\":\"" ++ amount ++ "\"" ++
  Bool.pick(String, unit, ",\"unit\":\"τ\"}", "}")

def bad_line() -> LineState:
  LS{False{}, 0, "", True{}, "", "", "", False{}, 0n}

def phase_atom(ok: Bool, char: String, st: LineState) -> LineState:
  match ok st:
    case False{} _:
      bad_line()
    case True{} LS{_, _, _, _, _, left, right, compared, count}:
      LS{True{}, 1, char, True{}, "", left, right, compared, count}

def phase_compare(ok: Bool, st: LineState) -> LineState:
  match ok st:
    case False{} _:
      bad_line()
    case True{} LS{_, _, _, _, _, left, _, _, _}:
      LS{True{}, 0, "", True{}, "", left, "", True{}, 0n}

def phase_zero(is_iso: Bool, +cp: U32, +st: LineState) -> LineState:
  match is_iso st:
    case True{} LS{_, _, _, _, _, +left, _, +compared, _}:
      phase_compare({Bool.not(compared) && Bool.not(String.is_empty(left)) : Bool}, st)
    case False{} _:
      phase_atom(Letters.is_letter(cp), Char.show(Chr{cp}), st)

def phase_arrow(valid: Bool, forward: Bool, st: LineState) -> LineState:
  match valid st:
    case False{} _:
      bad_line()
    case True{} LS{_, _, base, _, _, left, right, compared, count}:
      LS{True{}, 2, base, forward, "", left, right, compared, count}

def phase_amount_letter(valid: Bool, amount: String, st: LineState) -> LineState:
  match valid st:
    case False{} _:
      bad_line()
    case True{} LS{_, _, base, forward, _, left, right, compared, count}:
      append_term(compared, term_json(base, forward, amount, False{}), left, right, count)

def phase_amount(paren: Bool, +cp: U32, st: LineState) -> LineState:
  match paren st:
    case True{} LS{_, _, base, forward, _, left, right, compared, count}:
      LS{True{}, 3, base, forward, "", left, right, compared, count}
    case False{} _:
      phase_amount_letter(Letters.is_letter(cp), Char.show(Chr{cp}), st)

def phase_parameter(valid: Bool, amount: String, st: LineState) -> LineState:
  match valid st:
    case False{} _:
      bad_line()
    case True{} LS{_, _, base, forward, _, left, right, compared, count}:
      LS{True{}, 4, base, forward, amount, left, right, compared, count}

def phase_advance(valid: Bool, phase: U32, st: LineState) -> LineState:
  match valid st:
    case False{} _:
      bad_line()
    case True{} LS{_, _, base, forward, amount, left, right, compared, count}:
      LS{True{}, phase, base, forward, amount, left, right, compared, count}

def phase_close(valid: Bool, st: LineState) -> LineState:
  match valid st:
    case False{} _:
      bad_line()
    case True{} LS{_, _, base, forward, amount, left, right, compared, count}:
      append_term(compared, term_json(base, forward, amount, True{}), left, right, count)

def parse_phase(+cp: U32, +st: LineState) -> LineState:
  match st:
    case LS{False{}, _, _, _, _, _, _, _, _}:
      st
    case LS{True{}, 0, _, _, _, _, _, _, _}:
      phase_zero(U32.is_eq(cp, 8773), cp, st)
    case LS{True{}, 1, _, _, _, _, _, _, _}:
      phase_arrow({U32.is_eq(cp, 8593) || U32.is_eq(cp, 8595) : Bool}, U32.is_eq(cp, 8593), st)
    case LS{True{}, 2, _, _, _, _, _, _, _}:
      phase_amount(U32.is_eq(cp, 40), cp, st)
    case LS{True{}, 3, _, _, _, _, _, _, _}:
      phase_parameter(Letters.is_letter(cp), Char.show(Chr{cp}), st)
    case LS{True{}, 4, _, _, _, _, _, _, _}:
      phase_advance(U32.is_eq(cp, 183), 5, st)
    case LS{True{}, 5, _, _, _, _, _, _, _}:
      phase_advance(U32.is_eq(cp, 964), 6, st)
    case LS{True{}, 6, _, _, _, _, _, _, _}:
      phase_close(U32.is_eq(cp, 41), st)
    case _:
      bad_line()

def parse_space(space: Bool, cp: U32, st: LineState) -> LineState:
  match space:
    case True{}:
      st
    case False{}:
      parse_phase(cp, st)

def parse_chars(chars: String, st: LineState) -> LineState:
  match chars:
    case SNil{}:
      st
    case SCon{Chr{+cp}, tail}:
      parse_chars(tail, parse_space({U32.is_eq(cp, 32) || U32.is_eq(cp, 9) || U32.is_eq(cp, 13) : Bool}, cp, st))

type ParsedLine is Data:
  Blank{}
  Invalid{}
  Parsed{json: String}

def line_ready(compared: Bool, +line: Nat, left: String, right: String) -> ParsedLine:
  match compared:
    case False{}:
      Parsed{"{\"line\":" ++ Nat.show(line) ++ ",\"lhs\":[" ++ left ++ "],\"rhs\":null}"}
    case True{}:
      Parsed{"{\"line\":" ++ Nat.show(line) ++ ",\"lhs\":[" ++ left ++ "],\"rhs\":[" ++ right ++ "]}"}

def line_empty(empty: Bool, compared: Bool) -> ParsedLine:
  match empty compared:
    case True{} False{}:
      Blank{}
    case _ _:
      Invalid{}

def finish_line(st: LineState, line: Nat) -> ParsedLine:
  match st:
    case LS{True{}, 0, _, _, _, +left, _, compared, 0n}:
      line_empty(String.is_empty(left), compared)
    case LS{True{}, 0, _, _, _, left, right, compared, 1n+_}:
      line_ready(compared, line, left, right)
    case _:
      Invalid{}

type DocumentState is Data:
  DS{error: String, line: Nat, scope: String, scopes: String, statements: Nat, scope_count: Nat}

def flush_scope(empty: Bool, error: String, line: Nat, scope: String, scopes: String, count: Nat, scope_count: Nat) -> DocumentState:
  match empty:
    case True{}:
      DS{error, line, "", scopes, count, scope_count}
    case False{}:
      DS{error, line, "", join(scopes, "{\"statements\":[" ++ scope ++ "]}"), count, 1n+scope_count}

def document_line(parsed: ParsedLine, st: DocumentState) -> DocumentState:
  match parsed st:
    case Blank{} DS{error, line, +scope, scopes, count, scope_count}:
      flush_scope(String.is_empty(scope), error, 1n+line, scope, scopes, count, scope_count)
    case Invalid{} DS{_, +line, scope, scopes, count, scope_count}:
      DS{"invalid canonical N syntax at line " ++ Nat.show(line), 1n+line, scope, scopes, count, scope_count}
    case Parsed{json} DS{error, line, scope, scopes, count, scope_count}:
      DS{error, 1n+line, join(scope, json), scopes, 1n+count, scope_count}

def document_step(raw: String, +st: DocumentState) -> DocumentState:
  match st:
    case DS{_, line, _, _, _, _}:
      document_line(finish_line(parse_chars(raw, LS{True{}, 0, "", True{}, "", "", "", False{}, 0n}), line), st)

def document_go(lines: List<&2, String>, st: DocumentState) -> DocumentState:
  match lines:
    case Nil{}:
      st
    case Con{line, tail}:
      document_go(tail, document_step(line, st))

type Compilation is Data:
  Rejected{message: String}
  Compiled{json: String, scopes: Nat, statements: Nat}

def finish_document_error(empty_error: Bool, error: String, scopes: String, count: Nat, scope_count: Nat) -> Compilation:
  match empty_error count:
    case False{} _:
      Rejected{error}
    case True{} 0n:
      Rejected{"empty canonical N file"}
    case True{} 1n+p:
      Compiled{"{\"version\":1,\"scopes\":[" ++ scopes ++ "]}\n", scope_count, 1n+p}

def finish_document(st: DocumentState) -> Compilation:
  match st:
    case DS{+error, _, _, scopes, count, scope_count}:
      finish_document_error(String.is_empty(error), error, scopes, count, scope_count)

def final_flush(st: DocumentState) -> Compilation:
  match st:
    case DS{error, line, +scope, scopes, count, scope_count}:
      finish_document(flush_scope(String.is_empty(scope), error, line, scope, scopes, count, scope_count))

def compile_unicode(st: UTFState) -> Compilation:
  match st:
    case UTF{True{}, 0, _, _, reversed}:
      final_flush(document_go(String.lines(String.reverse(reversed)), DS{"", 1n, "", "", 0n, 0n}))
    case _:
      Rejected{"input is not valid UTF-8"}

def compile(raw: Bytes.Bytes) -> Compilation:
  compile_unicode(utf_go(Bytes.to_string(raw), UTF{True{}, 0, 0, 0, ""}))
