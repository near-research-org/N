# Word names use the same spin and scope IR as compact N.
import Base
import ./Canonical.bend as C
import ./UnicodeLetters.bend as Letters

def ascii_letter(+cp: U32) -> Bool:
  {((65 <= cp : U32) && (cp <= 90 : U32)) || ((97 <= cp : U32) && (cp <= 122 : U32)) : Bool}

def word_tail(name: String) -> Bool:
  match name:
    case SNil{}: True{}
    case SCon{Chr{+cp}, rest}:
      {(ascii_letter(cp) || ((48 <= cp : U32) && (cp <= 57 : U32)) || U32.is_eq(cp, 95)) && word_tail(rest) : Bool}

def word_name(name: String) -> Bool:
  match name:
    case SCon{Chr{cp}, rest}: Bool.and(ascii_letter(cp), word_tail(rest))
    case SNil{}: False{}

def long_name(name: String) -> Bool:
  Nat.is_gt(String.length(name), 1n)

def valid_label(+name: String) -> Bool:
  match name:
    case SCon{Chr{cp}, SNil{}}: Letters.is_letter(cp)
    case _: word_name(name)

def qualified_parts(parts: List<&2, String>) -> Bool:
  match parts:
    case Con{label, Nil{}}: valid_label(label)
    case Con{part, rest}: {word_name(part) && qualified_parts(rest) : Bool}
    case _: False{}

def qualified_name_parts(parts: List<&2, String>) -> Bool:
  match parts:
    case Con{part, Con{next, rest}}: {word_name(part) && qualified_parts(Con{next, rest}) : Bool}
    case _: False{}

def qualified_name(name: String) -> Bool:
  qualified_name_parts(String.split(name, '.'))

def valid_name(+name: String) -> Bool:
  {valid_label(name) || qualified_name(name) : Bool}

def delimit(+cp: U32, +tail: String) -> String:
  +ch = Char.show(Chr{cp})
  +space = {U32.is_eq(cp, 9) || U32.is_eq(cp, 13) : Bool}
  +symbol = {U32.is_eq(cp, 949) || U32.is_eq(cp, 8593) || U32.is_eq(cp, 8595) ||
    U32.is_eq(cp, 40) || U32.is_eq(cp, 41) || U32.is_eq(cp, 183) : Bool}
  Bool.pick(String, space, " " ++ tail,
    Bool.pick(String, symbol, " " ++ ch ++ " " ++ tail, ch ++ tail))

def separate(input: String) -> String:
  match input:
    case SNil{}: ""
    case SCon{Chr{cp}, rest}: delimit(cp, separate(rest))

type Side is Data:
  Side{terms: List<&2, C.Term>}
  BadSide{}

def valid_term(+base: String, +arrow: String, +amount: String) -> Bool:
  {valid_name(base) && valid_name(amount) && (String.eq(arrow, "↑") || String.eq(arrow, "↓")) : Bool}

def read_side(tokens: List<&2, String>, reversed: List<&2, C.Term>, valid: Bool) -> Side:
  match tokens valid:
    case _ False{}: BadSide{}
    case Nil{} True{}: Side{List.reverse(&2, C.Term, reversed)}
    case Con{+base, Con{+arrow, Con{"(", Con{+name, Con{"·", Con{"τ", Con{")", rest}}}}}}} True{}:
      read_side(rest, Con{C.Spin{base, String.eq(arrow, "↑"), name, True{}}, reversed}, valid_term(base, arrow, name))
    case Con{+base, Con{+arrow, Con{+name, rest}}} True{}:
      read_side(rest, Con{C.Spin{base, String.eq(arrow, "↑"), name, False{}}, reversed}, valid_term(base, arrow, name))
    case _ _: BadSide{}

def parse_side(text: String) -> Side:
  read_side(List.filter(~String, ~(s => Bool.not(String.is_empty(s))), String.split(separate(text), ' ')), Nil{}, True{})

def expression(side: Side, line: Nat) -> C.ParsedLine:
  match side:
    case Side{Con{first, rest}}: C.Parsed{C.Statement{line, Con{first, rest}, Nil{}}}
    case _: C.Invalid{}

def comparison(left: Side, right: Side, line: Nat) -> C.ParsedLine:
  match left right:
    case Side{Con{a, left_rest}} Side{Con{b, right_rest}}:
      C.Parsed{C.Statement{line, Con{a, left_rest}, Con{b, right_rest}}}
    case _ _: C.Invalid{}

def words_line(parts: List<&2, String>, line: Nat) -> C.ParsedLine:
  match parts:
    case Con{only, Nil{}}: expression(parse_side(only), line)
    case Con{left, Con{right, Nil{}}}: comparison(parse_side(left), parse_side(right), line)
    case _: C.Invalid{}

def prefer_compact(parsed: C.ParsedLine, raw: String, line: Nat) -> C.ParsedLine:
  match parsed:
    case C.Invalid{}: words_line(String.split(raw, '≅'), line)
    case C.Blank{}: C.Blank{}
    case C.Parsed{stmt}: C.Parsed{stmt}

def read_line(+raw: String, +line: Nat) -> C.ParsedLine:
  prefer_compact(C.finish_line(C.parse_chars(raw, C.LS{True{}, 0, "", True{}, "", Nil{}, Nil{}, False{}, 0n}), line), raw, line)

def document_step(raw: String, +st: C.DocumentState) -> C.DocumentState:
  match st:
    case C.DS{_, line, _, _, _, _}: C.document_line(read_line(raw, line), st)

def document_go(lines: List<&2, String>, st: C.DocumentState) -> C.DocumentState:
  match lines:
    case Nil{}: st
    case Con{raw, rest}: document_go(rest, document_step(raw, st))

def compile(decoded: C.UTFState) -> C.Compilation:
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}:
      C.final_flush(document_go(String.lines(String.reverse(reversed)), C.DS{"", 1n, Nil{}, Nil{}, 0n, 0n}))
    case _: C.Rejected{"input is not valid UTF-8"}
