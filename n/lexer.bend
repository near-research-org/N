import Base

# ============================================================================
# Theory of N — Pure Bend 2 UTF-8 Character-Stream Lexer (`n/lexer.bend`)
#
# Zero regex, zero `@unsafe`, zero `?TODO`, mandatory structural/fuel
# termination. Normalizes literate prose/comments, Unicode math notation,
# and LaTeX commands into a clean token stream with 1-based line numbers.
# ============================================================================

type TokKind is Data:
  TKIdent{name: String}
  TKNum{val: String}
  TKStr{val: String}
  # Keywords
  TKImport{}
  TKAlias{}
  TKData{}
  TKStruct{}
  TKCategory{}
  TKDef{}
  TKWitness{}
  TKLaw{}
  TKTheorem{}
  TKClaim{}
  TKLaws{}
  TKWhere{}
  TKLet{}
  TKIn{}
  TKMatch{}
  TKWith{}
  TKFun{}
  TKType{}
  TKProp{}
  TKSorry{}
  TKAxiom{}
  TKAdmit{}
  # Math & logic operators
  TKSimeq{}
  TKEquiv{}
  TKLe{}
  TKGe{}
  TKLt{}
  TKGt{}
  TKNeq{}
  TKAnd{}
  TKOr{}
  TKNot{}
  TKForall{}
  TKExists{}
  TKArrow{}
  TKFatArrow{}
  TKTop{}
  TKBot{}
  TKDag{}
  TKComp{}
  TKAct{}
  TKScale{}
  TKStar{}
  TKSq{}
  TKInv{}
  TKNorm{}
  TKCommL{}
  TKCommR{}
  TKDotL{}
  TKDotR{}
  TKAngleL{}
  TKAngleR{}
  TKFrac{}
  # Punctuation
  TKLParen{}
  TKRParen{}
  TKLBrace{}
  TKRBrace{}
  TKLBrack{}
  TKRBrack{}
  TKColon{}
  TKColonEq{}
  TKComma{}
  TKDot{}
  TKEq{}
  TKPipe{}
  TKPlus{}
  TKMinus{}
  TKSlash{}
  TKCaret{}
  TKSemi{}
  TKNewline{}

type Token is Data:
  Token{kind: TokKind, line: U32}

type StepResult is Data:
  StepSkip{rest: String, line: U32, at_bol: Bool}
  StepEmit{tok: Token, rest: String, line: U32, at_bol: Bool}

# ----------------------------------------------------------------------------
# Control-Flow Combinators (Lazy, Affine-Safe)
# ----------------------------------------------------------------------------

def if_b(-R: Type, b: Bool, t: Unit -> R, e: Unit -> R) -> R:
  match b:
    case True{}:
      t(Unit{})
    case False{}:
      e(Unit{})

def on_step(
  -R: Type,
  st: StepResult,
  on_skip: String -> U32 -> Bool -> R,
  on_emit: Token -> String -> U32 -> Bool -> R
) -> R:
  match st:
    case StepSkip{rest, line, bol}:
      on_skip(rest, line, bol)
    case StepEmit{tok, rest, line, bol}:
      on_emit(tok, rest, line, bol)

# ----------------------------------------------------------------------------
# Character Classification (UTF-8 / Unicode Code Points)
# ----------------------------------------------------------------------------

def in_range(+x: U32, lo: U32, hi: U32) -> Bool:
  Bool.and(U32.is_ge(x, lo), U32.is_le(x, hi))

def is_ascii_alpha(+x: U32) -> Bool:
  Bool.or(in_range(x, 65, 90), in_range(x, 97, 122))

def is_ascii_digit(+x: U32) -> Bool:
  in_range(x, 48, 57)

def is_horiz_space(+x: U32) -> Bool:
  Bool.or(U32.is_eq(x, 32), Bool.or(U32.is_eq(x, 9), U32.is_eq(x, 13)))

def is_greek(+x: U32) -> Bool:
  in_range(x, 880, 1023)

def is_math_alnum(+x: U32) -> Bool:
  in_range(x, 119808, 120831)

def is_letterlike(+x: U32) -> Bool:
  # Blackboard bold & letterlike symbols: ℂ(8450), ℍ(8461), ℕ(8469), ℚ(8474), ℝ(8477), ℤ(8484), etc.
  in_range(x, 8448, 8527)

def is_subscript(+x: U32) -> Bool:
  # ₀..₉, ₊, ₋, ₐ..ₓ (8320..8351) and ᵢ..ᵪ (7522..7530)
  Bool.or(in_range(x, 8320, 8351), in_range(x, 7522, 7530))

def is_ident_start_code(+x: U32) -> Bool:
  Bool.or(is_ascii_alpha(x),
  Bool.or(U32.is_eq(x, 95),
  Bool.or(is_greek(x),
  Bool.or(is_math_alnum(x), is_letterlike(x)))))

def is_ident_cont_code(+x: U32) -> Bool:
  Bool.or(is_ident_start_code(x),
  Bool.or(is_ascii_digit(x),
  Bool.or(U32.is_eq(x, 39), is_subscript(x))))

def is_ident_start(c: Char) -> Bool:
  is_ident_start_code(Char.to_u32(c))

def is_ident_cont(c: Char) -> Bool:
  is_ident_cont_code(Char.to_u32(c))

def is_digit_char(c: Char) -> Bool:
  is_ascii_digit(Char.to_u32(c))

def is_alpha_char(c: Char) -> Bool:
  is_ascii_alpha(Char.to_u32(c))

# ----------------------------------------------------------------------------
# Keyword & Symbol Normalization
# ----------------------------------------------------------------------------

def classify_ident(+w: String) -> TokKind:
  if_b(TokKind, String.eq(w, "import"), _ => TKImport{}, _ =>
  if_b(TokKind, String.eq(w, "alias"), _ => TKAlias{}, _ =>
  if_b(TokKind, String.eq(w, "data"), _ => TKData{}, _ =>
  if_b(TokKind, String.eq(w, "structure"), _ => TKStruct{}, _ =>
  if_b(TokKind, String.eq(w, "category"), _ => TKCategory{}, _ =>
  if_b(TokKind, String.eq(w, "def"), _ => TKDef{}, _ =>
  if_b(TokKind, String.eq(w, "witness"), _ => TKWitness{}, _ =>
  if_b(TokKind, String.eq(w, "law"), _ => TKLaw{}, _ =>
  if_b(TokKind, String.eq(w, "theorem"), _ => TKTheorem{}, _ =>
  if_b(TokKind, String.eq(w, "claim"), _ => TKClaim{}, _ =>
  if_b(TokKind, String.eq(w, "laws"), _ => TKLaws{}, _ =>
  if_b(TokKind, String.eq(w, "where"), _ => TKWhere{}, _ =>
  if_b(TokKind, String.eq(w, "let"), _ => TKLet{}, _ =>
  if_b(TokKind, String.eq(w, "in"), _ => TKIn{}, _ =>
  if_b(TokKind, String.eq(w, "match"), _ => TKMatch{}, _ =>
  if_b(TokKind, String.eq(w, "with"), _ => TKWith{}, _ =>
  if_b(TokKind, String.eq(w, "fun"), _ => TKFun{}, _ =>
  if_b(TokKind, String.eq(w, "forall"), _ => TKForall{}, _ =>
  if_b(TokKind, String.eq(w, "exists"), _ => TKExists{}, _ =>
  if_b(TokKind, String.eq(w, "and"), _ => TKAnd{}, _ =>
  if_b(TokKind, String.eq(w, "or"), _ => TKOr{}, _ =>
  if_b(TokKind, String.eq(w, "not"), _ => TKNot{}, _ =>
  if_b(TokKind, String.eq(w, "Type"), _ => TKType{}, _ =>
  if_b(TokKind, String.eq(w, "Prop"), _ => TKProp{}, _ =>
  if_b(TokKind, String.eq(w, "sorry"), _ => TKSorry{}, _ =>
  if_b(TokKind, String.eq(w, "axiom"), _ => TKAxiom{}, _ =>
  if_b(TokKind, String.eq(w, "admit"), _ => TKAdmit{}, _ =>
  # Normalized Unicode / math identifier aliases
  if_b(TokKind, String.eq(w, "ΔΦ"), _ => TKIdent{"catErased"}, _ =>
  if_b(TokKind, String.eq(w, "T₃"), _ => TKIdent{"hecke3"}, _ =>
  if_b(TokKind, String.eq(w, "T₅"), _ => TKIdent{"hecke5"}, _ =>
  if_b(TokKind, String.eq(w, "S_YM"), _ => TKIdent{"wilsonAction"}, _ =>
  if_b(TokKind, String.eq(w, "ℍ"), _ => TKIdent{"HQ"}, _ =>
  if_b(TokKind, String.eq(w, "ℚ"), _ => TKIdent{"Q"}, _ =>
  if_b(TokKind, String.eq(w, "ℚ₊"), _ => TKIdent{"PosQ"}, _ =>
  if_b(TokKind, String.eq(w, "ℤ"), _ => TKIdent{"Z"}, _ =>
  if_b(TokKind, String.eq(w, "ℕ"), _ => TKIdent{"Nat"}, _ =>
  if_b(TokKind, String.eq(w, "ℂ"), _ => TKIdent{"CQ"}, _ =>
  if_b(TokKind, String.eq(w, "𝐢"), _ => TKIdent{"hI"}, _ =>
  if_b(TokKind, String.eq(w, "𝐣"), _ => TKIdent{"hJ"}, _ =>
  if_b(TokKind, String.eq(w, "𝐤"), _ => TKIdent{"hK"}, _ =>
  TKIdent{w}))))))))))))))))))))))))))))))))))))))))

def classify_latex_cmd(+cmd: String) -> TokKind:
  if_b(TokKind, String.eq(cmd, "frac"), _ => TKFrac{}, _ =>
  if_b(TokKind, String.eq(cmd, "simeq"), _ => TKSimeq{}, _ =>
  if_b(TokKind, String.eq(cmd, "equiv"), _ => TKEquiv{}, _ =>
  if_b(TokKind, Bool.or(String.eq(cmd, "le"), Bool.or(String.eq(cmd, "leq"), String.eq(cmd, "preccurlyeq"))), _ => TKLe{}, _ =>
  if_b(TokKind, Bool.or(String.eq(cmd, "ge"), Bool.or(String.eq(cmd, "geq"), String.eq(cmd, "succcurlyeq"))), _ => TKGe{}, _ =>
  if_b(TokKind, Bool.or(String.eq(cmd, "lt"), String.eq(cmd, "prec")), _ => TKLt{}, _ =>
  if_b(TokKind, Bool.or(String.eq(cmd, "gt"), String.eq(cmd, "succ")), _ => TKGt{}, _ =>
  if_b(TokKind, Bool.or(String.eq(cmd, "neq"), String.eq(cmd, "ne")), _ => TKNeq{}, _ =>
  if_b(TokKind, Bool.or(String.eq(cmd, "land"), String.eq(cmd, "wedge")), _ => TKAnd{}, _ =>
  if_b(TokKind, Bool.or(String.eq(cmd, "lor"), String.eq(cmd, "vee")), _ => TKOr{}, _ =>
  if_b(TokKind, Bool.or(String.eq(cmd, "neg"), String.eq(cmd, "lnot")), _ => TKNot{}, _ =>
  if_b(TokKind, String.eq(cmd, "forall"), _ => TKForall{}, _ =>
  if_b(TokKind, String.eq(cmd, "exists"), _ => TKExists{}, _ =>
  if_b(TokKind, Bool.or(String.eq(cmd, "to"), String.eq(cmd, "rightarrow")), _ => TKArrow{}, _ =>
  if_b(TokKind, Bool.or(String.eq(cmd, "mapsto"), String.eq(cmd, "Rightarrow")), _ => TKFatArrow{}, _ =>
  if_b(TokKind, String.eq(cmd, "top"), _ => TKTop{}, _ =>
  if_b(TokKind, String.eq(cmd, "bot"), _ => TKBot{}, _ =>
  if_b(TokKind, String.eq(cmd, "dagger"), _ => TKDag{}, _ =>
  if_b(TokKind, String.eq(cmd, "circ"), _ => TKComp{}, _ =>
  if_b(TokKind, String.eq(cmd, "triangleright"), _ => TKAct{}, _ =>
  if_b(TokKind, String.eq(cmd, "bullet"), _ => TKScale{}, _ =>
  if_b(TokKind, String.eq(cmd, "cdot"), _ => TKStar{}, _ =>
  if_b(TokKind, String.eq(cmd, "langle"), _ => TKAngleL{}, _ =>
  if_b(TokKind, String.eq(cmd, "rangle"), _ => TKAngleR{}, _ =>
  TKIdent{cmd}))))))))))))))))))))))))

def classify_mathbb(+arg: String) -> String:
  if_b(String, String.eq(arg, "H"), _ => "HQ", _ =>
  if_b(String, String.eq(arg, "Q"), _ => "Q", _ =>
  if_b(String, String.eq(arg, "Z"), _ => "Z", _ =>
  if_b(String, String.eq(arg, "N"), _ => "Nat", _ =>
  if_b(String, String.eq(arg, "C"), _ => "CQ", _ =>
  arg)))))

def classify_mathbf(+arg: String) -> String:
  if_b(String, String.eq(arg, "i"), _ => "hI", _ =>
  if_b(String, String.eq(arg, "j"), _ => "hJ", _ =>
  if_b(String, String.eq(arg, "k"), _ => "hK", _ =>
  arg)))

# ----------------------------------------------------------------------------
# Structurally-Terminating Character Scanners
# ----------------------------------------------------------------------------

def skip_to_eol(s: String, +line: U32) -> StepResult:
  match s:
    case SNil{}:
      StepSkip{SNil{}, line, True{}}
    case SCon{+c, +rest}:
      if_b(StepResult, U32.is_eq(Char.to_u32(c), 10),
        _ => StepEmit{Token{TKNewline{}, line}, rest, (line + 1 : U32), True{}},
        _ => skip_to_eol(rest, line))

def skip_c_comment(s: String, +line: U32, +start_line: U32, saw_star: Bool) -> Result<&2, &2, String, StepResult>:
  match s saw_star:
    case SNil{} _:
      Fail{"Line " ++ U32.show(start_line) ++ ": unclosed /* ... */ comment"}
    case SCon{+c, +rest} True{}:
      if_b(Result<&2, &2, String, StepResult>, U32.is_eq(Char.to_u32(c), 47),
        _ => Done{StepSkip{rest, line, False{}}},
        _ => if_b(Result<&2, &2, String, StepResult>, U32.is_eq(Char.to_u32(c), 10),
          _ => skip_c_comment(rest, (line + 1 : U32), start_line, False{}),
          _ => skip_c_comment(rest, line, start_line, U32.is_eq(Char.to_u32(c), 42))))
    case SCon{+c, +rest} False{}:
      if_b(Result<&2, &2, String, StepResult>, U32.is_eq(Char.to_u32(c), 10),
        _ => skip_c_comment(rest, (line + 1 : U32), start_line, False{}),
        _ => skip_c_comment(rest, line, start_line, U32.is_eq(Char.to_u32(c), 42)))

def skip_triple_quote(s: String, +line: U32, +start_line: U32, +qcount: U32) -> Result<&2, &2, String, StepResult>:
  match s:
    case SNil{}:
      Fail{"Line " ++ U32.show(start_line) ++ ": unclosed \"\"\" doc block"}
    case SCon{+c, +rest}:
      if_b(Result<&2, &2, String, StepResult>, U32.is_eq(Char.to_u32(c), 34),
        _ => if_b(Result<&2, &2, String, StepResult>, U32.is_eq(qcount, 2),
          _ => Done{StepSkip{rest, line, False{}}},
          _ => skip_triple_quote(rest, line, start_line, (qcount + 1 : U32))),
        _ => if_b(Result<&2, &2, String, StepResult>, U32.is_eq(Char.to_u32(c), 10),
          _ => skip_triple_quote(rest, (line + 1 : U32), start_line, 0),
          _ => skip_triple_quote(rest, line, start_line, 0)))

def scan_str_lit(s: String, +line: U32, +start_line: U32, +acc: String, escaped: Bool) -> Result<&2, &2, String, StepResult>:
  match s escaped:
    case SNil{} _:
      Fail{"Line " ++ U32.show(start_line) ++ ": unclosed string literal"}
    case SCon{+c, rest} True{}:
      scan_str_lit(rest, line, start_line, SCon{c, acc}, False{})
    case SCon{+c, +rest} False{}:
      if_b(Result<&2, &2, String, StepResult>, U32.is_eq(Char.to_u32(c), 34),
        _ => Done{StepEmit{Token{TKStr{String.reverse(acc)}, start_line}, rest, line, False{}}},
        _ => if_b(Result<&2, &2, String, StepResult>, U32.is_eq(Char.to_u32(c), 92),
          _ => scan_str_lit(rest, line, start_line, acc, True{}),
          _ => if_b(Result<&2, &2, String, StepResult>, U32.is_eq(Char.to_u32(c), 10),
            _ => scan_str_lit(rest, (line + 1 : U32), start_line, SCon{c, acc}, False{}),
            _ => scan_str_lit(rest, line, start_line, SCon{c, acc}, False{}))))

def scan_ident(s: String, +acc: String) -> String & String:
  match s:
    case SNil{}:
      (String.reverse(acc), SNil{})
    case SCon{+c, +rest}:
      if_b(String & String, is_ident_cont(c),
        _ => scan_ident(rest, SCon{c, acc}),
        _ => (String.reverse(acc), SCon{c, rest}))

def scan_digits(s: String, +acc: String) -> String & String:
  match s:
    case SNil{}:
      (String.reverse(acc), SNil{})
    case SCon{+c, +rest}:
      if_b(String & String, is_digit_char(c),
        _ => scan_digits(rest, SCon{c, acc}),
        _ => (String.reverse(acc), SCon{c, rest}))

def scan_ascii_word(s: String, +acc: String) -> String & String:
  match s:
    case SNil{}:
      (String.reverse(acc), SNil{})
    case SCon{+c, +rest}:
      if_b(String & String, is_alpha_char(c),
        _ => scan_ascii_word(rest, SCon{c, acc}),
        _ => (String.reverse(acc), SCon{c, rest}))

def skip_horiz(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+c, +rest}:
      if_b(String, is_horiz_space(Char.to_u32(c)),
        _ => skip_horiz(rest),
        _ => SCon{c, rest})

def scan_braced_content(s: String, +acc: String) -> Maybe<&1, String & String>:
  match s:
    case SNil{}:
      None{}
    case SCon{+c, +rest}:
      if_b(Maybe<&1, String & String>, U32.is_eq(Char.to_u32(c), 125),
        _ => Some{(String.reverse(acc), rest)},
        _ => scan_braced_content(rest, SCon{c, acc}))

def try_scan_braced(s: String) -> Maybe<&1, String & String>:
  match s:
    case SCon{+c, +rest}:
      if_b(Maybe<&1, String & String>, U32.is_eq(Char.to_u32(c), 123),
        _ => scan_braced_content(rest, SNil{}),
        _ => None{})
    case SNil{}:
      None{}

def try_consume_sub_plus_braced(s: String, +orig: String) -> Bool & String:
  match s:
    case SCon{+c3, SCon{+c4, +r4}}:
      if_b(Bool & String, Bool.and(U32.is_eq(Char.to_u32(c3), 43), U32.is_eq(Char.to_u32(c4), 125)),
        _ => (True{}, r4),
        _ => (False{}, orig))
    case _:
      (False{}, orig)

def try_consume_sub_plus_after_us(s: String, +orig: String) -> Bool & String:
  match s:
    case SCon{+c2, +r2}:
      if_b(Bool & String, U32.is_eq(Char.to_u32(c2), 43),
        _ => (True{}, r2),
        _ => if_b(Bool & String, U32.is_eq(Char.to_u32(c2), 123),
          _ => try_consume_sub_plus_braced(r2, orig),
          _ => (False{}, orig)))
    case SNil{}:
      (False{}, orig)

def try_consume_sub_plus(s: String) -> Bool & String:
  match s:
    case SCon{+c1, +r1}:
      if_b(Bool & String, U32.is_eq(Char.to_u32(c1), 95),
        _ => try_consume_sub_plus_after_us(r1, SCon{c1, r1}),
        _ => (False{}, SCon{c1, r1}))
    case SNil{}:
      (False{}, SNil{})

def drop_chars(n: Nat, s: String) -> String:
  match n s:
    case 0n s:
      s
    case 1n+p SNil{}:
      SNil{}
    case 1n+p SCon{_, t}:
      drop_chars(p, t)

def try_consume_latex_phi(+s: String) -> Bool & String:
  +trimmed = skip_horiz(s)
  if_b(Bool & String, String.starts_with(trimmed, "\\Phi"),
    _ => (True{}, drop_chars(4n, trimmed)),
    _ => (False{}, s))

# ----------------------------------------------------------------------------
# LaTeX Command Scanner (after leading `\`)
# ----------------------------------------------------------------------------

def finish_mathbb_q(res: Bool & String, +line: U32) -> StepResult:
  (is_pos, +rest) = res
  if_b(StepResult, is_pos,
    _ => StepEmit{Token{TKIdent{"PosQ"}, line}, rest, line, False{}},
    _ => StepEmit{Token{TKIdent{"Q"}, line}, rest, line, False{}})

def finish_mathbb(m: Maybe<&1, String & String>, fallback_rest: String, +line: U32) -> StepResult:
  match m:
    case None{}:
      StepEmit{Token{TKIdent{"mathbb"}, line}, fallback_rest, line, False{}}
    case Some{pair}:
      (+arg, +rest2) = pair
      +base = classify_mathbb(arg)
      if_b(StepResult, String.eq(base, "Q"),
        _ => finish_mathbb_q(try_consume_sub_plus(rest2), line),
        _ => StepEmit{Token{TKIdent{base}, line}, rest2, line, False{}})

def finish_mathbf(m: Maybe<&1, String & String>, fallback_rest: String, +line: U32) -> StepResult:
  match m:
    case None{}:
      StepEmit{Token{TKIdent{"mathbf"}, line}, fallback_rest, line, False{}}
    case Some{pair}:
      (arg, rest2) = pair
      StepEmit{Token{TKIdent{classify_mathbf(arg)}, line}, rest2, line, False{}}

def finish_delta(res: Bool & String, +line: U32) -> StepResult:
  (had_phi, +rest) = res
  if_b(StepResult, had_phi,
    _ => StepEmit{Token{TKIdent{"catErased"}, line}, rest, line, False{}},
    _ => StepEmit{Token{TKIdent{"Delta"}, line}, rest, line, False{}})

def finish_latex_word(pair: String & String, +line: U32) -> Result<&2, &2, String, StepResult>:
  (+cmd, +rest) = pair
  if_b(Result<&2, &2, String, StepResult>, String.is_empty(cmd),
    _ => Fail{"Line " ++ U32.show(line) ++ ": unexpected lone backslash '\\'"},
    _ => if_b(Result<&2, &2, String, StepResult>, String.eq(cmd, "mathbb"),
      _ => Done{finish_mathbb(try_scan_braced(skip_horiz(rest)), rest, line)},
      _ => if_b(Result<&2, &2, String, StepResult>, String.eq(cmd, "mathbf"),
        _ => Done{finish_mathbf(try_scan_braced(skip_horiz(rest)), rest, line)},
        _ => if_b(Result<&2, &2, String, StepResult>, String.eq(cmd, "Delta"),
          _ => Done{finish_delta(try_consume_latex_phi(rest), line)},
          _ => Done{StepEmit{Token{classify_latex_cmd(cmd), line}, rest, line, False{}}}))))

def scan_latex(rest: String, +line: U32) -> Result<&2, &2, String, StepResult>:
  match rest:
    case SNil{}:
      Fail{"Line " ++ U32.show(line) ++ ": unexpected trailing backslash '\\'"}
    case SCon{+c, +r}:
      if_b(Result<&2, &2, String, StepResult>, U32.is_eq(Char.to_u32(c), 124),
        _ => Done{StepEmit{Token{TKNorm{}, line}, r, line, False{}}},
        _ => if_b(Result<&2, &2, String, StepResult>, U32.is_eq(Char.to_u32(c), 47),
          _ => Done{StepEmit{Token{TKOr{}, line}, r, line, False{}}},
          _ => finish_latex_word(scan_ascii_word(SCon{c, r}, SNil{}), line)))

# ----------------------------------------------------------------------------
# Multi-Character Lookahead Helpers
# ----------------------------------------------------------------------------

def scan_after_slash(rest: String, +line: U32) -> Result<&2, &2, String, StepResult>:
  match rest:
    case SCon{+c2, +r2}:
      if_b(Result<&2, &2, String, StepResult>, U32.is_eq(Char.to_u32(c2), 47),
        _ => Done{skip_to_eol(r2, line)},
        _ => if_b(Result<&2, &2, String, StepResult>, U32.is_eq(Char.to_u32(c2), 42),
          _ => skip_c_comment(r2, line, line, False{}),
          _ => if_b(Result<&2, &2, String, StepResult>, U32.is_eq(Char.to_u32(c2), 92),
            _ => Done{StepEmit{Token{TKAnd{}, line}, r2, line, False{}}},
            _ => Done{StepEmit{Token{TKSlash{}, line}, SCon{c2, r2}, line, False{}}})))
    case SNil{}:
      Done{StepEmit{Token{TKSlash{}, line}, SNil{}, line, False{}}}

def scan_after_minus(rest: String, +line: U32) -> StepResult:
  match rest:
    case SCon{+c2, +r2}:
      if_b(StepResult, U32.is_eq(Char.to_u32(c2), 45),
        _ => skip_to_eol(r2, line),
        _ => if_b(StepResult, U32.is_eq(Char.to_u32(c2), 62),
          _ => StepEmit{Token{TKArrow{}, line}, r2, line, False{}},
          _ => StepEmit{Token{TKMinus{}, line}, SCon{c2, r2}, line, False{}}))
    case SNil{}:
      StepEmit{Token{TKMinus{}, line}, SNil{}, line, False{}}

def scan_after_eq(rest: String, +line: U32) -> StepResult:
  match rest:
    case SCon{+c2, +r2}:
      if_b(StepResult, U32.is_eq(Char.to_u32(c2), 62),
        _ => StepEmit{Token{TKFatArrow{}, line}, r2, line, False{}},
        _ => if_b(StepResult, U32.is_eq(Char.to_u32(c2), 61),
          _ => StepEmit{Token{TKSimeq{}, line}, r2, line, False{}},
          _ => StepEmit{Token{TKEq{}, line}, SCon{c2, r2}, line, False{}}))
    case SNil{}:
      StepEmit{Token{TKEq{}, line}, SNil{}, line, False{}}

def scan_after_colon(rest: String, +line: U32) -> StepResult:
  match rest:
    case SCon{+c2, +r2}:
      if_b(StepResult, U32.is_eq(Char.to_u32(c2), 61),
        _ => StepEmit{Token{TKColonEq{}, line}, r2, line, False{}},
        _ => StepEmit{Token{TKColon{}, line}, SCon{c2, r2}, line, False{}})
    case SNil{}:
      StepEmit{Token{TKColon{}, line}, SNil{}, line, False{}}

def scan_after_lt(rest: String, +line: U32) -> StepResult:
  match rest:
    case SCon{+c2, +r2}:
      if_b(StepResult, U32.is_eq(Char.to_u32(c2), 61),
        _ => StepEmit{Token{TKLe{}, line}, r2, line, False{}},
        _ => StepEmit{Token{TKLt{}, line}, SCon{c2, r2}, line, False{}})
    case SNil{}:
      StepEmit{Token{TKLt{}, line}, SNil{}, line, False{}}

def scan_after_gt(rest: String, +line: U32, at_bol: Bool) -> StepResult:
  match rest at_bol:
    case r True{}:
      skip_to_eol(r, line)
    case SCon{+c2, +r2} False{}:
      if_b(StepResult, U32.is_eq(Char.to_u32(c2), 61),
        _ => StepEmit{Token{TKGe{}, line}, r2, line, False{}},
        _ => StepEmit{Token{TKGt{}, line}, SCon{c2, r2}, line, False{}})
    case SNil{} False{}:
      StepEmit{Token{TKGt{}, line}, SNil{}, line, False{}}

def scan_after_bang(rest: String, +line: U32) -> StepResult:
  match rest:
    case SCon{+c2, +r2}:
      if_b(StepResult, U32.is_eq(Char.to_u32(c2), 61),
        _ => StepEmit{Token{TKNeq{}, line}, r2, line, False{}},
        _ => StepEmit{Token{TKNot{}, line}, SCon{c2, r2}, line, False{}})
    case SNil{}:
      StepEmit{Token{TKNot{}, line}, SNil{}, line, False{}}

def scan_after_quote(rest: String, +line: U32) -> Result<&2, &2, String, StepResult>:
  match rest:
    case SCon{+c2, SCon{+c3, +r3}}:
      if_b(Result<&2, &2, String, StepResult>, Bool.and(U32.is_eq(Char.to_u32(c2), 34), U32.is_eq(Char.to_u32(c3), 34)),
        _ => skip_triple_quote(r3, line, line, 0),
        _ => scan_str_lit(SCon{c2, SCon{c3, r3}}, line, line, SNil{}, False{}))
    case r:
      scan_str_lit(r, line, line, SNil{}, False{})

def scan_after_sup_minus(rest: String, +line: U32) -> Result<&2, &2, String, StepResult>:
  match rest:
    case SCon{+c2, +r2}:
      if_b(Result<&2, &2, String, StepResult>, U32.is_eq(Char.to_u32(c2), 185),
        _ => Done{StepEmit{Token{TKInv{}, line}, r2, line, False{}}},
        _ => Fail{"Line " ++ U32.show(line) ++ ": unexpected superscript minus (expected '⁻¹')"})
    case SNil{}:
      Fail{"Line " ++ U32.show(line) ++ ": unexpected trailing superscript minus"}

def finish_ident(pair: String & String, +line: U32) -> StepResult:
  (word, rest) = pair
  StepEmit{Token{classify_ident(word), line}, rest, line, False{}}

def finish_hole(pair: String & String, +line: U32) -> StepResult:
  (word, rest) = pair
  StepEmit{Token{TKIdent{"?" ++ word}, line}, rest, line, False{}}

def finish_num(pair: String & String, +line: U32) -> StepResult:
  (digits, rest) = pair
  StepEmit{Token{TKNum{digits}, line}, rest, line, False{}}

# ----------------------------------------------------------------------------
# Single-Character Unicode & Punctuation Dispatch
# ----------------------------------------------------------------------------

def scan_unicode_sym(+code: U32, +rest: String, +line: U32) -> Result<&2, &2, String, StepResult>:
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8771), _ => Done{StepEmit{Token{TKSimeq{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8801), _ => Done{StepEmit{Token{TKEquiv{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, Bool.or(U32.is_eq(code, 8828), U32.is_eq(code, 8804)), _ => Done{StepEmit{Token{TKLe{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, Bool.or(U32.is_eq(code, 8829), U32.is_eq(code, 8805)), _ => Done{StepEmit{Token{TKGe{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8826), _ => Done{StepEmit{Token{TKLt{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8827), _ => Done{StepEmit{Token{TKGt{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8800), _ => Done{StepEmit{Token{TKNeq{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8743), _ => Done{StepEmit{Token{TKAnd{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8744), _ => Done{StepEmit{Token{TKOr{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 172), _ => Done{StepEmit{Token{TKNot{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8704), _ => Done{StepEmit{Token{TKForall{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8707), _ => Done{StepEmit{Token{TKExists{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8594), _ => Done{StepEmit{Token{TKArrow{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, Bool.or(U32.is_eq(code, 8658), U32.is_eq(code, 8614)), _ => Done{StepEmit{Token{TKFatArrow{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8868), _ => Done{StepEmit{Token{TKTop{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8869), _ => Done{StepEmit{Token{TKBot{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8224), _ => Done{StepEmit{Token{TKDag{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8728), _ => Done{StepEmit{Token{TKComp{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 9655), _ => Done{StepEmit{Token{TKAct{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8226), _ => Done{StepEmit{Token{TKScale{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 183), _ => Done{StepEmit{Token{TKStar{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 178), _ => Done{StepEmit{Token{TKSq{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8315), _ => scan_after_sup_minus(rest, line), _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8214), _ => Done{StepEmit{Token{TKNorm{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8261), _ => Done{StepEmit{Token{TKCommL{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 8262), _ => Done{StepEmit{Token{TKCommR{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 10218), _ => Done{StepEmit{Token{TKDotL{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 10219), _ => Done{StepEmit{Token{TKDotR{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 10216), _ => Done{StepEmit{Token{TKAngleL{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 10217), _ => Done{StepEmit{Token{TKAngleR{}, line}, rest, line, False{}}}, _ =>
  Fail{"Line " ++ U32.show(line) ++ ": unexpected character code " ++ U32.show(code)}))))))))))))))))))))))))))))))

def scan_ascii_punct(+code: U32, +rest: String, +line: U32, +at_bol: Bool) -> Result<&2, &2, String, StepResult>:
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 40), _ => Done{StepEmit{Token{TKLParen{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 41), _ => Done{StepEmit{Token{TKRParen{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 123), _ => Done{StepEmit{Token{TKLBrace{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 125), _ => Done{StepEmit{Token{TKRBrace{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 91), _ => Done{StepEmit{Token{TKLBrack{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 93), _ => Done{StepEmit{Token{TKRBrack{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 58), _ => Done{scan_after_colon(rest, line)}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 44), _ => Done{StepEmit{Token{TKComma{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 46), _ => Done{StepEmit{Token{TKDot{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 61), _ => Done{scan_after_eq(rest, line)}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 124), _ => Done{StepEmit{Token{TKPipe{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 43), _ => Done{StepEmit{Token{TKPlus{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 45), _ => Done{scan_after_minus(rest, line)}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 42), _ => Done{StepEmit{Token{TKStar{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 47), _ => scan_after_slash(rest, line), _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 94), _ => Done{StepEmit{Token{TKCaret{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 59), _ => Done{StepEmit{Token{TKSemi{}, line}, rest, line, False{}}}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 60), _ => Done{scan_after_lt(rest, line)}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 62), _ => Done{scan_after_gt(rest, line, at_bol)}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 33), _ => Done{scan_after_bang(rest, line)}, _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 34), _ => scan_after_quote(rest, line), _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 92), _ => scan_latex(rest, line), _ =>
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 63), _ => Done{finish_hole(scan_ident(rest, SNil{}), line)}, _ =>
  scan_unicode_sym(code, rest, line))))))))))))))))))))))))

def scan_one(+c: Char, +rest: String, +line: U32, +at_bol: Bool) -> Result<&2, &2, String, StepResult>:
  +code = Char.to_u32(c)
  # Newline
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 10),
    _ => Done{StepEmit{Token{TKNewline{}, line}, rest, (line + 1 : U32), True{}}},
    _ =>
  # Horizontal whitespace preserves at_bol
  if_b(Result<&2, &2, String, StepResult>, is_horiz_space(code),
    _ => Done{StepSkip{rest, line, at_bol}},
    _ =>
  # `#` line comment / Markdown heading
  if_b(Result<&2, &2, String, StepResult>, U32.is_eq(code, 35),
    _ => Done{skip_to_eol(rest, line)},
    _ =>
  # Numeric literal
  if_b(Result<&2, &2, String, StepResult>, is_ascii_digit(code),
    _ => Done{finish_num(scan_digits(rest, SCon{c, SNil{}}), line)},
    _ =>
  # Identifier / keyword / normalized Unicode symbol
  if_b(Result<&2, &2, String, StepResult>, is_ident_start_code(code),
    _ => Done{finish_ident(scan_ident(rest, SCon{c, SNil{}}), line)},
    _ =>
  scan_ascii_punct(code, rest, line, at_bol))))))

# ----------------------------------------------------------------------------
# Main Lexer Loop & Newline Normalization
# ----------------------------------------------------------------------------

def lex_go(+fuel: Nat, s: String, line: U32, at_bol: Bool, +acc: List<&2, Token>) -> Result<&2, &2, String, List<&2, Token>>:
  match fuel s:
    case 0n _:
      Fail{"Line " ++ U32.show(line) ++ ": lexer fuel exhausted"}
    case 1n+f SNil{}:
      Done{List.reverse(&2, Token, acc)}
    case 1n+f SCon{c, rest}:
      Result.bind(&2, &2, String, StepResult, List<&2, Token>,
        scan_one(c, rest, line, at_bol),
        st => on_step(Result<&2, &2, String, List<&2, Token>>, st,
          r => l => b => lex_go(f, r, l, b, acc),
          t => r => l => b => lex_go(f, r, l, b, Con{t, acc})))

def is_newline_tok(t: Token) -> Bool:
  match t:
    case Token{TKNewline{}, _}:
      True{}
    case _:
      False{}

def collapse_newlines(toks: List<&2, Token>, prev_nl: Bool) -> List<&2, Token>:
  match toks prev_nl:
    case Nil{} _:
      Nil{}
    case Con{+t, +rest} True{}:
      if_b(List<&2, Token>, is_newline_tok(t),
        _ => collapse_newlines(rest, True{}),
        _ => Con{t, collapse_newlines(rest, False{})})
    case Con{+t, +rest} False{}:
      if_b(List<&2, Token>, is_newline_tok(t),
        _ => Con{t, collapse_newlines(rest, True{})},
        _ => Con{t, collapse_newlines(rest, False{})})

def lex(+src: String) -> Result<&2, &2, String, List<&2, Token>>:
  Result.map(&2, &2, String, List<&2, Token>, List<&2, Token>,
    toks => collapse_newlines(toks, True{}),
    lex_go(1n+String.length(src), src, 1, True{}, Nil{}))
