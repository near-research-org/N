# N/lang/Lexer.bend — Pure total lexer for N v0.1 (zero @unsafe, 100% terminating)
import Base
import ./AST.bend as A

type LexRes is Data:
  LErr{line: U32, msg: String}
  LOk{toks: List<&2, A.Tok>}

type LexStep is Data:
  LS_EOF{}
  LS_Err{line: U32, msg: String}
  LS_Skip{rest: String, line: U32}
  LS_Emit{tok: A.Tok, rest: String, line: U32}
  LS_Emit2{tok1: A.Tok, tok2: A.Tok, rest: String, line: U32}

type SupDigit is Data:
  SupNone{}
  SupSome{d: Char}

def if_else(-R: Type, c: Bool, t: Unit -> R, f: Unit -> R) -> R:
  match c:
    case True{}:
      t(Unit{})
    case False{}:
      f(Unit{})

def match_step(-R: Type, step: LexStep,
    on_eof: Unit -> R,
    on_err: U32 -> String -> R,
    on_skip: String -> U32 -> R,
    on_emit: A.Tok -> String -> U32 -> R,
    on_emit2: A.Tok -> A.Tok -> String -> U32 -> R) -> R:
  match step:
    case LS_EOF{}:
      on_eof(Unit{})
    case LS_Err{l, m}:
      on_err(l, m)
    case LS_Skip{r, l}:
      on_skip(r, l)
    case LS_Emit{tok, r, l}:
      on_emit(tok, r, l)
    case LS_Emit2{tok1, tok2, r, l}:
      on_emit2(tok1, tok2, r, l)

def is_ident_start(+c: Char) -> Bool:
  Bool.or(Char.is_alpha(c), Char.is_eq(c, '_'))

def is_ident_cont(+c: Char) -> Bool:
  Bool.or(is_ident_start(c), Char.is_digit(c))

def is_single_sym(+c: Char) -> Bool:
  Bool.or(Char.is_eq(c, '+'),
  Bool.or(Char.is_eq(c, '-'),
  Bool.or(Char.is_eq(c, '*'),
  Bool.or(Char.is_eq(c, '/'),
  Bool.or(Char.is_eq(c, '^'),
  Bool.or(Char.is_eq(c, '='),
  Bool.or(Char.is_eq(c, '('),
  Bool.or(Char.is_eq(c, ')'),
  Bool.or(Char.is_eq(c, ','),
          Char.is_eq(c, ':'))))))))))

def skip_comment(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+h, +t}:
      if_else(String, Char.is_eq(h, '\n'),
        _ => SCon{h, t},
        _ => skip_comment(t))

def count_indent(s: String, +n: U32) -> U32 & String:
  match s:
    case SNil{}:
      (n, SNil{})
    case SCon{+h, +t}:
      if_else(U32 & String, Char.is_eq(h, ' '),
        _ => count_indent(t, (n + 1 : U32)),
        _ => if_else(U32 & String, Char.is_eq(h, '\t'),
          _ => count_indent(t, (n + 4 : U32)),
          _ => (n, SCon{h, t})))

def take_ident_go(s: String, +acc: String) -> String & String:
  match s:
    case SNil{}:
      (String.reverse(acc), SNil{})
    case SCon{+h, +t}:
      if_else(String & String, is_ident_cont(h),
        _ => take_ident_go(t, SCon{h, acc}),
        _ => (String.reverse(acc), SCon{h, t}))

def take_num_go(s: String, +acc: String) -> String & String:
  match s:
    case SNil{}:
      (String.reverse(acc), SNil{})
    case SCon{+h, +t}:
      if_else(String & String, Char.is_digit(h),
        _ => take_num_go(t, SCon{h, acc}),
        _ => (String.reverse(acc), SCon{h, t}))

def sup_to_digit(+c: Char) -> SupDigit:
  if_else(SupDigit, Char.is_eq(c, '⁰'),
    _ => SupSome{'0'},
    _ => if_else(SupDigit, Char.is_eq(c, '¹'),
      _ => SupSome{'1'},
      _ => if_else(SupDigit, Char.is_eq(c, '²'),
        _ => SupSome{'2'},
        _ => if_else(SupDigit, Char.is_eq(c, '³'),
          _ => SupSome{'3'},
          _ => if_else(SupDigit, Char.is_eq(c, '⁴'),
            _ => SupSome{'4'},
            _ => if_else(SupDigit, Char.is_eq(c, '⁵'),
              _ => SupSome{'5'},
              _ => if_else(SupDigit, Char.is_eq(c, '⁶'),
                _ => SupSome{'6'},
                _ => if_else(SupDigit, Char.is_eq(c, '⁷'),
                  _ => SupSome{'7'},
                  _ => if_else(SupDigit, Char.is_eq(c, '⁸'),
                    _ => SupSome{'8'},
                    _ => if_else(SupDigit, Char.is_eq(c, '⁹'),
                      _ => SupSome{'9'},
                      _ => SupNone{}))))))))))

def match_sup(-R: Type, sd: SupDigit, on_none: Unit -> R, on_some: Char -> R) -> R:
  match sd:
    case SupNone{}:
      on_none(Unit{})
    case SupSome{d}:
      on_some(d)

def take_sup_go(s: String, +acc: String) -> String & String:
  match s:
    case SNil{}:
      (String.reverse(acc), SNil{})
    case SCon{+h, +t}:
      match_sup(String & String, sup_to_digit(h),
        _ => (String.reverse(acc), SCon{h, t}),
        d => take_sup_go(t, SCon{d, acc}))

def emit_nl_pair(+next_line: U32, p: U32 & String) -> LexStep:
  (ind, rest) = p
  LS_Emit{A.TNL{next_line, ind}, rest, next_line}

def emit_id_pair(+line: U32, h: Char, p: String & String) -> LexStep:
  (tail_id, rest) = p
  LS_Emit{A.TId{line, SCon{h, tail_id}}, rest, line}

def emit_num_pair(+line: U32, h: Char, p: String & String) -> LexStep:
  (tail_num, rest) = p
  LS_Emit{A.TNum{line, SCon{h, tail_num}}, rest, line}

def emit_sup_pair(+line: U32, d0: Char, p: String & String) -> LexStep:
  (tail_digits, rest) = p
  LS_Emit2{A.TSym{line, "^"}, A.TNum{line, SCon{d0, tail_digits}}, rest, line}

def step_sup(+h: Char, t: String, +line: U32) -> LexStep:
  match_sup(LexStep, sup_to_digit(h),
    _ => LS_Err{line, "unexpected character: '" ++ SCon{h, "'"}},
    d => emit_sup_pair(line, d, take_sup_go(t, SNil{})))

def step_sym(is_sym: Bool, +h: Char, t: String, +line: U32) -> LexStep:
  match is_sym:
    case True{}:
      LS_Emit{A.TSym{line, SCon{h, SNil{}}}, t, line}
    case False{}:
      step_sup(h, t, line)

def step_num(is_num: Bool, +h: Char, t: String, line: U32) -> LexStep:
  match is_num:
    case True{}:
      emit_num_pair(line, h, take_num_go(t, SNil{}))
    case False{}:
      step_sym(is_single_sym(h), h, t, line)

def step_id(is_id: Bool, +h: Char, t: String, line: U32) -> LexStep:
  match is_id:
    case True{}:
      emit_id_pair(line, h, take_ident_go(t, SNil{}))
    case False{}:
      step_num(Char.is_digit(h), h, t, line)

def step_arrow(is_gt: Bool, h2: Char, t2: String, +line: U32) -> LexStep:
  match is_gt:
    case True{}:
      LS_Emit{A.TSym{line, "->"}, t2, line}
    case False{}:
      LS_Emit{A.TSym{line, "-"}, SCon{h2, t2}, line}

def step_minus_next(t: String, +line: U32) -> LexStep:
  match t:
    case SNil{}:
      LS_Emit{A.TSym{line, "-"}, SNil{}, line}
    case SCon{+h2, t2}:
      step_arrow(Char.is_eq(h2, '>'), h2, t2, line)

def step_minus(is_minus: Bool, +h: Char, t: String, line: U32) -> LexStep:
  match is_minus:
    case True{}:
      step_minus_next(t, line)
    case False{}:
      step_id(is_ident_start(h), h, t, line)

def step_bang_eq(is_eq: Bool, t2: String, +line: U32) -> LexStep:
  match is_eq:
    case True{}:
      LS_Emit{A.TSym{line, "!="}, t2, line}
    case False{}:
      LS_Err{line, "unexpected '!' (did you mean '!='?)"}

def step_bang_next(t: String, line: U32) -> LexStep:
  match t:
    case SNil{}:
      LS_Err{line, "unexpected '!' (did you mean '!='?)"}
    case SCon{+h2, t2}:
      step_bang_eq(Char.is_eq(h2, '='), t2, line)

def step_bang(is_bang: Bool, +h: Char, t: String, line: U32) -> LexStep:
  match is_bang:
    case True{}:
      step_bang_next(t, line)
    case False{}:
      step_minus(Char.is_eq(h, '-'), h, t, line)

def step_hash(is_hash: Bool, +h: Char, t: String, line: U32) -> LexStep:
  match is_hash:
    case True{}:
      LS_Skip{skip_comment(t), line}
    case False{}:
      step_bang(Char.is_eq(h, '!'), h, t, line)

def step_ws(is_ws: Bool, +h: Char, t: String, line: U32) -> LexStep:
  match is_ws:
    case True{}:
      LS_Skip{t, line}
    case False{}:
      step_hash(Char.is_eq(h, '#'), h, t, line)

def step_nl(is_nl: Bool, +h: Char, t: String, line: U32) -> LexStep:
  match is_nl:
    case True{}:
      emit_nl_pair((line + 1 : U32), count_indent(t, 0))
    case False{}:
      step_ws(Bool.or(Char.is_eq(h, ' '), Bool.or(Char.is_eq(h, '\t'), Char.is_eq(h, '\r'))),
              h, t, line)

def lex_step(s: String, line: U32) -> LexStep:
  match s:
    case SNil{}:
      LS_EOF{}
    case SCon{+h, t}:
      step_nl(Char.is_eq(h, '\n'), h, t, line)

def rev_toks(xs: List<&2, A.Tok>, acc: List<&2, A.Tok>) -> List<&2, A.Tok>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      rev_toks(t, Con{h, acc})

def clean_nls_pair(l: U32, ind: U32, next_h: A.Tok, next_t: List<&2, A.Tok>) -> List<&2, A.Tok>:
  match next_h:
    case A.TNL{l2, ind2}:
      Con{A.TNL{l2, ind2}, next_t}
    case other:
      Con{A.TNL{l, ind}, Con{other, next_t}}

def clean_nls_after_nl(l: U32, ind: U32, rest: List<&2, A.Tok>) -> List<&2, A.Tok>:
  match rest:
    case Nil{}:
      Nil{}
    case Con{next_h, next_t}:
      clean_nls_pair(l, ind, next_h, next_t)

def clean_nls_head(h: A.Tok, rest: List<&2, A.Tok>) -> List<&2, A.Tok>:
  match h:
    case A.TNL{l, ind}:
      clean_nls_after_nl(l, ind, rest)
    case other:
      Con{other, rest}

def clean_nls(xs: List<&2, A.Tok>) -> List<&2, A.Tok>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      clean_nls_head(h, clean_nls(t))

def drop_leading_nl_head(h: A.Tok, t: List<&2, A.Tok>) -> List<&2, A.Tok>:
  match h:
    case A.TNL{_, _}:
      t
    case other:
      Con{other, t}

def drop_leading_nl(xs: List<&2, A.Tok>) -> List<&2, A.Tok>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      drop_leading_nl_head(h, t)

def lex_go(+fuel: Nat, s: String, +line: U32, +acc: List<&2, A.Tok>) -> LexRes:
  match fuel:
    case 0n:
      LErr{line, "lexer fuel exhausted"}
    case 1n+p:
      match_step(LexRes, lex_step(s, line),
        _ => LOk{drop_leading_nl(clean_nls(rev_toks(acc, Nil{})))},
        err_l => err_m => LErr{err_l, err_m},
        rest => next_l => lex_go(p, rest, next_l, acc),
        tok => rest => next_l => lex_go(p, rest, next_l, Con{tok, acc}),
        tok1 => tok2 => rest => next_l => lex_go(p, rest, next_l, Con{tok2, Con{tok1, acc}}))

def lex(+src: String) -> LexRes:
  lex_go(Nat.add(String.length(src), 16n), src, 1, Nil{})
