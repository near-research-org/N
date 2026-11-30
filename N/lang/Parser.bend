# N/lang/Parser.bend — Pure total recursive-descent + precedence-climbing parser for N v0.1
import Base
import ./AST.bend as A

type ProgRes is Data:
  ProgErr{line: U32, msg: String}
  ProgOk{stmts: List<&2, A.TopStmt>}

type EGoal is Data:
  GExpr{min_prec: U32}
  GClimb{min_prec: U32, lhs: A.Expr}
  GArgs{fn: String, acc: List<&2, A.Expr>}

def if_else(-R: Type, c: Bool, t: Unit -> R, f: Unit -> R) -> R:
  match c:
    case True{}:
      t(Unit{})
    case False{}:
      f(Unit{})

def bind_res(-X: Data, -Y: Data, r: A.ParseRes<&2, X>,
    k: X -> List<&2, A.Tok> -> A.ParseRes<&2, Y>) -> A.ParseRes<&2, Y>:
  match r:
    case A.PErr{l, m}:
      A.PErr{l, m}
    case A.POk{v, rest}:
      k(v, rest)

def match_toks(-R: Type, toks: List<&2, A.Tok>,
    on_nil: Unit -> R,
    on_con: A.Tok -> List<&2, A.Tok> -> R) -> R:
  match toks:
    case Nil{}:
      on_nil(Unit{})
    case Con{h, t}:
      on_con(h, t)

def match_tok(-R: Type, tok: A.Tok,
    on_id: U32 -> String -> R,
    on_num: U32 -> String -> R,
    on_sym: U32 -> String -> R,
    on_nl: U32 -> U32 -> R) -> R:
  match tok:
    case A.TId{l, s}:
      on_id(l, s)
    case A.TNum{l, s}:
      on_num(l, s)
    case A.TSym{l, s}:
      on_sym(l, s)
    case A.TNL{l, ind}:
      on_nl(l, ind)

def tok_line(toks: List<&2, A.Tok>) -> U32:
  match toks:
    case Nil{}:
      0
    case Con{h, _}:
      match h:
        case A.TId{l, _}: l
        case A.TNum{l, _}: l
        case A.TSym{l, _}: l
        case A.TNL{l, _}: l

def rev_exprs(xs: List<&2, A.Expr>, acc: List<&2, A.Expr>) -> List<&2, A.Expr>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      rev_exprs(t, Con{h, acc})

def rev_params(xs: List<&2, A.Param>, acc: List<&2, A.Param>) -> List<&2, A.Param>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      rev_params(t, Con{h, acc})

def rev_body(xs: List<&2, A.BodyStmt>, acc: List<&2, A.BodyStmt>) -> List<&2, A.BodyStmt>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      rev_body(t, Con{h, acc})

def rev_top(xs: List<&2, A.TopStmt>, acc: List<&2, A.TopStmt>) -> List<&2, A.TopStmt>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      rev_top(t, Con{h, acc})

def bin_prec(+sym: String) -> U32:
  if_else(U32, Bool.or(String.eq(sym, "="), String.eq(sym, "!=")),
    _ => 1,
    _ => if_else(U32, Bool.or(String.eq(sym, "+"), String.eq(sym, "-")),
      _ => 2,
      _ => if_else(U32, Bool.or(String.eq(sym, "*"), String.eq(sym, "/")),
        _ => 3,
        _ => if_else(U32, String.eq(sym, "^"),
          _ => 4,
          _ => 0))))

def next_bin_prec(+sym: String) -> U32:
  if_else(U32, String.eq(sym, "^"),
    _ => 4,
    _ => (bin_prec(sym) + 1 : U32))

def expect_sym(+want: String, toks: List<&2, A.Tok>) -> A.ParseRes<&2, Unit>:
  match toks:
    case Nil{}:
      A.PErr{0, "expected '" ++ want ++ "', reached end of file"}
    case Con{tok, rest}:
      match tok:
        case A.TSym{+l, +s}:
          if_else(A.ParseRes<&2, Unit>, String.eq(s, want),
            _ => A.POk{Unit{}, rest},
            _ => A.PErr{l, "expected '" ++ want ++ "', found '" ++ s ++ "'"})
        case A.TId{l, s}:
          A.PErr{l, "expected '" ++ want ++ "', found '" ++ s ++ "'"}
        case A.TNum{l, s}:
          A.PErr{l, "expected '" ++ want ++ "', found '" ++ s ++ "'"}
        case A.TNL{l, _}:
          A.PErr{l, "expected '" ++ want ++ "', found newline"}

def expect_id(what: String, toks: List<&2, A.Tok>) -> A.ParseRes<&2, String>:
  match toks:
    case Nil{}:
      A.PErr{0, "expected " ++ what ++ ", reached end of file"}
    case Con{tok, rest}:
      match tok:
        case A.TId{_, name}:
          A.POk{name, rest}
        case A.TNum{l, s}:
          A.PErr{l, "expected " ++ what ++ ", found number '" ++ s ++ "'"}
        case A.TSym{l, s}:
          A.PErr{l, "expected " ++ what ++ ", found '" ++ s ++ "'"}
        case A.TNL{l, _}:
          A.PErr{l, "expected " ++ what ++ ", found newline"}

def expect_eol(+toks: List<&2, A.Tok>) -> A.ParseRes<&2, Unit>:
  match toks:
    case Nil{}:
      A.POk{Unit{}, Nil{}}
    case Con{tok, rest}:
      match tok:
        case A.TNL{l, ind}:
          A.POk{Unit{}, Con{A.TNL{l, ind}, rest}}
        case A.TId{l, s}:
          A.PErr{l, "unexpected token '" ++ s ++ "' at end of line"}
        case A.TNum{l, s}:
          A.PErr{l, "unexpected number '" ++ s ++ "' at end of line"}
        case A.TSym{l, s}:
          A.PErr{l, "unexpected symbol '" ++ s ++ "' at end of line"}

# Single fuel-bounded expression parser (Pratt / precedence climbing + calls)
def parse_e(+fuel: Nat, goal: EGoal, toks: List<&2, A.Tok>) -> A.ParseRes<&2, A.Expr>:
  match fuel:
    case 0n:
      A.PErr{tok_line(toks), "expression parser fuel exhausted"}
    case 1n+p:
      match goal:
        case GExpr{+min_prec}:
          match toks:
            case Nil{}:
              A.PErr{0, "unexpected end of input in expression"}
            case Con{tok, +rest}:
              match tok:
                case A.TNum{_, val}:
                  parse_e(p, GClimb{min_prec, A.ENum{val}}, rest)
                case A.TId{_, +name}:
                  match rest:
                    case Nil{}:
                      parse_e(p, GClimb{min_prec, A.EVar{name}}, Nil{})
                    case Con{tok2, +rest2}:
                      match tok2:
                        case A.TSym{+l2, +s2}:
                          if_else(A.ParseRes<&2, A.Expr>, String.eq(s2, "("),
                            _ => match_toks(A.ParseRes<&2, A.Expr>, rest2,
                              _ => A.PErr{l2, "unclosed '(' in call to " ++ name},
                              tok3 => +rest3 =>
                                match_tok(A.ParseRes<&2, A.Expr>, tok3,
                                  l3 => s3 => bind_res(A.Expr, A.Expr,
                                    parse_e(p, GArgs{name, Nil{}}, Con{A.TId{l3, s3}, rest3}),
                                    call_e => r => parse_e(p, GClimb{min_prec, call_e}, r)),
                                  l3 => s3 => bind_res(A.Expr, A.Expr,
                                    parse_e(p, GArgs{name, Nil{}}, Con{A.TNum{l3, s3}, rest3}),
                                    call_e => r => parse_e(p, GClimb{min_prec, call_e}, r)),
                                  +l3 => +s3 => if_else(A.ParseRes<&2, A.Expr>, String.eq(s3, ")"),
                                    _ => parse_e(p, GClimb{min_prec, A.ECall{name, Nil{}}}, rest3),
                                    _ => bind_res(A.Expr, A.Expr,
                                      parse_e(p, GArgs{name, Nil{}}, Con{A.TSym{l3, s3}, rest3}),
                                      call_e => r => parse_e(p, GClimb{min_prec, call_e}, r))),
                                  l3 => _ => A.PErr{l3, "unexpected newline inside call to " ++ name})),
                            _ => parse_e(p, GClimb{min_prec, A.EVar{name}}, Con{A.TSym{l2, s2}, rest2}))
                        case other2:
                          parse_e(p, GClimb{min_prec, A.EVar{name}}, Con{other2, rest2})
                case A.TSym{+line, +sym}:
                  if_else(A.ParseRes<&2, A.Expr>, String.eq(sym, "-"),
                    _ => bind_res(A.Expr, A.Expr,
                           parse_e(p, GExpr{4}, rest),
                           arg => r => parse_e(p, GClimb{min_prec, A.EUn{"-", arg}}, r)),
                    _ => if_else(A.ParseRes<&2, A.Expr>, String.eq(sym, "("),
                      _ => bind_res(A.Expr, A.Expr,
                             parse_e(p, GExpr{1}, rest),
                             inner => r => bind_res(Unit, A.Expr,
                               expect_sym(")", r),
                               _ => r2 => parse_e(p, GClimb{min_prec, inner}, r2))),
                      _ => A.PErr{line, "unexpected symbol '" ++ sym ++ "' in expression"}))
                case A.TNL{line, _}:
                  A.PErr{line, "unexpected newline in expression"}

        case GClimb{+min_prec, +lhs}:
          match toks:
            case Nil{}:
              A.POk{lhs, Nil{}}
            case Con{tok, +rest}:
              match tok:
                case A.TSym{+tline, +sym}:
                  if_else(A.ParseRes<&2, A.Expr>, U32.is_ge(bin_prec(sym), min_prec),
                    _ => bind_res(A.Expr, A.Expr,
                           parse_e(p, GExpr{next_bin_prec(sym)}, rest),
                           rhs => r => parse_e(p, GClimb{min_prec, A.EBin{sym, lhs, rhs}}, r)),
                    _ => A.POk{lhs, Con{A.TSym{tline, sym}, rest}})
                case other:
                  A.POk{lhs, Con{other, rest}}

        case GArgs{+fn, +acc}:
          bind_res(A.Expr, A.Expr,
            parse_e(p, GExpr{1}, toks),
            +arg => rest =>
              match_toks(A.ParseRes<&2, A.Expr>, rest,
                _ => A.PErr{0, "expected ',' or ')' in call to " ++ fn},
                tok => +rest2 =>
                  match_tok(A.ParseRes<&2, A.Expr>, tok,
                    l => s => A.PErr{l, "expected ',' or ')' in call to " ++ fn ++ ", found '" ++ s ++ "'"},
                    l => s => A.PErr{l, "expected ',' or ')' in call to " ++ fn ++ ", found '" ++ s ++ "'"},
                    +l => +s => if_else(A.ParseRes<&2, A.Expr>, String.eq(s, ","),
                      _ => parse_e(p, GArgs{fn, Con{arg, acc}}, rest2),
                      _ => if_else(A.ParseRes<&2, A.Expr>, String.eq(s, ")"),
                        _ => A.POk{A.ECall{fn, rev_exprs(Con{arg, acc}, Nil{})}, rest2},
                        _ => A.PErr{l, "expected ',' or ')' in call to " ++ fn ++ ", found '" ++ s ++ "'"})),
                    l => _ => A.PErr{l, "expected ',' or ')' in call to " ++ fn ++ ", found newline"})))

def parse_expr(+toks: List<&2, A.Tok>) -> A.ParseRes<&2, A.Expr>:
  fuel = Nat.add(Nat.mul(List.length(&2, A.Tok, toks), 4n), 16n)
  parse_e(fuel, GExpr{1}, toks)

# Parse comma-separated parameter list after '(' has been consumed
def parse_params_go(+fuel: Nat, toks: List<&2, A.Tok>, +acc: List<&2, A.Param>) -> A.ParseRes<&2, List<&2, A.Param>>:
  match fuel:
    case 0n:
      A.PErr{tok_line(toks), "parameter list parser fuel exhausted"}
    case 1n+p:
      bind_res(String, List<&2, A.Param>,
        expect_id("parameter name", toks),
        +pname => r1 =>
          bind_res(Unit, List<&2, A.Param>,
            expect_sym(":", r1),
            _ => r2 =>
              bind_res(String, List<&2, A.Param>,
                expect_id("parameter type", r2),
                +pty => r3 =>
                  match_toks(A.ParseRes<&2, List<&2, A.Param>>, r3,
                    _ => A.PErr{0, "expected ',' or ')' in parameter list"},
                    tok => +r4 =>
                      match_tok(A.ParseRes<&2, List<&2, A.Param>>, tok,
                        l => s => A.PErr{l, "expected ',' or ')' in parameter list, found '" ++ s ++ "'"},
                        l => s => A.PErr{l, "expected ',' or ')' in parameter list, found '" ++ s ++ "'"},
                        +l => +s => if_else(A.ParseRes<&2, List<&2, A.Param>>, String.eq(s, ","),
                          _ => parse_params_go(p, r4, Con{A.Param{pname, pty}, acc}),
                          _ => if_else(A.ParseRes<&2, List<&2, A.Param>>, String.eq(s, ")"),
                            _ => A.POk{rev_params(Con{A.Param{pname, pty}, acc}, Nil{}), r4},
                            _ => A.PErr{l, "expected ',' or ')' in parameter list, found '" ++ s ++ "'"})),
                        l => _ => A.PErr{l, "expected ',' or ')' in parameter list, found newline"})))))

def parse_paren_params(toks: List<&2, A.Tok>) -> A.ParseRes<&2, List<&2, A.Param>>:
  match toks:
    case Nil{}:
      A.PErr{0, "unclosed '(' in parameter list"}
    case Con{tok, +rest}:
      match tok:
        case A.TSym{+l, +s}:
          if_else(A.ParseRes<&2, List<&2, A.Param>>, String.eq(s, ")"),
            _ => A.POk{Nil{}, rest},
            _ => A.PErr{l, "expected parameter name or ')', found '" ++ s ++ "'"})
        case other:
          +full = {Con{other, rest} : List<&2, A.Tok>}
          parse_params_go(Nat.add(List.length(&2, A.Tok, full), 8n), full, Nil{})

def parse_opt_params(toks: List<&2, A.Tok>) -> A.ParseRes<&2, List<&2, A.Param>>:
  match toks:
    case Nil{}:
      A.POk{Nil{}, Nil{}}
    case Con{tok, +rest}:
      match tok:
        case A.TSym{+l, +s}:
          if_else(A.ParseRes<&2, List<&2, A.Param>>, String.eq(s, "("),
            _ => parse_paren_params(rest),
            _ => A.POk{Nil{}, Con{A.TSym{l, s}, rest}})
        case other:
          A.POk{Nil{}, Con{other, rest}}

# Parse optional ': Type' annotation (returns "" if absent)
def parse_opt_colon_type(toks: List<&2, A.Tok>) -> A.ParseRes<&2, String>:
  match toks:
    case Nil{}:
      A.POk{"", Nil{}}
    case Con{tok, +rest}:
      match tok:
        case A.TSym{+l, +s}:
          if_else(A.ParseRes<&2, String>, String.eq(s, ":"),
            _ => expect_id("type name", rest),
            _ => A.POk{"", Con{A.TSym{l, s}, rest}})
        case other:
          A.POk{"", Con{other, rest}}

# Parse optional '-> RetType' annotation (returns "" if absent)
def parse_opt_arrow_type(toks: List<&2, A.Tok>) -> A.ParseRes<&2, String>:
  match toks:
    case Nil{}:
      A.POk{"", Nil{}}
    case Con{tok, +rest}:
      match tok:
        case A.TSym{+l, +s}:
          if_else(A.ParseRes<&2, String>, String.eq(s, "->"),
            _ => expect_id("return type", rest),
            _ => A.POk{"", Con{A.TSym{l, s}, rest}})
        case other:
          A.POk{"", Con{other, rest}}

# Parse a single statement inside a `law` block: let / require / hint / claim
def parse_body_stmt(toks: List<&2, A.Tok>) -> A.ParseRes<&2, A.BodyStmt>:
  match toks:
    case Nil{}:
      A.PErr{0, "unexpected end of file in law body"}
    case Con{tok, +rest}:
      match tok:
        case A.TId{+l, +w}:
          if_else(A.ParseRes<&2, A.BodyStmt>, String.eq(w, "let"),
            _ => bind_res(String, A.BodyStmt,
                   expect_id("variable name after 'let'", rest),
                   vname => r1 =>
                     bind_res(String, A.BodyStmt,
                       parse_opt_colon_type(r1),
                       vty => r2 =>
                         bind_res(Unit, A.BodyStmt,
                           expect_sym("=", r2),
                           _ => r3 =>
                             bind_res(A.Expr, A.BodyStmt,
                               parse_expr(r3),
                               val => r4 =>
                                 bind_res(Unit, A.BodyStmt,
                                   expect_eol(r4),
                                   _ => r5 => A.POk{A.SLet{vname, vty, val}, r5}))))),
            _ => if_else(A.ParseRes<&2, A.BodyStmt>, String.eq(w, "require"),
              _ => bind_res(A.Expr, A.BodyStmt,
                     parse_expr(rest),
                     cond => r1 =>
                       bind_res(Unit, A.BodyStmt,
                         expect_eol(r1),
                         _ => r2 => A.POk{A.SReq{cond}, r2})),
              _ => if_else(A.ParseRes<&2, A.BodyStmt>, String.eq(w, "hint"),
                _ => bind_res(A.Expr, A.BodyStmt,
                       parse_expr(rest),
                       cl => r1 =>
                         bind_res(Unit, A.BodyStmt,
                           expect_eol(r1),
                           _ => r2 => A.POk{A.SHint{cl}, r2})),
                _ => bind_res(A.Expr, A.BodyStmt,
                       parse_expr(Con{A.TId{l, w}, rest}),
                       cl => r1 =>
                         bind_res(Unit, A.BodyStmt,
                           expect_eol(r1),
                           _ => r2 => A.POk{A.SClaim{cl}, r2})))))
        case other:
          bind_res(A.Expr, A.BodyStmt,
            parse_expr(Con{other, rest}),
            cl => r1 =>
              bind_res(Unit, A.BodyStmt,
                expect_eol(r1),
                _ => r2 => A.POk{A.SClaim{cl}, r2}))

def parse_law_lines(+fuel: Nat, toks: List<&2, A.Tok>, +acc: List<&2, A.BodyStmt>) -> A.ParseRes<&2, List<&2, A.BodyStmt>>:
  match fuel:
    case 0n:
      A.PErr{tok_line(toks), "law body parser fuel exhausted"}
    case 1n+p:
      match toks:
        case Nil{}:
          A.POk{rev_body(acc, Nil{}), Nil{}}
        case Con{tok, +rest}:
          match tok:
            case A.TNL{+l, +ind}:
              if_else(A.ParseRes<&2, List<&2, A.BodyStmt>>, U32.is_gt(ind, 0),
                _ => bind_res(A.BodyStmt, List<&2, A.BodyStmt>,
                       parse_body_stmt(rest),
                       stmt => r1 => parse_law_lines(p, r1, Con{stmt, acc})),
                _ => A.POk{rev_body(acc, Nil{}), Con{A.TNL{l, ind}, rest}})
            case other:
              A.PErr{tok_line(Con{other, rest}), "expected newline inside law block"}

def parse_law_body(+law_line: U32, toks: List<&2, A.Tok>) -> A.ParseRes<&2, List<&2, A.BodyStmt>>:
  match toks:
    case Nil{}:
      A.PErr{law_line, "empty law body"}
    case Con{tok, +rest}:
      match tok:
        case A.TNL{+l, +ind}:
          if_else(A.ParseRes<&2, List<&2, A.BodyStmt>>, U32.is_gt(ind, 0),
            _ => bind_res(A.BodyStmt, List<&2, A.BodyStmt>,
                   parse_body_stmt(rest),
                   first => +r1 =>
                     parse_law_lines(Nat.add(List.length(&2, A.Tok, r1), 8n), r1, Con{first, Nil{}})),
            _ => A.PErr{l, "expected indented law body after ':'"})
        case other:
          # One-line inline law: `law name: 2 + 2 = 4`
          bind_res(A.BodyStmt, List<&2, A.BodyStmt>,
            parse_body_stmt(Con{other, rest}),
            stmt => r1 => A.POk{Con{stmt, Nil{}}, r1})

def parse_top_stmt(toks: List<&2, A.Tok>) -> A.ParseRes<&2, A.TopStmt>:
  match toks:
    case Nil{}:
      A.PErr{0, "unexpected end of file"}
    case Con{tok, +rest}:
      match tok:
        case A.TId{+l, +w}:
          if_else(A.ParseRes<&2, A.TopStmt>, String.eq(w, "eval"),
            _ => bind_res(A.Expr, A.TopStmt,
                   parse_expr(rest),
                   e => r1 =>
                     bind_res(Unit, A.TopStmt,
                       expect_eol(r1),
                       _ => r2 => A.POk{A.TEval{l, e}, r2})),
            _ => if_else(A.ParseRes<&2, A.TopStmt>, String.eq(w, "let"),
              _ => bind_res(String, A.TopStmt,
                     expect_id("variable name after 'let'", rest),
                     vname => r1 =>
                       bind_res(String, A.TopStmt,
                         parse_opt_colon_type(r1),
                         vty => r2 =>
                           bind_res(Unit, A.TopStmt,
                             expect_sym("=", r2),
                             _ => r3 =>
                               bind_res(A.Expr, A.TopStmt,
                                 parse_expr(r3),
                                 val => r4 =>
                                   bind_res(Unit, A.TopStmt,
                                     expect_eol(r4),
                                     _ => r5 => A.POk{A.TLet{l, vname, vty, val}, r5}))))),
              _ => if_else(A.ParseRes<&2, A.TopStmt>, String.eq(w, "def"),
                _ => bind_res(String, A.TopStmt,
                       expect_id("function name after 'def'", rest),
                       fname => r1 =>
                         bind_res(Unit, A.TopStmt,
                           expect_sym("(", r1),
                           _ => r2 =>
                             bind_res(List<&2, A.Param>, A.TopStmt,
                               parse_paren_params(r2),
                               params => r3 =>
                                 bind_res(String, A.TopStmt,
                                   parse_opt_arrow_type(r3),
                                   ret => r4 =>
                                     bind_res(Unit, A.TopStmt,
                                       expect_sym("=", r4),
                                       _ => r5 =>
                                         bind_res(A.Expr, A.TopStmt,
                                           parse_expr(r5),
                                           body => r6 =>
                                             bind_res(Unit, A.TopStmt,
                                               expect_eol(r6),
                                               _ => r7 => A.POk{A.TDef{l, fname, params, ret, body}, r7}))))))),
                _ => if_else(A.ParseRes<&2, A.TopStmt>, String.eq(w, "law"),
                  _ => bind_res(String, A.TopStmt,
                         expect_id("law name after 'law'", rest),
                         lname => r1 =>
                           bind_res(List<&2, A.Param>, A.TopStmt,
                             parse_opt_params(r1),
                             params => r2 =>
                               bind_res(Unit, A.TopStmt,
                                 expect_sym(":", r2),
                                 _ => r3 =>
                                   bind_res(List<&2, A.BodyStmt>, A.TopStmt,
                                     parse_law_body(l, r3),
                                     body => r4 => A.POk{A.TLaw{l, lname, params, body}, r4})))),
                  _ => bind_res(A.Expr, A.TopStmt,
                         parse_expr(Con{A.TId{l, w}, rest}),
                         cl => r1 =>
                           bind_res(Unit, A.TopStmt,
                             expect_eol(r1),
                             _ => r2 => A.POk{A.TClaim{l, cl}, r2}))))))
        case +other:
          cl_line = tok_line(Con{other, Nil{}})
          bind_res(A.Expr, A.TopStmt,
            parse_expr(Con{other, rest}),
            cl => r1 =>
              bind_res(Unit, A.TopStmt,
                expect_eol(r1),
                _ => r2 => A.POk{A.TClaim{cl_line, cl}, r2}))

def match_top_res(res: A.ParseRes<&2, A.TopStmt>,
    on_err: U32 -> String -> ProgRes,
    on_ok: A.TopStmt -> List<&2, A.Tok> -> ProgRes) -> ProgRes:
  match res:
    case A.PErr{l, m}:
      on_err(l, m)
    case A.POk{st, rest}:
      on_ok(st, rest)

def parse_top_go(+fuel: Nat, toks: List<&2, A.Tok>, +acc: List<&2, A.TopStmt>) -> ProgRes:
  match fuel:
    case 0n:
      ProgErr{tok_line(toks), "top-level parser fuel exhausted"}
    case 1n+p:
      match toks:
        case Nil{}:
          ProgOk{rev_top(acc, Nil{})}
        case Con{tok, +rest}:
          match tok:
            case A.TNL{+l, +ind}:
              if_else(ProgRes, U32.is_zero(ind),
                _ => parse_top_go(p, rest, acc),
                _ => ProgErr{l, "unexpected indentation at top level"})
            case other:
              match_top_res(parse_top_stmt(Con{other, rest}),
                l => m => ProgErr{l, m},
                st => r1 => parse_top_go(p, r1, Con{st, acc}))

def parse(+toks: List<&2, A.Tok>) -> ProgRes:
  parse_top_go(Nat.add(List.length(&2, A.Tok, toks), 16n), toks, Nil{})
