# N six-primitive prefix AST, total stack parser, module parser, and roundtrip proofs.
import Base

type Tok is Data:
  TTop{}
  TBot{}
  TLift{}
  TSeal{}
  TPar{}
  TSeq{}
  TAtom{name: String}

type Expr is Data:
  Top{}
  Bot{a: Expr}
  Lift{a: Expr}
  Seal{a: Expr}
  Par{a: Expr, b: Expr}
  Seq{a: Expr, b: Expr}
  Atom{name: String}

type Frame is Data:
  FBot{}
  FLift{}
  FSeal{}
  FPar1{}
  FPar2{a: Expr}
  FSeq1{}
  FSeq2{a: Expr}

type Decl is Data:
  Decl{line: U32, name: String, body: Expr}

type Module is Data:
  Module{rel: String, imports: List<&2, String>, decls: List<&2, Decl>}

type LineState is Data:
  LineState{
    rel: String,
    is_stdlib: Bool,
    ln: U32,
    seen_imp: Bool,
    blank_imp: Bool,
    seen_code: Bool,
    imps: List<&2, String>,
    decls: List<&2, Decl>
  }

def tok_of_str(+s: String) -> Tok:
  Bool.pick(Tok, String.eq(s, "⊤"), TTop{},
    Bool.pick(Tok, String.eq(s, "⊥"), TBot{},
      Bool.pick(Tok, String.eq(s, "↑"), TLift{},
        Bool.pick(Tok, String.eq(s, "▸"), TSeal{},
          Bool.pick(Tok, String.eq(s, "⊗"), TPar{},
            Bool.pick(Tok, String.eq(s, "∘"), TSeq{}, TAtom{s}))))))

def str_of_tok(t: Tok) -> String:
  match t:
    case TTop{}:
      "⊤"
    case TBot{}:
      "⊥"
    case TLift{}:
      "↑"
    case TSeal{}:
      "▸"
    case TPar{}:
      "⊗"
    case TSeq{}:
      "∘"
    case TAtom{s}:
      s

def is_primitive_tok(t: Tok) -> Bool:
  match t:
    case TAtom{_}:
      False{}
    case _:
      True{}

def is_primitive(s: String) -> Bool:
  is_primitive_tok(tok_of_str(s))

def is_ws_code(+c: U32) -> Bool:
  U32.is_eq(c, 32) || U32.is_eq(c, 9) || U32.is_eq(c, 13) || U32.is_eq(c, 10)

def flush_word(cur_rev: List<&2, Char>, acc: List<&2, String>) -> List<&2, String>:
  match cur_rev:
    case Nil{}:
      acc
    case Con{h, t}:
      Con{String.from_list(List.reverse(&2, Char, Con{h, t})), acc}

def tokenize.one(ws: Bool, c: U32, st: List<&2, Char> & List<&2, String>) -> List<&2, Char> & List<&2, String>:
  match ws:
    case True{}:
      (cur_rev, acc) = st
      (Nil{}, flush_word(cur_rev, acc))
    case False{}:
      (cur_rev, acc) = st
      (Con{Chr{c}, cur_rev}, acc)

def tokenize.go(cs: List<&2, Char>, st: List<&2, Char> & List<&2, String>) -> List<&2, String>:
  match cs:
    case Nil{}:
      (cur_rev, acc) = st
      List.reverse(&2, String, flush_word(cur_rev, acc))
    case Con{Chr{+c}, rest}:
      tokenize.go(rest, tokenize.one(is_ws_code(c), c, st))

def tokenize(line: String) -> List<&2, String>:
  tokenize.go(String.to_list(line), (Nil{}, Nil{}))

def lex_strings(xs: List<&2, String>) -> List<&2, Tok>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      Con{tok_of_str(s), lex_strings(rest)}

def reduce_frames(stack: List<&2, Frame>, e: Expr) -> Either<&2, &2, Expr, List<&2, Frame>>:
  match stack:
    case Nil{}:
      Inl{e}
    case Con{f, rest}:
      match f:
        case FBot{}:
          reduce_frames(rest, Bot{e})
        case FLift{}:
          reduce_frames(rest, Lift{e})
        case FSeal{}:
          reduce_frames(rest, Seal{e})
        case FPar1{}:
          Inr{Con{FPar2{e}, rest}}
        case FPar2{a}:
          reduce_frames(rest, Par{a, e})
        case FSeq1{}:
          Inr{Con{FSeq2{e}, rest}}
        case FSeq2{a}:
          reduce_frames(rest, Seq{a, e})

def parse_toks.step(tok: Tok, stack: List<&2, Frame>) -> Either<&2, &2, Expr, List<&2, Frame>>:
  match tok:
    case TTop{}:
      reduce_frames(stack, Top{})
    case TAtom{s}:
      reduce_frames(stack, Atom{s})
    case TBot{}:
      Inr{Con{FBot{}, stack}}
    case TLift{}:
      Inr{Con{FLift{}, stack}}
    case TSeal{}:
      Inr{Con{FSeal{}, stack}}
    case TPar{}:
      Inr{Con{FPar1{}, stack}}
    case TSeq{}:
      Inr{Con{FSeq1{}, stack}}

def parse_toks(toks: List<&2, Tok>, cur: Either<&2, &2, Expr, List<&2, Frame>>) -> Maybe<(Expr & List<&2, Tok>)>:
  match toks cur:
    case rem Inl{done}:
      Some{(done, rem)}
    case Nil{} Inr{_}:
      None{}
    case Con{t, rest} Inr{stack}:
      parse_toks(rest, parse_toks.step(t, stack))

def parse_one(toks: List<&2, Tok>) -> Maybe<(Expr & List<&2, Tok>)>:
  match toks:
    case Nil{}:
      None{}
    case Con{t, rest}:
      parse_toks(rest, parse_toks.step(t, Nil{}))

def parse_full.fin(res: Maybe<(Expr & List<&2, Tok>)>) -> Result<&2, &2, String, Expr>:
  match res:
    case None{}:
      Fail{"unexpected end of prefix expression"}
    case Some{(e, rem)}:
      match rem:
        case Nil{}:
          Done{e}
        case Con{h, _}:
          Fail{"trailing tokens after complete prefix expression: " ++ str_of_tok(h)}

def parse_full(strs: List<&2, String>) -> Result<&2, &2, String, Expr>:
  parse_full.fin(parse_one(lex_strings(strs)))

def parse_expr(src: String) -> Result<&2, &2, String, Expr>:
  parse_full(tokenize(src))

def encode_toks_acc(e: Expr, acc: List<&2, Tok>) -> List<&2, Tok>:
  match e:
    case Top{}:
      Con{TTop{}, acc}
    case Bot{a}:
      Con{TBot{}, encode_toks_acc(a, acc)}
    case Lift{a}:
      Con{TLift{}, encode_toks_acc(a, acc)}
    case Seal{a}:
      Con{TSeal{}, encode_toks_acc(a, acc)}
    case Par{a, b}:
      Con{TPar{}, encode_toks_acc(a, encode_toks_acc(b, acc))}
    case Seq{a, b}:
      Con{TSeq{}, encode_toks_acc(a, encode_toks_acc(b, acc))}
    case Atom{name}:
      Con{TAtom{name}, acc}

def encode_toks(e: Expr) -> List<&2, Tok>:
  encode_toks_acc(e, Nil{})

def toks_to_strings(ts: List<&2, Tok>) -> List<&2, String>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{str_of_tok(t), toks_to_strings(rest)}

def print_expr(e: Expr) -> String:
  String.join(toks_to_strings(encode_toks(e)), " ")

def parse_decl.body(+rel: String, +ln: U32, name: String, parsed: Result<&2, &2, String, Expr>) -> Result<&2, &2, String, Decl>:
  match parsed:
    case Fail{msg}:
      Fail{rel ++ ":" ++ U32.show(ln) ++ ": " ++ msg}
    case Done{body}:
      Done{Decl{ln, name, body}}

def parse_decl_toks(+rel: String, +ln: U32, toks: List<&2, String>) -> Result<&2, &2, String, Decl>:
  match toks:
    case Nil{}:
      Fail{rel ++ ":" ++ U32.show(ln) ++ ": empty declaration"}
    case Con{+name, +body_toks}:
      Bool.pick(Result<&2, &2, String, Decl>, String.eq(name, "↑"),
        Fail{rel ++ ":" ++ U32.show(ln) ++ ": legacy leading ↑ on declaration"},
        Bool.pick(Result<&2, &2, String, Decl>, is_primitive(name),
          Fail{rel ++ ":" ++ U32.show(ln) ++ ": cannot define primitive " ++ name},
          Bool.pick(Result<&2, &2, String, Decl>, List.is_empty(&2, String, body_toks),
            Fail{rel ++ ":" ++ U32.show(ln) ++ ": incomplete declaration " ++ name},
            parse_decl.body(rel, ln, name, parse_full(body_toks)))))

def step_decl(
  dres: Result<&2, &2, String, Decl>,
  rel: String, is_stdlib: Bool, next_ln: U32, seen_imp: Bool,
  imps: List<&2, String>, decls: List<&2, Decl>
) -> Result<&2, &2, String, LineState>:
  match dres:
    case Fail{e}:
      Fail{e}
    case Done{d}:
      Done{LineState{rel, is_stdlib, next_ln, seen_imp, False{}, True{}, imps, Con{d, decls}}}

def step_line(raw: String, has_more: Bool, st: LineState) -> Result<&2, &2, String, LineState>:
  LineState{+rel, +is_stdlib, +ln, +seen_imp, +blank_imp, +seen_code, +imps, +decls} = st
  +trimmed = String.trim(raw)
  +next_ln = (ln + 1 : U32)
  +is_blank = String.is_empty(trimmed)
  +is_comment = String.starts_with(trimmed, "#")
  +is_arrow = String.starts_with(trimmed, "←")
  +toks = tokenize(trimmed)
  +is_imp = Bool.not(is_blank) && Bool.not(is_comment) && Bool.not(seen_code) && Nat.is_eq(List.length(&2, String, toks), 1n) && String.contains(trimmed, "/")
  Bool.pick(Result<&2, &2, String, LineState>, is_blank,
    Bool.pick(Result<&2, &2, String, LineState>, is_stdlib && has_more,
      Fail{rel ++ ":" ++ U32.show(ln) ++ ": blank line forbidden in stdlib"},
      Done{LineState{rel, is_stdlib, next_ln, seen_imp, seen_imp && Bool.not(seen_code), seen_code, imps, decls}}),
    Bool.pick(Result<&2, &2, String, LineState>, is_comment,
      Bool.pick(Result<&2, &2, String, LineState>, is_stdlib || seen_imp || seen_code,
        Fail{rel ++ ":" ++ U32.show(ln) ++ ": comment forbidden here"},
        Done{LineState{rel, is_stdlib, next_ln, seen_imp, blank_imp, seen_code, imps, decls}}),
      Bool.pick(Result<&2, &2, String, LineState>, is_arrow,
        Fail{rel ++ ":" ++ U32.show(ln) ++ ": legacy ← import prefix"},
        Bool.pick(Result<&2, &2, String, LineState>, is_imp,
          Done{LineState{rel, is_stdlib, next_ln, True{}, False{}, False{}, Con{trimmed, imps}, decls}},
          Bool.pick(Result<&2, &2, String, LineState>, seen_imp && Bool.not(seen_code) && Bool.not(blank_imp),
            Fail{rel ++ ":" ++ U32.show(ln) ++ ": missing blank line between imports and declarations"},
            step_decl(parse_decl_toks(rel, ln, toks), rel, is_stdlib, next_ln, seen_imp, imps, decls))))))

def parse_lines(lines: List<&2, String>, cur: Result<&2, &2, String, LineState>) -> Result<&2, &2, String, Module>:
  match lines cur:
    case _ Fail{e}:
      Fail{e}
    case Nil{} Done{LineState{rel, _, _, _, _, _, imps, decls}}:
      Done{Module{rel, List.reverse(&2, String, imps), List.reverse(&2, Decl, decls)}}
    case Con{raw, +rest} Done{st}:
      +more = Bool.not(List.is_empty(&2, String, rest))
      parse_lines(rest, step_line(raw, more, st))

def parse_module(+rel: String, src: String) -> Result<&2, &2, String, Module>:
  init = {LineState{rel, String.starts_with(rel, "stdlib/"), 1, False{}, False{}, False{}, Nil{}, Nil{}} : LineState}
  parse_lines(String.lines(src), Done{init})

# ---- Formal Grammar & Self-Delimiting Prefix Roundtrip Proofs ----
law prim_tok_not_atom:
  for +s: String
  {is_primitive_tok(TAtom{s}) == False{} : Bool}

def prim_tok_not_atom(s):
  {==}

law parse_encode_stack:
  for +e: Expr
  for +rest: List<&2, Tok>
  for +stack: List<&2, Frame>
  {parse_toks(encode_toks_acc(e, rest), Inr{stack})
   == parse_toks(rest, reduce_frames(stack, e))
   : Maybe<(Expr & List<&2, Tok>)>}

def parse_encode_stack(e, rest, stack):
  match e:
    case Top{}:
      {==}
    case Atom{name}:
      {==}
    case Bot{a}:
      parse_encode_stack(a, rest, Con{FBot{}, stack})
    case Lift{a}:
      parse_encode_stack(a, rest, Con{FLift{}, stack})
    case Seal{a}:
      parse_encode_stack(a, rest, Con{FSeal{}, stack})
    case Par{+a, +b}:
      ih_a = parse_encode_stack(a, encode_toks_acc(b, rest), Con{FPar1{}, stack})
      ih_b = parse_encode_stack(b, rest, Con{FPar2{a}, stack})
      %ih_b : {parse_toks(encode_toks_acc(a, encode_toks_acc(b, rest)), Inr{Con{FPar1{}, stack}}) == _ : Maybe<(Expr & List<&2, Tok>)>}
      ih_a
    case Seq{+a, +b}:
      ih_a = parse_encode_stack(a, encode_toks_acc(b, rest), Con{FSeq1{}, stack})
      ih_b = parse_encode_stack(b, rest, Con{FSeq2{a}, stack})
      %ih_b : {parse_toks(encode_toks_acc(a, encode_toks_acc(b, rest)), Inr{Con{FSeq1{}, stack}}) == _ : Maybe<(Expr & List<&2, Tok>)>}
      ih_a

def parse_in_done(extra: List<&2, Tok>, e: Expr) -> {parse_toks(extra, Inl{e}) == Some{(e, extra)} : Maybe<(Expr & List<&2, Tok>)>}:
  match extra:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

law parse_encode_prefix:
  for +e: Expr
  for +extra: List<&2, Tok>
  {parse_toks(encode_toks_acc(e, extra), Inr{Nil{}})
   == Some{(e, extra)}
   : Maybe<(Expr & List<&2, Tok>)>}

def parse_encode_prefix(e, extra):
  s1 = parse_encode_stack(e, extra, Nil{})
  s2 = parse_in_done(extra, e)
  Equal.trans(
    Maybe<(Expr & List<&2, Tok>)>,
    parse_toks(encode_toks_acc(e, extra), Inr{Nil{}}),
    parse_toks(extra, Inl{e}),
    Some{(e, extra)},
    s1, s2)

law parse_encode_roundtrip:
  for +e: Expr
  {parse_one(encode_toks(e))
   == Some{(e, Nil{})}
   : Maybe<(Expr & List<&2, Tok>)>}

def parse_encode_roundtrip(e):
  match e:
    case Top{}:
      {==}
    case Atom{name}:
      {==}
    case Bot{a}:
      parse_encode_stack(a, Nil{}, [FBot{}])
    case Lift{a}:
      parse_encode_stack(a, Nil{}, [FLift{}])
    case Seal{a}:
      parse_encode_stack(a, Nil{}, [FSeal{}])
    case Par{+a, +b}:
      ih_a = parse_encode_stack(a, encode_toks_acc(b, Nil{}), [FPar1{}])
      ih_b = parse_encode_stack(b, Nil{}, [FPar2{a}])
      %ih_b : {parse_toks(encode_toks_acc(a, encode_toks_acc(b, Nil{})), Inr{[FPar1{}]}) == _ : Maybe<(Expr & List<&2, Tok>)>}
      ih_a
    case Seq{+a, +b}:
      ih_a = parse_encode_stack(a, encode_toks_acc(b, Nil{}), [FSeq1{}])
      ih_b = parse_encode_stack(b, Nil{}, [FSeq2{a}])
      %ih_b : {parse_toks(encode_toks_acc(a, encode_toks_acc(b, Nil{})), Inr{[FSeq1{}]}) == _ : Maybe<(Expr & List<&2, Tok>)>}
      ih_a

law parse_full_encode:
  for +e: Expr
  {parse_full.fin(parse_one(encode_toks(e)))
   == Done{e}
   : Result<&2, &2, String, Expr>}

def parse_full_encode(e):
  sym = Equal.sym(Maybe<(Expr & List<&2, Tok>)>, parse_one(encode_toks(e)), Some{(e, Nil{})}, parse_encode_roundtrip(e))
  %sym : {parse_full.fin(_) == Done{e} : Result<&2, &2, String, Expr>}
  {==}
