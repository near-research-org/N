import Base
import ./ast.bend as Ast
import ./lexer.bend as Lex

# ============================================================================
# Theory of N — Pure Bend 2 Recursive-Descent + Precedence-Climbing Parser
# (`n/parser.bend`)
#
# Zero `@unsafe`, zero `?TODO`, mandatory `Nat`-fuel termination.
# Parses all `.n` declaration forms (`import`, `alias`, `data`, `structure`,
# `category`, `def` including pattern-matching `| .nil => ...`, `witness`,
# `law`/`theorem`/`claim`, `laws (...)` desugared into `DLaw`s, and `axiom`),
# full math expressions, and logical propositions/types.
# ============================================================================

type StopKind is Data:
  StopRParen{}
  StopRBrack{}
  StopAngleR{}
  StopGt{}

type ParseOut is Data:
  OutExpr{expr: Ast.Expr, rest: List<&2, Lex.Token>}
  OutType{ty: Ast.TypeExpr, rest: List<&2, Lex.Token>}
  OutExprs{exprs: List<&2, Ast.Expr>, rest: List<&2, Lex.Token>}
  OutTypes{tys: List<&2, Ast.TypeExpr>, rest: List<&2, Lex.Token>}
  OutArms{arms: List<&2, Ast.MatchArm>, rest: List<&2, Lex.Token>}
  OutParams{params: List<&2, Ast.Param>, rest: List<&2, Lex.Token>}

type TypeFlags is Data:
  TypeFlags{allow_eq: Bool, allow_gt: Bool}

type ParseMode is Data:
  # Expressions
  MExpr{}
  MAdd{}
  MAddCont{lhs: Ast.Expr}
  MMul{}
  MMulCont{lhs: Ast.Expr}
  MUnary{}
  MPow{}
  MPostfix{}
  MPostfixCont{cur: Ast.Expr}
  MJuxtCont{fn: Ast.Expr, acc: List<&2, Ast.Expr>}
  MAtom{}
  MExprList{stop: StopKind, acc: List<&2, Ast.Expr>}
  MMatchArms{acc: List<&2, Ast.MatchArm>}
  MLamBinders{acc: List<&2, String>}
  # Types / Propositions
  MType{flags: TypeFlags}
  MOr{flags: TypeFlags}
  MAnd{flags: TypeFlags}
  MNot{flags: TypeFlags}
  MTypeAtom{}
  MTypeList{stop: StopKind, acc: List<&2, Ast.TypeExpr>}
  MQuantBinders{is_forall: Bool, names: List<&2, String>}
  # Parameters
  MParams{acc: List<&2, Ast.Param>}
  MParenParams{implicit: Bool, acc: List<&2, Ast.Param>}
  MAngleParams{acc: List<&2, Ast.Param>}

type RelOp is Data:
  REq{}
  RPEq{}
  RLe{}
  RGe{}
  RLt{}
  RGt{}
  RNeq{}

type StrListOut is Data:
  StrListOut{items: List<&2, String>, rest: List<&2, Lex.Token>}

type DottedOut is Data:
  DottedOut{had_dot: Bool, full: String, rest: List<&2, Lex.Token>}

# ----------------------------------------------------------------------------
# Control-Flow & Parser Combinators (Lazy, Affine-Safe)
# ----------------------------------------------------------------------------

def if_b(-R: Type, b: Bool, t: Unit -> R, e: Unit -> R) -> R:
  match b:
    case True{}:
      t(Unit{})
    case False{}:
      e(Unit{})

def on_expr(
  -R: Data,
  r: Result<&2, &2, String, ParseOut>,
  ok: @+e: Ast.Expr -> @+rest: List<&2, Lex.Token> -> Result<&2, &2, String, R>
) -> Result<&2, &2, String, R>:
  match r:
    case Fail{msg}:
      Fail{msg}
    case Done{OutExpr{+e, +rest}}:
      ok(e, rest)
    case Done{_}:
      Fail{"Parser internal error: expected expression result"}

def on_type(
  -R: Data,
  r: Result<&2, &2, String, ParseOut>,
  ok: @+t: Ast.TypeExpr -> @+rest: List<&2, Lex.Token> -> Result<&2, &2, String, R>
) -> Result<&2, &2, String, R>:
  match r:
    case Fail{msg}:
      Fail{msg}
    case Done{OutType{+t, +rest}}:
      ok(t, rest)
    case Done{_}:
      Fail{"Parser internal error: expected type result"}

def on_exprs(
  -R: Data,
  r: Result<&2, &2, String, ParseOut>,
  ok: @+es: List<&2, Ast.Expr> -> @+rest: List<&2, Lex.Token> -> Result<&2, &2, String, R>
) -> Result<&2, &2, String, R>:
  match r:
    case Fail{msg}:
      Fail{msg}
    case Done{OutExprs{+es, +rest}}:
      ok(es, rest)
    case Done{_}:
      Fail{"Parser internal error: expected expression-list result"}

def on_types(
  -R: Data,
  r: Result<&2, &2, String, ParseOut>,
  ok: @+ts: List<&2, Ast.TypeExpr> -> @+rest: List<&2, Lex.Token> -> Result<&2, &2, String, R>
) -> Result<&2, &2, String, R>:
  match r:
    case Fail{msg}:
      Fail{msg}
    case Done{OutTypes{+ts, +rest}}:
      ok(ts, rest)
    case Done{_}:
      Fail{"Parser internal error: expected type-list result"}

def on_arms(
  -R: Data,
  r: Result<&2, &2, String, ParseOut>,
  ok: @+arms: List<&2, Ast.MatchArm> -> @+rest: List<&2, Lex.Token> -> Result<&2, &2, String, R>
) -> Result<&2, &2, String, R>:
  match r:
    case Fail{msg}:
      Fail{msg}
    case Done{OutArms{+arms, +rest}}:
      ok(arms, rest)
    case Done{_}:
      Fail{"Parser internal error: expected match-arms result"}

def on_params(
  -R: Data,
  r: Result<&2, &2, String, ParseOut>,
  ok: @+ps: List<&2, Ast.Param> -> @+rest: List<&2, Lex.Token> -> Result<&2, &2, String, R>
) -> Result<&2, &2, String, R>:
  match r:
    case Fail{msg}:
      Fail{msg}
    case Done{OutParams{+ps, +rest}}:
      ok(ps, rest)
    case Done{_}:
      Fail{"Parser internal error: expected parameter-list result"}

def try_parse(
  -R: Data,
  r: Result<&2, &2, String, ParseOut>,
  ok: @+out: ParseOut -> Result<&2, &2, String, R>,
  fallback: Unit -> Result<&2, &2, String, R>
) -> Result<&2, &2, String, R>:
  match r:
    case Done{+out}:
      ok(out)
    case Fail{_}:
      fallback(Unit{})

def on_out_expr(
  -R: Type,
  out: ParseOut,
  ok: @+e: Ast.Expr -> @+rest: List<&2, Lex.Token> -> R,
  other: Unit -> R
) -> R:
  match out:
    case OutExpr{+e, +rest}:
      ok(e, rest)
    case _:
      other(Unit{})

def on_eapp(
  -R: Type,
  e: Ast.Expr,
  ok: @+args: List<&2, Ast.Expr> -> R,
  other: Unit -> R
) -> R:
  match e:
    case Ast.EApp{_, +args}:
      ok(args)
    case _:
      other(Unit{})

def on_maybe_str(
  -R: Type,
  m: Maybe<&2, String>,
  on_some: @+s: String -> R,
  on_none: Unit -> R
) -> R:
  match m:
    case Some{+s}:
      on_some(s)
    case None{}:
      on_none(Unit{})

def on_maybe_rel(
  -R: Type,
  m: Maybe<&2, RelOp>,
  on_some: @+op: RelOp -> R,
  on_none: Unit -> R
) -> R:
  match m:
    case Some{+op}:
      on_some(op)
    case None{}:
      on_none(Unit{})

def on_str_list(
  -R: Type,
  s: StrListOut,
  f: @+items: List<&2, String> -> @+rest: List<&2, Lex.Token> -> R
) -> R:
  match s:
    case StrListOut{+items, +rest}:
      f(items, rest)

def on_dotted(
  -R: Type,
  d: DottedOut,
  f: @+had_dot: Bool -> @+full: String -> @+rest: List<&2, Lex.Token> -> R
) -> R:
  match d:
    case DottedOut{+hd, +full, +rest}:
      f(hd, full, rest)

# ----------------------------------------------------------------------------
# Token Inspection & Stream Helpers
# ----------------------------------------------------------------------------

def tok_line(toks: List<&2, Lex.Token>) -> U32:
  match toks:
    case Nil{}:
      0
    case Con{Lex.Token{_, l}, _}:
      l

def err_at(toks: List<&2, Lex.Token>, msg: String) -> String:
  "Line " ++ U32.show(tok_line(toks)) ++ ": " ++ msg

def skip_nl(toks: List<&2, Lex.Token>) -> List<&2, Lex.Token>:
  match toks:
    case Con{Lex.Token{Lex.TKNewline{}, _}, rest}:
      skip_nl(rest)
    case other:
      other

def skip_sep(toks: List<&2, Lex.Token>) -> List<&2, Lex.Token>:
  match toks:
    case Con{Lex.Token{Lex.TKNewline{}, _}, rest}:
      skip_sep(rest)
    case Con{Lex.Token{Lex.TKSemi{}, _}, rest}:
      skip_sep(rest)
    case other:
      other

def drop1(toks: List<&2, Lex.Token>) -> List<&2, Lex.Token>:
  match toks:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def drop_opt_comma(toks: List<&2, Lex.Token>) -> List<&2, Lex.Token>:
  match toks:
    case Con{Lex.Token{Lex.TKComma{}, _}, rest}:
      rest
    case other:
      other

def is_top_kw(k: Lex.TokKind) -> Bool:
  match k:
    case Lex.TKImport{}: True{}
    case Lex.TKAlias{}: True{}
    case Lex.TKData{}: True{}
    case Lex.TKStruct{}: True{}
    case Lex.TKCategory{}: True{}
    case Lex.TKDef{}: True{}
    case Lex.TKWitness{}: True{}
    case Lex.TKLaw{}: True{}
    case Lex.TKTheorem{}: True{}
    case Lex.TKClaim{}: True{}
    case Lex.TKLaws{}: True{}
    case Lex.TKAxiom{}: True{}
    case _: False{}

def at_top_kw(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{k, _}, _}:
      is_top_kw(k)
    case Nil{}:
      True{}

def name_of_kind(k: Lex.TokKind) -> Maybe<&2, String>:
  match k:
    case Lex.TKIdent{s}: Some{s}
    case Lex.TKType{}: Some{"Type"}
    case Lex.TKProp{}: Some{"Prop"}
    case Lex.TKSorry{}: Some{"sorry"}
    case Lex.TKAxiom{}: Some{"axiom"}
    case Lex.TKAdmit{}: Some{"admit"}
    case _: None{}

def peek_ident(toks: List<&2, Lex.Token>) -> Maybe<&2, String>:
  match toks:
    case Con{Lex.Token{k, _}, _}:
      name_of_kind(k)
    case Nil{}:
      None{}

def is_tok_stop(stop: StopKind, toks: List<&2, Lex.Token>) -> Bool:
  match stop toks:
    case StopRParen{} Con{Lex.Token{Lex.TKRParen{}, _}, _}: True{}
    case StopRBrack{} Con{Lex.Token{Lex.TKRBrack{}, _}, _}: True{}
    case StopAngleR{} Con{Lex.Token{Lex.TKAngleR{}, _}, _}: True{}
    case StopGt{} Con{Lex.Token{Lex.TKGt{}, _}, _}: True{}
    case _ _: False{}

def is_tok_comma(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKComma{}, _}, _}: True{}
    case _: False{}

def is_tok_colon(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKColon{}, _}, _}: True{}
    case _: False{}

def is_tok_dot(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKDot{}, _}, _}: True{}
    case _: False{}

def is_tok_assign(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKEq{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKColonEq{}, _}, _}: True{}
    case _: False{}

def is_tok_rparen(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKRParen{}, _}, _}: True{}
    case _: False{}

def is_tok_rbrace(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKRBrace{}, _}, _}: True{}
    case _: False{}

def is_tok_lbrace(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKLBrace{}, _}, _}: True{}
    case _: False{}

def is_tok_lparen(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKLParen{}, _}, _}: True{}
    case _: False{}

def is_tok_lt(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKLt{}, _}, _}: True{}
    case _: False{}

def is_tok_gt(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKGt{}, _}, _}: True{}
    case _: False{}

def is_tok_norm(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKNorm{}, _}, _}: True{}
    case _: False{}

def is_tok_sq(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKSq{}, _}, _}: True{}
    case _: False{}

def is_tok_commr(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKCommR{}, _}, _}: True{}
    case _: False{}

def is_tok_dotr(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKDotR{}, _}, _}: True{}
    case _: False{}

def is_tok_fat_arrow(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKFatArrow{}, _}, _}: True{}
    case _: False{}

def is_tok_arrow(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKArrow{}, _}, _}: True{}
    case _: False{}

def is_tok_and(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKAnd{}, _}, _}: True{}
    case _: False{}

def is_tok_or(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKOr{}, _}, _}: True{}
    case _: False{}

def is_tok_in(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKIn{}, _}, _}: True{}
    case _: False{}

def is_tok_with(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKWith{}, _}, _}: True{}
    case _: False{}

def is_tok_where(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKWhere{}, _}, _}: True{}
    case _: False{}

def is_tok_pipe(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKPipe{}, _}, _}: True{}
    case _: False{}

def is_tok_caret(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKCaret{}, _}, _}: True{}
    case _: False{}

def is_add_op_tok(toks: List<&2, Lex.Token>) -> Maybe<&2, String>:
  match toks:
    case Con{Lex.Token{Lex.TKPlus{}, _}, _}: Some{"+"}
    case Con{Lex.Token{Lex.TKMinus{}, _}, _}: Some{"-"}
    case _: None{}

def is_mul_op_tok(toks: List<&2, Lex.Token>) -> Maybe<&2, String>:
  match toks:
    case Con{Lex.Token{Lex.TKStar{}, _}, _}: Some{"*"}
    case Con{Lex.Token{Lex.TKSlash{}, _}, _}: Some{"/"}
    case Con{Lex.Token{Lex.TKScale{}, _}, _}: Some{"scale"}
    case Con{Lex.Token{Lex.TKComp{}, _}, _}: Some{"comp"}
    case Con{Lex.Token{Lex.TKAct{}, _}, _}: Some{"act"}
    case _: None{}

def peek_rel_op(flags: TypeFlags, toks: List<&2, Lex.Token>) -> Maybe<&2, RelOp>:
  match flags toks:
    case _ Con{Lex.Token{Lex.TKSimeq{}, _}, _}: Some{REq{}}
    case TypeFlags{True{}, _} Con{Lex.Token{Lex.TKEq{}, _}, _}: Some{REq{}}
    case _ Con{Lex.Token{Lex.TKEquiv{}, _}, _}: Some{RPEq{}}
    case _ Con{Lex.Token{Lex.TKLe{}, _}, _}: Some{RLe{}}
    case _ Con{Lex.Token{Lex.TKGe{}, _}, _}: Some{RGe{}}
    case _ Con{Lex.Token{Lex.TKLt{}, _}, _}: Some{RLt{}}
    case TypeFlags{_, True{}} Con{Lex.Token{Lex.TKGt{}, _}, _}: Some{RGt{}}
    case _ Con{Lex.Token{Lex.TKNeq{}, _}, _}: Some{RNeq{}}
    case _ _: None{}

def flags_for_stop(stop: StopKind) -> TypeFlags:
  match stop:
    case StopGt{}: TypeFlags{True{}, False{}}
    case _: TypeFlags{True{}, True{}}

def make_rel(op: RelOp, lhs: Ast.Expr, rhs: Ast.Expr) -> Ast.TypeExpr:
  match op:
    case REq{}: Ast.TEq{lhs, rhs}
    case RPEq{}: Ast.TPEq{lhs, rhs}
    case RLe{}: Ast.TLe{lhs, rhs}
    case RGe{}: Ast.TLe{rhs, lhs}
    case RLt{}: Ast.TLt{lhs, rhs}
    case RGt{}: Ast.TLt{rhs, lhs}
    case RNeq{}: Ast.TNot{Ast.TEq{lhs, rhs}}

def make_div_or_frac(lhs: Ast.Expr, rhs: Ast.Expr) -> Ast.Expr:
  match lhs rhs:
    case Ast.ENum{n} Ast.ENum{d}:
      Ast.EFrac{n, d}
    case a b:
      Ast.EBin{"/", a, b}

def make_mul_node(+op: String, +lhs: Ast.Expr, +rhs: Ast.Expr) -> Ast.Expr:
  if_b(Ast.Expr, String.eq(op, "/"),
    _ => make_div_or_frac(lhs, rhs),
    _ => Ast.EBin{op, lhs, rhs})

def make_app_node(fn: Ast.Expr, args: List<&2, Ast.Expr>) -> Ast.Expr:
  match fn args:
    case Ast.EVar{+name} Con{+arg, Nil{}}:
      if_b(Ast.Expr, String.eq(name, "wilsonAction"),
        _ => Ast.EUn{"wilson", arg},
        _ => Ast.EApp{Ast.EVar{name}, Con{arg, Nil{}}})
    case f as:
      Ast.EApp{f, as}

def can_be_juxt_fn(e: Ast.Expr) -> Bool:
  match e:
    case Ast.EVar{_}: True{}
    case Ast.EField{_, _}: True{}
    case Ast.EApp{_, _}: True{}
    case _: False{}

def can_start_juxt_arg(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKIdent{_}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKNum{_}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKLParen{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKLBrack{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKAngleL{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKCommL{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKDotL{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKFrac{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKSorry{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKAxiom{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKAdmit{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKDot{}, _}, Con{Lex.Token{Lex.TKIdent{_}, _}, _}}: True{}
    case _: False{}

def is_ident_fat_arrow(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKIdent{_}, _}, Con{Lex.Token{Lex.TKFatArrow{}, _}, _}}: True{}
    case _: False{}

def is_ident_colon_ahead(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKIdent{_}, _}, rest}:
      match rest:
        case Con{Lex.Token{Lex.TKColon{}, _}, _}:
          True{}
        case other:
          is_ident_colon_ahead(other)
    case _:
      False{}

def is_dep_arrow_start(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKLParen{}, _}, r}:
      is_ident_colon_ahead(skip_nl(r))
    case Con{Lex.Token{Lex.TKLBrace{}, _}, r}:
      is_ident_colon_ahead(skip_nl(r))
    case _:
      False{}

def is_generic_type_start(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKIdent{_}, _}, Con{Lex.Token{Lex.TKLt{}, _}, _}}: True{}
    case _: False{}

def unwrap_paren_exprs(es: List<&2, Ast.Expr>) -> Ast.Expr:
  match es:
    case Con{single, Nil{}}:
      single
    case other:
      Ast.ETuple{other}

def wrap_lams(names: List<&2, String>, +ty: Maybe<&2, Ast.TypeExpr>, body: Ast.Expr) -> Ast.Expr:
  match names:
    case Nil{}:
      body
    case Con{n, rest}:
      Ast.ELam{n, ty, wrap_lams(rest, ty, body)}

def wrap_quant(names: List<&2, String>, +is_forall: Bool, +ty: Ast.TypeExpr, body: Ast.TypeExpr) -> Ast.TypeExpr:
  match names:
    case Nil{}:
      body
    case Con{+n, rest}:
      +inner = wrap_quant(rest, is_forall, ty, body)
      if_b(Ast.TypeExpr, is_forall,
        _ => Ast.TForall{n, ty, inner},
        _ => Ast.TExists{n, ty, inner})

def wrap_dep_arrows(names: List<&2, String>, +dom: Ast.TypeExpr, cod: Ast.TypeExpr) -> Ast.TypeExpr:
  match names:
    case Nil{}:
      cod
    case Con{n, rest}:
      Ast.TArrow{n, dom, wrap_dep_arrows(rest, dom, cod)}

def apply_type_args(args: List<&2, Ast.TypeExpr>, head: Ast.TypeExpr) -> Ast.TypeExpr:
  match args:
    case Nil{}:
      head
    case Con{a, rest}:
      apply_type_args(rest, Ast.TApp{head, a})

def collect_dotted_name(toks: List<&2, Lex.Token>, had_dot: Bool, acc: String) -> DottedOut:
  match toks:
    case Con{Lex.Token{Lex.TKDot{}, _}, Con{Lex.Token{Lex.TKIdent{fld}, _}, rest}}:
      collect_dotted_name(rest, True{}, acc ++ "." ++ fld)
    case other:
      DottedOut{had_dot, acc, other}

def scan_binder_names(toks: List<&2, Lex.Token>, acc: List<&2, String>) -> StrListOut:
  match toks:
    case Con{Lex.Token{Lex.TKIdent{n}, _}, rest}:
      scan_binder_names(rest, Con{n, acc})
    case other:
      StrListOut{List.reverse(&2, String, acc), other}

def scan_arm_paren_binders(toks: List<&2, Lex.Token>, acc: List<&2, String>) -> StrListOut:
  match toks:
    case Con{Lex.Token{Lex.TKNewline{}, _}, rest}:
      scan_arm_paren_binders(rest, acc)
    case Con{Lex.Token{Lex.TKComma{}, _}, rest}:
      scan_arm_paren_binders(rest, acc)
    case Con{Lex.Token{Lex.TKRParen{}, _}, rest}:
      StrListOut{List.reverse(&2, String, acc), rest}
    case Con{Lex.Token{Lex.TKIdent{n}, _}, rest}:
      scan_arm_paren_binders(rest, Con{n, acc})
    case other:
      StrListOut{List.reverse(&2, String, acc), other}

def scan_arm_binders(toks: List<&2, Lex.Token>, acc: List<&2, String>) -> StrListOut:
  match toks:
    case Con{Lex.Token{Lex.TKIdent{n}, _}, rest}:
      scan_arm_binders(rest, Con{n, acc})
    case Con{Lex.Token{Lex.TKLParen{}, _}, rest}:
      scan_arm_paren_binders(rest, acc)
    case other:
      StrListOut{List.reverse(&2, String, acc), other}

def make_params_for_names(names: List<&2, String>, +ty: Ast.TypeExpr, +imp: Bool, acc: List<&2, Ast.Param>) -> List<&2, Ast.Param>:
  match names:
    case Nil{}:
      acc
    case Con{n, rest}:
      make_params_for_names(rest, ty, imp, Con{Ast.Param{n, ty, imp}, acc})

def scan_import_path(toks: List<&2, Lex.Token>, acc: String) -> DottedOut:
  match toks:
    case Con{Lex.Token{Lex.TKDot{}, _}, Con{Lex.Token{Lex.TKIdent{seg}, _}, rest}}:
      scan_import_path(rest, acc ++ "." ++ seg)
    case other:
      DottedOut{False{}, acc, other}

def last_param_name(ps: List<&2, Ast.Param>, cur: String) -> String:
  match ps:
    case Nil{}:
      cur
    case Con{Ast.Param{n, _, _}, rest}:
      last_param_name(rest, n)

def is_cont_tok(toks: List<&2, Lex.Token>) -> Bool:
  match toks:
    case Con{Lex.Token{Lex.TKAnd{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKOr{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKArrow{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKSimeq{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKEquiv{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKLe{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKGe{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKLt{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKGt{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKNeq{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKPlus{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKStar{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKSlash{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKScale{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKComp{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKAct{}, _}, _}: True{}
    case Con{Lex.Token{Lex.TKCaret{}, _}, _}: True{}
    case _: False{}

def peek_cont(+toks: List<&2, Lex.Token>) -> List<&2, Lex.Token>:
  +after_nl = skip_nl(toks)
  if_b(List<&2, Lex.Token>, is_cont_tok(after_nl),
    _ => after_nl,
    _ => toks)

# ----------------------------------------------------------------------------
# Unified Mutually-Recursive Expression / Type / Param Parser (`parse_core`)
# ----------------------------------------------------------------------------

def parse_core(+fuel: Nat, mode: ParseMode, +toks: List<&2, Lex.Token>) -> Result<&2, &2, String, ParseOut>:
  match fuel mode toks:
    case 0n _ _:
      Fail{err_at(toks, "parser fuel exhausted (nesting too deep)")}

    # --- Full Expression: skip leading newline, then let / fun / match / x ↦ / additive ---
    case 1n+f MExpr{} Con{Lex.Token{Lex.TKNewline{}, _}, r1}:
      parse_core(f, MExpr{}, r1)
    case 1n+f MExpr{} Con{Lex.Token{Lex.TKLet{}, _}, +r1}:
      on_maybe_str(Result<&2, &2, String, ParseOut>, peek_ident(skip_nl(r1)),
        +vname =>
          +r2 = skip_nl(drop1(skip_nl(r1)))
          if_b(Result<&2, &2, String, ParseOut>, is_tok_colon(r2),
            _ => on_type(ParseOut, parse_core(f, MType{TypeFlags{False{}, True{}}}, skip_nl(drop1(r2))),
              +_ty => +r3 =>
                if_b(Result<&2, &2, String, ParseOut>, is_tok_assign(skip_nl(r3)),
                  _ => on_expr(ParseOut, parse_core(f, MExpr{}, skip_nl(drop1(skip_nl(r3)))),
                    +val => +r4 =>
                      +r5 = skip_nl(r4)
                      +r6 = if_b(List<&2, Lex.Token>, is_tok_in(r5), _ => skip_nl(drop1(r5)), _ => r5)
                      on_expr(ParseOut, parse_core(f, MExpr{}, r6),
                        +body => +r7 => Done{OutExpr{Ast.ELet{vname, val, body}, r7}})),
                  _ => Fail{err_at(r3, "expected '=' or ':=' in let binding")})),
            _ => if_b(Result<&2, &2, String, ParseOut>, is_tok_assign(r2),
              _ => on_expr(ParseOut, parse_core(f, MExpr{}, skip_nl(drop1(r2))),
                +val => +r4 =>
                  +r5 = skip_nl(r4)
                  +r6 = if_b(List<&2, Lex.Token>, is_tok_in(r5), _ => skip_nl(drop1(r5)), _ => r5)
                  on_expr(ParseOut, parse_core(f, MExpr{}, r6),
                    +body => +r7 => Done{OutExpr{Ast.ELet{vname, val, body}, r7}})),
              _ => Fail{err_at(r2, "expected '=' or ':=' in let binding")})),
        _ => Fail{err_at(r1, "expected identifier after 'let'")})
    case 1n+f MExpr{} Con{Lex.Token{Lex.TKFun{}, _}, r1}:
      parse_core(f, MLamBinders{Nil{}}, skip_nl(r1))
    case 1n+f MExpr{} Con{Lex.Token{Lex.TKMatch{}, _}, r1}:
      on_expr(ParseOut, parse_core(f, MExpr{}, skip_nl(r1)),
        +scrut => +r2 =>
          +r3 = skip_nl(r2)
          +r4 = if_b(List<&2, Lex.Token>, is_tok_with(r3), _ => skip_nl(drop1(r3)), _ => r3)
          on_arms(ParseOut, parse_core(f, MMatchArms{Nil{}}, r4),
            +arms => +r5 => Done{OutExpr{Ast.EMatch{scrut, arms}, r5}}))
    case 1n+f MExpr{} +o:
      if_b(Result<&2, &2, String, ParseOut>, is_ident_fat_arrow(o),
        _ => on_maybe_str(Result<&2, &2, String, ParseOut>, peek_ident(o),
          +vname => on_expr(ParseOut, parse_core(f, MExpr{}, skip_nl(drop1(drop1(o)))),
            +body => +r2 => Done{OutExpr{Ast.ELam{vname, None{}, body}, r2}}),
          _ => Fail{err_at(o, "expected lambda binder")}),
        _ => parse_core(f, MAdd{}, o))

    # --- Lambda Binders after `fun` ---
    case 1n+f MLamBinders{acc} Con{Lex.Token{Lex.TKNewline{}, _}, r1}:
      parse_core(f, MLamBinders{acc}, r1)
    case 1n+f MLamBinders{+acc} Con{Lex.Token{Lex.TKFatArrow{}, _}, r1}:
      on_expr(ParseOut, parse_core(f, MExpr{}, skip_nl(r1)),
        +body => +r2 => Done{OutExpr{wrap_lams(List.reverse(&2, String, acc), None{}, body), r2}})
    case 1n+f MLamBinders{+acc} Con{Lex.Token{Lex.TKColon{}, _}, r1}:
      on_type(ParseOut, parse_core(f, MType{TypeFlags{True{}, True{}}}, skip_nl(r1)),
        +ty => +r2 =>
          if_b(Result<&2, &2, String, ParseOut>, is_tok_fat_arrow(skip_nl(r2)),
            _ => on_expr(ParseOut, parse_core(f, MExpr{}, skip_nl(drop1(skip_nl(r2)))),
              +body => +r3 => Done{OutExpr{wrap_lams(List.reverse(&2, String, acc), Some{ty}, body), r3}}),
            _ => Fail{err_at(r2, "expected '=>' or '↦' after lambda type")}))
    case 1n+f MLamBinders{+acc} Con{Lex.Token{Lex.TKLParen{}, _}, r1}:
      on_str_list(Result<&2, &2, String, ParseOut>, scan_binder_names(skip_nl(r1), Nil{}),
        +names => +r2 =>
          if_b(Result<&2, &2, String, ParseOut>, is_tok_colon(skip_nl(r2)),
            _ => on_type(ParseOut, parse_core(f, MType{TypeFlags{True{}, True{}}}, skip_nl(drop1(skip_nl(r2)))),
              +ty => +r3 =>
                if_b(Result<&2, &2, String, ParseOut>, is_tok_rparen(skip_nl(r3)),
                  _ => on_expr(ParseOut, parse_core(f, MLamBinders{Nil{}}, skip_nl(drop1(skip_nl(r3)))),
                    +body => +r4 => Done{OutExpr{wrap_lams(List.reverse(&2, String, acc), None{}, wrap_lams(names, Some{ty}, body)), r4}}),
                  _ => Fail{err_at(r3, "expected ')' in lambda parameter")})),
            _ => Fail{err_at(r2, "expected ':' in parenthesized lambda parameter")}))
    case 1n+f MLamBinders{acc} Con{Lex.Token{Lex.TKIdent{n}, _}, r1}:
      parse_core(f, MLamBinders{Con{n, acc}}, r1)
    case 1n+f MLamBinders{_} other:
      Fail{err_at(other, "expected binder or '=>' in 'fun' expression")}

    # --- Match Arms: `| ctor binders => body` ---
    case 1n+f MMatchArms{acc} Con{Lex.Token{Lex.TKNewline{}, _}, r1}:
      parse_core(f, MMatchArms{acc}, r1)
    case 1n+f MMatchArms{+acc} Con{Lex.Token{Lex.TKPipe{}, _}, r1}:
      +r2 = skip_nl(r1)
      +has_dot = is_tok_dot(r2)
      +r3 = if_b(List<&2, Lex.Token>, has_dot, _ => drop1(r2), _ => r2)
      on_maybe_str(Result<&2, &2, String, ParseOut>, peek_ident(r3),
        +cname =>
          +ctor = if_b(String, has_dot, _ => "." ++ cname, _ => cname)
          on_str_list(Result<&2, &2, String, ParseOut>, scan_arm_binders(drop1(r3), Nil{}),
            +binders => +r4 =>
              if_b(Result<&2, &2, String, ParseOut>, is_tok_fat_arrow(skip_nl(r4)),
                _ => on_expr(ParseOut, parse_core(f, MExpr{}, skip_nl(drop1(skip_nl(r4)))),
                  +body => +r5 => parse_core(f, MMatchArms{Con{Ast.MatchArm{ctor, binders, body}, acc}}, r5)),
                _ => Fail{err_at(r4, "expected '=>' in match arm")})),
        _ => Fail{err_at(r3, "expected constructor name after '|'")})
    case 1n+f MMatchArms{acc} other:
      Done{OutArms{List.reverse(&2, Ast.MatchArm, acc), other}}

    # --- Additive: `+`, `-` ---
    case 1n+f MAdd{} ts:
      on_expr(ParseOut, parse_core(f, MMul{}, ts),
        +lhs => +r1 => parse_core(f, MAddCont{lhs}, r1))

    case 1n+f MAddCont{+lhs} +ts:
      +c = peek_cont(ts)
      on_maybe_str(Result<&2, &2, String, ParseOut>, is_add_op_tok(c),
        +op => on_expr(ParseOut, parse_core(f, MMul{}, skip_nl(drop1(c))),
          +rhs => +r2 => parse_core(f, MAddCont{Ast.EBin{op, lhs, rhs}}, r2)),
        _ => Done{OutExpr{lhs, ts}})

    # --- Multiplicative: `*`, `/`, `•`, `∘`, `▷` ---
    case 1n+f MMul{} ts:
      on_expr(ParseOut, parse_core(f, MUnary{}, ts),
        +lhs => +r1 => parse_core(f, MMulCont{lhs}, r1))

    case 1n+f MMulCont{+lhs} +ts:
      +c = peek_cont(ts)
      on_maybe_str(Result<&2, &2, String, ParseOut>, is_mul_op_tok(c),
        +op => on_expr(ParseOut, parse_core(f, MUnary{}, skip_nl(drop1(c))),
          +rhs => +r2 => parse_core(f, MMulCont{make_mul_node(op, lhs, rhs)}, r2)),
        _ => Done{OutExpr{lhs, ts}})

    # --- Unary prefix: `-` ---
    case 1n+f MUnary{} Con{Lex.Token{Lex.TKMinus{}, _}, r1}:
      on_expr(ParseOut, parse_core(f, MUnary{}, skip_nl(r1)),
        +arg => +r2 => Done{OutExpr{Ast.EUn{"neg", arg}, r2}})
    case 1n+f MUnary{} other:
      parse_core(f, MPow{}, other)

    # --- Power: `^` (right-associative) ---
    case 1n+f MPow{} ts:
      on_expr(ParseOut, parse_core(f, MPostfix{}, ts),
        +base => +r1 =>
          +c = peek_cont(r1)
          if_b(Result<&2, &2, String, ParseOut>, is_tok_caret(c),
            _ => on_expr(ParseOut, parse_core(f, MUnary{}, skip_nl(drop1(c))),
              +exp => +r2 => Done{OutExpr{Ast.EBin{"^", base, exp}, r2}}),
            _ => Done{OutExpr{base, r1}}))

    # --- Postfix: `.field`, `(args)`, `†`, `⁻¹`, `²`, same-line juxtaposition ---
    case 1n+f MPostfix{} ts:
      on_expr(ParseOut, parse_core(f, MAtom{}, ts),
        +atom => +r1 => parse_core(f, MPostfixCont{atom}, r1))

    case 1n+f MPostfixCont{+cur} Con{Lex.Token{Lex.TKDot{}, _}, +r1}:
      on_maybe_str(Result<&2, &2, String, ParseOut>, peek_ident(r1),
        +fld => parse_core(f, MPostfixCont{Ast.EField{cur, fld}}, drop1(r1)),
        _ => Fail{err_at(r1, "expected field name after '.'")})
    case 1n+f MPostfixCont{+cur} Con{Lex.Token{Lex.TKLParen{}, _}, r1}:
      on_exprs(ParseOut, parse_core(f, MExprList{StopRParen{}, Nil{}}, skip_nl(r1)),
        +args => +r2 => parse_core(f, MPostfixCont{make_app_node(cur, args)}, r2))
    case 1n+f MPostfixCont{cur} Con{Lex.Token{Lex.TKDag{}, _}, r1}:
      parse_core(f, MPostfixCont{Ast.EUn{"dag", cur}}, r1)
    case 1n+f MPostfixCont{cur} Con{Lex.Token{Lex.TKInv{}, _}, r1}:
      parse_core(f, MPostfixCont{Ast.EUn{"inv", cur}}, r1)
    case 1n+f MPostfixCont{cur} Con{Lex.Token{Lex.TKSq{}, _}, r1}:
      parse_core(f, MPostfixCont{Ast.EUn{"sq", cur}}, r1)
    case 1n+f MPostfixCont{+cur} +o:
      if_b(Result<&2, &2, String, ParseOut>, Bool.and(can_be_juxt_fn(cur), can_start_juxt_arg(o)),
        _ => parse_core(f, MJuxtCont{cur, Nil{}}, o),
        _ => Done{OutExpr{cur, o}})

    case 1n+f MJuxtCont{+fn, +acc} +ts:
      if_b(Result<&2, &2, String, ParseOut>, can_start_juxt_arg(ts),
        _ => on_expr(ParseOut, parse_core(f, MAtom{}, ts),
          +arg => +r1 =>
            on_expr(ParseOut, parse_core(f, MPostfixCont{arg}, r1),
              +arg2 => +r2 => parse_core(f, MJuxtCont{fn, Con{arg2, acc}}, r2))),
        _ => Done{OutExpr{make_app_node(fn, List.reverse(&2, Ast.Expr, acc)), ts}})

    # --- Expression Atoms ---
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKNum{v}, _}, r1}:
      Done{OutExpr{Ast.ENum{v}, r1}}
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKIdent{n}, _}, r1}:
      Done{OutExpr{Ast.EVar{n}, r1}}
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKSorry{}, _}, r1}:
      Done{OutExpr{Ast.EVar{"sorry"}, r1}}
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKAxiom{}, _}, r1}:
      Done{OutExpr{Ast.EVar{"axiom"}, r1}}
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKAdmit{}, _}, r1}:
      Done{OutExpr{Ast.EVar{"admit"}, r1}}
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKType{}, _}, r1}:
      Done{OutExpr{Ast.EVar{"Type"}, r1}}
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKProp{}, _}, r1}:
      Done{OutExpr{Ast.EVar{"Prop"}, r1}}
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKStr{s}, _}, r1}:
      Done{OutExpr{Ast.EVar{"\"" ++ s ++ "\""}, r1}}
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKDot{}, _}, +r1}:
      on_maybe_str(Result<&2, &2, String, ParseOut>, peek_ident(r1),
        +n => Done{OutExpr{Ast.EVar{"." ++ n}, drop1(r1)}},
        _ => Fail{err_at(r1, "expected identifier after '.'")})
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKLParen{}, _}, r1}:
      on_exprs(ParseOut, parse_core(f, MExprList{StopRParen{}, Nil{}}, skip_nl(r1)),
        +es => +r2 => Done{OutExpr{unwrap_paren_exprs(es), r2}})
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKLBrack{}, _}, r1}:
      on_exprs(ParseOut, parse_core(f, MExprList{StopRBrack{}, Nil{}}, skip_nl(r1)),
        +es => +r2 => Done{OutExpr{Ast.EList{es}, r2}})
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKAngleL{}, _}, r1}:
      on_exprs(ParseOut, parse_core(f, MExprList{StopAngleR{}, Nil{}}, skip_nl(r1)),
        +es => +r2 => Done{OutExpr{Ast.ETuple{es}, r2}})
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKNorm{}, _}, r1}:
      on_expr(ParseOut, parse_core(f, MExpr{}, skip_nl(r1)),
        +inner => +r2 =>
          +r3 = skip_nl(r2)
          if_b(Result<&2, &2, String, ParseOut>, is_tok_norm(r3),
            _ =>
              +r4 = drop1(r3)
              +r5 = if_b(List<&2, Lex.Token>, is_tok_sq(r4), _ => drop1(r4), _ => r4)
              Done{OutExpr{Ast.EUn{"normSq", inner}, r5}},
            _ => Fail{err_at(r3, "expected closing '‖' in norm expression")}))
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKCommL{}, _}, r1}:
      on_expr(ParseOut, parse_core(f, MExpr{}, skip_nl(r1)),
        +a => +r2 =>
          if_b(Result<&2, &2, String, ParseOut>, is_tok_comma(skip_nl(r2)),
            _ => on_expr(ParseOut, parse_core(f, MExpr{}, skip_nl(drop1(skip_nl(r2)))),
              +b => +r3 =>
                if_b(Result<&2, &2, String, ParseOut>, is_tok_commr(skip_nl(r3)),
                  _ => Done{OutExpr{Ast.EBin{"comm", a, b}, drop1(skip_nl(r3))}},
                  _ => Fail{err_at(r3, "expected closing '⁆'")})),
            _ => Fail{err_at(r2, "expected ',' inside commutator ⁅a, b⁆")}))
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKDotL{}, _}, r1}:
      on_expr(ParseOut, parse_core(f, MExpr{}, skip_nl(r1)),
        +a => +r2 =>
          if_b(Result<&2, &2, String, ParseOut>, is_tok_comma(skip_nl(r2)),
            _ => on_expr(ParseOut, parse_core(f, MExpr{}, skip_nl(drop1(skip_nl(r2)))),
              +b => +r3 =>
                if_b(Result<&2, &2, String, ParseOut>, is_tok_dotr(skip_nl(r3)),
                  _ => Done{OutExpr{Ast.EBin{"dot", a, b}, drop1(skip_nl(r3))}},
                  _ => Fail{err_at(r3, "expected closing '⟫'")})),
            _ => Fail{err_at(r2, "expected ',' inside inner product ⟪a, b⟫")}))
    case 1n+f MAtom{} Con{Lex.Token{Lex.TKFrac{}, _}, +r1}:
      if_b(Result<&2, &2, String, ParseOut>, is_tok_lbrace(skip_nl(r1)),
        _ => on_expr(ParseOut, parse_core(f, MExpr{}, skip_nl(drop1(skip_nl(r1)))),
          +num => +r2 =>
            if_b(Result<&2, &2, String, ParseOut>, is_tok_rbrace(skip_nl(r2)),
              _ =>
                +r3 = skip_nl(drop1(skip_nl(r2)))
                if_b(Result<&2, &2, String, ParseOut>, is_tok_lbrace(r3),
                  _ => on_expr(ParseOut, parse_core(f, MExpr{}, skip_nl(drop1(r3))),
                    +den => +r4 =>
                      if_b(Result<&2, &2, String, ParseOut>, is_tok_rbrace(skip_nl(r4)),
                        _ => Done{OutExpr{make_div_or_frac(num, den), drop1(skip_nl(r4))}},
                        _ => Fail{err_at(r4, "expected '}' closing \\frac denominator")})),
                  _ => Fail{err_at(r3, "expected '{' starting \\frac denominator")}),
              _ => Fail{err_at(r2, "expected '}' closing \\frac numerator")})),
        _ => Fail{err_at(r1, "expected '{' after \\frac")})
    case 1n+f MAtom{} other:
      Fail{err_at(other, "expected expression")}

    # --- Comma-Separated Expression List until `)` / `]` / `⟩` ---
    case 1n+f MExprList{+stop, +acc} +ts0:
      +ts = skip_nl(ts0)
      if_b(Result<&2, &2, String, ParseOut>, is_tok_stop(stop, ts),
        _ => Done{OutExprs{List.reverse(&2, Ast.Expr, acc), drop1(ts)}},
        _ => on_expr(ParseOut, parse_core(f, MExpr{}, ts),
          +e => +r1 =>
            +r2 = skip_nl(r1)
            if_b(Result<&2, &2, String, ParseOut>, is_tok_comma(r2),
              _ => parse_core(f, MExprList{stop, Con{e, acc}}, skip_nl(drop1(r2))),
              _ => if_b(Result<&2, &2, String, ParseOut>, is_tok_stop(stop, r2),
                _ => Done{OutExprs{List.reverse(&2, Ast.Expr, Con{e, acc}), drop1(r2)}},
                _ => Fail{err_at(r2, "expected ',' or closing delimiter in expression list")}))))

    # --- Full Type / Proposition: `∀`, `∃`, dependent `(x : A) → B`, `A → B` ---
    case 1n+f MType{fl} Con{Lex.Token{Lex.TKNewline{}, _}, r1}:
      parse_core(f, MType{fl}, r1)
    case 1n+f MType{_} Con{Lex.Token{Lex.TKForall{}, _}, r1}:
      parse_core(f, MQuantBinders{True{}, Nil{}}, skip_nl(r1))
    case 1n+f MType{_} Con{Lex.Token{Lex.TKExists{}, _}, r1}:
      parse_core(f, MQuantBinders{False{}, Nil{}}, skip_nl(r1))
    case 1n+f MType{+fl} +o:
      if_b(Result<&2, &2, String, ParseOut>, is_dep_arrow_start(o),
        _ =>
          +is_imp = is_tok_lbrace(o)
          on_str_list(Result<&2, &2, String, ParseOut>, scan_binder_names(skip_nl(drop1(o)), Nil{}),
            +names => +r1 =>
              if_b(Result<&2, &2, String, ParseOut>, is_tok_colon(skip_nl(r1)),
                _ => on_type(ParseOut, parse_core(f, MType{TypeFlags{True{}, True{}}}, skip_nl(drop1(skip_nl(r1)))),
                  +dom => +r2 =>
                    +r3 = skip_nl(r2)
                    +closed = if_b(Bool, is_imp, _ => is_tok_rbrace(r3), _ => is_tok_rparen(r3))
                    if_b(Result<&2, &2, String, ParseOut>, closed,
                      _ =>
                        +r4 = peek_cont(drop1(r3))
                        if_b(Result<&2, &2, String, ParseOut>, is_tok_arrow(r4),
                          _ => on_type(ParseOut, parse_core(f, MType{fl}, skip_nl(drop1(r4))),
                            +cod => +r5 => Done{OutType{wrap_dep_arrows(names, dom, cod), r5}}),
                          _ => Fail{err_at(r4, "expected '→' after dependent binder")}),
                      _ => Fail{err_at(r3, "expected closing delimiter in dependent arrow binder")})),
                _ => Fail{err_at(r1, "expected ':' in dependent arrow binder")})),
        _ => on_type(ParseOut, parse_core(f, MOr{fl}, o),
          +lhs => +r1 =>
            +c = peek_cont(r1)
            if_b(Result<&2, &2, String, ParseOut>, is_tok_arrow(c),
              _ => on_type(ParseOut, parse_core(f, MType{fl}, skip_nl(drop1(c))),
                +rhs => +r2 => Done{OutType{Ast.TArrow{"", lhs, rhs}, r2}}),
              _ => Done{OutType{lhs, r1}})))

    # --- Quantifier Binders: `∀ x : T, P` / `∀ (x : T), P` / `∀ x y : T, P` ---
    case 1n+f MQuantBinders{is_fa, names} Con{Lex.Token{Lex.TKNewline{}, _}, r1}:
      parse_core(f, MQuantBinders{is_fa, names}, r1)
    case 1n+f MQuantBinders{+is_fa, _} Con{Lex.Token{Lex.TKLParen{}, _}, r1}:
      on_str_list(Result<&2, &2, String, ParseOut>, scan_binder_names(skip_nl(r1), Nil{}),
        +bnames => +r2 =>
          if_b(Result<&2, &2, String, ParseOut>, is_tok_colon(skip_nl(r2)),
            _ => on_type(ParseOut, parse_core(f, MType{TypeFlags{True{}, True{}}}, skip_nl(drop1(skip_nl(r2)))),
              +ty => +r3 =>
                if_b(Result<&2, &2, String, ParseOut>, is_tok_rparen(skip_nl(r3)),
                  _ =>
                    +r4 = skip_nl(drop1(skip_nl(r3)))
                    +r5 = if_b(List<&2, Lex.Token>, Bool.or(is_tok_comma(r4), is_tok_dot(r4)),
                            _ => skip_nl(drop1(r4)), _ => r4)
                    on_type(ParseOut, parse_core(f, MType{TypeFlags{True{}, True{}}}, r5),
                      +body => +r6 => Done{OutType{wrap_quant(bnames, is_fa, ty, body), r6}}),
                  _ => Fail{err_at(r3, "expected ')' in quantifier binder")})),
            _ => Fail{err_at(r2, "expected ':' in quantifier binder")}))
    case 1n+f MQuantBinders{+is_fa, +names} Con{Lex.Token{Lex.TKColon{}, _}, r1}:
      on_type(ParseOut, parse_core(f, MType{TypeFlags{True{}, True{}}}, skip_nl(r1)),
        +ty => +r2 =>
          +r3 = skip_nl(r2)
          if_b(Result<&2, &2, String, ParseOut>, Bool.or(is_tok_comma(r3), is_tok_dot(r3)),
            _ => on_type(ParseOut, parse_core(f, MType{TypeFlags{True{}, True{}}}, skip_nl(drop1(r3))),
              +body => +r4 => Done{OutType{wrap_quant(List.reverse(&2, String, names), is_fa, ty, body), r4}}),
            _ => Fail{err_at(r3, "expected ',' or '.' after quantifier domain")}))
    case 1n+f MQuantBinders{is_fa, names} Con{Lex.Token{Lex.TKIdent{n}, _}, r1}:
      parse_core(f, MQuantBinders{is_fa, Con{n, names}}, r1)
    case 1n+f MQuantBinders{_, _} other:
      Fail{err_at(other, "expected quantifier variable binder")}

    # --- Disjunction: `∨` (right-associative) ---
    case 1n+f MOr{+fl} ts:
      on_type(ParseOut, parse_core(f, MAnd{fl}, ts),
        +lhs => +r1 =>
          +c = peek_cont(r1)
          if_b(Result<&2, &2, String, ParseOut>, is_tok_or(c),
            _ => on_type(ParseOut, parse_core(f, MOr{fl}, skip_nl(drop1(c))),
              +rhs => +r2 => Done{OutType{Ast.TOr{lhs, rhs}, r2}}),
            _ => Done{OutType{lhs, r1}}))

    # --- Conjunction: `∧` (right-associative) ---
    case 1n+f MAnd{+fl} ts:
      on_type(ParseOut, parse_core(f, MNot{fl}, ts),
        +lhs => +r1 =>
          +c = peek_cont(r1)
          if_b(Result<&2, &2, String, ParseOut>, is_tok_and(c),
            _ => on_type(ParseOut, parse_core(f, MAnd{fl}, skip_nl(drop1(c))),
              +rhs => +r2 => Done{OutType{Ast.TAnd{lhs, rhs}, r2}}),
            _ => Done{OutType{lhs, r1}}))

    # --- Negation `¬` & Relations (`≃`, `=`, `≡`, `≼`, `≺`, `≠`) vs Type Atom ---
    case 1n+f MNot{fl} Con{Lex.Token{Lex.TKNewline{}, _}, r1}:
      parse_core(f, MNot{fl}, r1)
    case 1n+f MNot{fl} Con{Lex.Token{Lex.TKNot{}, _}, r1}:
      on_type(ParseOut, parse_core(f, MNot{fl}, skip_nl(r1)),
        +p => +r2 => Done{OutType{Ast.TNot{p}, r2}})
    case 1n+f MNot{_} Con{Lex.Token{Lex.TKTop{}, _}, r1}:
      Done{OutType{Ast.TTop{}, r1}}
    case 1n+f MNot{_} Con{Lex.Token{Lex.TKBot{}, _}, r1}:
      Done{OutType{Ast.TBot{}, r1}}
    case 1n+f MNot{_} Con{Lex.Token{Lex.TKForall{}, _}, r1}:
      parse_core(f, MQuantBinders{True{}, Nil{}}, skip_nl(r1))
    case 1n+f MNot{_} Con{Lex.Token{Lex.TKExists{}, _}, r1}:
      parse_core(f, MQuantBinders{False{}, Nil{}}, skip_nl(r1))
    case 1n+f MNot{+fl} +o:
      if_b(Result<&2, &2, String, ParseOut>, is_generic_type_start(o),
        _ => try_parse(ParseOut, parse_core(f, MTypeAtom{}, o),
          +out => Done{out},
          _ => try_parse(ParseOut, parse_core(f, MExpr{}, o),
            +eout => on_out_expr(Result<&2, &2, String, ParseOut>, eout,
              +lhs => +r1 =>
                +c = peek_cont(r1)
                on_maybe_rel(Result<&2, &2, String, ParseOut>, peek_rel_op(fl, c),
                  +rop => try_parse(ParseOut, parse_core(f, MExpr{}, skip_nl(drop1(c))),
                    +rout => on_out_expr(Result<&2, &2, String, ParseOut>, rout,
                      +rhs => +r2 => Done{OutType{make_rel(rop, lhs, rhs), r2}},
                      _ => parse_core(f, MTypeAtom{}, o)),
                    _ => parse_core(f, MTypeAtom{}, o)),
                  _ => parse_core(f, MTypeAtom{}, o)),
              _ => parse_core(f, MTypeAtom{}, o)),
            _ => parse_core(f, MTypeAtom{}, o))),
        _ => try_parse(ParseOut, parse_core(f, MExpr{}, o),
          +eout => on_out_expr(Result<&2, &2, String, ParseOut>, eout,
            +lhs => +r1 =>
              +c = peek_cont(r1)
              on_maybe_rel(Result<&2, &2, String, ParseOut>, peek_rel_op(fl, c),
                +rop => try_parse(ParseOut, parse_core(f, MExpr{}, skip_nl(drop1(c))),
                  +rout => on_out_expr(Result<&2, &2, String, ParseOut>, rout,
                    +rhs => +r2 => Done{OutType{make_rel(rop, lhs, rhs), r2}},
                    _ => parse_core(f, MTypeAtom{}, o)),
                  _ => parse_core(f, MTypeAtom{}, o)),
                _ => parse_core(f, MTypeAtom{}, o)),
            _ => parse_core(f, MTypeAtom{}, o)),
          _ => parse_core(f, MTypeAtom{}, o)))

    # --- Type / Predicate Atom ---
    case 1n+f MTypeAtom{} Con{Lex.Token{Lex.TKNewline{}, _}, r1}:
      parse_core(f, MTypeAtom{}, r1)
    case 1n+f MTypeAtom{} Con{Lex.Token{Lex.TKTop{}, _}, r1}:
      Done{OutType{Ast.TTop{}, r1}}
    case 1n+f MTypeAtom{} Con{Lex.Token{Lex.TKBot{}, _}, r1}:
      Done{OutType{Ast.TBot{}, r1}}
    case 1n+f MTypeAtom{} Con{Lex.Token{Lex.TKType{}, _}, r1}:
      Done{OutType{Ast.TName{"Type"}, r1}}
    case 1n+f MTypeAtom{} Con{Lex.Token{Lex.TKProp{}, _}, r1}:
      Done{OutType{Ast.TName{"Prop"}, r1}}
    case 1n+f MTypeAtom{} Con{Lex.Token{Lex.TKSorry{}, _}, r1}:
      Done{OutType{Ast.TName{"sorry"}, r1}}
    case 1n+f MTypeAtom{} Con{Lex.Token{Lex.TKAxiom{}, _}, r1}:
      Done{OutType{Ast.TName{"axiom"}, r1}}
    case 1n+f MTypeAtom{} Con{Lex.Token{Lex.TKAdmit{}, _}, r1}:
      Done{OutType{Ast.TName{"admit"}, r1}}
    case 1n+f MTypeAtom{} Con{Lex.Token{Lex.TKLParen{}, _}, r1}:
      on_type(ParseOut, parse_core(f, MType{TypeFlags{True{}, True{}}}, skip_nl(r1)),
        +inner => +r2 =>
          if_b(Result<&2, &2, String, ParseOut>, is_tok_rparen(skip_nl(r2)),
            _ => Done{OutType{inner, drop1(skip_nl(r2))}},
            _ => Fail{err_at(r2, "expected ')' closing parenthesized type/proposition")}))
    case 1n+f MTypeAtom{} Con{Lex.Token{Lex.TKIdent{name}, _}, r1}:
      on_dotted(Result<&2, &2, String, ParseOut>, collect_dotted_name(r1, False{}, name),
        +has_dot => +full_name => +r2 =>
          # Angle-bracket generic type application: `List<PairWeight>`, `EquiIso<C, A, B>`
          if_b(Result<&2, &2, String, ParseOut>, is_tok_lt(r2),
            _ => on_types(ParseOut, parse_core(f, MTypeList{StopGt{}, Nil{}}, skip_nl(drop1(r2))),
              +targs => +r3 => Done{OutType{apply_type_args(targs, Ast.TName{full_name}), r3}}),
            # Parenthesized args: `C.State(A)` (dotted -> TApp) vs `IsUnitSpin(g)` (plain -> TPred)
            _ => if_b(Result<&2, &2, String, ParseOut>, is_tok_lparen(r2),
              _ => if_b(Result<&2, &2, String, ParseOut>, has_dot,
                _ => on_types(ParseOut, parse_core(f, MTypeList{StopRParen{}, Nil{}}, skip_nl(drop1(r2))),
                  +targs => +r3 => Done{OutType{apply_type_args(targs, Ast.TName{full_name}), r3}}),
                _ => on_exprs(ParseOut, parse_core(f, MExprList{StopRParen{}, Nil{}}, skip_nl(drop1(r2))),
                  +eargs => +r3 => Done{OutType{Ast.TPred{full_name, eargs}, r3}})),
              # Same-line juxtaposed predicate args: `IsPureSpin v`, `HeightLe W c (unitFamily W)`
              _ => if_b(Result<&2, &2, String, ParseOut>, can_start_juxt_arg(r2),
                _ => on_expr(ParseOut, parse_core(f, MJuxtCont{Ast.EVar{full_name}, Nil{}}, r2),
                  +eapp => +r3 => on_eapp(Result<&2, &2, String, ParseOut>, eapp,
                    +args => Done{OutType{Ast.TPred{full_name, args}, r3}},
                    _ => Done{OutType{Ast.TName{full_name}, r3}})),
                _ => Done{OutType{Ast.TName{full_name}, r2}}))))
    case 1n+f MTypeAtom{} other:
      Fail{err_at(other, "expected type or proposition")}

    # --- Comma-Separated Type List until `>` or `)` ---
    case 1n+f MTypeList{+stop, +acc} +ts0:
      +ts = skip_nl(ts0)
      if_b(Result<&2, &2, String, ParseOut>, is_tok_stop(stop, ts),
        _ => Done{OutTypes{List.reverse(&2, Ast.TypeExpr, acc), drop1(ts)}},
        _ => on_type(ParseOut, parse_core(f, MType{flags_for_stop(stop)}, ts),
          +t => +r1 =>
            +r2 = skip_nl(r1)
            if_b(Result<&2, &2, String, ParseOut>, is_tok_comma(r2),
              _ => parse_core(f, MTypeList{stop, Con{t, acc}}, skip_nl(drop1(r2))),
              _ => if_b(Result<&2, &2, String, ParseOut>, is_tok_stop(stop, r2),
                _ => Done{OutTypes{List.reverse(&2, Ast.TypeExpr, Con{t, acc}), drop1(r2)}},
                _ => Fail{err_at(r2, "expected ',' or closing delimiter in type argument list")}))))

    # --- Parameter Lists: `(x : T)` `{y : U}` `(x : T, y : U)` `<A, B>` ---
    case 1n+f MParams{+acc} Con{Lex.Token{Lex.TKLParen{}, _}, r1}:
      on_params(ParseOut, parse_core(f, MParenParams{False{}, Nil{}}, skip_nl(r1)),
        +ps => +r2 => parse_core(f, MParams{List.append(&2, Ast.Param, List.reverse(&2, Ast.Param, ps), acc)}, r2))
    case 1n+f MParams{+acc} Con{Lex.Token{Lex.TKLBrace{}, _}, r1}:
      on_params(ParseOut, parse_core(f, MParenParams{True{}, Nil{}}, skip_nl(r1)),
        +ps => +r2 => parse_core(f, MParams{List.append(&2, Ast.Param, List.reverse(&2, Ast.Param, ps), acc)}, r2))
    case 1n+f MParams{+acc} Con{Lex.Token{Lex.TKLt{}, _}, r1}:
      on_params(ParseOut, parse_core(f, MAngleParams{Nil{}}, skip_nl(r1)),
        +ps => +r2 => parse_core(f, MParams{List.append(&2, Ast.Param, List.reverse(&2, Ast.Param, ps), acc)}, r2))
    case 1n+f MParams{acc} other:
      Done{OutParams{List.reverse(&2, Ast.Param, acc), other}}

    case 1n+f MParenParams{+imp, +acc} +ts0:
      +ts = skip_nl(ts0)
      +closed = if_b(Bool, imp, _ => is_tok_rbrace(ts), _ => is_tok_rparen(ts))
      if_b(Result<&2, &2, String, ParseOut>, closed,
        _ => Done{OutParams{List.reverse(&2, Ast.Param, acc), drop1(ts)}},
        _ => on_str_list(Result<&2, &2, String, ParseOut>, scan_binder_names(ts, Nil{}),
          +names => +r1 =>
            if_b(Result<&2, &2, String, ParseOut>, List.is_empty(&2, String, names),
              _ => Fail{err_at(ts, "expected parameter name")},
              _ => if_b(Result<&2, &2, String, ParseOut>, is_tok_colon(skip_nl(r1)),
                _ => on_type(ParseOut, parse_core(f, MType{TypeFlags{True{}, True{}}}, skip_nl(drop1(skip_nl(r1)))),
                  +ty => +r2 =>
                    +next_acc = make_params_for_names(names, ty, imp, acc)
                    +r3 = skip_nl(r2)
                    if_b(Result<&2, &2, String, ParseOut>, is_tok_comma(r3),
                      _ => parse_core(f, MParenParams{imp, next_acc}, skip_nl(drop1(r3))),
                      _ =>
                        +closed2 = if_b(Bool, imp, _ => is_tok_rbrace(r3), _ => is_tok_rparen(r3))
                        if_b(Result<&2, &2, String, ParseOut>, closed2,
                          _ => Done{OutParams{List.reverse(&2, Ast.Param, next_acc), drop1(r3)}},
                          _ => Fail{err_at(r3, "expected ',' or closing delimiter in parameter list")}))),
                _ => Fail{err_at(r1, "expected ':' after parameter name(s)")}))))

    case 1n+f MAngleParams{+acc} +ts0:
      +ts = skip_nl(ts0)
      if_b(Result<&2, &2, String, ParseOut>, is_tok_gt(ts),
        _ => Done{OutParams{List.reverse(&2, Ast.Param, acc), drop1(ts)}},
        _ => on_maybe_str(Result<&2, &2, String, ParseOut>, peek_ident(ts),
          +n =>
            +next_acc = {Con{Ast.Param{n, Ast.TName{"Type"}, False{}}, acc} : List<&2, Ast.Param>}
            +r1 = skip_nl(drop1(ts))
            if_b(Result<&2, &2, String, ParseOut>, is_tok_comma(r1),
              _ => parse_core(f, MAngleParams{next_acc}, skip_nl(drop1(r1))),
              _ => if_b(Result<&2, &2, String, ParseOut>, is_tok_gt(r1),
                _ => Done{OutParams{List.reverse(&2, Ast.Param, next_acc), drop1(r1)}},
                _ => Fail{err_at(r1, "expected ',' or '>' in type parameter list")})),
          _ => Fail{err_at(ts, "expected type parameter name inside '<...>'")}))

# ----------------------------------------------------------------------------
# Convenience Entrypoints to `parse_core`
# ----------------------------------------------------------------------------

def core_fuel(toks: List<&2, Lex.Token>) -> Nat:
  Nat.mul(16n, 2n+List.length(&2, Lex.Token, toks))

def p_expr(+toks: List<&2, Lex.Token>) -> Result<&2, &2, String, ParseOut>:
  parse_core(core_fuel(toks), MExpr{}, toks)

def p_type(+toks: List<&2, Lex.Token>) -> Result<&2, &2, String, ParseOut>:
  parse_core(core_fuel(toks), MType{TypeFlags{True{}, True{}}}, toks)

def p_type_no_eq(+toks: List<&2, Lex.Token>) -> Result<&2, &2, String, ParseOut>:
  parse_core(core_fuel(toks), MType{TypeFlags{False{}, True{}}}, toks)

def p_params(+toks: List<&2, Lex.Token>) -> Result<&2, &2, String, ParseOut>:
  parse_core(core_fuel(toks), MParams{Nil{}}, toks)

def p_arms(+toks: List<&2, Lex.Token>) -> Result<&2, &2, String, ParseOut>:
  parse_core(core_fuel(toks), MMatchArms{Nil{}}, toks)

# ----------------------------------------------------------------------------
# Top-Level Declaration Parsers (Non-Mutually-Recursive!)
# ----------------------------------------------------------------------------

type FieldListOut is Data:
  FieldListOut{fields: List<&2, Ast.FieldDecl>, rest: List<&2, Lex.Token>}

type AssignListOut is Data:
  AssignListOut{assigns: List<&2, Ast.FieldAssign>, rest: List<&2, Lex.Token>}

type CtorListOut is Data:
  CtorListOut{ctors: List<&2, Ast.CtorDecl>, rest: List<&2, Lex.Token>}

type DeclListOut is Data:
  DeclListOut{decls: List<&2, Ast.Decl>, rest: List<&2, Lex.Token>}

def on_fields(
  -R: Data,
  r: Result<&2, &2, String, FieldListOut>,
  ok: @+fs: List<&2, Ast.FieldDecl> -> @+rest: List<&2, Lex.Token> -> Result<&2, &2, String, R>
) -> Result<&2, &2, String, R>:
  match r:
    case Fail{e}: Fail{e}
    case Done{FieldListOut{+fs, +rest}}: ok(fs, rest)

def on_assigns(
  -R: Data,
  r: Result<&2, &2, String, AssignListOut>,
  ok: @+as: List<&2, Ast.FieldAssign> -> @+rest: List<&2, Lex.Token> -> Result<&2, &2, String, R>
) -> Result<&2, &2, String, R>:
  match r:
    case Fail{e}: Fail{e}
    case Done{AssignListOut{+as, +rest}}: ok(as, rest)

def on_ctors(
  -R: Data,
  r: Result<&2, &2, String, CtorListOut>,
  ok: @+cs: List<&2, Ast.CtorDecl> -> @+rest: List<&2, Lex.Token> -> Result<&2, &2, String, R>
) -> Result<&2, &2, String, R>:
  match r:
    case Fail{e}: Fail{e}
    case Done{CtorListOut{+cs, +rest}}: ok(cs, rest)

def on_decls(
  -R: Data,
  r: Result<&2, &2, String, DeclListOut>,
  ok: @+ds: List<&2, Ast.Decl> -> @+rest: List<&2, Lex.Token> -> Result<&2, &2, String, R>
) -> Result<&2, &2, String, R>:
  match r:
    case Fail{e}: Fail{e}
    case Done{DeclListOut{+ds, +rest}}: ok(ds, rest)

def skip_block_opener(toks: List<&2, Lex.Token>) -> List<&2, Lex.Token>:
  +ts = skip_nl(toks)
  if_b(List<&2, Lex.Token>, Bool.or(is_tok_colon(ts), is_tok_where(ts)),
    _ => skip_sep(drop1(ts)),
    _ => skip_sep(ts))

def parse_field_decls(+fuel: Nat, +toks: List<&2, Lex.Token>, +acc: List<&2, Ast.FieldDecl>) -> Result<&2, &2, String, FieldListOut>:
  match fuel:
    case 0n:
      Fail{err_at(toks, "parser fuel exhausted in structure/category fields")}
    case 1n+f:
      +ts = skip_sep(toks)
      if_b(Result<&2, &2, String, FieldListOut>, at_top_kw(ts),
        _ => Done{FieldListOut{List.reverse(&2, Ast.FieldDecl, acc), ts}},
        _ => on_maybe_str(Result<&2, &2, String, FieldListOut>, peek_ident(ts),
          +fname =>
            +r1 = skip_nl(drop1(ts))
            if_b(Result<&2, &2, String, FieldListOut>, is_tok_colon(r1),
              _ => on_type(FieldListOut, p_type(skip_nl(drop1(r1))),
                +fty => +r2 => parse_field_decls(f, r2, Con{Ast.FieldDecl{fname, fty}, acc})),
              _ => Fail{err_at(r1, "expected ':' after field name '" ++ fname ++ "'")}),
          _ => Done{FieldListOut{List.reverse(&2, Ast.FieldDecl, acc), ts}}))

def parse_field_assigns(+fuel: Nat, +toks: List<&2, Lex.Token>, +acc: List<&2, Ast.FieldAssign>) -> Result<&2, &2, String, AssignListOut>:
  match fuel:
    case 0n:
      Fail{err_at(toks, "parser fuel exhausted in witness assignments")}
    case 1n+f:
      +ts = skip_sep(toks)
      if_b(Result<&2, &2, String, AssignListOut>, at_top_kw(ts),
        _ => Done{AssignListOut{List.reverse(&2, Ast.FieldAssign, acc), ts}},
        _ => on_maybe_str(Result<&2, &2, String, AssignListOut>, peek_ident(ts),
          +fname =>
            +r1 = skip_nl(drop1(ts))
            if_b(Result<&2, &2, String, AssignListOut>, is_tok_assign(r1),
              _ => on_expr(AssignListOut, p_expr(skip_nl(drop1(r1))),
                +fval => +r2 => parse_field_assigns(f, r2, Con{Ast.FieldAssign{fname, fval}, acc})),
              _ => Fail{err_at(r1, "expected '=' or ':=' after witness field '" ++ fname ++ "'")}),
          _ => Done{AssignListOut{List.reverse(&2, Ast.FieldAssign, acc), ts}}))

def parse_ctor_decls(+fuel: Nat, +tname: String, +toks: List<&2, Lex.Token>, +acc: List<&2, Ast.CtorDecl>) -> Result<&2, &2, String, CtorListOut>:
  match fuel:
    case 0n:
      Fail{err_at(toks, "parser fuel exhausted in data constructors")}
    case 1n+f:
      +ts = skip_sep(toks)
      if_b(Result<&2, &2, String, CtorListOut>, is_tok_pipe(ts),
        _ =>
          +r1 = skip_nl(drop1(ts))
          +r2 = if_b(List<&2, Lex.Token>, is_tok_dot(r1), _ => drop1(r1), _ => r1)
          on_maybe_str(Result<&2, &2, String, CtorListOut>, peek_ident(r2),
            +cname =>
              on_params(CtorListOut, p_params(drop1(r2)),
                +cparams => +r3 =>
                  if_b(Result<&2, &2, String, CtorListOut>, is_tok_colon(r3),
                    _ => on_type(CtorListOut, p_type(skip_nl(drop1(r3))),
                      +cret => +r4 => parse_ctor_decls(f, tname, r4, Con{Ast.CtorDecl{cname, cparams, cret}, acc})),
                    _ => parse_ctor_decls(f, tname, r3, Con{Ast.CtorDecl{cname, cparams, Ast.TName{tname}}, acc}))),
            _ => Fail{err_at(r2, "expected constructor name after '|'")}),
        _ => Done{CtorListOut{List.reverse(&2, Ast.CtorDecl, acc), ts}})

def parse_laws_entries(
  +fuel: Nat,
  +shared: List<&2, Ast.Param>,
  +toks: List<&2, Lex.Token>,
  +acc: List<&2, Ast.Decl>
) -> Result<&2, &2, String, DeclListOut>:
  match fuel:
    case 0n:
      Fail{err_at(toks, "parser fuel exhausted in laws block")}
    case 1n+f:
      +ts = skip_sep(toks)
      if_b(Result<&2, &2, String, DeclListOut>, at_top_kw(ts),
        _ => Done{DeclListOut{List.reverse(&2, Ast.Decl, acc), ts}},
        _ => on_maybe_str(Result<&2, &2, String, DeclListOut>, peek_ident(ts),
          +lname =>
            on_params(DeclListOut, p_params(drop1(ts)),
              +lparams => +r1 =>
                if_b(Result<&2, &2, String, DeclListOut>, is_tok_colon(skip_nl(r1)),
                  _ => on_type(DeclListOut, p_type(skip_nl(drop1(skip_nl(r1)))),
                    +prop => +r2 =>
                      +all_params = List.append(&2, Ast.Param, shared, lparams)
                      parse_laws_entries(f, shared, r2, Con{Ast.DLaw{lname, all_params, prop}, acc})),
                  _ => Fail{err_at(r1, "expected ':' after law name '" ++ lname ++ "' in laws block")})),
          _ => Done{DeclListOut{List.reverse(&2, Ast.Decl, acc), ts}}))

def parse_def_body(+params: List<&2, Ast.Param>, +name: String, +ret: Ast.TypeExpr, +toks: List<&2, Lex.Token>) -> Result<&2, &2, String, DeclListOut>:
  +ts = skip_nl(toks)
  if_b(Result<&2, &2, String, DeclListOut>, is_tok_pipe(ts),
    _ => on_arms(DeclListOut, p_arms(ts),
      +arms => +r2 =>
        +scrut_name = last_param_name(params, "_")
        Done{DeclListOut{Con{Ast.DDef{name, params, ret, Ast.EMatch{Ast.EVar{scrut_name}, arms}}, Nil{}}, r2}}),
    _ => on_expr(DeclListOut, p_expr(ts),
      +body => +r2 => Done{DeclListOut{Con{Ast.DDef{name, params, ret, body}, Nil{}}, r2}}))

def parse_import_target(r1: List<&2, Lex.Token>) -> Result<&2, &2, String, DeclListOut>:
  match r1:
    case Con{Lex.Token{Lex.TKStr{m}, _}, r2}:
      Done{DeclListOut{Con{Ast.DImport{m}, Nil{}}, r2}}
    case Con{Lex.Token{Lex.TKIdent{first}, _}, r2}:
      on_dotted(Result<&2, &2, String, DeclListOut>, scan_import_path(r2, first),
        +_ => +full => +r3 => Done{DeclListOut{Con{Ast.DImport{full}, Nil{}}, r3}})
    case other:
      Fail{err_at(other, "expected module name after 'import'")}

def parse_one_decl(+toks: List<&2, Lex.Token>) -> Result<&2, &2, String, DeclListOut>:
  match toks:
    # import Mod.Sub
    case Con{Lex.Token{Lex.TKImport{}, _}, r1}:
      parse_import_target(r1)

    # alias Name (params...) = TypeExpr
    case Con{Lex.Token{Lex.TKAlias{}, _}, +r1}:
      on_maybe_str(Result<&2, &2, String, DeclListOut>, peek_ident(r1),
        +name => on_params(DeclListOut, p_params(drop1(r1)),
          +params => +r2 =>
            if_b(Result<&2, &2, String, DeclListOut>, is_tok_assign(skip_nl(r2)),
              _ => on_type(DeclListOut, p_type(skip_nl(drop1(skip_nl(r2)))),
                +target => +r3 => Done{DeclListOut{Con{Ast.DAlias{name, params, target}, Nil{}}, r3}}),
              _ => Fail{err_at(r2, "expected '=' or ':=' in alias '" ++ name ++ "'")})),
        _ => Fail{err_at(r1, "expected name after 'alias'")})

    # data Name (params...) (: | where) | Ctor ...
    case Con{Lex.Token{Lex.TKData{}, _}, +r1}:
      on_maybe_str(Result<&2, &2, String, DeclListOut>, peek_ident(r1),
        +name => on_params(DeclListOut, p_params(drop1(r1)),
          +params => +r2 =>
            on_ctors(DeclListOut, parse_ctor_decls(1n+List.length(&2, Lex.Token, r2), name, skip_block_opener(r2), Nil{}),
              +ctors => +r3 => Done{DeclListOut{Con{Ast.DData{name, params, ctors}, Nil{}}, r3}})),
        _ => Fail{err_at(r1, "expected name after 'data'")})

    # structure Name (params...) (: | where) fields...
    case Con{Lex.Token{Lex.TKStruct{}, _}, +r1}:
      on_maybe_str(Result<&2, &2, String, DeclListOut>, peek_ident(r1),
        +name => on_params(DeclListOut, p_params(drop1(r1)),
          +params => +r2 =>
            on_fields(DeclListOut, parse_field_decls(1n+List.length(&2, Lex.Token, r2), skip_block_opener(r2), Nil{}),
              +fields => +r3 => Done{DeclListOut{Con{Ast.DStruct{False{}, name, params, fields}, Nil{}}, r3}})),
        _ => Fail{err_at(r1, "expected name after 'structure'")})

    # category Name (params...) (: | where) fields...
    case Con{Lex.Token{Lex.TKCategory{}, _}, +r1}:
      on_maybe_str(Result<&2, &2, String, DeclListOut>, peek_ident(r1),
        +name => on_params(DeclListOut, p_params(drop1(r1)),
          +params => +r2 =>
            on_fields(DeclListOut, parse_field_decls(1n+List.length(&2, Lex.Token, r2), skip_block_opener(r2), Nil{}),
              +fields => +r3 => Done{DeclListOut{Con{Ast.DStruct{True{}, name, params, fields}, Nil{}}, r3}})),
        _ => Fail{err_at(r1, "expected name after 'category'")})

    # def name (params...) (: RetType)? (= | :=)? body (or `| .nil => ...`)
    case Con{Lex.Token{Lex.TKDef{}, _}, +r1}:
      on_maybe_str(Result<&2, &2, String, DeclListOut>, peek_ident(r1),
        +name => on_params(DeclListOut, p_params(drop1(r1)),
          +params => +r2 =>
            if_b(Result<&2, &2, String, DeclListOut>, is_tok_colon(r2),
              _ => on_type(DeclListOut, p_type_no_eq(skip_nl(drop1(r2))),
                +ret => +r3 =>
                  +r4 = skip_nl(r3)
                  +r5 = if_b(List<&2, Lex.Token>, is_tok_assign(r4), _ => drop1(r4), _ => r4)
                  parse_def_body(params, name, ret, r5)),
              _ =>
                +r3 = skip_nl(r2)
                +r4 = if_b(List<&2, Lex.Token>, is_tok_assign(r3), _ => drop1(r3), _ => r3)
                parse_def_body(params, name, Ast.TName{"_"}, r4))),
        _ => Fail{err_at(r1, "expected name after 'def'")})

    # witness name (params...) : Target (where | : | =) assigns...
    case Con{Lex.Token{Lex.TKWitness{}, _}, +r1}:
      on_maybe_str(Result<&2, &2, String, DeclListOut>, peek_ident(r1),
        +name => on_params(DeclListOut, p_params(drop1(r1)),
          +params => +r2 =>
            if_b(Result<&2, &2, String, DeclListOut>, is_tok_colon(skip_nl(r2)),
              _ => on_type(DeclListOut, p_type_no_eq(skip_nl(drop1(skip_nl(r2)))),
                +target => +r3 =>
                  +r4 = skip_nl(r3)
                  +r5 = if_b(List<&2, Lex.Token>, Bool.or(is_tok_where(r4), Bool.or(is_tok_colon(r4), is_tok_assign(r4))),
                          _ => skip_sep(drop1(r4)), _ => skip_sep(r4))
                  on_assigns(DeclListOut, parse_field_assigns(1n+List.length(&2, Lex.Token, r5), r5, Nil{}),
                    +assigns => +r6 => Done{DeclListOut{Con{Ast.DWitness{name, params, target, assigns}, Nil{}}, r6}})),
              _ => Fail{err_at(r2, "expected ': TargetType' in witness '" ++ name ++ "'")})),
        _ => Fail{err_at(r1, "expected name after 'witness'")})

    # law / theorem / claim name (params...) : Prop
    case Con{Lex.Token{Lex.TKLaw{}, _}, +r1}:
      on_maybe_str(Result<&2, &2, String, DeclListOut>, peek_ident(r1),
        +name => on_params(DeclListOut, p_params(drop1(r1)),
          +params => +r2 =>
            if_b(Result<&2, &2, String, DeclListOut>, is_tok_colon(skip_nl(r2)),
              _ => on_type(DeclListOut, p_type(skip_nl(drop1(skip_nl(r2)))),
                +prop => +r3 => Done{DeclListOut{Con{Ast.DLaw{name, params, prop}, Nil{}}, r3}}),
              _ => Fail{err_at(r2, "expected ':' in law '" ++ name ++ "'")})),
        _ => Fail{err_at(r1, "expected name after 'law'")})

    case Con{Lex.Token{Lex.TKTheorem{}, _}, +r1}:
      on_maybe_str(Result<&2, &2, String, DeclListOut>, peek_ident(r1),
        +name => on_params(DeclListOut, p_params(drop1(r1)),
          +params => +r2 =>
            if_b(Result<&2, &2, String, DeclListOut>, is_tok_colon(skip_nl(r2)),
              _ => on_type(DeclListOut, p_type(skip_nl(drop1(skip_nl(r2)))),
                +prop => +r3 => Done{DeclListOut{Con{Ast.DLaw{name, params, prop}, Nil{}}, r3}}),
              _ => Fail{err_at(r2, "expected ':' in theorem '" ++ name ++ "'")})),
        _ => Fail{err_at(r1, "expected name after 'theorem'")})

    case Con{Lex.Token{Lex.TKClaim{}, _}, +r1}:
      on_maybe_str(Result<&2, &2, String, DeclListOut>, peek_ident(r1),
        +name => on_params(DeclListOut, p_params(drop1(r1)),
          +params => +r2 =>
            if_b(Result<&2, &2, String, DeclListOut>, is_tok_colon(skip_nl(r2)),
              _ => on_type(DeclListOut, p_type(skip_nl(drop1(skip_nl(r2)))),
                +prop => +r3 => Done{DeclListOut{Con{Ast.DLaw{name, params, prop}, Nil{}}, r3}}),
              _ => Fail{err_at(r2, "expected ':' in claim '" ++ name ++ "'")})),
        _ => Fail{err_at(r1, "expected name after 'claim'")})

    # laws (params...): desugared into individual DLaws with shared params prepended
    case Con{Lex.Token{Lex.TKLaws{}, _}, +r1}:
      on_params(DeclListOut, p_params(r1),
        +shared => +r2 =>
          parse_laws_entries(1n+List.length(&2, Lex.Token, r2), shared, skip_block_opener(r2), Nil{}))

    # axiom name (params...) : Prop -> tagged with explicit `axiom` for vacuity gate
    case Con{Lex.Token{Lex.TKAxiom{}, _}, +r1}:
      on_maybe_str(Result<&2, &2, String, DeclListOut>, peek_ident(r1),
        +name => on_params(DeclListOut, p_params(drop1(r1)),
          +params => +r2 =>
            if_b(Result<&2, &2, String, DeclListOut>, is_tok_colon(skip_nl(r2)),
              _ => on_type(DeclListOut, p_type(skip_nl(drop1(skip_nl(r2)))),
                +prop => +r3 => Done{DeclListOut{Con{Ast.DLaw{name, params, Ast.TAnd{Ast.TName{"axiom"}, prop}}, Nil{}}, r3}}),
              _ => Fail{err_at(r2, "expected ':' in axiom '" ++ name ++ "'")})),
        _ => Fail{err_at(r1, "expected name after 'axiom'")})

    case other:
      Fail{err_at(other, "expected top-level declaration (import, alias, data, structure, category, def, witness, law, theorem, claim, laws)")}

def parse_decls(+fuel: Nat, +toks: List<&2, Lex.Token>, +acc: List<&2, Ast.Decl>) -> Result<&2, &2, String, List<&2, Ast.Decl>>:
  match fuel toks:
    case 0n _:
      Fail{err_at(toks, "parser fuel exhausted at top level")}
    case 1n+f Nil{}:
      Done{List.reverse(&2, Ast.Decl, acc)}
    case 1n+f Con{Lex.Token{Lex.TKNewline{}, _}, rest}:
      parse_decls(f, rest, acc)
    case 1n+f Con{Lex.Token{Lex.TKSemi{}, _}, rest}:
      parse_decls(f, rest, acc)
    case 1n+f non_empty:
      on_decls(List<&2, Ast.Decl>, parse_one_decl(non_empty),
        +ds => +rest =>
          +next_acc = List.append(&2, Ast.Decl, List.reverse(&2, Ast.Decl, ds), acc)
          parse_decls(f, rest, next_acc))

def parse_tokens(+toks: List<&2, Lex.Token>) -> Result<&2, &2, String, Ast.Module>:
  Result.map(&2, &2, String, List<&2, Ast.Decl>, Ast.Module,
    ds => Ast.Module{ds},
    parse_decls(1n+List.length(&2, Lex.Token, toks), toks, Nil{}))

def parse_module(+src: String) -> Result<&2, &2, String, Ast.Module>:
  Result.bind(&2, &2, String, List<&2, Lex.Token>, Ast.Module,
    Lex.lex(src),
    toks => parse_tokens(toks))
