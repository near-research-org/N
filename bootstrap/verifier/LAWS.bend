import Base
import ../parser/parser.bend as P
import ./verifier.bend as V

type SixTree is Data:
  STop{}
  SBot{a: SixTree}
  SLift{a: SixTree}
  SSeal{a: SixTree}
  SPar{a: SixTree, b: SixTree}
  SSeq{a: SixTree, b: SixTree}

def six_to_expr(t: SixTree) -> P.Expr:
  match t:
    case STop{}:
      P.Top{}
    case SBot{a}:
      P.Bot{six_to_expr(a)}
    case SLift{a}:
      P.Lift{six_to_expr(a)}
    case SSeal{a}:
      P.Seal{six_to_expr(a)}
    case SPar{a, b}:
      P.Par{six_to_expr(a), six_to_expr(b)}
    case SSeq{a, b}:
      P.Seq{six_to_expr(a), six_to_expr(b)}

def eval_six(t: SixTree) -> V.Gen:
  match t:
    case STop{}:
      V.top_gen()
    case SBot{a}:
      V.bot_gen(eval_six(a))
    case SLift{a}:
      V.lift_gen(eval_six(a))
    case SSeal{a}:
      V.seal_gen(eval_six(a))
    case SPar{a, b}:
      V.par_gen(eval_six(a), eval_six(b))
    case SSeq{a, b}:
      V.seq_gen(eval_six(a), eval_six(b))

def fold_parsed(res: Maybe<(P.Expr & List<&2, P.Tok>)>, env: List<&2, V.Bind>) -> Maybe<&2, V.Gen>:
  match res:
    case None{}:
      None{}
    case Some{(e, rem)}:
      match rem:
        case Nil{}:
          V.fold(e, env)
        case Con{_, _}:
          None{}

law dual_pol_involutive:
  for +p: V.Pol
  {V.dual_pol(V.dual_pol(p)) == p : V.Pol}

law lift_strict_univ:
  for +t: V.GenTag
  for +u: Nat
  for +s: Nat
  for +p: V.Pol
  {V.lift_gen(V.Gen{t, u, s, p}) == V.Gen{V.GLift{}, 1n+u, s, p} : V.Gen}

law seal_strict_stage:
  for +t: V.GenTag
  for +u: Nat
  for +s: Nat
  for +p: V.Pol
  {V.seal_gen(V.Gen{t, u, s, p}) == V.Gen{V.GSeal{}, u, 1n+s, p} : V.Gen}

law bot_involution_pol:
  for +t: V.GenTag
  for +u: Nat
  for +s: Nat
  for +p: V.Pol
  {V.bot_gen(V.bot_gen(V.Gen{t, u, s, p})) == V.Gen{V.GBot{}, u, s, p} : V.Gen}

law fold_unbound_atom_fails:
  for +s: String
  {V.fold(P.Atom{s}, Nil{}) == None{} : Maybe<&2, V.Gen>}

law fold_closed_six_sound:
  for +t: SixTree
  for +env: List<&2, V.Bind>
  {V.fold(six_to_expr(t), env) == Some{eval_six(t)} : Maybe<&2, V.Gen>}

law fold_decls_empty:
  for +env: List<&2, V.Bind>
  {V.fold_decls(Nil{}, env) == Some{env} : Maybe<&2, List<&2, V.Bind>>}

law fold_decl_step_dup_fails:
  for +g: V.Gen
  for +nm: String
  for +body: P.Expr
  for +env: List<&2, V.Bind>
  {V.fold_decl.step(Some{g}, nm, body, env) == None{} : Maybe<&2, List<&2, V.Bind>>}

law verify_empty_module:
  for +rel: String
  for +imps: List<&2, String>
  {V.verify_module(P.Module{rel, imps, Nil{}}) == True{} : Bool}

law parse_then_fold_closed_six:
  for +t: SixTree
  for +env: List<&2, V.Bind>
  {fold_parsed(P.parse_one(P.encode_toks(six_to_expr(t))), env)
   == Some{eval_six(t)} : Maybe<&2, V.Gen>}

law fold_lambda_closed:
  for +x: String
  for +t: SixTree
  {V.fold(P.Seq{P.Atom{x}, six_to_expr(t)}, Nil{})
   == Some{V.seq_gen(V.top_gen(), eval_six(t))} : Maybe<&2, V.Gen>}

law fold_typed_binder_closed:
  for +x: String
  for +t: SixTree
  for +b: SixTree
  {V.fold(P.Seq{P.Par{P.Atom{x}, six_to_expr(t)}, six_to_expr(b)}, Nil{})
   == Some{V.seq_gen(eval_six(t), eval_six(b))} : Maybe<&2, V.Gen>}

law fold_sigma_closed:
  for +x: String
  for +t: SixTree
  for +b: SixTree
  {V.fold(P.Par{P.Par{P.Atom{x}, six_to_expr(t)}, six_to_expr(b)}, Nil{})
   == Some{V.par_gen(eval_six(t), eval_six(b))} : Maybe<&2, V.Gen>}
