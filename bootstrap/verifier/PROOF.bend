import Base
import ../parser/parser.bend as P
import ../parser/LAWS.bend as PLaws
import ../parser/PROOF.bend as PProof
import ./LAWS.bend as Laws
import ./verifier.bend as V

def Laws.dual_pol_involutive(p):
  match p:
    case V.Pos{}:
      {==}
    case V.Neg{}:
      {==}
    case V.BiPol{+l, +r}:
      sl = Equal.sym(V.Pol, V.dual_pol(V.dual_pol(l)), l, Laws.dual_pol_involutive(l))
      sr = Equal.sym(V.Pol, V.dual_pol(V.dual_pol(r)), r, Laws.dual_pol_involutive(r))
      %sl : {V.BiPol{_, V.dual_pol(V.dual_pol(r))} == V.BiPol{l, r} : V.Pol}
      %sr : {V.BiPol{l, _} == V.BiPol{l, r} : V.Pol}
      {==}

def Laws.lift_strict_univ(t, u, s, p):
  {==}

def Laws.seal_strict_stage(t, u, s, p):
  {==}

def Laws.bot_involution_pol(t, u, s, p):
  sp = Equal.sym(V.Pol, V.dual_pol(V.dual_pol(p)), p, Laws.dual_pol_involutive(p))
  %sp : {V.Gen{V.GBot{}, u, s, _} == V.Gen{V.GBot{}, u, s, p} : V.Gen}
  {==}

def Laws.fold_unbound_atom_fails(s):
  {==}

def fold_par_six(a: Laws.SixTree, b: P.Expr, env: List<&2, V.Bind>) -> {V.fold(P.Par{Laws.six_to_expr(a), b}, env) == V.map2_gen(V.fold(Laws.six_to_expr(a), env), V.fold(b, env), ga => gb => V.par_gen(ga, gb)) : Maybe<&2, V.Gen>}:
  match a:
    case Laws.STop{}:
      {==}
    case Laws.SBot{_}:
      {==}
    case Laws.SLift{_}:
      {==}
    case Laws.SSeal{_}:
      {==}
    case Laws.SSeq{_, _}:
      {==}
    case Laws.SPar{a1, _}:
      match a1:
        case Laws.STop{}:
          {==}
        case Laws.SBot{_}:
          {==}
        case Laws.SLift{_}:
          {==}
        case Laws.SSeal{_}:
          {==}
        case Laws.SPar{_, _}:
          {==}
        case Laws.SSeq{_, _}:
          {==}

def fold_seq_six(a: Laws.SixTree, b: P.Expr, env: List<&2, V.Bind>) -> {V.fold(P.Seq{Laws.six_to_expr(a), b}, env) == V.map2_gen(V.fold(Laws.six_to_expr(a), env), V.fold(b, env), ga => gb => V.seq_gen(ga, gb)) : Maybe<&2, V.Gen>}:
  match a:
    case Laws.STop{}:
      {==}
    case Laws.SBot{_}:
      {==}
    case Laws.SLift{_}:
      {==}
    case Laws.SSeal{_}:
      {==}
    case Laws.SSeq{_, _}:
      {==}
    case Laws.SPar{a1, _}:
      match a1:
        case Laws.STop{}:
          {==}
        case Laws.SBot{_}:
          {==}
        case Laws.SLift{_}:
          {==}
        case Laws.SSeal{_}:
          {==}
        case Laws.SPar{_, _}:
          {==}
        case Laws.SSeq{_, _}:
          {==}

def Laws.fold_closed_six_sound(t, env):
  match t:
    case Laws.STop{}:
      {==}
    case Laws.SBot{+a}:
      ih = Equal.sym(Maybe<&2, V.Gen>, V.fold(Laws.six_to_expr(a), env), Some{Laws.eval_six(a)}, Laws.fold_closed_six_sound(a, env))
      %ih : {V.map_gen(_, g => V.bot_gen(g)) == Some{V.bot_gen(Laws.eval_six(a))} : Maybe<&2, V.Gen>}
      {==}
    case Laws.SLift{+a}:
      ih = Equal.sym(Maybe<&2, V.Gen>, V.fold(Laws.six_to_expr(a), env), Some{Laws.eval_six(a)}, Laws.fold_closed_six_sound(a, env))
      %ih : {V.map_gen(_, g => V.lift_gen(g)) == Some{V.lift_gen(Laws.eval_six(a))} : Maybe<&2, V.Gen>}
      {==}
    case Laws.SSeal{+a}:
      ih = Equal.sym(Maybe<&2, V.Gen>, V.fold(Laws.six_to_expr(a), env), Some{Laws.eval_six(a)}, Laws.fold_closed_six_sound(a, env))
      %ih : {V.map_gen(_, g => V.seal_gen(g)) == Some{V.seal_gen(Laws.eval_six(a))} : Maybe<&2, V.Gen>}
      {==}
    case Laws.SPar{+a, +b}:
      spar = Equal.sym(
        Maybe<&2, V.Gen>,
        V.fold(P.Par{Laws.six_to_expr(a), Laws.six_to_expr(b)}, env),
        V.map2_gen(V.fold(Laws.six_to_expr(a), env), V.fold(Laws.six_to_expr(b), env), ga => gb => V.par_gen(ga, gb)),
        fold_par_six(a, Laws.six_to_expr(b), env))
      %spar : {_ == Some{V.par_gen(Laws.eval_six(a), Laws.eval_six(b))} : Maybe<&2, V.Gen>}
      iha = Equal.sym(Maybe<&2, V.Gen>, V.fold(Laws.six_to_expr(a), env), Some{Laws.eval_six(a)}, Laws.fold_closed_six_sound(a, env))
      ihb = Equal.sym(Maybe<&2, V.Gen>, V.fold(Laws.six_to_expr(b), env), Some{Laws.eval_six(b)}, Laws.fold_closed_six_sound(b, env))
      %iha : {V.map2_gen(_, V.fold(Laws.six_to_expr(b), env), ga => gb => V.par_gen(ga, gb)) == Some{V.par_gen(Laws.eval_six(a), Laws.eval_six(b))} : Maybe<&2, V.Gen>}
      %ihb : {V.map2_gen(Some{Laws.eval_six(a)}, _, ga => gb => V.par_gen(ga, gb)) == Some{V.par_gen(Laws.eval_six(a), Laws.eval_six(b))} : Maybe<&2, V.Gen>}
      {==}
    case Laws.SSeq{+a, +b}:
      sseq = Equal.sym(
        Maybe<&2, V.Gen>,
        V.fold(P.Seq{Laws.six_to_expr(a), Laws.six_to_expr(b)}, env),
        V.map2_gen(V.fold(Laws.six_to_expr(a), env), V.fold(Laws.six_to_expr(b), env), ga => gb => V.seq_gen(ga, gb)),
        fold_seq_six(a, Laws.six_to_expr(b), env))
      %sseq : {_ == Some{V.seq_gen(Laws.eval_six(a), Laws.eval_six(b))} : Maybe<&2, V.Gen>}
      iha = Equal.sym(Maybe<&2, V.Gen>, V.fold(Laws.six_to_expr(a), env), Some{Laws.eval_six(a)}, Laws.fold_closed_six_sound(a, env))
      ihb = Equal.sym(Maybe<&2, V.Gen>, V.fold(Laws.six_to_expr(b), env), Some{Laws.eval_six(b)}, Laws.fold_closed_six_sound(b, env))
      %iha : {V.map2_gen(_, V.fold(Laws.six_to_expr(b), env), ga => gb => V.seq_gen(ga, gb)) == Some{V.seq_gen(Laws.eval_six(a), Laws.eval_six(b))} : Maybe<&2, V.Gen>}
      %ihb : {V.map2_gen(Some{Laws.eval_six(a)}, _, ga => gb => V.seq_gen(ga, gb)) == Some{V.seq_gen(Laws.eval_six(a), Laws.eval_six(b))} : Maybe<&2, V.Gen>}
      {==}

def Laws.fold_decls_empty(env):
  {==}

def Laws.fold_decl_step_dup_fails(g, nm, body, env):
  {==}

def Laws.verify_empty_module(rel, imps):
  {==}

def Laws.parse_then_fold_closed_six(t, env):
  +e = Laws.six_to_expr(t)
  sp = Equal.sym(Maybe<(P.Expr & List<&2, P.Tok>)>, P.parse_one(P.encode_toks(e)), Some{(e, Nil{})}, PLaws.parse_encode_roundtrip(e))
  %sp : {Laws.fold_parsed(_, env) == Some{Laws.eval_six(t)} : Maybe<&2, V.Gen>}
  Laws.fold_closed_six_sound(t, env)

def Laws.fold_lambda_closed(x, t):
  ih = Equal.sym(Maybe<&2, V.Gen>, V.fold(Laws.six_to_expr(t), Con{V.Bind{x, V.top_gen()}, Nil{}}), Some{Laws.eval_six(t)}, Laws.fold_closed_six_sound(t, Con{V.Bind{x, V.top_gen()}, Nil{}}))
  %ih : {V.map_gen(_, gb => V.seq_gen(V.top_gen(), gb)) == Some{V.seq_gen(V.top_gen(), Laws.eval_six(t))} : Maybe<&2, V.Gen>}
  {==}

def Laws.fold_typed_binder_closed(x, t, b):
  iht = Equal.sym(Maybe<&2, V.Gen>, V.fold(Laws.six_to_expr(t), Nil{}), Some{Laws.eval_six(t)}, Laws.fold_closed_six_sound(t, Nil{}))
  %iht : {V.bind_gen(_, +gt => V.map_gen(V.fold(Laws.six_to_expr(b), Con{V.Bind{x, gt}, Nil{}}), gb => V.seq_gen(gt, gb))) == Some{V.seq_gen(Laws.eval_six(t), Laws.eval_six(b))} : Maybe<&2, V.Gen>}
  ihb = Equal.sym(Maybe<&2, V.Gen>, V.fold(Laws.six_to_expr(b), Con{V.Bind{x, Laws.eval_six(t)}, Nil{}}), Some{Laws.eval_six(b)}, Laws.fold_closed_six_sound(b, Con{V.Bind{x, Laws.eval_six(t)}, Nil{}}))
  %ihb : {V.map_gen(_, gb => V.seq_gen(Laws.eval_six(t), gb)) == Some{V.seq_gen(Laws.eval_six(t), Laws.eval_six(b))} : Maybe<&2, V.Gen>}
  {==}

def Laws.fold_sigma_closed(x, t, b):
  iht = Equal.sym(Maybe<&2, V.Gen>, V.fold(Laws.six_to_expr(t), Nil{}), Some{Laws.eval_six(t)}, Laws.fold_closed_six_sound(t, Nil{}))
  %iht : {V.bind_gen(_, +gt => V.map_gen(V.fold(Laws.six_to_expr(b), Con{V.Bind{x, gt}, Nil{}}), gb => V.par_gen(gt, gb))) == Some{V.par_gen(Laws.eval_six(t), Laws.eval_six(b))} : Maybe<&2, V.Gen>}
  ihb = Equal.sym(Maybe<&2, V.Gen>, V.fold(Laws.six_to_expr(b), Con{V.Bind{x, Laws.eval_six(t)}, Nil{}}), Some{Laws.eval_six(b)}, Laws.fold_closed_six_sound(b, Con{V.Bind{x, Laws.eval_six(t)}, Nil{}}))
  %ihb : {V.map_gen(_, gb => V.par_gen(Laws.eval_six(t), gb)) == Some{V.par_gen(Laws.eval_six(t), Laws.eval_six(b))} : Maybe<&2, V.Gen>}
  {==}
