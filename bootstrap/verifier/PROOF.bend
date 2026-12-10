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
      iha = Equal.sym(Maybe<&2, V.Gen>, V.fold(Laws.six_to_expr(a), env), Some{Laws.eval_six(a)}, Laws.fold_closed_six_sound(a, env))
      ihb = Equal.sym(Maybe<&2, V.Gen>, V.fold(Laws.six_to_expr(b), env), Some{Laws.eval_six(b)}, Laws.fold_closed_six_sound(b, env))
      %iha : {V.map2_gen(_, V.fold(Laws.six_to_expr(b), env), ga => gb => V.par_gen(ga, gb)) == Some{V.par_gen(Laws.eval_six(a), Laws.eval_six(b))} : Maybe<&2, V.Gen>}
      %ihb : {V.map2_gen(Some{Laws.eval_six(a)}, _, ga => gb => V.par_gen(ga, gb)) == Some{V.par_gen(Laws.eval_six(a), Laws.eval_six(b))} : Maybe<&2, V.Gen>}
      {==}
    case Laws.SSeq{+a, +b}:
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
