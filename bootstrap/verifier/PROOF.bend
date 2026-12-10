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

def Laws.term_eq_refl(t):
  match t:
    case V.NTop{}:
      {==}
    case V.NSelf{}:
      {==}
    case V.NBot{a}:
      Laws.term_eq_refl(a)
    case V.NLift{a}:
      Laws.term_eq_refl(a)
    case V.NSeal{a}:
      Laws.term_eq_refl(a)
    case V.NPar{+a, +b}:
      sa = Equal.sym(Bool, V.term_eq(a, a), True{}, Laws.term_eq_refl(a))
      sb = Equal.sym(Bool, V.term_eq(b, b), True{}, Laws.term_eq_refl(b))
      %sa : {Bool.and(_, V.term_eq(b, b)) == True{} : Bool}
      %sb : {Bool.and(True{}, _) == True{} : Bool}
      {==}
    case V.NSeq{+a, +b}:
      sa = Equal.sym(Bool, V.term_eq(a, a), True{}, Laws.term_eq_refl(a))
      sb = Equal.sym(Bool, V.term_eq(b, b), True{}, Laws.term_eq_refl(b))
      %sa : {Bool.and(_, V.term_eq(b, b)) == True{} : Bool}
      %sb : {Bool.and(True{}, _) == True{} : Bool}
      {==}

def Laws.has_term_head(nm, t, g, rest):
  st = Equal.sym(Bool, V.term_eq(t, t), True{}, Laws.term_eq_refl(t))
  %st : {Bool.pick(Bool, _, True{}, V.has_term(rest, t)) == True{} : Bool}
  {==}

def Laws.fold_decl_dup_body_rejected(nm, nm2, t, g, rest):
  sh = Equal.sym(Bool, V.has_term(Con{V.Bind{nm, t, g}, rest}, t), True{}, Laws.has_term_head(nm, t, g, rest))
  %sh : {V.fold_decl.check_dup(_, nm2, t, Con{V.Bind{nm, t, g}, rest}) == None{} : Maybe<&2, List<&2, V.Bind>>}
  {==}

def Laws.fold_unbound_atom_fails(s):
  {==}

def map2_none_l(mb: Maybe<&2, V.Term>, f: V.Term -> V.Term -> V.Term) -> {V.map2_term(None{}, mb, f) == None{} : Maybe<&2, V.Term>}:
  match mb:
    case None{}:
      {==}
    case Some{_}:
      {==}

def Laws.fold_seq_unbound_fails(x, b):
  sn = Equal.sym(Maybe<&2, V.Term>, V.map2_term(None{}, V.unfold(b, Nil{}), ta => tb => V.NSeq{ta, tb}), None{}, map2_none_l(V.unfold(b, Nil{}), ta => tb => V.NSeq{ta, tb}))
  %sn : {V.fold.fin(_) == None{} : Maybe<&2, V.Gen>}
  {==}

def Laws.fold_par_unbound_fails(x, b):
  sn = Equal.sym(Maybe<&2, V.Term>, V.map2_term(None{}, V.unfold(b, Nil{}), ta => tb => V.NPar{ta, tb}), None{}, map2_none_l(V.unfold(b, Nil{}), ta => tb => V.NPar{ta, tb}))
  %sn : {V.fold.fin(_) == None{} : Maybe<&2, V.Gen>}
  {==}

def Laws.unfold_closed_six_sound(t, env):
  match t:
    case Laws.STop{}:
      {==}
    case Laws.SBot{+a}:
      ih = Equal.sym(Maybe<&2, V.Term>, V.unfold(Laws.six_to_expr(a), env), Some{Laws.six_to_term(a)}, Laws.unfold_closed_six_sound(a, env))
      %ih : {V.map_term(_, x => V.bot_norm(x)) == Some{V.bot_norm(Laws.six_to_term(a))} : Maybe<&2, V.Term>}
      {==}
    case Laws.SLift{+a}:
      ih = Equal.sym(Maybe<&2, V.Term>, V.unfold(Laws.six_to_expr(a), env), Some{Laws.six_to_term(a)}, Laws.unfold_closed_six_sound(a, env))
      %ih : {V.map_term(_, x => V.NLift{x}) == Some{V.NLift{Laws.six_to_term(a)}} : Maybe<&2, V.Term>}
      {==}
    case Laws.SSeal{+a}:
      ih = Equal.sym(Maybe<&2, V.Term>, V.unfold(Laws.six_to_expr(a), env), Some{Laws.six_to_term(a)}, Laws.unfold_closed_six_sound(a, env))
      %ih : {V.map_term(_, x => V.NSeal{x}) == Some{V.NSeal{Laws.six_to_term(a)}} : Maybe<&2, V.Term>}
      {==}
    case Laws.SPar{+a, +b}:
      iha = Equal.sym(Maybe<&2, V.Term>, V.unfold(Laws.six_to_expr(a), env), Some{Laws.six_to_term(a)}, Laws.unfold_closed_six_sound(a, env))
      ihb = Equal.sym(Maybe<&2, V.Term>, V.unfold(Laws.six_to_expr(b), env), Some{Laws.six_to_term(b)}, Laws.unfold_closed_six_sound(b, env))
      %iha : {V.map2_term(_, V.unfold(Laws.six_to_expr(b), env), ta => tb => V.NPar{ta, tb}) == Some{V.NPar{Laws.six_to_term(a), Laws.six_to_term(b)}} : Maybe<&2, V.Term>}
      %ihb : {V.map2_term(Some{Laws.six_to_term(a)}, _, ta => tb => V.NPar{ta, tb}) == Some{V.NPar{Laws.six_to_term(a), Laws.six_to_term(b)}} : Maybe<&2, V.Term>}
      {==}
    case Laws.SSeq{+a, +b}:
      iha = Equal.sym(Maybe<&2, V.Term>, V.unfold(Laws.six_to_expr(a), env), Some{Laws.six_to_term(a)}, Laws.unfold_closed_six_sound(a, env))
      ihb = Equal.sym(Maybe<&2, V.Term>, V.unfold(Laws.six_to_expr(b), env), Some{Laws.six_to_term(b)}, Laws.unfold_closed_six_sound(b, env))
      %iha : {V.map2_term(_, V.unfold(Laws.six_to_expr(b), env), ta => tb => V.NSeq{ta, tb}) == Some{V.NSeq{Laws.six_to_term(a), Laws.six_to_term(b)}} : Maybe<&2, V.Term>}
      %ihb : {V.map2_term(Some{Laws.six_to_term(a)}, _, ta => tb => V.NSeq{ta, tb}) == Some{V.NSeq{Laws.six_to_term(a), Laws.six_to_term(b)}} : Maybe<&2, V.Term>}
      {==}

def Laws.fold_decls_empty(env):
  {==}

def Laws.fold_decl_step_dup_fails(t, nm, body, env):
  {==}

def Laws.verify_empty_module(rel, imps):
  {==}

def Laws.parse_then_unfold_closed_six(t, env):
  +e = Laws.six_to_expr(t)
  sp = Equal.sym(Maybe<(P.Expr & List<&2, P.Tok>)>, P.parse_one(P.encode_toks(e)), Some{(e, Nil{})}, PLaws.parse_encode_roundtrip(e))
  %sp : {Laws.unfold_parsed(_, env) == Some{Laws.six_to_term(t)} : Maybe<&2, V.Term>}
  Laws.unfold_closed_six_sound(t, env)
