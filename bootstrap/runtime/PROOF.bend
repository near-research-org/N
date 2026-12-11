import Base
import ../parser/parser.bend as P
import ../parser/LAWS.bend as PLaws
import ../parser/PROOF.bend as PProof
import ../verifier/verifier.bend as V
import ../verifier/LAWS.bend as VLaws
import ../verifier/PROOF.bend as VProof
import ./LAWS.bend as Laws
import ./runtime.bend as R

def Laws.compress_empty_node(t):
  match t:
    case VLaws.STop{}:
      {==}
    case VLaws.SBot{+a}:
      ih = Equal.sym(R.CompRes, R.compress_node(VLaws.six_to_expr(a), V.empty_env()), R.CompRes{VLaws.six_to_expr(a), Some{VLaws.six_to_term(a)}, False{}}, Laws.compress_empty_node(a))
      %ih : {R.comp_unary(_, V.TEmpty{}, x => P.Bot{x}, y => V.bot_norm(y)) == R.CompRes{P.Bot{VLaws.six_to_expr(a)}, Some{V.bot_norm(VLaws.six_to_term(a))}, False{}} : R.CompRes}
      {==}
    case VLaws.SLift{+a}:
      ih = Equal.sym(R.CompRes, R.compress_node(VLaws.six_to_expr(a), V.empty_env()), R.CompRes{VLaws.six_to_expr(a), Some{VLaws.six_to_term(a)}, False{}}, Laws.compress_empty_node(a))
      %ih : {R.comp_unary(_, V.TEmpty{}, x => P.Lift{x}, y => V.mk_lift(y)) == R.CompRes{P.Lift{VLaws.six_to_expr(a)}, Some{V.mk_lift(VLaws.six_to_term(a))}, False{}} : R.CompRes}
      {==}
    case VLaws.SSeal{+a}:
      ih = Equal.sym(R.CompRes, R.compress_node(VLaws.six_to_expr(a), V.empty_env()), R.CompRes{VLaws.six_to_expr(a), Some{VLaws.six_to_term(a)}, False{}}, Laws.compress_empty_node(a))
      %ih : {R.comp_unary(_, V.TEmpty{}, x => P.Seal{x}, y => V.mk_seal(y)) == R.CompRes{P.Seal{VLaws.six_to_expr(a)}, Some{V.mk_seal(VLaws.six_to_term(a))}, False{}} : R.CompRes}
      {==}
    case VLaws.SPar{+a, +b}:
      iha = Equal.sym(R.CompRes, R.compress_node(VLaws.six_to_expr(a), V.empty_env()), R.CompRes{VLaws.six_to_expr(a), Some{VLaws.six_to_term(a)}, False{}}, Laws.compress_empty_node(a))
      ihb = Equal.sym(R.CompRes, R.compress_node(VLaws.six_to_expr(b), V.empty_env()), R.CompRes{VLaws.six_to_expr(b), Some{VLaws.six_to_term(b)}, False{}}, Laws.compress_empty_node(b))
      %iha : {R.comp_binary(_, R.compress_node(VLaws.six_to_expr(b), V.empty_env()), V.TEmpty{}, x => y => P.Par{x, y}, ta => tb => V.mk_par(ta, tb)) == R.CompRes{P.Par{VLaws.six_to_expr(a), VLaws.six_to_expr(b)}, Some{V.mk_par(VLaws.six_to_term(a), VLaws.six_to_term(b))}, False{}} : R.CompRes}
      %ihb : {R.comp_binary(R.CompRes{VLaws.six_to_expr(a), Some{VLaws.six_to_term(a)}, False{}}, _, V.TEmpty{}, x => y => P.Par{x, y}, ta => tb => V.mk_par(ta, tb)) == R.CompRes{P.Par{VLaws.six_to_expr(a), VLaws.six_to_expr(b)}, Some{V.mk_par(VLaws.six_to_term(a), VLaws.six_to_term(b))}, False{}} : R.CompRes}
      {==}
    case VLaws.SSeq{+a, +b}:
      iha = Equal.sym(R.CompRes, R.compress_node(VLaws.six_to_expr(a), V.empty_env()), R.CompRes{VLaws.six_to_expr(a), Some{VLaws.six_to_term(a)}, False{}}, Laws.compress_empty_node(a))
      ihb = Equal.sym(R.CompRes, R.compress_node(VLaws.six_to_expr(b), V.empty_env()), R.CompRes{VLaws.six_to_expr(b), Some{VLaws.six_to_term(b)}, False{}}, Laws.compress_empty_node(b))
      %iha : {R.comp_binary(_, R.compress_node(VLaws.six_to_expr(b), V.empty_env()), V.TEmpty{}, x => y => P.Seq{x, y}, ta => tb => V.seq_norm(ta, tb)) == R.CompRes{P.Seq{VLaws.six_to_expr(a), VLaws.six_to_expr(b)}, Some{V.seq_norm(VLaws.six_to_term(a), VLaws.six_to_term(b))}, False{}} : R.CompRes}
      %ihb : {R.comp_binary(R.CompRes{VLaws.six_to_expr(a), Some{VLaws.six_to_term(a)}, False{}}, _, V.TEmpty{}, x => y => P.Seq{x, y}, ta => tb => V.seq_norm(ta, tb)) == R.CompRes{P.Seq{VLaws.six_to_expr(a), VLaws.six_to_expr(b)}, Some{V.seq_norm(VLaws.six_to_term(a), VLaws.six_to_term(b))}, False{}} : R.CompRes}
      {==}

def Laws.compress_empty_identity(t):
  sn = Equal.sym(R.CompRes, R.compress_node(VLaws.six_to_expr(t), V.empty_env()), R.CompRes{VLaws.six_to_expr(t), Some{VLaws.six_to_term(t)}, False{}}, Laws.compress_empty_node(t))
  %sn : {R.comp_expr(_) == VLaws.six_to_expr(t) : P.Expr}
  {==}

def pick_term(found: Maybe<&2, String>, fb: P.Expr, t: V.Term, c: Bool) -> {R.comp_term(R.pick_compressed(found, fb, t, c)) == Some{t} : Maybe<&2, V.Term>}:
  match found:
    case Some{_}:
      {==}
    case None{}:
      {==}

def unary_term(
  ra: R.CompRes, +ta: V.Term, idx: V.TermTrie,
  mk_e: P.Expr -> P.Expr, mk_t: V.Term -> V.Term,
  h: {R.comp_term(ra) == Some{ta} : Maybe<&2, V.Term>}
) -> {R.comp_term(R.comp_unary(ra, idx, mk_e, mk_t)) == Some{mk_t(ta)} : Maybe<&2, V.Term>}:
  match ra h:
    case R.CompRes{ea, mt, ca} eq:
      se = Equal.sym(Maybe<&2, V.Term>, mt, Some{ta}, eq)
      %se : {R.comp_term(R.comp_unary(R.CompRes{ea, _, ca}, idx, mk_e, mk_t)) == Some{mk_t(ta)} : Maybe<&2, V.Term>}
      +t = mk_t(ta)
      pick_term(V.trie_find(32n, V.term_hash(t), t, idx), mk_e(ea), t, ca)

def binary_term(
  ra: R.CompRes, rb: R.CompRes, +ta: V.Term, +tb: V.Term, idx: V.TermTrie,
  mk_e: P.Expr -> P.Expr -> P.Expr, mk_t: V.Term -> V.Term -> V.Term,
  ha: {R.comp_term(ra) == Some{ta} : Maybe<&2, V.Term>},
  hb: {R.comp_term(rb) == Some{tb} : Maybe<&2, V.Term>}
) -> {R.comp_term(R.comp_binary(ra, rb, idx, mk_e, mk_t)) == Some{mk_t(ta, tb)} : Maybe<&2, V.Term>}:
  match ra rb ha hb:
    case R.CompRes{ea, mta, ca} R.CompRes{eb, mtb, cb} eqa eqb:
      sa = Equal.sym(Maybe<&2, V.Term>, mta, Some{ta}, eqa)
      sb = Equal.sym(Maybe<&2, V.Term>, mtb, Some{tb}, eqb)
      %sa : {R.comp_term(R.comp_binary(R.CompRes{ea, _, ca}, R.CompRes{eb, mtb, cb}, idx, mk_e, mk_t)) == Some{mk_t(ta, tb)} : Maybe<&2, V.Term>}
      %sb : {R.comp_term(R.comp_binary(R.CompRes{ea, Some{ta}, ca}, R.CompRes{eb, _, cb}, idx, mk_e, mk_t)) == Some{mk_t(ta, tb)} : Maybe<&2, V.Term>}
      +t = mk_t(ta, tb)
      pick_term(V.trie_find(32n, V.term_hash(t), t, idx), mk_e(ea, eb), t, ca || cb)

def Laws.compress_preserves_term(t, env):
  match t:
    case VLaws.STop{}:
      {==}
    case VLaws.SBot{+a}:
      unary_term(
        R.compress_node(VLaws.six_to_expr(a), env), VLaws.six_to_term(a),
        V.env_index(env), x => P.Bot{x}, y => V.bot_norm(y),
        Laws.compress_preserves_term(a, env))
    case VLaws.SLift{+a}:
      unary_term(
        R.compress_node(VLaws.six_to_expr(a), env), VLaws.six_to_term(a),
        V.env_index(env), x => P.Lift{x}, y => V.mk_lift(y),
        Laws.compress_preserves_term(a, env))
    case VLaws.SSeal{+a}:
      unary_term(
        R.compress_node(VLaws.six_to_expr(a), env), VLaws.six_to_term(a),
        V.env_index(env), x => P.Seal{x}, y => V.mk_seal(y),
        Laws.compress_preserves_term(a, env))
    case VLaws.SPar{+a, +b}:
      binary_term(
        R.compress_node(VLaws.six_to_expr(a), env),
        R.compress_node(VLaws.six_to_expr(b), env),
        VLaws.six_to_term(a), VLaws.six_to_term(b),
        V.env_index(env), x => y => P.Par{x, y}, ta => tb => V.mk_par(ta, tb),
        Laws.compress_preserves_term(a, env),
        Laws.compress_preserves_term(b, env))
    case VLaws.SSeq{+a, +b}:
      binary_term(
        R.compress_node(VLaws.six_to_expr(a), env),
        R.compress_node(VLaws.six_to_expr(b), env),
        VLaws.six_to_term(a), VLaws.six_to_term(b),
        V.env_index(env), x => y => P.Seq{x, y}, ta => tb => V.seq_norm(ta, tb),
        Laws.compress_preserves_term(a, env),
        Laws.compress_preserves_term(b, env))

def compress_bot_node(+nm: String, env: V.Env) -> {R.compress_node(P.Bot{P.Top{}}, V.env_add(nm, V.mk_bot(V.NTop{}), env)) == R.CompRes{P.Atom{nm}, Some{V.mk_bot(V.NTop{})}, True{}} : R.CompRes}:
  match env:
    case V.Env{_, idx, _, rk}:
      +t = V.mk_bot(V.NTop{})
      sf = Equal.sym(
        Maybe<&2, String>,
        V.trie_find(32n, V.term_hash(t), t, V.trie_insert(32n, V.term_hash(t), V.Entry{nm, t, rk}, idx)),
        Some{nm},
        VLaws.trie_find_insert(32n, V.term_hash(t), nm, t, rk, idx))
      %sf : {R.pick_compressed(_, P.Bot{P.Top{}}, t, False{}) == R.CompRes{P.Atom{nm}, Some{t}, True{}} : R.CompRes}
      {==}

def Laws.compress_replaces_bot(nm, env):
  sn = Equal.sym(
    R.CompRes,
    R.compress_node(P.Bot{P.Top{}}, V.env_add(nm, V.mk_bot(V.NTop{}), env)),
    R.CompRes{P.Atom{nm}, Some{V.mk_bot(V.NTop{})}, True{}},
    compress_bot_node(nm, env))
  %sn : {R.comp_expr(_) == P.Atom{nm} : P.Expr}
  {==}

def Laws.compress_replaces_in_lift(nm, env):
  sn = Equal.sym(
    R.CompRes,
    R.compress_node(P.Bot{P.Top{}}, V.env_add(nm, V.mk_bot(V.NTop{}), env)),
    R.CompRes{P.Atom{nm}, Some{V.mk_bot(V.NTop{})}, True{}},
    compress_bot_node(nm, env))
  %sn : {R.root_unary(_, x => P.Lift{x}) == (P.Lift{P.Atom{nm}}, True{}) : P.Expr & Bool}
  {==}

def Laws.compress_replaces_in_par(nm, env):
  sn = Equal.sym(
    R.CompRes,
    R.compress_node(P.Bot{P.Top{}}, V.env_add(nm, V.mk_bot(V.NTop{}), env)),
    R.CompRes{P.Atom{nm}, Some{V.mk_bot(V.NTop{})}, True{}},
    compress_bot_node(nm, env))
  %sn : {R.root_binary(_, R.CompRes{P.Top{}, Some{V.NTop{}}, False{}}, x => y => P.Par{x, y}) == (P.Par{P.Atom{nm}, P.Top{}}, True{}) : P.Expr & Bool}
  {==}

def Laws.compress_replaces_in_seq(nm, env):
  sn = Equal.sym(
    R.CompRes,
    R.compress_node(P.Bot{P.Top{}}, V.env_add(nm, V.mk_bot(V.NTop{}), env)),
    R.CompRes{P.Atom{nm}, Some{V.mk_bot(V.NTop{})}, True{}},
    compress_bot_node(nm, env))
  %sn : {R.root_binary(_, R.CompRes{P.Top{}, Some{V.NTop{}}, False{}}, x => y => P.Seq{x, y}) == (P.Seq{P.Atom{nm}, P.Top{}}, True{}) : P.Expr & Bool}
  {==}

def Laws.parse_reexport_roundtrip(e, env):
  PLaws.parse_full_encode(R.compress_expr(e, env))

def Laws.eval_top_fixed(fuel):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

def Laws.step_bot_invol():
  {==}

def Laws.step_seq_id_l(a):
  {==}

def Laws.step_wire_left(a, b):
  {==}

def Laws.step_wire_right(a, b):
  {==}
