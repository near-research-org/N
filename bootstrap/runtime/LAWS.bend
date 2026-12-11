import Base
import ../parser/parser.bend as P
import ../verifier/verifier.bend as V
import ../verifier/LAWS.bend as VLaws
import ./runtime.bend as R

law compress_empty_node:
  for +t: VLaws.SixTree
  {R.compress_node(VLaws.six_to_expr(t), V.empty_env())
   == R.CompRes{VLaws.six_to_expr(t), Some{VLaws.six_to_term(t)}, False{}} : R.CompRes}

law compress_empty_identity:
  for +t: VLaws.SixTree
  {R.compress_expr(VLaws.six_to_expr(t), V.empty_env()) == VLaws.six_to_expr(t) : P.Expr}

law compress_preserves_term:
  for +t: VLaws.SixTree
  for +env: V.Env
  {R.comp_term(R.compress_node(VLaws.six_to_expr(t), env))
   == Some{VLaws.six_to_term(t)} : Maybe<&2, V.Term>}

law compress_replaces_bot:
  for +nm: String
  for +env: V.Env
  {R.compress_expr(P.Bot{P.Top{}}, V.env_add(nm, V.mk_bot(V.NTop{}), env))
   == P.Atom{nm} : P.Expr}

law compress_replaces_in_lift:
  for +nm: String
  for +env: V.Env
  {R.compress_decl_body(P.Lift{P.Bot{P.Top{}}}, V.env_add(nm, V.mk_bot(V.NTop{}), env))
   == (P.Lift{P.Atom{nm}}, True{}) : P.Expr & Bool}

law compress_replaces_in_par:
  for +nm: String
  for +env: V.Env
  {R.compress_decl_body(P.Par{P.Bot{P.Top{}}, P.Top{}}, V.env_add(nm, V.mk_bot(V.NTop{}), env))
   == (P.Par{P.Atom{nm}, P.Top{}}, True{}) : P.Expr & Bool}

law compress_replaces_in_seq:
  for +nm: String
  for +env: V.Env
  {R.compress_decl_body(P.Seq{P.Bot{P.Top{}}, P.Top{}}, V.env_add(nm, V.mk_bot(V.NTop{}), env))
   == (P.Seq{P.Atom{nm}, P.Top{}}, True{}) : P.Expr & Bool}

law parse_reexport_roundtrip:
  for +e: P.Expr
  for +env: V.Env
  {P.parse_full.fin(P.parse_one(P.encode_toks(R.compress_expr(e, env))))
   == Done{R.compress_expr(e, env)} : Result<&2, &2, String, P.Expr>}

law eval_top_fixed:
  for +fuel: Nat
  {R.eval_term(fuel, V.NTop{}) == V.NTop{} : V.Term}

law step_bot_invol:
  {R.step_term(V.mk_bot(V.mk_bot(V.NTop{}))) == V.NTop{} : V.Term}

law step_seq_id_l:
  for +a: V.Term
  {R.step_seq(V.NTop{}, a) == a : V.Term}

law step_wire_left:
  for +a: V.Term
  for +b: V.Term
  {R.step_seq(V.mk_par(V.NTop{}, V.mk_bot(V.NTop{})), V.mk_par(a, b)) == a : V.Term}

law step_wire_right:
  for +a: V.Term
  for +b: V.Term
  {R.step_seq(V.mk_par(V.mk_bot(V.NTop{}), V.NTop{}), V.mk_par(a, b)) == b : V.Term}
