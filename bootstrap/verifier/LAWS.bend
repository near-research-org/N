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

def six_to_term(t: SixTree) -> V.Term:
  match t:
    case STop{}:
      V.NTop{}
    case SBot{a}:
      V.bot_norm(six_to_term(a))
    case SLift{a}:
      V.mk_lift(six_to_term(a))
    case SSeal{a}:
      V.mk_seal(six_to_term(a))
    case SPar{a, b}:
      V.mk_par(six_to_term(a), six_to_term(b))
    case SSeq{a, b}:
      V.seq_norm(six_to_term(a), six_to_term(b))

def unfold_parsed(res: Maybe<(P.Expr & List<&2, P.Tok>)>, env: V.Env) -> Result<&2, &2, String, V.Term>:
  match res:
    case None{}:
      Fail{"parse failed"}
    case Some{(e, rem)}:
      match rem:
        case Nil{}:
          V.unfold(e, env)
        case Con{_, _}:
          Fail{"trailing tokens"}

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

law term_eq_refl:
  for +t: V.Term
  {V.term_eq(t, t) == True{} : Bool}

law trie_find_insert:
  for +d: Nat
  for +h: U32
  for +nm: String
  for +t: V.Term
  for +rk: U32
  for +tr: V.TermTrie
  {V.trie_find(d, h, t, V.trie_insert(d, h, V.Entry{nm, t, rk}, tr)) == Some{nm} : Maybe<&2, String>}

law env_find_after_add:
  for +nm: String
  for +t: V.Term
  for +env: V.Env
  {V.env_find_term(V.env_add(nm, t, env), t) == Some{nm} : Maybe<&2, String>}

law fold_decl_dup_body_rejected:
  for +nm: String
  for +nm2: String
  for +t: V.Term
  for +env: V.Env
  {V.fold_decl.put(nm2, Done{t}, V.env_add(nm, t, env))
   == Fail{"duplicate of " ++ nm} : Result<&2, &2, String, V.Env>}

law fold_unbound_atom_fails:
  for +s: String
  {V.fold(P.Atom{s}, V.empty_env()) == None{} : Maybe<&2, V.Gen>}

law fold_seq_unbound_fails:
  for +x: String
  for +b: P.Expr
  {V.fold(P.Seq{P.Atom{x}, b}, V.empty_env()) == None{} : Maybe<&2, V.Gen>}

law fold_par_unbound_fails:
  for +x: String
  for +b: P.Expr
  {V.fold(P.Par{P.Atom{x}, b}, V.empty_env()) == None{} : Maybe<&2, V.Gen>}

law unfold_closed_six_sound:
  for +t: SixTree
  for +env: V.Env
  {V.unfold(six_to_expr(t), env) == Done{six_to_term(t)} : Result<&2, &2, String, V.Term>}

law fold_decls_empty:
  for +env: V.Env
  {V.fold_decls(Nil{}, env) == Done{env} : Result<&2, &2, String, V.Env>}

law fold_decl_step_dup_fails:
  for +t: V.Term
  for +nm: String
  for +body: P.Expr
  for +env: V.Env
  {V.fold_decl.step(Some{t}, nm, body, env) == Fail{"duplicate name " ++ nm} : Result<&2, &2, String, V.Env>}

law verify_empty_module:
  for +rel: String
  for +imps: List<&2, String>
  {V.verify_module(P.Module{rel, imps, Nil{}}) == True{} : Bool}

law parse_then_unfold_closed_six:
  for +t: SixTree
  for +env: V.Env
  {unfold_parsed(P.parse_one(P.encode_toks(six_to_expr(t))), env)
   == Done{six_to_term(t)} : Result<&2, &2, String, V.Term>}

law bot_lift_comm:
  for +t: V.Term
  {V.bot_norm(V.mk_lift(t)) == V.mk_lift(V.bot_norm(t)) : V.Term}

law seq_id_l:
  for +t: V.Term
  {V.seq_norm(V.NTop{}, t) == t : V.Term}

law seq_assoc:
  for +f: V.Term
  for +g: V.Term
  for +x: V.Term
  {V.seq_norm(V.mk_seq(f, g), x) == V.seq_norm(f, V.seq_norm(g, x)) : V.Term}

law seq_proj_l:
  for +a: V.Term
  for +b: V.Term
  {V.seq_norm(V.mk_par(V.NTop{}, V.mk_bot(V.NTop{})), V.mk_par(a, b)) == a : V.Term}

law seq_proj_r:
  for +a: V.Term
  for +b: V.Term
  {V.seq_norm(V.mk_par(V.mk_bot(V.NTop{}), V.NTop{}), V.mk_par(a, b)) == b : V.Term}

law seq_lift_func:
  for +f: V.Term
  for +x: V.Term
  {V.seq_norm(V.mk_lift(f), V.mk_lift(x)) == V.mk_lift(V.seq_norm(f, x)) : V.Term}

law seq_seal_func:
  for +f: V.Term
  for +x: V.Term
  {V.seq_norm(V.mk_seal(f), V.mk_seal(x)) == V.mk_seal(V.seq_norm(f, x)) : V.Term}
