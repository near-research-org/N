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
      V.mk_seq(six_to_term(a), six_to_term(b))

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
  for +tr: V.TermTrie
  {V.trie_find(d, h, t, V.trie_insert(d, h, V.Entry{nm, t}, tr)) == Some{nm} : Maybe<&2, String>}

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

law unfold_rejects_remint_bot:
  for +nm: String
  for +env: V.Env
  {V.unfold(P.Bot{P.Top{}}, V.env_add(nm, V.mk_bot(V.NTop{}), env))
   == Fail{"reminted " ++ nm} : Result<&2, &2, String, V.Term>}

law unfold_rejects_remint_in_lift:
  for +nm: String
  for +env: V.Env
  {V.unfold(P.Lift{P.Bot{P.Top{}}}, V.env_add(nm, V.mk_bot(V.NTop{}), env))
   == Fail{"reminted " ++ nm} : Result<&2, &2, String, V.Term>}

law unfold_rejects_remint_in_par:
  for +nm: String
  for +b: P.Expr
  for +env: V.Env
  {V.unfold(P.Par{P.Bot{P.Top{}}, b}, V.env_add(nm, V.mk_bot(V.NTop{}), env))
   == Fail{"reminted " ++ nm} : Result<&2, &2, String, V.Term>}

law unfold_rejects_remint_in_seq:
  for +nm: String
  for +b: P.Expr
  for +env: V.Env
  {V.unfold(P.Seq{P.Bot{P.Top{}}, b}, V.env_add(nm, V.mk_bot(V.NTop{}), env))
   == Fail{"reminted " ++ nm} : Result<&2, &2, String, V.Term>}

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
  {V.unfold(six_to_expr(t), V.empty_env()) == Done{six_to_term(t)} : Result<&2, &2, String, V.Term>}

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
  {unfold_parsed(P.parse_one(P.encode_toks(six_to_expr(t))), V.empty_env())
   == Done{six_to_term(t)} : Result<&2, &2, String, V.Term>}
