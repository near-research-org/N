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
    case V.NBot{_, a}:
      Laws.term_eq_refl(a)
    case V.NLift{_, a}:
      Laws.term_eq_refl(a)
    case V.NSeal{_, a}:
      Laws.term_eq_refl(a)
    case V.NPar{_, +a, +b}:
      sa = Equal.sym(Bool, V.term_eq(a, a), True{}, Laws.term_eq_refl(a))
      sb = Equal.sym(Bool, V.term_eq(b, b), True{}, Laws.term_eq_refl(b))
      %sa : {Bool.and(_, V.term_eq(b, b)) == True{} : Bool}
      %sb : {Bool.and(True{}, _) == True{} : Bool}
      {==}
    case V.NSeq{_, +a, +b}:
      sa = Equal.sym(Bool, V.term_eq(a, a), True{}, Laws.term_eq_refl(a))
      sb = Equal.sym(Bool, V.term_eq(b, b), True{}, Laws.term_eq_refl(b))
      %sa : {Bool.and(_, V.term_eq(b, b)) == True{} : Bool}
      %sb : {Bool.and(True{}, _) == True{} : Bool}
      {==}

def bucket_find_head(+nm: String, +t: V.Term, rest: List<&2, V.Entry>) -> {V.bucket_find(Con{V.Entry{nm, t}, rest}, t) == Some{nm} : Maybe<&2, String>}:
  st = Equal.sym(Bool, V.term_eq(t, t), True{}, Laws.term_eq_refl(t))
  %st : {Bool.pick(Maybe<&2, String>, _, Some{nm}, V.bucket_find(rest, t)) == Some{nm} : Maybe<&2, String>}
  {==}

def trie_find_insert_eq(
  bit0: Bool, p: Nat, +h: U32, +nm: String, +t: V.Term, z: V.TermTrie, o: V.TermTrie,
  hb: {U32.is_eq((h % 2 : U32), 0) == bit0 : Bool},
  ihz: {V.trie_find(p, (h / 2 : U32), t, V.trie_insert(p, (h / 2 : U32), V.Entry{nm, t}, z)) == Some{nm} : Maybe<&2, String>},
  iho: {V.trie_find(p, (h / 2 : U32), t, V.trie_insert(p, (h / 2 : U32), V.Entry{nm, t}, o)) == Some{nm} : Maybe<&2, String>}
) -> {V.trie_find(1n+p, h, t, V.trie_insert.branch(bit0, z, o, sub => V.trie_insert(p, (h / 2 : U32), V.Entry{nm, t}, sub))) == Some{nm} : Maybe<&2, String>}:
  match bit0 hb:
    case True{} e:
      se = Equal.sym(Bool, U32.is_eq((h % 2 : U32), 0), True{}, e)
      %se : {V.trie_find.branch(_, V.trie_insert(p, (h / 2 : U32), V.Entry{nm, t}, z), o, sub => V.trie_find(p, (h / 2 : U32), t, sub)) == Some{nm} : Maybe<&2, String>}
      ihz
    case False{} e:
      se = Equal.sym(Bool, U32.is_eq((h % 2 : U32), 0), False{}, e)
      %se : {V.trie_find.branch(_, z, V.trie_insert(p, (h / 2 : U32), V.Entry{nm, t}, o), sub => V.trie_find(p, (h / 2 : U32), t, sub)) == Some{nm} : Maybe<&2, String>}
      iho

def Laws.trie_find_insert(d, h, nm, t, tr):
  match d:
    case 0n:
      match tr:
        case V.TEmpty{}:
          bucket_find_head(nm, t, Nil{})
        case V.TLeaf{es}:
          bucket_find_head(nm, t, es)
        case V.TNode{_, _}:
          bucket_find_head(nm, t, Nil{})
    case 1n+p:
      match tr:
        case V.TNode{z, o}:
          trie_find_insert_eq(
            U32.is_eq((h % 2 : U32), 0), p, h, nm, t, z, o, {==},
            Laws.trie_find_insert(p, (h / 2 : U32), nm, t, z),
            Laws.trie_find_insert(p, (h / 2 : U32), nm, t, o))
        case V.TEmpty{}:
          trie_find_insert_eq(
            U32.is_eq((h % 2 : U32), 0), p, h, nm, t, V.TEmpty{}, V.TEmpty{}, {==},
            Laws.trie_find_insert(p, (h / 2 : U32), nm, t, V.TEmpty{}),
            Laws.trie_find_insert(p, (h / 2 : U32), nm, t, V.TEmpty{}))
        case V.TLeaf{_}:
          trie_find_insert_eq(
            U32.is_eq((h % 2 : U32), 0), p, h, nm, t, V.TEmpty{}, V.TEmpty{}, {==},
            Laws.trie_find_insert(p, (h / 2 : U32), nm, t, V.TEmpty{}),
            Laws.trie_find_insert(p, (h / 2 : U32), nm, t, V.TEmpty{}))

def Laws.env_find_after_add(nm, t, env):
  match env:
    case V.Env{_, idx}:
      Laws.trie_find_insert(12n, V.term_hash(t), nm, t, idx)

def Laws.fold_decl_dup_body_rejected(nm, nm2, t, env):
  sf = Equal.sym(Maybe<&2, String>, V.env_find_term(V.env_add(nm, t, env), t), Some{nm}, Laws.env_find_after_add(nm, t, env))
  %sf : {V.fold_decl.check_dup(_, nm2, t, V.env_add(nm, t, env)) == Fail{"duplicate of " ++ nm} : Result<&2, &2, String, V.Env>}
  {==}

def Laws.unfold_rejects_remint_bot(nm, env):
  match env:
    case V.Env{_, idx}:
      +t = V.mk_bot(V.NTop{})
      sf = Equal.sym(
        Maybe<&2, String>,
        V.trie_find(12n, V.term_hash(t), t, V.trie_insert(12n, V.term_hash(t), V.Entry{nm, t}, idx)),
        Some{nm},
        Laws.trie_find_insert(12n, V.term_hash(t), nm, t, idx))
      %sf : {V.check_fresh(_, t) == Fail{"reminted " ++ nm} : Result<&2, &2, String, V.Term>}
      {==}

def Laws.unfold_rejects_remint_in_lift(nm, env):
  match env:
    case V.Env{bs, idx}:
      +e = V.env_add(nm, V.mk_bot(V.NTop{}), V.Env{bs, idx})
      sr = Equal.sym(
        Result<&2, &2, String, V.Term>,
        V.unfold(P.Bot{P.Top{}}, e),
        Fail{"reminted " ++ nm},
        Laws.unfold_rejects_remint_bot(nm, V.Env{bs, idx}))
      %sr : {V.step1(_, V.trie_insert(12n, V.term_hash(V.mk_bot(V.NTop{})), V.Entry{nm, V.mk_bot(V.NTop{})}, idx), t => V.mk_lift(t)) == Fail{"reminted " ++ nm} : Result<&2, &2, String, V.Term>}
      {==}

def step2_fail_l(e: String, rb: Result<&2, &2, String, V.Term>, idx: V.TermTrie, f: V.Term -> V.Term -> V.Term) -> {V.step2(Fail{e}, rb, idx, f) == Fail{e} : Result<&2, &2, String, V.Term>}:
  match rb:
    case Fail{_}:
      {==}
    case Done{_}:
      {==}

def Laws.unfold_rejects_remint_in_par(nm, b, env):
  match env:
    case V.Env{bs, idx}:
      +e = V.env_add(nm, V.mk_bot(V.NTop{}), V.Env{bs, idx})
      +idx2 = V.trie_insert(12n, V.term_hash(V.mk_bot(V.NTop{})), V.Entry{nm, V.mk_bot(V.NTop{})}, idx)
      sr = Equal.sym(
        Result<&2, &2, String, V.Term>,
        V.unfold(P.Bot{P.Top{}}, e),
        Fail{"reminted " ++ nm},
        Laws.unfold_rejects_remint_bot(nm, V.Env{bs, idx}))
      %sr : {V.step2(_, V.unfold(b, e), idx2, ta => tb => V.mk_par(ta, tb)) == Fail{"reminted " ++ nm} : Result<&2, &2, String, V.Term>}
      step2_fail_l("reminted " ++ nm, V.unfold(b, e), idx2, ta => tb => V.mk_par(ta, tb))

def Laws.unfold_rejects_remint_in_seq(nm, b, env):
  match env:
    case V.Env{bs, idx}:
      +e = V.env_add(nm, V.mk_bot(V.NTop{}), V.Env{bs, idx})
      +idx2 = V.trie_insert(12n, V.term_hash(V.mk_bot(V.NTop{})), V.Entry{nm, V.mk_bot(V.NTop{})}, idx)
      sr = Equal.sym(
        Result<&2, &2, String, V.Term>,
        V.unfold(P.Bot{P.Top{}}, e),
        Fail{"reminted " ++ nm},
        Laws.unfold_rejects_remint_bot(nm, V.Env{bs, idx}))
      %sr : {V.step2(_, V.unfold(b, e), idx2, ta => tb => V.mk_seq(ta, tb)) == Fail{"reminted " ++ nm} : Result<&2, &2, String, V.Term>}
      step2_fail_l("reminted " ++ nm, V.unfold(b, e), idx2, ta => tb => V.mk_seq(ta, tb))

def Laws.fold_unbound_atom_fails(s):
  {==}

def Laws.fold_seq_unbound_fails(x, b):
  sn = Equal.sym(
    Result<&2, &2, String, V.Term>,
    V.step2(Fail{"unbound " ++ x}, V.unfold(b, V.empty_env()), V.TEmpty{}, ta => tb => V.mk_seq(ta, tb)),
    Fail{"unbound " ++ x},
    step2_fail_l("unbound " ++ x, V.unfold(b, V.empty_env()), V.TEmpty{}, ta => tb => V.mk_seq(ta, tb)))
  %sn : {V.fold.fin(_) == None{} : Maybe<&2, V.Gen>}
  {==}

def Laws.fold_par_unbound_fails(x, b):
  sn = Equal.sym(
    Result<&2, &2, String, V.Term>,
    V.step2(Fail{"unbound " ++ x}, V.unfold(b, V.empty_env()), V.TEmpty{}, ta => tb => V.mk_par(ta, tb)),
    Fail{"unbound " ++ x},
    step2_fail_l("unbound " ++ x, V.unfold(b, V.empty_env()), V.TEmpty{}, ta => tb => V.mk_par(ta, tb)))
  %sn : {V.fold.fin(_) == None{} : Maybe<&2, V.Gen>}
  {==}

def Laws.unfold_closed_six_sound(t):
  match t:
    case Laws.STop{}:
      {==}
    case Laws.SBot{+a}:
      ih = Equal.sym(Result<&2, &2, String, V.Term>, V.unfold(Laws.six_to_expr(a), V.empty_env()), Done{Laws.six_to_term(a)}, Laws.unfold_closed_six_sound(a))
      %ih : {V.step1(_, V.TEmpty{}, x => V.bot_norm(x)) == Done{V.bot_norm(Laws.six_to_term(a))} : Result<&2, &2, String, V.Term>}
      {==}
    case Laws.SLift{+a}:
      ih = Equal.sym(Result<&2, &2, String, V.Term>, V.unfold(Laws.six_to_expr(a), V.empty_env()), Done{Laws.six_to_term(a)}, Laws.unfold_closed_six_sound(a))
      %ih : {V.step1(_, V.TEmpty{}, x => V.mk_lift(x)) == Done{V.mk_lift(Laws.six_to_term(a))} : Result<&2, &2, String, V.Term>}
      {==}
    case Laws.SSeal{+a}:
      ih = Equal.sym(Result<&2, &2, String, V.Term>, V.unfold(Laws.six_to_expr(a), V.empty_env()), Done{Laws.six_to_term(a)}, Laws.unfold_closed_six_sound(a))
      %ih : {V.step1(_, V.TEmpty{}, x => V.mk_seal(x)) == Done{V.mk_seal(Laws.six_to_term(a))} : Result<&2, &2, String, V.Term>}
      {==}
    case Laws.SPar{+a, +b}:
      iha = Equal.sym(Result<&2, &2, String, V.Term>, V.unfold(Laws.six_to_expr(a), V.empty_env()), Done{Laws.six_to_term(a)}, Laws.unfold_closed_six_sound(a))
      ihb = Equal.sym(Result<&2, &2, String, V.Term>, V.unfold(Laws.six_to_expr(b), V.empty_env()), Done{Laws.six_to_term(b)}, Laws.unfold_closed_six_sound(b))
      %iha : {V.step2(_, V.unfold(Laws.six_to_expr(b), V.empty_env()), V.TEmpty{}, ta => tb => V.mk_par(ta, tb)) == Done{V.mk_par(Laws.six_to_term(a), Laws.six_to_term(b))} : Result<&2, &2, String, V.Term>}
      %ihb : {V.step2(Done{Laws.six_to_term(a)}, _, V.TEmpty{}, ta => tb => V.mk_par(ta, tb)) == Done{V.mk_par(Laws.six_to_term(a), Laws.six_to_term(b))} : Result<&2, &2, String, V.Term>}
      {==}
    case Laws.SSeq{+a, +b}:
      iha = Equal.sym(Result<&2, &2, String, V.Term>, V.unfold(Laws.six_to_expr(a), V.empty_env()), Done{Laws.six_to_term(a)}, Laws.unfold_closed_six_sound(a))
      ihb = Equal.sym(Result<&2, &2, String, V.Term>, V.unfold(Laws.six_to_expr(b), V.empty_env()), Done{Laws.six_to_term(b)}, Laws.unfold_closed_six_sound(b))
      %iha : {V.step2(_, V.unfold(Laws.six_to_expr(b), V.empty_env()), V.TEmpty{}, ta => tb => V.mk_seq(ta, tb)) == Done{V.mk_seq(Laws.six_to_term(a), Laws.six_to_term(b))} : Result<&2, &2, String, V.Term>}
      %ihb : {V.step2(Done{Laws.six_to_term(a)}, _, V.TEmpty{}, ta => tb => V.mk_seq(ta, tb)) == Done{V.mk_seq(Laws.six_to_term(a), Laws.six_to_term(b))} : Result<&2, &2, String, V.Term>}
      {==}

def Laws.fold_decls_empty(env):
  {==}

def Laws.fold_decl_step_dup_fails(t, nm, body, env):
  {==}

def Laws.verify_empty_module(rel, imps):
  {==}

def Laws.parse_then_unfold_closed_six(t):
  +e = Laws.six_to_expr(t)
  sp = Equal.sym(Maybe<(P.Expr & List<&2, P.Tok>)>, P.parse_one(P.encode_toks(e)), Some{(e, Nil{})}, PLaws.parse_encode_roundtrip(e))
  %sp : {Laws.unfold_parsed(_, V.empty_env()) == Done{Laws.six_to_term(t)} : Result<&2, &2, String, V.Term>}
  Laws.unfold_closed_six_sound(t)
