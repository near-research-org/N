# Single-pass hash-trie subterm compressor and .n source re-exporter for N.
import Base
import ../parser/parser.bend as P
import ../verifier/verifier.bend as V

type CompRes is Data:
  CompRes{expr: P.Expr, term: Maybe<&2, V.Term>, changed: Bool}

type DeclComp is Data:
  DeclComp{decl: P.Decl, changed: Bool}

type ModComp is Data:
  ModComp{mod: P.Module, changed: Bool}

def comp_expr(r: CompRes) -> P.Expr:
  CompRes{e, _, _} = r
  e

def comp_term(r: CompRes) -> Maybe<&2, V.Term>:
  CompRes{_, mt, _} = r
  mt

def comp_changed(r: CompRes) -> Bool:
  CompRes{_, _, c} = r
  c

def pick_compressed(found: Maybe<&2, String>, fallback: P.Expr, t: V.Term, c: Bool) -> CompRes:
  match found:
    case Some{nm}:
      CompRes{P.Atom{nm}, Some{t}, True{}}
    case None{}:
      CompRes{fallback, Some{t}, c}

def comp_unary(
  ra: CompRes, idx: V.TermTrie,
  mk_e: P.Expr -> P.Expr,
  mk_t: V.Term -> V.Term
) -> CompRes:
  match ra:
    case CompRes{ea, None{}, ca}:
      CompRes{mk_e(ea), None{}, ca}
    case CompRes{ea, Some{ta}, ca}:
      +t = mk_t(ta)
      pick_compressed(V.trie_find(32n, V.term_hash(t), t, idx), mk_e(ea), t, ca)

def comp_binary(
  ra: CompRes, rb: CompRes, idx: V.TermTrie,
  mk_e: P.Expr -> P.Expr -> P.Expr,
  mk_t: V.Term -> V.Term -> V.Term
) -> CompRes:
  match ra rb:
    case CompRes{ea, Some{ta}, ca} CompRes{eb, Some{tb}, cb}:
      +t = mk_t(ta, tb)
      pick_compressed(V.trie_find(32n, V.term_hash(t), t, idx), mk_e(ea, eb), t, ca || cb)
    case CompRes{ea, _, ca} CompRes{eb, _, cb}:
      CompRes{mk_e(ea, eb), None{}, ca || cb}

def compress_node(e: P.Expr, +env: V.Env) -> CompRes:
  match e:
    case P.Top{}:
      CompRes{P.Top{}, Some{V.NTop{}}, False{}}
    case P.Atom{+s}:
      CompRes{P.Atom{s}, V.lookup_term(env, s), False{}}
    case P.Bot{a}:
      comp_unary(compress_node(a, env), V.env_index(env), x => P.Bot{x}, t => V.bot_norm(t))
    case P.Lift{a}:
      comp_unary(compress_node(a, env), V.env_index(env), x => P.Lift{x}, t => V.mk_lift(t))
    case P.Seal{a}:
      comp_unary(compress_node(a, env), V.env_index(env), x => P.Seal{x}, t => V.mk_seal(t))
    case P.Par{a, b}:
      comp_binary(compress_node(a, env), compress_node(b, env), V.env_index(env), x => y => P.Par{x, y}, ta => tb => V.mk_par(ta, tb))
    case P.Seq{a, b}:
      comp_binary(compress_node(a, env), compress_node(b, env), V.env_index(env), x => y => P.Seq{x, y}, ta => tb => V.seq_norm(ta, tb))

def compress_expr(e: P.Expr, env: V.Env) -> P.Expr:
  comp_expr(compress_node(e, env))

def root_unary(ra: CompRes, mk_e: P.Expr -> P.Expr) -> P.Expr & Bool:
  CompRes{ea, _, ca} = ra
  (mk_e(ea), ca)

def root_binary(ra: CompRes, rb: CompRes, mk_e: P.Expr -> P.Expr -> P.Expr) -> P.Expr & Bool:
  CompRes{ea, _, ca} = ra
  CompRes{eb, _, cb} = rb
  (mk_e(ea, eb), ca || cb)

def compress_decl_body(body: P.Expr, +senv: V.Env) -> P.Expr & Bool:
  match body:
    case P.Top{}:
      (P.Top{}, False{})
    case P.Atom{s}:
      (P.Atom{s}, False{})
    case P.Bot{a}:
      root_unary(compress_node(a, senv), x => P.Bot{x})
    case P.Lift{a}:
      root_unary(compress_node(a, senv), x => P.Lift{x})
    case P.Seal{a}:
      root_unary(compress_node(a, senv), x => P.Seal{x})
    case P.Par{a, b}:
      root_binary(compress_node(a, senv), compress_node(b, senv), x => y => P.Par{x, y})
    case P.Seq{a, b}:
      root_binary(compress_node(a, senv), compress_node(b, senv), x => y => P.Seq{x, y})

def comp_unary_before(
  ra: CompRes, idx: V.TermTrie, limit: U32,
  mk_e: P.Expr -> P.Expr,
  mk_t: V.Term -> V.Term
) -> CompRes:
  match ra:
    case CompRes{ea, None{}, ca}:
      CompRes{mk_e(ea), None{}, ca}
    case CompRes{ea, Some{ta}, ca}:
      +t = mk_t(ta)
      pick_compressed(V.trie_find_before(32n, V.term_hash(t), t, idx, limit), mk_e(ea), t, ca)

def comp_binary_before(
  ra: CompRes, rb: CompRes, idx: V.TermTrie, limit: U32,
  mk_e: P.Expr -> P.Expr -> P.Expr,
  mk_t: V.Term -> V.Term -> V.Term
) -> CompRes:
  match ra rb:
    case CompRes{ea, Some{ta}, ca} CompRes{eb, Some{tb}, cb}:
      +t = mk_t(ta, tb)
      pick_compressed(V.trie_find_before(32n, V.term_hash(t), t, idx, limit), mk_e(ea, eb), t, ca || cb)
    case CompRes{ea, _, ca} CompRes{eb, _, cb}:
      CompRes{mk_e(ea, eb), None{}, ca || cb}

def compress_node_before(e: P.Expr, +env: V.Env, +limit: U32) -> CompRes:
  match e:
    case P.Top{}:
      CompRes{P.Top{}, Some{V.NTop{}}, False{}}
    case P.Atom{+s}:
      CompRes{P.Atom{s}, V.lookup_term(env, s), False{}}
    case P.Bot{a}:
      comp_unary_before(compress_node_before(a, env, limit), V.env_index(env), limit, x => P.Bot{x}, t => V.bot_norm(t))
    case P.Lift{a}:
      comp_unary_before(compress_node_before(a, env, limit), V.env_index(env), limit, x => P.Lift{x}, t => V.mk_lift(t))
    case P.Seal{a}:
      comp_unary_before(compress_node_before(a, env, limit), V.env_index(env), limit, x => P.Seal{x}, t => V.mk_seal(t))
    case P.Par{a, b}:
      comp_binary_before(compress_node_before(a, env, limit), compress_node_before(b, env, limit), V.env_index(env), limit, x => y => P.Par{x, y}, ta => tb => V.mk_par(ta, tb))
    case P.Seq{a, b}:
      comp_binary_before(compress_node_before(a, env, limit), compress_node_before(b, env, limit), V.env_index(env), limit, x => y => P.Seq{x, y}, ta => tb => V.seq_norm(ta, tb))

def compress_decl_body_before(body: P.Expr, +senv: V.Env, +limit: U32) -> P.Expr & Bool:
  match body:
    case P.Top{}:
      (P.Top{}, False{})
    case P.Atom{s}:
      (P.Atom{s}, False{})
    case P.Bot{a}:
      root_unary(compress_node_before(a, senv, limit), x => P.Bot{x})
    case P.Lift{a}:
      root_unary(compress_node_before(a, senv, limit), x => P.Lift{x})
    case P.Seal{a}:
      root_unary(compress_node_before(a, senv, limit), x => P.Seal{x})
    case P.Par{a, b}:
      root_binary(compress_node_before(a, senv, limit), compress_node_before(b, senv, limit), x => y => P.Par{x, y})
    case P.Seq{a, b}:
      root_binary(compress_node_before(a, senv, limit), compress_node_before(b, senv, limit), x => y => P.Seq{x, y})

def compress_decl.fin(ln: U32, nm: String, res: P.Expr & Bool) -> DeclComp:
  (body2, ch) = res
  DeclComp{P.Decl{ln, nm, body2}, ch}

def compress_decl(d: P.Decl, +env: V.Env) -> DeclComp:
  P.Decl{ln, +nm, body} = d
  limit = V.lookup_rank(env, nm)
  compress_decl.fin(ln, nm, compress_decl_body_before(body, V.env_with_self(nm, env), limit))

def compress_decls.fin(
  dc: DeclComp, acc: List<&2, P.Decl>, ch: Bool,
  cont: List<&2, P.Decl> -> Bool -> List<&2, P.Decl> & Bool
) -> List<&2, P.Decl> & Bool:
  DeclComp{d2, c1} = dc
  cont(Con{d2, acc}, ch || c1)

def compress_decls.go(
  ds: List<&2, P.Decl>, +env: V.Env, acc: List<&2, P.Decl>, ch: Bool
) -> List<&2, P.Decl> & Bool:
  match ds:
    case Nil{}:
      (List.reverse(&2, P.Decl, acc), ch)
    case Con{d, rest}:
      compress_decls.fin(compress_decl(d, env), acc, ch, a => c => compress_decls.go(rest, env, a, c))

def compress_decls(ds: List<&2, P.Decl>, env: V.Env) -> List<&2, P.Decl> & Bool:
  compress_decls.go(ds, env, Nil{}, False{})

def compress_module.fin(rel: String, imps: List<&2, String>, res: List<&2, P.Decl> & Bool) -> ModComp:
  (ds2, ch) = res
  ModComp{P.Module{rel, imps, ds2}, ch}

def compress_module(m: P.Module, env: V.Env) -> ModComp:
  P.Module{rel, imps, ds} = m
  compress_module.fin(rel, imps, compress_decls(ds, env))

def print_decl(d: P.Decl) -> String:
  P.Decl{_, nm, body} = d
  nm ++ " " ++ P.print_expr(body)

def print_decls(ds: List<&2, P.Decl>) -> List<&2, String>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{print_decl(d), print_decls(rest)}

def print_module.go(imps: List<&2, String>, ds: List<&2, P.Decl>) -> String:
  match imps:
    case Nil{}:
      String.join(print_decls(ds), "\n") ++ "\n"
    case Con{h, t}:
      String.join(Con{h, t}, "\n") ++ "\n\n" ++ String.join(print_decls(ds), "\n") ++ "\n"

def print_module(m: P.Module) -> String:
  P.Module{_, imps, ds} = m
  print_module.go(imps, ds)

# Pure 6-primitive circuit evaluator over canonical V.Term (zero stdlib special cases).
def step_seq_par(f: V.Term, g: V.Term, a: V.Term, b: V.Term) -> V.Term:
  match f g:
    case V.NTop{} V.NBot{_, V.NTop{}}:
      a
    case V.NBot{_, V.NTop{}} V.NTop{}:
      b
    case f2 g2:
      V.mk_par(V.mk_seq(f2, a), V.mk_seq(g2, b))

def step_seq_bot(a: V.Term, x: V.Term) -> V.Term:
  match a:
    case V.NTop{}:
      V.mk_bot(V.NTop{})
    case a2:
      match x:
        case V.NTop{}:
          V.mk_bot(a2)
        case x2:
          V.mk_seq(V.mk_bot(a2), x2)

def step_seq_par_x(f1: V.Term, f2: V.Term, x: V.Term) -> V.Term:
  match x:
    case V.NTop{}:
      V.mk_par(f1, f2)
    case V.NPar{_, a, b}:
      step_seq_par(f1, f2, a, b)
    case x2:
      V.mk_seq(V.mk_par(f1, f2), x2)

def step_seq_seq_x(f1: V.Term, f2: V.Term, x: V.Term) -> V.Term:
  match x:
    case V.NTop{}:
      V.mk_seq(f1, f2)
    case x2:
      V.mk_seq(f1, V.mk_seq(f2, x2))

def step_seq_lift_x(f1: V.Term, x: V.Term) -> V.Term:
  match x:
    case V.NTop{}:
      V.mk_lift(f1)
    case V.NLift{_, x1}:
      V.mk_lift(V.mk_seq(f1, x1))
    case x2:
      V.mk_seq(V.mk_lift(f1), x2)

def step_seq_seal_x(f1: V.Term, x: V.Term) -> V.Term:
  match x:
    case V.NTop{}:
      V.mk_seal(f1)
    case V.NSeal{_, x1}:
      V.mk_seal(V.mk_seq(f1, x1))
    case x2:
      V.mk_seq(V.mk_seal(f1), x2)

def step_seq_other(f: V.Term, x: V.Term) -> V.Term:
  match x:
    case V.NTop{}:
      f
    case x2:
      V.mk_seq(f, x2)

def step_seq(f: V.Term, x: V.Term) -> V.Term:
  V.seq_norm(f, x)

def step_term(t: V.Term) -> V.Term:
  match t:
    case V.NTop{}:
      V.NTop{}
    case V.NSelf{}:
      V.NSelf{}
    case V.NBot{_, a}:
      V.bot_norm(step_term(a))
    case V.NLift{_, a}:
      V.mk_lift(step_term(a))
    case V.NSeal{_, a}:
      V.mk_seal(step_term(a))
    case V.NPar{_, a, b}:
      V.mk_par(step_term(a), step_term(b))
    case V.NSeq{_, f, x}:
      step_seq(step_term(f), step_term(x))

def same_term.go(heq: Bool, t: V.Term, t2: V.Term) -> Bool:
  match heq:
    case True{}:
      V.term_eq(t, t2)
    case False{}:
      False{}

def same_term(+t: V.Term, +t2: V.Term) -> Bool:
  same_term.go(U32.is_eq(V.term_hash(t), V.term_hash(t2)), t, t2)

def eval_term.pick(same: Bool, t2: V.Term, cont: V.Term -> V.Term) -> V.Term:
  match same:
    case True{}:
      t2
    case False{}:
      cont(t2)

def eval_term.step(+t: V.Term, +t2: V.Term, cont: V.Term -> V.Term) -> V.Term:
  eval_term.pick(same_term(t, t2), t2, cont)

def eval_term(fuel: Nat, +t: V.Term) -> V.Term:
  match fuel:
    case 0n:
      t
    case 1n+p:
      eval_term.step(t, step_term(t), u => eval_term(p, u))

def term_to_expr_pick(found: Maybe<&2, String>, fb: Unit -> P.Expr) -> P.Expr:
  match found:
    case Some{nm}:
      P.Atom{nm}
    case None{}:
      fb(Unit{})

def term_to_expr_in(t: V.Term, +idx: V.TermTrie) -> P.Expr:
  match t:
    case V.NTop{}:
      P.Top{}
    case V.NSelf{}:
      P.Top{}
    case V.NBot{+h, +a}:
      term_to_expr_pick(V.trie_find(32n, h, V.NBot{h, a}, idx), _ => P.Bot{term_to_expr_in(a, idx)})
    case V.NLift{+h, +a}:
      term_to_expr_pick(V.trie_find(32n, h, V.NLift{h, a}, idx), _ => P.Lift{term_to_expr_in(a, idx)})
    case V.NSeal{+h, +a}:
      term_to_expr_pick(V.trie_find(32n, h, V.NSeal{h, a}, idx), _ => P.Seal{term_to_expr_in(a, idx)})
    case V.NPar{+h, +a, +b}:
      term_to_expr_pick(V.trie_find(32n, h, V.NPar{h, a, b}, idx), _ => P.Par{term_to_expr_in(a, idx), term_to_expr_in(b, idx)})
    case V.NSeq{+h, +a, +b}:
      term_to_expr_pick(V.trie_find(32n, h, V.NSeq{h, a, b}, idx), _ => P.Seq{term_to_expr_in(a, idx), term_to_expr_in(b, idx)})

def norm_binds_index.skip(
  is_skip: Bool, nm: String, t: V.Term, acc: V.TermTrie
) -> V.TermTrie:
  match is_skip:
    case True{}:
      acc
    case False{}:
      +nf = eval_term(64n, t)
      V.trie_insert(32n, V.term_hash(nf), V.Entry{nm, nf, 0}, acc)

def norm_binds_index(bs: List<&2, V.Bind>, +skip: String, acc: V.TermTrie) -> V.TermTrie:
  match bs:
    case Nil{}:
      acc
    case Con{V.Bind{+nm, t, _}, rest}:
      norm_binds_index(rest, skip, norm_binds_index.skip(String.eq(nm, skip), nm, t, acc))

def eval_index(env: V.Env, skip: String) -> V.TermTrie:
  V.Env{bs, _, _, _} = env
  norm_binds_index(bs, skip, V.TEmpty{})

def eval_skip_name(e: P.Expr) -> String:
  match e:
    case P.Atom{s}:
      s
    case _:
      ""

def eval_expr.fin(r: Result<&2, &2, String, V.Term>, env: V.Env, skip: String) -> Result<&2, &2, String, P.Expr>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{t}:
      Done{term_to_expr_in(eval_term(64n, t), eval_index(env, skip))}

def eval_expr(+e: P.Expr, +env: V.Env) -> Result<&2, &2, String, P.Expr>:
  eval_expr.fin(V.unfold(e, env), env, eval_skip_name(e))
