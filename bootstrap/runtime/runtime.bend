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
      pick_compressed(V.trie_find(12n, V.term_hash(t), t, idx), mk_e(ea), t, ca)

def comp_binary(
  ra: CompRes, rb: CompRes, idx: V.TermTrie,
  mk_e: P.Expr -> P.Expr -> P.Expr,
  mk_t: V.Term -> V.Term -> V.Term
) -> CompRes:
  match ra rb:
    case CompRes{ea, Some{ta}, ca} CompRes{eb, Some{tb}, cb}:
      +t = mk_t(ta, tb)
      pick_compressed(V.trie_find(12n, V.term_hash(t), t, idx), mk_e(ea, eb), t, ca || cb)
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
      comp_binary(compress_node(a, env), compress_node(b, env), V.env_index(env), x => y => P.Seq{x, y}, ta => tb => V.mk_seq(ta, tb))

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

def compress_decl.fin(ln: U32, nm: String, res: P.Expr & Bool) -> DeclComp:
  (body2, ch) = res
  DeclComp{P.Decl{ln, nm, body2}, ch}

def compress_decl(d: P.Decl, env: V.Env) -> DeclComp:
  P.Decl{ln, +nm, body} = d
  compress_decl.fin(ln, nm, compress_decl_body(body, V.env_with_self(nm, env)))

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
