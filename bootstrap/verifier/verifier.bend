# Pure six-generator canonical-unfolding verifier with O(1) hash-trie duplicate index.
import Base
import ../parser/parser.bend as P

type Pol is Data:
  Pos{}
  Neg{}
  BiPol{l: Pol, r: Pol}

type GenTag is Data:
  GTop{}
  GBot{}
  GLift{}
  GSeal{}
  GPar{}
  GSeq{}

type Gen is Data:
  Gen{tag: GenTag, univ: Nat, stage: Nat, pol: Pol}

type Term is Data:
  NTop{}
  NSelf{}
  NBot{h: U32, a: Term}
  NLift{h: U32, a: Term}
  NSeal{h: U32, a: Term}
  NPar{h: U32, a: Term, b: Term}
  NSeq{h: U32, a: Term, b: Term}

type Entry is Data:
  Entry{name: String, term: Term, rank: U32}

type TermTrie is Data:
  TEmpty{}
  TLeaf{entries: List<&2, Entry>}
  TNode{zero: TermTrie, one: TermTrie}

type Bind is Data:
  Bind{name: String, term: Term, rank: U32}

type NameTrie is Data:
  NEmpty{}
  NLeaf{binds: List<&2, Bind>}
  NNode{zero: NameTrie, one: NameTrie}

type Env is Data:
  Env{binds: List<&2, Bind>, index: TermTrie, names: NameTrie, next_rank: U32}

def dual_pol(p: Pol) -> Pol:
  match p:
    case Pos{}:
      Neg{}
    case Neg{}:
      Pos{}
    case BiPol{l, r}:
      BiPol{dual_pol(r), dual_pol(l)}

def top_gen() -> Gen:
  Gen{GTop{}, 0n, 0n, Pos{}}

def bot_gen(a: Gen) -> Gen:
  Gen{_, u, s, p} = a
  Gen{GBot{}, u, s, dual_pol(p)}

def lift_gen(a: Gen) -> Gen:
  Gen{_, u, s, p} = a
  Gen{GLift{}, 1n+u, s, p}

def seal_gen(a: Gen) -> Gen:
  Gen{_, u, s, p} = a
  Gen{GSeal{}, u, 1n+s, p}

def par_gen(a: Gen, b: Gen) -> Gen:
  Gen{_, ua, sa, pa} = a
  Gen{_, ub, sb, pb} = b
  Gen{GPar{}, Nat.max(ua, ub), Nat.max(sa, sb), BiPol{pa, pb}}

def seq_gen(a: Gen, b: Gen) -> Gen:
  Gen{_, ua, sa, _} = a
  Gen{_, ub, sb, pb} = b
  Gen{GSeq{}, Nat.max(ua, ub), Nat.max(sa, sb), pb}

def term_hash(t: Term) -> U32:
  match t:
    case NTop{}:
      1
    case NSelf{}:
      2
    case NBot{h, _}:
      h
    case NLift{h, _}:
      h
    case NSeal{h, _}:
      h
    case NPar{h, _, _}:
      h
    case NSeq{h, _, _}:
      h

def mix1(tag: U32, ha: U32) -> U32:
  ((((tag * 16777619 : U32) + ha) : U32) * 2654435761 : U32)

def mix2(tag: U32, ha: U32, hb: U32) -> U32:
  ((((((tag * 16777619 : U32) + ha) : U32) * 2654435761 : U32) + hb : U32) * 2246822519 : U32)

def mk_bot(+a: Term) -> Term:
  NBot{mix1(3, term_hash(a)), a}

def mk_lift(+a: Term) -> Term:
  NLift{mix1(5, term_hash(a)), a}

def mk_seal(+a: Term) -> Term:
  NSeal{mix1(7, term_hash(a)), a}

def mk_par(+a: Term, +b: Term) -> Term:
  NPar{mix2(11, term_hash(a), term_hash(b)), a, b}

def mk_seq(+a: Term, +b: Term) -> Term:
  NSeq{mix2(13, term_hash(a), term_hash(b)), a, b}

def bot_norm(t: Term) -> Term:
  match t:
    case NBot{_, a}:
      a
    case NLift{_, a}:
      mk_lift(bot_norm(a))
    case other:
      mk_bot(other)

def seq_norm(f: Term, x: Term) -> Term:
  match f:
    case NTop{}:
      x
    case NSeq{_, f1, f2}:
      seq_norm(f1, seq_norm(f2, x))
    case NPar{_, f1, f2}:
      match f1 f2:
        case NTop{} NBot{_, NTop{}}:
          match x:
            case NTop{}:
              mk_par(NTop{}, mk_bot(NTop{}))
            case NPar{_, a, _}:
              a
            case x2:
              mk_seq(mk_par(NTop{}, mk_bot(NTop{})), x2)
        case NBot{_, NTop{}} NTop{}:
          match x:
            case NTop{}:
              mk_par(mk_bot(NTop{}), NTop{})
            case NPar{_, _, b}:
              b
            case x2:
              mk_seq(mk_par(mk_bot(NTop{}), NTop{}), x2)
        case g1 g2:
          match x:
            case NTop{}:
              mk_par(g1, g2)
            case NPar{_, a, b}:
              mk_par(seq_norm(g1, a), seq_norm(g2, b))
            case x2:
              mk_seq(mk_par(g1, g2), x2)
    case NLift{_, f1}:
      match x:
        case NTop{}:
          mk_lift(f1)
        case NLift{_, x1}:
          mk_lift(seq_norm(f1, x1))
        case x2:
          mk_seq(mk_lift(f1), x2)
    case NSeal{_, f1}:
      match x:
        case NTop{}:
          mk_seal(f1)
        case NSeal{_, x1}:
          mk_seal(seq_norm(f1, x1))
        case x2:
          mk_seq(mk_seal(f1), x2)
    case NSelf{}:
      match x:
        case NTop{}:
          NSelf{}
        case x2:
          mk_seq(NSelf{}, x2)
    case NBot{_, a}:
      match x:
        case NTop{}:
          mk_bot(a)
        case x2:
          mk_seq(mk_bot(a), x2)

def eval_gen(t: Term) -> Gen:
  match t:
    case NTop{}:
      top_gen()
    case NSelf{}:
      top_gen()
    case NBot{_, a}:
      bot_gen(eval_gen(a))
    case NLift{_, a}:
      lift_gen(eval_gen(a))
    case NSeal{_, a}:
      seal_gen(eval_gen(a))
    case NPar{_, a, b}:
      par_gen(eval_gen(a), eval_gen(b))
    case NSeq{_, a, b}:
      seq_gen(eval_gen(a), eval_gen(b))

def and_lazy(a: Bool, k: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      k(Unit{})
    case False{}:
      False{}

def term_eq(a: Term, b: Term) -> Bool:
  match a b:
    case NTop{} NTop{}:
      True{}
    case NSelf{} NSelf{}:
      True{}
    case NBot{_, x} NBot{_, y}:
      term_eq(x, y)
    case NLift{_, x} NLift{_, y}:
      term_eq(x, y)
    case NSeal{_, x} NSeal{_, y}:
      term_eq(x, y)
    case NPar{_, x1, x2} NPar{_, y1, y2}:
      and_lazy(term_eq(x1, y1), _ => term_eq(x2, y2))
    case NSeq{_, x1, x2} NSeq{_, y1, y2}:
      and_lazy(term_eq(x1, y1), _ => term_eq(x2, y2))
    case _ _:
      False{}

def bucket_find.pick(eq: Bool, nm: String, k: Unit -> Maybe<&2, String>) -> Maybe<&2, String>:
  match eq:
    case True{}:
      Some{nm}
    case False{}:
      k(Unit{})

def bucket_find(entries: List<&2, Entry>, +t: Term) -> Maybe<&2, String>:
  match entries:
    case Nil{}:
      None{}
    case Con{Entry{nm, t2, _}, rest}:
      bucket_find.pick(term_eq(t2, t), nm, _ => bucket_find(rest, t))

def bucket_find_before(entries: List<&2, Entry>, +t: Term, +limit: U32) -> Maybe<&2, String>:
  match entries:
    case Nil{}:
      None{}
    case Con{Entry{nm, t2, r}, rest}:
      bucket_find.pick(and_lazy((r < limit : U32), _ => term_eq(t2, t)), nm, _ => bucket_find_before(rest, t, limit))

def trie_insert.branch(
  bit0: Bool, z: TermTrie, o: TermTrie,
  ins: TermTrie -> TermTrie
) -> TermTrie:
  match bit0:
    case True{}:
      TNode{ins(z), o}
    case False{}:
      TNode{z, ins(o)}

def trie_insert(d: Nat, +h: U32, e: Entry, tr: TermTrie) -> TermTrie:
  match d:
    case 0n:
      match tr:
        case TLeaf{es}:
          TLeaf{Con{e, es}}
        case _:
          TLeaf{Con{e, Nil{}}}
    case 1n+p:
      match tr:
        case TNode{z, o}:
          trie_insert.branch(U32.is_eq((h % 2 : U32), 0), z, o, sub => trie_insert(p, (h / 2 : U32), e, sub))
        case _:
          trie_insert.branch(U32.is_eq((h % 2 : U32), 0), TEmpty{}, TEmpty{}, sub => trie_insert(p, (h / 2 : U32), e, sub))

def trie_find.branch(
  bit0: Bool, z: TermTrie, o: TermTrie,
  find: TermTrie -> Maybe<&2, String>
) -> Maybe<&2, String>:
  match bit0:
    case True{}:
      find(z)
    case False{}:
      find(o)

def trie_find(d: Nat, +h: U32, +t: Term, tr: TermTrie) -> Maybe<&2, String>:
  match d:
    case 0n:
      match tr:
        case TLeaf{es}:
          bucket_find(es, t)
        case _:
          None{}
    case 1n+p:
      match tr:
        case TNode{z, o}:
          trie_find.branch(U32.is_eq((h % 2 : U32), 0), z, o, sub => trie_find(p, (h / 2 : U32), t, sub))
        case _:
          None{}

def trie_find_before(d: Nat, +h: U32, +t: Term, tr: TermTrie, +limit: U32) -> Maybe<&2, String>:
  match d:
    case 0n:
      match tr:
        case TLeaf{es}:
          bucket_find_before(es, t, limit)
        case _:
          None{}
    case 1n+p:
      match tr:
        case TNode{z, o}:
          trie_find.branch(U32.is_eq((h % 2 : U32), 0), z, o, sub => trie_find_before(p, (h / 2 : U32), t, sub, limit))
        case _:
          None{}

def str_hash.go(s: String, acc: U32) -> U32:
  match s:
    case SNil{}:
      acc
    case SCon{c, rest}:
      str_hash.go(rest, ((U32.xor(acc, Char.to_u32(c)) * 16777619) : U32))

def str_hash(s: String) -> U32:
  str_hash.go(s, 2166136261)

def lookup_binds.pick(eq: Bool, t: Term, k: Unit -> Maybe<&2, Term>) -> Maybe<&2, Term>:
  match eq:
    case True{}:
      Some{t}
    case False{}:
      k(Unit{})

def lookup_binds(bs: List<&2, Bind>, +k: String) -> Maybe<&2, Term>:
  match bs:
    case Nil{}:
      None{}
    case Con{Bind{+nm, t, _}, rest}:
      lookup_binds.pick(String.eq(nm, k), t, _ => lookup_binds(rest, k))

def lookup_rank.pick(eq: Bool, r: U32, k: Unit -> U32) -> U32:
  match eq:
    case True{}:
      r
    case False{}:
      k(Unit{})

def lookup_binds_rank(bs: List<&2, Bind>, +k: String) -> U32:
  match bs:
    case Nil{}:
      4294967295
    case Con{Bind{+nm, _, r}, rest}:
      lookup_rank.pick(String.eq(nm, k), r, _ => lookup_binds_rank(rest, k))

def ntrie_insert.branch(
  bit0: Bool, z: NameTrie, o: NameTrie,
  ins: NameTrie -> NameTrie
) -> NameTrie:
  match bit0:
    case True{}:
      NNode{ins(z), o}
    case False{}:
      NNode{z, ins(o)}

def ntrie_insert(d: Nat, +h: U32, b: Bind, tr: NameTrie) -> NameTrie:
  match d:
    case 0n:
      match tr:
        case NLeaf{bs}:
          NLeaf{Con{b, bs}}
        case _:
          NLeaf{Con{b, Nil{}}}
    case 1n+p:
      match tr:
        case NNode{z, o}:
          ntrie_insert.branch(U32.is_eq((h % 2 : U32), 0), z, o, sub => ntrie_insert(p, (h / 2 : U32), b, sub))
        case _:
          ntrie_insert.branch(U32.is_eq((h % 2 : U32), 0), NEmpty{}, NEmpty{}, sub => ntrie_insert(p, (h / 2 : U32), b, sub))

def ntrie_find.branch(
  bit0: Bool, z: NameTrie, o: NameTrie,
  find: NameTrie -> Maybe<&2, Term>
) -> Maybe<&2, Term>:
  match bit0:
    case True{}:
      find(z)
    case False{}:
      find(o)

def ntrie_find(d: Nat, tr: NameTrie, +h: U32, +k: String) -> Maybe<&2, Term>:
  match d:
    case 0n:
      match tr:
        case NLeaf{bs}:
          lookup_binds(bs, k)
        case _:
          None{}
    case 1n+p:
      match tr:
        case NNode{z, o}:
          ntrie_find.branch(U32.is_eq((h % 2 : U32), 0), z, o, sub => ntrie_find(p, sub, (h / 2 : U32), k))
        case _:
          None{}

def ntrie_find_rank.branch(
  bit0: Bool, z: NameTrie, o: NameTrie,
  find: NameTrie -> U32
) -> U32:
  match bit0:
    case True{}:
      find(z)
    case False{}:
      find(o)

def ntrie_find_rank(d: Nat, tr: NameTrie, +h: U32, +k: String) -> U32:
  match d:
    case 0n:
      match tr:
        case NLeaf{bs}:
          lookup_binds_rank(bs, k)
        case _:
          4294967295
    case 1n+p:
      match tr:
        case NNode{z, o}:
          ntrie_find_rank.branch(U32.is_eq((h % 2 : U32), 0), z, o, sub => ntrie_find_rank(p, sub, (h / 2 : U32), k))
        case _:
          4294967295

def empty_env() -> Env:
  Env{Nil{}, TEmpty{}, NEmpty{}, 1}

def env_find_term(env: Env, +t: Term) -> Maybe<&2, String>:
  Env{_, idx, _, _} = env
  trie_find(32n, term_hash(t), t, idx)

def env_add(+nm: String, +t: Term, env: Env) -> Env:
  Env{bs, idx, ns, +rk} = env
  Env{
    Con{Bind{nm, t, rk}, bs},
    trie_insert(32n, term_hash(t), Entry{nm, t, rk}, idx),
    ntrie_insert(16n, str_hash(nm), Bind{nm, t, rk}, ns),
    (rk + 1 : U32)
  }

def env_with_self(+nm: String, env: Env) -> Env:
  Env{bs, idx, ns, +rk} = env
  Env{
    Con{Bind{nm, NSelf{}, 0}, bs},
    idx,
    ntrie_insert(16n, str_hash(nm), Bind{nm, NSelf{}, 0}, ns),
    rk
  }

def lookup_term(env: Env, +k: String) -> Maybe<&2, Term>:
  Env{_, _, ns, _} = env
  ntrie_find(16n, ns, str_hash(k), k)

def lookup_rank(env: Env, +k: String) -> U32:
  Env{_, _, ns, _} = env
  ntrie_find_rank(16n, ns, str_hash(k), k)

def step1(r: Result<&2, &2, String, Term>, f: Term -> Term) -> Result<&2, &2, String, Term>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{ta}:
      Done{f(ta)}

def step2(
  ra: Result<&2, &2, String, Term>, rb: Result<&2, &2, String, Term>,
  f: Term -> Term -> Term
) -> Result<&2, &2, String, Term>:
  match ra rb:
    case Fail{e} _:
      Fail{e}
    case Done{_} Fail{e}:
      Fail{e}
    case Done{ta} Done{tb}:
      Done{f(ta, tb)}

def lookup_res(+s: String, m: Maybe<&2, Term>) -> Result<&2, &2, String, Term>:
  match m:
    case None{}:
      Fail{"unbound " ++ s}
    case Some{t}:
      Done{t}

def env_index(env: Env) -> TermTrie:
  Env{_, idx, _, _} = env
  idx

def unfold(e: P.Expr, +env: Env) -> Result<&2, &2, String, Term>:
  match e:
    case P.Top{}:
      Done{NTop{}}
    case P.Atom{+s}:
      lookup_res(s, lookup_term(env, s))
    case P.Bot{a}:
      step1(unfold(a, env), t => bot_norm(t))
    case P.Lift{a}:
      step1(unfold(a, env), t => mk_lift(t))
    case P.Seal{a}:
      step1(unfold(a, env), t => mk_seal(t))
    case P.Par{a, b}:
      step2(unfold(a, env), unfold(b, env), ta => tb => mk_par(ta, tb))
    case P.Seq{a, b}:
      step2(unfold(a, env), unfold(b, env), ta => tb => seq_norm(ta, tb))

def fold.fin(r: Result<&2, &2, String, Term>) -> Maybe<&2, Gen>:
  match r:
    case Fail{_}:
      None{}
    case Done{t}:
      Some{eval_gen(t)}

def fold(e: P.Expr, env: Env) -> Maybe<&2, Gen>:
  fold.fin(unfold(e, env))

def fold_decl.check_dup(
  found: Maybe<&2, String>, nm: String, t: Term, env: Env
) -> Result<&2, &2, String, Env>:
  match found:
    case Some{existing}:
      Fail{"duplicate of " ++ existing}
    case None{}:
      Done{env_add(nm, t, env)}

def fold_decl.put(
  nm: String, unfolded: Result<&2, &2, String, Term>, +env: Env
) -> Result<&2, &2, String, Env>:
  match unfolded:
    case Fail{e}:
      Fail{e}
    case Done{+t}:
      fold_decl.check_dup(env_find_term(env, t), nm, t, env)

def fold_decl.step(
  prev: Maybe<&2, Term>, +nm: String, body: P.Expr, +env: Env
) -> Result<&2, &2, String, Env>:
  match prev:
    case Some{_}:
      Fail{"duplicate name " ++ nm}
    case None{}:
      fold_decl.put(nm, unfold(body, env_with_self(nm, env)), env)

def fold_decl(d: P.Decl, +env: Env) -> Result<&2, &2, String, Env>:
  P.Decl{_, +nm, body} = d
  fold_decl.step(lookup_term(env, nm), nm, body, env)

def fold_decls.go(
  ds: List<&2, P.Decl>, cur: Result<&2, &2, String, Env>
) -> Result<&2, &2, String, Env>:
  match ds cur:
    case _ Fail{e}:
      Fail{e}
    case Nil{} Done{env}:
      Done{env}
    case Con{d, rest} Done{env}:
      fold_decls.go(rest, fold_decl(d, env))

def fold_decls(ds: List<&2, P.Decl>, env: Env) -> Result<&2, &2, String, Env>:
  fold_decls.go(ds, Done{env})

def verify_module_in(m: P.Module, env: Env) -> Result<&2, &2, String, Env>:
  P.Module{_, _, ds} = m
  fold_decls(ds, env)

def verify_module.ok(r: Result<&2, &2, String, Env>) -> Bool:
  match r:
    case Fail{_}:
      False{}
    case Done{_}:
      True{}

def verify_module(m: P.Module) -> Bool:
  verify_module.ok(verify_module_in(m, empty_env()))
