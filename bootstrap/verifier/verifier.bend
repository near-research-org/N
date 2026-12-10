# Pure six-generator canonical-unfolding verifier for N over bootstrap/parser.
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
  NBot{a: Term}
  NLift{a: Term}
  NSeal{a: Term}
  NPar{a: Term, b: Term}
  NSeq{a: Term, b: Term}

type Bind is Data:
  Bind{name: String, term: Term, val: Gen}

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

def bot_norm(t: Term) -> Term:
  match t:
    case NBot{a}:
      a
    case other:
      NBot{other}

def eval_gen(t: Term) -> Gen:
  match t:
    case NTop{}:
      top_gen()
    case NSelf{}:
      top_gen()
    case NBot{a}:
      bot_gen(eval_gen(a))
    case NLift{a}:
      lift_gen(eval_gen(a))
    case NSeal{a}:
      seal_gen(eval_gen(a))
    case NPar{a, b}:
      par_gen(eval_gen(a), eval_gen(b))
    case NSeq{a, b}:
      seq_gen(eval_gen(a), eval_gen(b))

def term_eq(a: Term, b: Term) -> Bool:
  match a b:
    case NTop{} NTop{}:
      True{}
    case NSelf{} NSelf{}:
      True{}
    case NBot{x} NBot{y}:
      term_eq(x, y)
    case NLift{x} NLift{y}:
      term_eq(x, y)
    case NSeal{x} NSeal{y}:
      term_eq(x, y)
    case NPar{x1, x2} NPar{y1, y2}:
      term_eq(x1, y1) && term_eq(x2, y2)
    case NSeq{x1, x2} NSeq{y1, y2}:
      term_eq(x1, y1) && term_eq(x2, y2)
    case _ _:
      False{}

def lookup_term(env: List<&2, Bind>, +k: String) -> Maybe<&2, Term>:
  match env:
    case Nil{}:
      None{}
    case Con{Bind{+nm, +t, _}, rest}:
      Bool.pick(Maybe<&2, Term>, String.eq(nm, k), Some{t}, lookup_term(rest, k))

def has_term(env: List<&2, Bind>, +t: Term) -> Bool:
  match env:
    case Nil{}:
      False{}
    case Con{Bind{_, t2, _}, rest}:
      Bool.pick(Bool, term_eq(t2, t), True{}, has_term(rest, t))

def map_term(m: Maybe<&2, Term>, f: Term -> Term) -> Maybe<&2, Term>:
  match m:
    case None{}:
      None{}
    case Some{t}:
      Some{f(t)}

def map2_term(ma: Maybe<&2, Term>, mb: Maybe<&2, Term>, f: Term -> Term -> Term) -> Maybe<&2, Term>:
  match ma mb:
    case Some{ta} Some{tb}:
      Some{f(ta, tb)}
    case _ _:
      None{}

def unfold(e: P.Expr, +env: List<&2, Bind>) -> Maybe<&2, Term>:
  match e:
    case P.Top{}:
      Some{NTop{}}
    case P.Bot{a}:
      map_term(unfold(a, env), t => bot_norm(t))
    case P.Lift{a}:
      map_term(unfold(a, env), t => NLift{t})
    case P.Seal{a}:
      map_term(unfold(a, env), t => NSeal{t})
    case P.Atom{s}:
      lookup_term(env, s)
    case P.Par{a, b}:
      map2_term(unfold(a, env), unfold(b, env), ta => tb => NPar{ta, tb})
    case P.Seq{a, b}:
      map2_term(unfold(a, env), unfold(b, env), ta => tb => NSeq{ta, tb})

def fold.fin(m: Maybe<&2, Term>) -> Maybe<&2, Gen>:
  match m:
    case None{}:
      None{}
    case Some{t}:
      Some{eval_gen(t)}

def fold(e: P.Expr, env: List<&2, Bind>) -> Maybe<&2, Gen>:
  fold.fin(unfold(e, env))

def fold_decl.check_dup(
  dup: Bool, nm: String, +t: Term, env: List<&2, Bind>
) -> Maybe<&2, List<&2, Bind>>:
  match dup:
    case True{}:
      None{}
    case False{}:
      Some{Con{Bind{nm, t, eval_gen(t)}, env}}

def fold_decl.put(
  nm: String, unfolded: Maybe<&2, Term>, +env: List<&2, Bind>
) -> Maybe<&2, List<&2, Bind>>:
  match unfolded:
    case None{}:
      None{}
    case Some{+t}:
      fold_decl.check_dup(has_term(env, t), nm, t, env)

def fold_decl.step(
  prev: Maybe<&2, Term>, +nm: String, body: P.Expr, +env: List<&2, Bind>
) -> Maybe<&2, List<&2, Bind>>:
  match prev:
    case Some{_}:
      None{}
    case None{}:
      fold_decl.put(nm, unfold(body, Con{Bind{nm, NSelf{}, top_gen()}, env}), env)

def fold_decl(d: P.Decl, +env: List<&2, Bind>) -> Maybe<&2, List<&2, Bind>>:
  P.Decl{_, +nm, body} = d
  fold_decl.step(lookup_term(env, nm), nm, body, env)

def fold_decls.go(
  ds: List<&2, P.Decl>, cur: Maybe<&2, List<&2, Bind>>
) -> Maybe<&2, List<&2, Bind>>:
  match ds cur:
    case _ None{}:
      None{}
    case Nil{} Some{env}:
      Some{env}
    case Con{d, rest} Some{env}:
      fold_decls.go(rest, fold_decl(d, env))

def fold_decls(ds: List<&2, P.Decl>, env: List<&2, Bind>) -> Maybe<&2, List<&2, Bind>>:
  fold_decls.go(ds, Some{env})

def verify_module_in(m: P.Module, env: List<&2, Bind>) -> Maybe<&2, List<&2, Bind>>:
  P.Module{_, _, ds} = m
  fold_decls(ds, env)

def verify_module(m: P.Module) -> Bool:
  Maybe.is_some(&2, List<&2, Bind>, verify_module_in(m, Nil{}))
