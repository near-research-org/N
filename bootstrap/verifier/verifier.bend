# Six-generator DAG-folding verifier for N over bootstrap/parser.bend.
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

type Bind is Data:
  Bind{name: String, val: Gen}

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

def lookup(env: List<&2, Bind>, +k: String) -> Maybe<&2, Gen>:
  match env:
    case Nil{}:
      None{}
    case Con{Bind{+nm, +g}, rest}:
      Bool.pick(Maybe<&2, Gen>, String.eq(nm, k), Some{g}, lookup(rest, k))

def map_gen(m: Maybe<&2, Gen>, f: Gen -> Gen) -> Maybe<&2, Gen>:
  match m:
    case None{}:
      None{}
    case Some{g}:
      Some{f(g)}

def map2_gen(ma: Maybe<&2, Gen>, mb: Maybe<&2, Gen>, f: Gen -> Gen -> Gen) -> Maybe<&2, Gen>:
  match ma mb:
    case Some{ga} Some{gb}:
      Some{f(ga, gb)}
    case _ _:
      None{}

def pick_maybe(
  prev: Maybe<&2, Gen>,
  on_some: Gen -> Maybe<&2, Gen>,
  on_none: Maybe<&2, Gen>
) -> Maybe<&2, Gen>:
  match prev:
    case Some{ga}:
      on_some(ga)
    case None{}:
      on_none

def bind_gen(m: Maybe<&2, Gen>, k: Gen -> Maybe<&2, Gen>) -> Maybe<&2, Gen>:
  match m:
    case None{}:
      None{}
    case Some{g}:
      k(g)

def fold(e: P.Expr, +env: List<&2, Bind>) -> Maybe<&2, Gen>:
  match e:
    case P.Top{}:
      Some{top_gen()}
    case P.Bot{a}:
      map_gen(fold(a, env), g => bot_gen(g))
    case P.Lift{a}:
      map_gen(fold(a, env), g => lift_gen(g))
    case P.Seal{a}:
      map_gen(fold(a, env), g => seal_gen(g))
    case P.Atom{s}:
      lookup(env, s)
    case P.Par{P.Par{P.Atom{+x}, +t}, +b}:
      pick_maybe(
        lookup(env, x),
        ga => map2_gen(map_gen(fold(t, env), gt => par_gen(ga, gt)), fold(b, env), g1 => g2 => par_gen(g1, g2)),
        bind_gen(fold(t, env), +gt => map_gen(fold(b, Con{Bind{x, gt}, env}), gb => par_gen(gt, gb))))
    case P.Par{a, b}:
      map2_gen(fold(a, env), fold(b, env), ga => gb => par_gen(ga, gb))
    case P.Seq{P.Atom{+x}, +b}:
      pick_maybe(
        lookup(env, x),
        ga => map_gen(fold(b, env), gb => seq_gen(ga, gb)),
        map_gen(fold(b, Con{Bind{x, top_gen()}, env}), gb => seq_gen(top_gen(), gb)))
    case P.Seq{P.Par{P.Atom{+x}, +t}, +b}:
      pick_maybe(
        lookup(env, x),
        ga => map2_gen(map_gen(fold(t, env), gt => par_gen(ga, gt)), fold(b, env), g1 => g2 => seq_gen(g1, g2)),
        bind_gen(fold(t, env), +gt => map_gen(fold(b, Con{Bind{x, gt}, env}), gb => seq_gen(gt, gb))))
    case P.Seq{a, b}:
      map2_gen(fold(a, env), fold(b, env), ga => gb => seq_gen(ga, gb))

def fold_decl.put(
  nm: String, folded: Maybe<&2, Gen>, env: List<&2, Bind>
) -> Maybe<&2, List<&2, Bind>>:
  match folded:
    case None{}:
      None{}
    case Some{g}:
      Some{Con{Bind{nm, g}, env}}

def fold_decl.step(
  prev: Maybe<&2, Gen>, +nm: String, body: P.Expr, +env: List<&2, Bind>
) -> Maybe<&2, List<&2, Bind>>:
  match prev:
    case Some{_}:
      None{}
    case None{}:
      fold_decl.put(nm, fold(body, Con{Bind{nm, top_gen()}, env}), env)

def fold_decl(d: P.Decl, +env: List<&2, Bind>) -> Maybe<&2, List<&2, Bind>>:
  P.Decl{_, +nm, body} = d
  fold_decl.step(lookup(env, nm), nm, body, env)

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
