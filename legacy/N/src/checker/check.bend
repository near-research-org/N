import Base

# N prover, stage 1: the N1 kernel's checking (src/lang/kernel.py check_theorem and the Rule admission
# of a checked theorem) in Bend 2. Semantics are ported, not code: see src/checker/README.md.
#
# Input: a stream of little-endian U32 words written by src/checker/shim.py (a .terms file).
# Output: one character per theorem event, '1' accepted, '0' rejected, in stream order.
#
# Every recursive def is @unsafe: the term type nests lists (a placement holds a list of placements),
# and walking it needs a term function and a list function that call each other; Bend 2.0.29 forbids
# mutual recursion outside @unsafe. All recursion is structural on finite input; termination is not
# Bend-proven.

# ---------------------------------------------------------------- terms

type Term is Data:
  TA{id: U32}
  TP{cs: List<&2, Term>}
  TV{id: U32}
  TS{id: U32}
  TC{id: U32, arg: Term}
  TT{xs: List<&2, Term>}
  TB{id: U32}
  TH{k: U32}
  TU{x: Term}
  TF{id: U32, xs: List<&2, Term>}
  TX{}

type Val is Data:
  One{t: Term}
  Many{ts: List<&2, Term>}

type SB is Data:
  SB{id: U32, v: Val}

type VK is Data:
  VK{id: U32, k: U32}

type AR is Data:
  AR{id: U32, n: U32}

type Pr is Data:
  Pr{a: U32, b: U32}

type Hyp is Data:
  HT{t: Term}
  HR{hs: List<&2, Term>, c: Term}

type Rule is Data:
  Rule{hyps: List<&2, Hyp>, concl: Term, fresh: List<&2, U32>, dv: List<&2, Pr>, vars: List<&2, VK>, ar: List<&2, AR>}

type Ref is Data:
  RL{id: U32}
  RT{id: U32, ex: List<&2, U32>}

type Step is Data:
  Step{label: U32, rule: U32, sub: List<&2, SB>, refs: List<&2, Ref>}

type IMap<-V: Data> is Data:
  ITip{}
  ILeaf{v: V}
  INode{lo: IMap<V>, hi: IMap<V>}

type Run is Data:
  Rej{}
  Go{lines: IMap<Term>, last: Maybe<&2, Term>}

# ---------------------------------------------------------------- int maps (bitwise tries)

@unsafe def iget(-V: Data, +m: IMap<V>, +key: U32, d: Nat) -> Maybe<&2, V>:
  match m:
    case ITip{}:
      None{}
    case ILeaf{v}:
      Some{v}
    case INode{lo, hi}:
      match d:
        case 0n:
          None{}
        case 1n+p:
          iget.br(V, U32.is_eq((key .&. 1 : U32), 1), lo, hi, U32.shr(key), p)

@unsafe def iget.br(-V: Data, b: Bool, +lo: IMap<V>, +hi: IMap<V>, +k2: U32, p: Nat) -> Maybe<&2, V>:
  match b:
    case True{}:
      iget(V, hi, k2, p)
    case False{}:
      iget(V, lo, k2, p)

@unsafe def iset(-V: Data, +m: IMap<V>, +key: U32, d: Nat, +v: V) -> IMap<V>:
  match d:
    case 0n:
      ILeaf{v}
    case 1n+p:
      iset.go(V, U32.is_eq((key .&. 1 : U32), 1), m, U32.shr(key), p, v)

@unsafe def iset.go(-V: Data, b: Bool, +m: IMap<V>, +k2: U32, p: Nat, +v: V) -> IMap<V>:
  match b:
    case True{}:
      match m:
        case INode{lo, hi}:
          INode{lo, iset(V, hi, k2, p, v)}
        case _:
          INode{ITip{}, iset(V, ITip{}, k2, p, v)}
    case False{}:
      match m:
        case INode{lo, hi}:
          INode{iset(V, lo, k2, p, v), hi}
        case _:
          INode{iset(V, ITip{}, k2, p, v), ITip{}}

@unsafe def mget(-V: Data, +m: IMap<V>, +key: U32) -> Maybe<&2, V>:
  iget(V, m, key, 32n)

@unsafe def mset(-V: Data, +m: IMap<V>, +key: U32, +v: V) -> IMap<V>:
  iset(V, m, key, 32n, v)

@unsafe def mhas(-V: Data, +m: IMap<V>, +key: U32) -> Bool:
  is_some(V, mget(V, m, key))

@unsafe def is_some(-V: Data, +m: Maybe<&2, V>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{v}:
      True{}

# ---------------------------------------------------------------- small list helpers

@unsafe def append(+xs: List<&2, Term>, +ys: List<&2, Term>) -> List<&2, Term>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      h <> append(t, ys)

@unsafe def rev.go(+xs: List<&2, Term>, +acc: List<&2, Term>) -> List<&2, Term>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      rev.go(t, h <> acc)

@unsafe def rev(+xs: List<&2, Term>) -> List<&2, Term>:
  rev.go(xs, Nil{})

@unsafe def len(+xs: List<&2, Term>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{h, t}:
      (1 + len(t) : U32)

@unsafe def u_mem(+x: U32, +xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      U32.is_eq(x, h) || u_mem(x, t)

@unsafe def u_append(+xs: List<&2, U32>, +ys: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      h <> u_append(t, ys)

@unsafe def u_len(+xs: List<&2, U32>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{h, t}:
      (1 + u_len(t) : U32)

@unsafe def ROLE() -> U32:
  1073741824

@unsafe def is_role(+t: Term) -> Bool:
  match t:
    case TA{id}:
      U32.is_ge(id, ROLE())
    case _:
      False{}

@unsafe def tag(+t: Term) -> U32:
  match t:
    case TA{id}:
      0
    case TP{cs}:
      1
    case TV{id}:
      2
    case TS{id}:
      3
    case TC{id, arg}:
      4
    case TT{xs}:
      5
    case TB{id}:
      6
    case TH{k}:
      7
    case TU{x}:
      8
    case TF{id, xs}:
      9
    case TX{}:
      10

# ---------------------------------------------------------------- order and equality

@unsafe def tcmp(+a: Term, +b: Term) -> Cmp:
  tcmp.tag(U32.cmp(tag(a), tag(b)), a, b)

@unsafe def tcmp.tag(c: Cmp, +a: Term, +b: Term) -> Cmp:
  match c:
    case LT{}:
      LT{}
    case GT{}:
      GT{}
    case EQ{}:
      tcmp.same(a, b)

@unsafe def cmp_then(c: Cmp, +d: Cmp) -> Cmp:
  match c:
    case LT{}:
      LT{}
    case GT{}:
      GT{}
    case EQ{}:
      d

@unsafe def tcmp.same(+a: Term, +b: Term) -> Cmp:
  match a b:
    case TA{x} TA{y}:
      U32.cmp(x, y)
    case TP{xs} TP{ys}:
      lcmp(xs, ys)
    case TV{x} TV{y}:
      U32.cmp(x, y)
    case TS{x} TS{y}:
      U32.cmp(x, y)
    case TC{x, p} TC{y, q}:
      tcmp.idk(U32.cmp(x, y), p, q)
    case TT{xs} TT{ys}:
      lcmp(xs, ys)
    case TB{x} TB{y}:
      U32.cmp(x, y)
    case TH{x} TH{y}:
      U32.cmp(x, y)
    case TU{p} TU{q}:
      tcmp(p, q)
    case TF{x, xs} TF{y, ys}:
      tcmp.idl(U32.cmp(x, y), xs, ys)
    case _ _:
      EQ{}

@unsafe def tcmp.idk(c: Cmp, +p: Term, +q: Term) -> Cmp:
  match c:
    case LT{}:
      LT{}
    case GT{}:
      GT{}
    case EQ{}:
      tcmp(p, q)

@unsafe def tcmp.idl(c: Cmp, +p: List<&2, Term>, +q: List<&2, Term>) -> Cmp:
  match c:
    case LT{}:
      LT{}
    case GT{}:
      GT{}
    case EQ{}:
      lcmp(p, q)

@unsafe def lcmp(+xs: List<&2, Term>, +ys: List<&2, Term>) -> Cmp:
  match xs ys:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} Con{h, t}:
      LT{}
    case Con{h, t} Nil{}:
      GT{}
    case Con{h1, t1} Con{h2, t2}:
      tcmp.idl(tcmp(h1, h2), t1, t2)

@unsafe def is_eqc(c: Cmp) -> Bool:
  match c:
    case EQ{}:
      True{}
    case _:
      False{}

@unsafe def is_gtc(c: Cmp) -> Bool:
  match c:
    case GT{}:
      True{}
    case _:
      False{}

@unsafe def teq(+a: Term, +b: Term) -> Bool:
  is_eqc(tcmp(a, b))

@unsafe def leq(+a: List<&2, Term>, +b: List<&2, Term>) -> Bool:
  is_eqc(lcmp(a, b))

# insertion sort (children of one placement: short lists)
@unsafe def ins(+x: Term, +xs: List<&2, Term>) -> List<&2, Term>:
  match xs:
    case Nil{}:
      [x]
    case Con{h, t}:
      ins.k(is_gtc(tcmp(x, h)), x, h, t)

@unsafe def ins.k(b: Bool, +x: Term, +h: Term, +t: List<&2, Term>) -> List<&2, Term>:
  match b:
    case True{}:
      h <> ins(x, t)
    case False{}:
      x <> (h <> t)

@unsafe def sort(+xs: List<&2, Term>) -> List<&2, Term>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      ins(h, sort(t))

# ---------------------------------------------------------------- placements (kernel.P, canon)

# P(children): merges U children into place (a mark has no petals: an error), sorts.
@unsafe def flat(+cs: List<&2, Term>) -> List<&2, Term>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      flat.one(h, flat(t))

@unsafe def flat.one(+h: Term, +rest: List<&2, Term>) -> List<&2, Term>:
  match h:
    case TU{x}:
      flat.u(x, rest)
    case _:
      h <> rest

@unsafe def flat.u(+x: Term, +rest: List<&2, Term>) -> List<&2, Term>:
  match x:
    case TP{ys}:
      append(ys, rest)
    case TA{id}:
      TX{} <> rest
    case _:
      TU{x} <> rest

@unsafe def mkP(+cs: List<&2, Term>) -> Term:
  TP{sort(flat(cs))}

@unsafe def canon(+t: Term) -> Term:
  match t:
    case TP{cs}:
      mkP(canon.l(cs))
    case TC{id, arg}:
      TC{id, canon(arg)}
    case TT{xs}:
      TT{canon.l(xs)}
    case TU{x}:
      TU{canon(x)}
    case TF{id, xs}:
      TF{id, canon.l(xs)}
    case _:
      t

@unsafe def canon.l(+xs: List<&2, Term>) -> List<&2, Term>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      canon(h) <> canon.l(t)

# a term holding an error node (where the Python kernel raised Rejected)
@unsafe def bad(+t: Term) -> Bool:
  match t:
    case TX{}:
      True{}
    case TP{cs}:
      bad.l(cs)
    case TC{id, arg}:
      bad(arg)
    case TT{xs}:
      bad.l(xs)
    case TU{x}:
      bad(x)
    case TF{id, xs}:
      bad.l(xs)
    case _:
      False{}

@unsafe def bad.l(+xs: List<&2, Term>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      bad(h) || bad.l(t)

@unsafe def has_all(+cs: List<&2, Term>) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{h, t}:
      teq(h, TA{0}) || has_all(t)

@unsafe def bump(b: Bool, +d: U32) -> U32:
  match b:
    case True{}:
      (d + 1 : U32)
    case False{}:
      d

@unsafe def umax(+a: U32, +b: U32) -> U32:
  U32.max(a, b)

# loose holes: 1 + the largest loose index (relative to the top), or 0 if none
@unsafe def lm(+t: Term, +d: U32) -> U32:
  match t:
    case TH{k}:
      lm.h(U32.is_ge(k, d), k, d)
    case TP{cs}:
      lm.l(cs, bump(has_all(cs), d))
    case TC{id, arg}:
      lm(arg, d)
    case TU{x}:
      lm(x, d)
    case TT{xs}:
      lm.l(xs, d)
    case TF{id, xs}:
      lm.l(xs, d)
    case _:
      0

@unsafe def lm.h(b: Bool, +k: U32, +d: U32) -> U32:
  match b:
    case True{}:
      (k - d + 1 : U32)
    case False{}:
      0

@unsafe def lm.l(+xs: List<&2, Term>, +d: U32) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{h, t}:
      umax(lm(h, d), lm.l(t, d))

@unsafe def closed(+t: Term) -> Bool:
  U32.is_eq(lm(t, 0), 0)

# fill the holes of index d with t; holes beyond move in by one
@unsafe def fill(+c: Term, +t: Term, +d: U32) -> Term:
  match c:
    case TH{k}:
      fill.h(U32.cmp(k, d), k, t)
    case TP{cs}:
      mkP(fill.l(cs, t, bump(has_all(cs), d)))
    case TC{id, arg}:
      TC{id, fill(arg, t, d)}
    case TT{xs}:
      TT{fill.l(xs, t, d)}
    case TU{x}:
      TU{fill(x, t, d)}
    case TF{id, xs}:
      TF{id, fill.l(xs, t, d)}
    case _:
      c

@unsafe def fill.h(c: Cmp, +k: U32, +t: Term) -> Term:
  match c:
    case EQ{}:
      t
    case GT{}:
      TH{(k - 1 : U32)}
    case LT{}:
      TH{k}

@unsafe def fill.l(+xs: List<&2, Term>, +t: Term, +d: U32) -> List<&2, Term>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, r}:
      fill(h, t, d) <> fill.l(r, t, d)

@unsafe def all_closed(+xs: List<&2, Term>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      closed(h) && all_closed(t)

@unsafe def ctx_args(+arg: Term) -> List<&2, Term>:
  match arg:
    case TT{xs}:
      xs
    case _:
      [arg]

@unsafe def fill.all(+out: Term, +rargs: List<&2, Term>) -> Term:
  match rargs:
    case Nil{}:
      out
    case Con{a, rest}:
      fill.all(fill(out, a, 0), rest)

@unsafe def apply_ctx(+val: Term, +arg: Term) -> Term:
  +args = {ctx_args(arg) : List<&2, Term>}
  apply_ctx.k(all_closed(args), val, args)

@unsafe def apply_ctx.k(ok: Bool, +val: Term, +args: List<&2, Term>) -> Term:
  match ok:
    case True{}:
      canon(fill.all(val, rev(args)))
    case False{}:
      TX{}

# ---------------------------------------------------------------- substitution

@unsafe def lookup(+s: List<&2, SB>, +id: U32) -> Maybe<&2, Val>:
  match s:
    case Nil{}:
      None{}
    case Con{h, t}:
      match h:
        case SB{x, v}:
          lookup.k(U32.is_eq(x, id), v, t, id)

@unsafe def lookup.k(b: Bool, +v: Val, +t: List<&2, SB>, +id: U32) -> Maybe<&2, Val>:
  match b:
    case True{}:
      Some{v}
    case False{}:
      lookup(t, id)

@unsafe def sub.v(+m: Maybe<&2, Val>, +node: Term) -> Term:
  match m:
    case None{}:
      node
    case Some{v}:
      match v:
        case One{t}:
          t
        case Many{ts}:
          TX{}

@unsafe def sub.c(+m: Maybe<&2, Val>, +id: U32, +a: Term) -> Term:
  match m:
    case None{}:
      TC{id, a}
    case Some{v}:
      match v:
        case One{t}:
          apply_ctx(t, a)
        case Many{ts}:
          TX{}

@unsafe def subst(+n: Term, +s: List<&2, SB>) -> Term:
  match n:
    case TV{id}:
      sub.v(lookup(s, id), TV{id})
    case TB{id}:
      sub.v(lookup(s, id), TB{id})
    case TC{id, arg}:
      sub.c(lookup(s, id), id, subst(arg, s))
    case TT{xs}:
      TT{subst.l(xs, s)}
    case TS{id}:
      TX{}
    case TU{x}:
      TU{subst(x, s)}
    case TF{id, xs}:
      TF{id, subst.l(xs, s)}
    case TP{cs}:
      mkP(subst.p(cs, s))
    case _:
      n

@unsafe def subst.l(+xs: List<&2, Term>, +s: List<&2, SB>) -> List<&2, Term>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      subst(h, s) <> subst.l(t, s)

# the children of a placement: a bound spread variable puts its petals in
@unsafe def subst.p(+cs: List<&2, Term>, +s: List<&2, SB>) -> List<&2, Term>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      subst.pc(h, s, subst.p(t, s))

@unsafe def subst.pc(+h: Term, +s: List<&2, SB>, +rest: List<&2, Term>) -> List<&2, Term>:
  match h:
    case TS{id}:
      subst.ps(lookup(s, id), rest)
    case _:
      subst(h, s) <> rest

@unsafe def subst.ps(+m: Maybe<&2, Val>, +rest: List<&2, Term>) -> List<&2, Term>:
  match m:
    case None{}:
      TX{} <> rest
    case Some{v}:
      match v:
        case Many{ts}:
          append(ts, rest)
        case One{t}:
          TX{} <> rest

# ---------------------------------------------------------------- variables, names, arities

@unsafe def names(+t: Term, +acc: List<&2, U32>) -> List<&2, U32>:
  match t:
    case TV{id}:
      id <> acc
    case TS{id}:
      id <> acc
    case TB{id}:
      id <> acc
    case TC{id, arg}:
      id <> names(arg, acc)
    case TP{cs}:
      names.l(cs, acc)
    case TT{xs}:
      names.l(xs, acc)
    case TF{id, xs}:
      names.l(xs, acc)
    case TU{x}:
      names(x, acc)
    case _:
      acc

@unsafe def names.l(+xs: List<&2, Term>, +acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      names(h, names.l(t, acc))

@unsafe def names.v(+v: Val) -> List<&2, U32>:
  match v:
    case One{t}:
      names(t, Nil{})
    case Many{ts}:
      names.l(ts, Nil{})

@unsafe def names.mv(+m: Maybe<&2, Val>) -> List<&2, U32>:
  match m:
    case None{}:
      Nil{}
    case Some{v}:
      names.v(v)

# occurrences: kind 0 term variable, 1 spread, 2 context (applied or bare)
@unsafe def vocc(+t: Term, +acc: List<&2, VK>) -> List<&2, VK>:
  match t:
    case TV{id}:
      VK{id, 0} <> acc
    case TS{id}:
      VK{id, 1} <> acc
    case TB{id}:
      VK{id, 2} <> acc
    case TC{id, arg}:
      VK{id, 2} <> vocc(arg, acc)
    case TP{cs}:
      vocc.l(cs, acc)
    case TT{xs}:
      vocc.l(xs, acc)
    case TF{id, xs}:
      vocc.l(xs, acc)
    case TU{x}:
      vocc(x, acc)
    case _:
      acc

@unsafe def vocc.l(+xs: List<&2, Term>, +acc: List<&2, VK>) -> List<&2, VK>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      vocc(h, vocc.l(t, acc))

# context arities: an applied context with n arguments; a bare use counts as one
@unsafe def aocc(+t: Term, +acc: List<&2, AR>) -> List<&2, AR>:
  match t:
    case TB{id}:
      AR{id, 1} <> acc
    case TC{id, arg}:
      AR{id, argn(arg)} <> aocc(arg, acc)
    case TP{cs}:
      aocc.l(cs, acc)
    case TT{xs}:
      aocc.l(xs, acc)
    case TF{id, xs}:
      aocc.l(xs, acc)
    case TU{x}:
      aocc(x, acc)
    case _:
      acc

@unsafe def argn(+arg: Term) -> U32:
  match arg:
    case TT{xs}:
      len(xs)
    case _:
      1

@unsafe def aocc.l(+xs: List<&2, Term>, +acc: List<&2, AR>) -> List<&2, AR>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      aocc(h, aocc.l(t, acc))

@unsafe def vkind(+vs: List<&2, VK>, +id: U32) -> Maybe<&2, U32>:
  match vs:
    case Nil{}:
      None{}
    case Con{h, t}:
      match h:
        case VK{x, k}:
          vkind.k(U32.is_eq(x, id), k, t, id)

@unsafe def vkind.k(b: Bool, +k: U32, +t: List<&2, VK>, +id: U32) -> Maybe<&2, U32>:
  match b:
    case True{}:
      Some{k}
    case False{}:
      vkind(t, id)

# a name used as two kinds
@unsafe def vconf(+vs: List<&2, VK>, +all: List<&2, VK>) -> Bool:
  match vs:
    case Nil{}:
      False{}
    case Con{h, t}:
      match h:
        case VK{x, k}:
          vconf.one(all, x, k) || vconf(t, all)

@unsafe def vconf.one(+vs: List<&2, VK>, +x: U32, +k: U32) -> Bool:
  match vs:
    case Nil{}:
      False{}
    case Con{h, t}:
      match h:
        case VK{y, j}:
          (U32.is_eq(x, y) && U32.is_ne(k, j)) || vconf.one(t, x, k)

@unsafe def vdedup(+vs: List<&2, VK>, +acc: List<&2, VK>) -> List<&2, VK>:
  match vs:
    case Nil{}:
      acc
    case Con{h, t}:
      match h:
        case VK{x, k}:
          vdedup.k(is_some(U32, vkind(acc, x)), x, k, t, acc)

@unsafe def vdedup.k(b: Bool, +x: U32, +k: U32, +t: List<&2, VK>, +acc: List<&2, VK>) -> List<&2, VK>:
  match b:
    case True{}:
      vdedup(t, acc)
    case False{}:
      vdedup(t, VK{x, k} <> acc)

@unsafe def arity(+ar: List<&2, AR>, +id: U32) -> U32:
  match ar:
    case Nil{}:
      1
    case Con{h, t}:
      match h:
        case AR{x, n}:
          arity.k(U32.is_eq(x, id), n, t, id)

@unsafe def arity.k(b: Bool, +n: U32, +t: List<&2, AR>, +id: U32) -> U32:
  match b:
    case True{}:
      n
    case False{}:
      arity(t, id)

@unsafe def aconf(+ar: List<&2, AR>, +all: List<&2, AR>) -> Bool:
  match ar:
    case Nil{}:
      False{}
    case Con{h, t}:
      match h:
        case AR{x, n}:
          aconf.one(all, x, n) || aconf(t, all)

@unsafe def aconf.one(+ar: List<&2, AR>, +x: U32, +n: U32) -> Bool:
  match ar:
    case Nil{}:
      False{}
    case Con{h, t}:
      match h:
        case AR{y, m}:
          (U32.is_eq(x, y) && U32.is_ne(n, m)) || aconf.one(t, x, n)

@unsafe def pats(+hs: List<&2, Hyp>) -> List<&2, Term>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      match h:
        case HT{x}:
          x <> pats(t)
        case HR{xs, c}:
          append(xs, c <> pats(t))

@unsafe def make_rule(+hs: List<&2, Hyp>, +c: Term, +fresh: List<&2, U32>, +dv: List<&2, Pr>) -> Rule:
  +ps = {c <> pats(hs) : List<&2, Term>}
  Rule{hs, c, fresh, dv, vdedup(vocc.l(ps, Nil{}), Nil{}), aocc.l(ps, Nil{})}

# ---------------------------------------------------------------- the builtin `distinct`

@unsafe def ground(+t: Term) -> Bool:
  match t:
    case TA{id}:
      True{}
    case TP{cs}:
      ground.l(cs)
    case _:
      False{}

@unsafe def ground.l(+xs: List<&2, Term>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      ground(h) && ground.l(t)

@unsafe def chain(n: Nat) -> Term:
  match n:
    case 0n:
      TP{Nil{}}
    case 1n+p:
      TP{[chain(p)]}

@unsafe def unfold.tail(+codes: List<&2, U32>) -> Term:
  match codes:
    case Nil{}:
      TP{Nil{}}
    case Con{h, t}:
      mkP([chain(U32.to_nat(h)), unfold.tail(t)])

@unsafe def unfold.mark(+m: Maybe<&2, List<&2, U32>>) -> Term:
  match m:
    case None{}:
      TX{}
    case Some{codes}:
      mkP([TP{Nil{}}, unfold.tail(codes), TP{[TP{[TP{Nil{}}]}]}])

@unsafe def unfold(+t: Term, +tab: IMap<List<&2, U32>>) -> Term:
  match t:
    case TA{id}:
      unfold.mark(mget(List<&2, U32>, tab, id))
    case TP{cs}:
      mkP(unfold.l(cs, tab))
    case _:
      TX{}

@unsafe def unfold.l(+xs: List<&2, Term>, +tab: IMap<List<&2, U32>>) -> List<&2, Term>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      unfold(h, tab) <> unfold.l(t, tab)

@unsafe def app.args(+xs: List<&2, Term>, +i: U32) -> List<&2, Term>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{a, t}:
      mkP([TA{(ROLE() + i : U32)}, a]) <> app.args(t, (i + 1 : U32))

@unsafe def app(+label: U32, +args: List<&2, Term>) -> Term:
  mkP(TA{label} <> app.args(args, 1))

@unsafe def one_of(+m: Maybe<&2, Val>) -> Maybe<&2, Term>:
  match m:
    case None{}:
      None{}
    case Some{v}:
      match v:
        case One{t}:
          Some{canon(t)}
        case Many{ts}:
          None{}

@unsafe def sub_len(+s: List<&2, SB>) -> U32:
  match s:
    case Nil{}:
      0
    case Con{h, t}:
      (1 + sub_len(t) : U32)

@unsafe def distinct(+sub: List<&2, SB>, +tab: IMap<List<&2, U32>>) -> Maybe<&2, Term>:
  distinct.k(U32.is_eq(sub_len(sub), 2), one_of(lookup(sub, 3)), one_of(lookup(sub, 4)), tab)

@unsafe def distinct.k(n2: Bool, +ma: Maybe<&2, Term>, +mb: Maybe<&2, Term>, +tab: IMap<List<&2, U32>>) -> Maybe<&2, Term>:
  match n2:
    case False{}:
      None{}
    case True{}:
      match ma mb:
        case Some{a} Some{b}:
          distinct.go(ground(a) && ground(b) && Bool.not(is_role(a)) && Bool.not(is_role(b)), a, b, tab)
        case _ _:
          None{}

@unsafe def distinct.go(ok: Bool, +a: Term, +b: Term, +tab: IMap<List<&2, U32>>) -> Maybe<&2, Term>:
  match ok:
    case False{}:
      None{}
    case True{}:
      distinct.fin(teq(unfold(a, tab), unfold(b, tab)) || bad(unfold(a, tab)), a, b)

@unsafe def distinct.fin(same: Bool, +a: Term, +b: Term) -> Maybe<&2, Term>:
  match same:
    case True{}:
      None{}
    case False{}:
      Some{app(1, [app(2, [a, b])])}

# ---------------------------------------------------------------- one proof step

@unsafe def keys_in(+sub: List<&2, SB>, +vars: List<&2, VK>) -> Bool:
  match sub:
    case Nil{}:
      True{}
    case Con{h, t}:
      match h:
        case SB{x, v}:
          is_some(U32, vkind(vars, x)) && keys_in(t, vars)

@unsafe def vars_in(+vars: List<&2, VK>, +sub: List<&2, SB>) -> Bool:
  match vars:
    case Nil{}:
      True{}
    case Con{h, t}:
      match h:
        case VK{x, k}:
          is_some(Val, lookup(sub, x)) && vars_in(t, sub)

@unsafe def is_shape_one(+t: Term) -> Bool:
  match t:
    case TS{id}:
      False{}
    case TU{x}:
      False{}
    case TT{xs}:
      False{}
    case _:
      Bool.not(is_role(t))

@unsafe def role_petals(+t: Term) -> Bool:
  match t:
    case TU{x}:
      match x:
        case TP{cs}:
          any_role(cs)
        case _:
          False{}
    case _:
      False{}

@unsafe def any_role(+xs: List<&2, Term>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      is_role(h) || any_role(t)

@unsafe def is_tt(+t: Term) -> Bool:
  match t:
    case TT{xs}:
      True{}
    case _:
      False{}

@unsafe def petals_ok(+xs: List<&2, Term>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      Bool.not(bad(h)) && Bool.not(is_tt(h)) && Bool.not(is_role(h)) && Bool.not(role_petals(h)) && closed(h) && petals_ok(t)

@unsafe def keep(ok: Bool, +v: Val) -> Maybe<&2, Val>:
  match ok:
    case True{}:
      Some{v}
    case False{}:
      None{}

@unsafe def val_ok(+k: U32, +m: Maybe<&2, Val>, +n: U32) -> Maybe<&2, Val>:
  match m:
    case None{}:
      None{}
    case Some{v}:
      match v:
        case Many{ts}:
          val_ok.many(U32.is_eq(k, 1), canon.l(ts))
        case One{t}:
          val_ok.one(Bool.not(U32.is_eq(k, 1)) && is_shape_one(t), k, canon(t), n)

@unsafe def val_ok.many(isS: Bool, +cts: List<&2, Term>) -> Maybe<&2, Val>:
  match isS:
    case False{}:
      None{}
    case True{}:
      keep(petals_ok(cts), Many{cts})

@unsafe def val_ok.one(ok: Bool, +k: U32, +ct: Term, +n: U32) -> Maybe<&2, Val>:
  match ok:
    case False{}:
      None{}
    case True{}:
      keep(Bool.not(bad(ct)) && val_ok.loose(U32.is_eq(k, 0), lm(ct, 0), n), One{ct})

@unsafe def val_ok.loose(isV: Bool, +l: U32, +n: U32) -> Bool:
  match isV:
    case True{}:
      U32.is_eq(l, 0)
    case False{}:
      U32.is_le(l, n)

# the rule's substitution: every variable's value checked and in canonical form
@unsafe def build(+vars: List<&2, VK>, +sub: List<&2, SB>, +ar: List<&2, AR>) -> Maybe<&2, List<&2, SB>>:
  match vars:
    case Nil{}:
      Some{Nil{}}
    case Con{h, t}:
      match h:
        case VK{x, k}:
          build.k(val_ok(k, lookup(sub, x), arity(ar, x)), x, t, sub, ar)

@unsafe def build.k(+m: Maybe<&2, Val>, +x: U32, +t: List<&2, VK>, +sub: List<&2, SB>, +ar: List<&2, AR>) -> Maybe<&2, List<&2, SB>>:
  match m:
    case None{}:
      None{}
    case Some{v}:
      build.c(v, x, build(t, sub, ar))

@unsafe def build.c(+v: Val, +x: U32, +m: Maybe<&2, List<&2, SB>>) -> Maybe<&2, List<&2, SB>>:
  match m:
    case None{}:
      None{}
    case Some{rest}:
      Some{SB{x, v} <> rest}

# a fresh variable's value must be one variable of the proof
@unsafe def fresh_name(+k: Maybe<&2, U32>, +m: Maybe<&2, Val>) -> Maybe<&2, U32>:
  match k:
    case None{}:
      None{}
    case Some{kk}:
      match m:
        case None{}:
          None{}
        case Some{v}:
          fresh_name.v(kk, v)

@unsafe def fresh_name.v(+kk: U32, +v: Val) -> Maybe<&2, U32>:
  match v:
    case One{t}:
      match t:
        case TV{x}:
          fresh_name.if(U32.is_eq(kk, 0), x)
        case _:
          None{}
    case Many{ts}:
      match ts:
        case Con{h, rest}:
          match h:
            case TS{x}:
              match rest:
                case Nil{}:
                  fresh_name.if(U32.is_eq(kk, 1), x)
                case _:
                  None{}
            case _:
              None{}
        case Nil{}:
          None{}

@unsafe def fresh_name.if(b: Bool, +x: U32) -> Maybe<&2, U32>:
  match b:
    case True{}:
      Some{x}
    case False{}:
      None{}

@unsafe def not_in_others(+s: List<&2, SB>, +f: U32, +x: U32) -> Bool:
  match s:
    case Nil{}:
      True{}
    case Con{h, t}:
      match h:
        case SB{y, v}:
          (U32.is_eq(y, f) || Bool.not(u_mem(x, names.v(v)))) && not_in_others(t, f, x)

@unsafe def fresh_ok(+fs: List<&2, U32>, +s: List<&2, SB>, +vars: List<&2, VK>, +sv: List<&2, U32>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, t}:
      fresh_ok.k(fresh_name(vkind(vars, f), lookup(s, f)), f, s, sv) && fresh_ok(t, s, vars, sv)

@unsafe def fresh_ok.k(+m: Maybe<&2, U32>, +f: U32, +s: List<&2, SB>, +sv: List<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      Bool.not(u_mem(x, sv)) && not_in_others(s, f, x)

@unsafe def fresh_extra_ok(+fs: List<&2, U32>, +s: List<&2, SB>, +vars: List<&2, VK>, +ex: List<&2, Term>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, t}:
      fresh_extra.k(fresh_name(vkind(vars, f), lookup(s, f)), names.l(ex, Nil{})) && fresh_extra_ok(t, s, vars, ex)

@unsafe def fresh_extra.k(+m: Maybe<&2, U32>, +ns: List<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      Bool.not(u_mem(x, ns))

@unsafe def pair_in(+u: U32, +w: U32, +dv: List<&2, Pr>) -> Bool:
  match dv:
    case Nil{}:
      False{}
    case Con{h, t}:
      match h:
        case Pr{a, b}:
          ((U32.is_eq(a, u) && U32.is_eq(b, w)) || (U32.is_eq(a, w) && U32.is_eq(b, u))) || pair_in(u, w, t)

@unsafe def dv_inner(+u: U32, +ws: List<&2, U32>, +dv: List<&2, Pr>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{w, t}:
      Bool.not(U32.is_eq(u, w)) && pair_in(u, w, dv) && dv_inner(u, t, dv)

@unsafe def dv_outer(+us: List<&2, U32>, +ws: List<&2, U32>, +dv: List<&2, Pr>) -> Bool:
  match us:
    case Nil{}:
      True{}
    case Con{u, t}:
      dv_inner(u, ws, dv) && dv_outer(t, ws, dv)

@unsafe def dv_ok(+rdv: List<&2, Pr>, +s: List<&2, SB>, +dv: List<&2, Pr>) -> Bool:
  match rdv:
    case Nil{}:
      True{}
    case Con{h, t}:
      match h:
        case Pr{a, b}:
          dv_outer(names.mv(lookup(s, a)), names.mv(lookup(s, b)), dv) && dv_ok(t, s, dv)

@unsafe def pairs_in(+ps: List<&2, Pr>, +dv: List<&2, Pr>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{h, t}:
      match h:
        case Pr{a, b}:
          pair_in(a, b, dv) && pairs_in(t, dv)

@unsafe def ref_len(+xs: List<&2, Ref>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{h, t}:
      (1 + ref_len(t) : U32)

@unsafe def hyp_len(+xs: List<&2, Hyp>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{h, t}:
      (1 + hyp_len(t) : U32)

# lines named as extra hypotheses (all must exist)
@unsafe def get_lines(+ids: List<&2, U32>, +lines: IMap<Term>) -> Maybe<&2, List<&2, Term>>:
  match ids:
    case Nil{}:
      Some{Nil{}}
    case Con{i, t}:
      get_lines.k(mget(Term, lines, i), get_lines(t, lines))

@unsafe def get_lines.k(+m: Maybe<&2, Term>, +r: Maybe<&2, List<&2, Term>>) -> Maybe<&2, List<&2, Term>>:
  match m r:
    case Some{x} Some{xs}:
      Some{x <> xs}
    case _ _:
      None{}

# a theorem's hypotheses equal the wanted list (a rule-premise among them never equals a line)
@unsafe def hyps_eq(+hs: List<&2, Hyp>, +ws: List<&2, Term>) -> Bool:
  match hs ws:
    case Nil{} Nil{}:
      True{}
    case Con{h, t} Con{w, u}:
      hyps_eq.k(h, w) && hyps_eq(t, u)
    case _ _:
      False{}

@unsafe def hyps_eq.k(+h: Hyp, +w: Term) -> Bool:
  match h:
    case HT{x}:
      teq(x, w)
    case HR{xs, c}:
      False{}

# premises: returns the extra lines named, or None when a premise fails
@unsafe def prem(+hs: List<&2, Hyp>, +refs: List<&2, Ref>, +s: List<&2, SB>, +lines: IMap<Term>, +rules: IMap<Rule>, +dv: List<&2, Pr>) -> Maybe<&2, List<&2, Term>>:
  match hs refs:
    case Nil{} Nil{}:
      Some{Nil{}}
    case Con{h, ht} Con{r, rt}:
      prem.one(h, r, ht, rt, s, lines, rules, dv)
    case _ _:
      None{}

@unsafe def prem.one(+h: Hyp, +r: Ref, +ht: List<&2, Hyp>, +rt: List<&2, Ref>, +s: List<&2, SB>, +lines: IMap<Term>, +rules: IMap<Rule>, +dv: List<&2, Pr>) -> Maybe<&2, List<&2, Term>>:
  match h:
    case HT{p}:
      match r:
        case RL{id}:
          prem.line(prem.eq(mget(Term, lines, id), subst(p, s)), ht, rt, s, lines, rules, dv)
        case RT{id, ex}:
          None{}
    case HR{xs, c}:
      match r:
        case RL{id}:
          prem.thm(mget(Rule, rules, id), Nil{}, xs, c, ht, rt, s, lines, rules, dv)
        case RT{id, ex}:
          prem.thm(mget(Rule, rules, id), ex, xs, c, ht, rt, s, lines, rules, dv)

@unsafe def prem.eq(+m: Maybe<&2, Term>, +want: Term) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{l}:
      Bool.not(bad(want)) && teq(want, l)

@unsafe def prem.line(ok: Bool, +ht: List<&2, Hyp>, +rt: List<&2, Ref>, +s: List<&2, SB>, +lines: IMap<Term>, +rules: IMap<Rule>, +dv: List<&2, Pr>) -> Maybe<&2, List<&2, Term>>:
  match ok:
    case False{}:
      None{}
    case True{}:
      prem(ht, rt, s, lines, rules, dv)

@unsafe def prem.thm(+mt: Maybe<&2, Rule>, +ex: List<&2, U32>, +xs: List<&2, Term>, +c: Term, +ht: List<&2, Hyp>, +rt: List<&2, Ref>, +s: List<&2, SB>, +lines: IMap<Term>, +rules: IMap<Rule>, +dv: List<&2, Pr>) -> Maybe<&2, List<&2, Term>>:
  match mt:
    case None{}:
      None{}
    case Some{t}:
      match t:
        case Rule{th, tc, tf, tdv, tv, ta}:
          prem.thm2(u_len(tf), get_lines(ex, lines), pairs_in(tdv, dv), th, tc, xs, c, ht, rt, s, lines, rules, dv)

@unsafe def prem.thm2(+nf: U32, +mex: Maybe<&2, List<&2, Term>>, dvok: Bool, +th: List<&2, Hyp>, +tc: Term, +xs: List<&2, Term>, +c: Term, +ht: List<&2, Hyp>, +rt: List<&2, Ref>, +s: List<&2, SB>, +lines: IMap<Term>, +rules: IMap<Rule>, +dv: List<&2, Pr>) -> Maybe<&2, List<&2, Term>>:
  match mex:
    case None{}:
      None{}
    case Some{exl}:
      prem.thm3(U32.is_eq(nf, 0) && dvok && prem.match(th, tc, append(subst.l(xs, s), exl), subst(c, s)), exl, ht, rt, s, lines, rules, dv)

@unsafe def prem.match(+th: List<&2, Hyp>, +tc: Term, +wh: List<&2, Term>, +wc: Term) -> Bool:
  Bool.not(bad(wc)) && Bool.not(bad.l(wh)) && hyps_eq(th, wh) && teq(tc, wc)

@unsafe def prem.thm3(ok: Bool, +exl: List<&2, Term>, +ht: List<&2, Hyp>, +rt: List<&2, Ref>, +s: List<&2, SB>, +lines: IMap<Term>, +rules: IMap<Rule>, +dv: List<&2, Pr>) -> Maybe<&2, List<&2, Term>>:
  match ok:
    case False{}:
      None{}
    case True{}:
      prem.cat(exl, prem(ht, rt, s, lines, rules, dv))

@unsafe def prem.cat(+exl: List<&2, Term>, +m: Maybe<&2, List<&2, Term>>) -> Maybe<&2, List<&2, Term>>:
  match m:
    case None{}:
      None{}
    case Some{rest}:
      Some{append(exl, rest)}

@unsafe def step(+st: Step, +lines: IMap<Term>, +rules: IMap<Rule>, +tab: IMap<List<&2, U32>>, +dv: List<&2, Pr>, +sv: List<&2, U32>) -> Run:
  match st:
    case Step{label, rid, sub, refs}:
      step.a(mhas(Term, lines, label), U32.is_eq(rid, 5), label, rid, sub, refs, lines, rules, tab, dv, sv)

@unsafe def step.a(dup: Bool, isb: Bool, +label: U32, +rid: U32, +sub: List<&2, SB>, +refs: List<&2, Ref>, +lines: IMap<Term>, +rules: IMap<Rule>, +tab: IMap<List<&2, U32>>, +dv: List<&2, Pr>, +sv: List<&2, U32>) -> Run:
  match dup:
    case True{}:
      Rej{}
    case False{}:
      match isb:
        case True{}:
          step.builtin(U32.is_eq(ref_len(refs), 0), distinct(sub, tab), label, lines)
        case False{}:
          step.rule(mget(Rule, rules, rid), label, sub, refs, lines, rules, dv, sv)

@unsafe def step.builtin(norefs: Bool, +m: Maybe<&2, Term>, +label: U32, +lines: IMap<Term>) -> Run:
  match norefs:
    case False{}:
      Rej{}
    case True{}:
      match m:
        case None{}:
          Rej{}
        case Some{out}:
          Go{mset(Term, lines, label, out), Some{out}}

@unsafe def step.rule(+mr: Maybe<&2, Rule>, +label: U32, +sub: List<&2, SB>, +refs: List<&2, Ref>, +lines: IMap<Term>, +rules: IMap<Rule>, +dv: List<&2, Pr>, +sv: List<&2, U32>) -> Run:
  match mr:
    case None{}:
      Rej{}
    case Some{r}:
      match r:
        case Rule{rh, rc, rf, rdv, rvars, rar}:
          step.keys(keys_in(sub, rvars) && vars_in(rvars, sub), label, sub, refs, lines, rules, dv, sv, rh, rc, rf, rdv, rvars, rar)

@unsafe def step.keys(ok: Bool, +label: U32, +sub: List<&2, SB>, +refs: List<&2, Ref>, +lines: IMap<Term>, +rules: IMap<Rule>, +dv: List<&2, Pr>, +sv: List<&2, U32>, +rh: List<&2, Hyp>, +rc: Term, +rf: List<&2, U32>, +rdv: List<&2, Pr>, +rvars: List<&2, VK>, +rar: List<&2, AR>) -> Run:
  match ok:
    case False{}:
      Rej{}
    case True{}:
      step.sub(build(rvars, sub, rar), label, refs, lines, rules, dv, sv, rh, rc, rf, rdv, rvars)

@unsafe def step.sub(+ms: Maybe<&2, List<&2, SB>>, +label: U32, +refs: List<&2, Ref>, +lines: IMap<Term>, +rules: IMap<Rule>, +dv: List<&2, Pr>, +sv: List<&2, U32>, +rh: List<&2, Hyp>, +rc: Term, +rf: List<&2, U32>, +rdv: List<&2, Pr>, +rvars: List<&2, VK>) -> Run:
  match ms:
    case None{}:
      Rej{}
    case Some{s}:
      step.pre(fresh_ok(rf, s, rvars, sv) && dv_ok(rdv, s, dv) && U32.is_eq(ref_len(refs), hyp_len(rh)), s, label, refs, lines, rules, dv, rh, rc, rf, rvars)

@unsafe def step.pre(ok: Bool, +s: List<&2, SB>, +label: U32, +refs: List<&2, Ref>, +lines: IMap<Term>, +rules: IMap<Rule>, +dv: List<&2, Pr>, +rh: List<&2, Hyp>, +rc: Term, +rf: List<&2, U32>, +rvars: List<&2, VK>) -> Run:
  match ok:
    case False{}:
      Rej{}
    case True{}:
      step.prem(prem(rh, refs, s, lines, rules, dv), s, label, lines, rc, rf, rvars)

@unsafe def step.prem(+mex: Maybe<&2, List<&2, Term>>, +s: List<&2, SB>, +label: U32, +lines: IMap<Term>, +rc: Term, +rf: List<&2, U32>, +rvars: List<&2, VK>) -> Run:
  match mex:
    case None{}:
      Rej{}
    case Some{ex}:
      step.out(fresh_extra_ok(rf, s, rvars, ex), subst(rc, s), label, lines)

@unsafe def step.out(ok: Bool, +out: Term, +label: U32, +lines: IMap<Term>) -> Run:
  step.fin(ok && Bool.not(bad(out)) && closed(out), out, label, lines)

@unsafe def step.fin(ok: Bool, +out: Term, +label: U32, +lines: IMap<Term>) -> Run:
  match ok:
    case False{}:
      Rej{}
    case True{}:
      Go{mset(Term, lines, label, out), Some{out}}

# ---------------------------------------------------------------- a theorem

@unsafe def steps(+sts: List<&2, Step>, +run: Run, +rules: IMap<Rule>, +tab: IMap<List<&2, U32>>, +dv: List<&2, Pr>, +sv: List<&2, U32>) -> Run:
  match sts:
    case Nil{}:
      run
    case Con{st, rest}:
      match run:
        case Rej{}:
          Rej{}
        case Go{lines, last}:
          steps(rest, step(st, lines, rules, tab, dv, sv), rules, tab, dv, sv)

@unsafe def any_hr(+hs: List<&2, Hyp>) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{h, t}:
      match h:
        case HT{x}:
          any_hr(t)
        case HR{xs, c}:
          True{}

@unsafe def canon.hyps(+hs: List<&2, Hyp>) -> List<&2, Hyp>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      match h:
        case HT{x}:
          HT{canon(x)} <> canon.hyps(t)
        case HR{xs, c}:
          HR{canon.l(xs), canon(c)} <> canon.hyps(t)

@unsafe def init_lines(+ls: List<&2, U32>, +hs: List<&2, Term>, +m: IMap<Term>) -> IMap<Term>:
  match ls hs:
    case Con{l, lt} Con{h, ht}:
      init_lines(lt, ht, mset(Term, m, l, h))
    case _ _:
      m

@unsafe def run_end(+run: Run, +c: Term) -> Bool:
  match run:
    case Rej{}:
      False{}
    case Go{lines, last}:
      match last:
        case None{}:
          False{}
        case Some{x}:
          teq(x, c)

# the theorem's own disjoint pairs that its statement uses
@unsafe def dv_stated(+dv: List<&2, Pr>, +sv: List<&2, U32>) -> List<&2, Pr>:
  match dv:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      match h:
        case Pr{a, b}:
          dv_stated.k(u_mem(a, sv) && u_mem(b, sv), a, b, dv_stated(t, sv))

@unsafe def dv_stated.k(keep: Bool, +a: U32, +b: U32, +rest: List<&2, Pr>) -> List<&2, Pr>:
  match keep:
    case True{}:
      Pr{a, b} <> rest
    case False{}:
      rest

@unsafe def dv_wf(+dv: List<&2, Pr>, +vars: List<&2, VK>) -> Bool:
  match dv:
    case Nil{}:
      True{}
    case Con{h, t}:
      match h:
        case Pr{a, b}:
          U32.is_ne(a, b) && is_v(vkind(vars, a)) && is_v(vkind(vars, b)) && dv_wf(t, vars)

@unsafe def is_v(+m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{k}:
      U32.is_eq(k, 0)

@unsafe def hts(+hs: List<&2, Term>) -> List<&2, Hyp>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      HT{h} <> hts(t)

# check a theorem; on acceptance return it as a rule (kernel: check_theorem, then Rule(...))
@unsafe def theorem(+hs: List<&2, Hyp>, +hls: List<&2, U32>, +concl: Term, +dv: List<&2, Pr>, +sts: List<&2, Step>, +rules: IMap<Rule>, +tab: IMap<List<&2, U32>>) -> Maybe<&2, Rule>:
  theorem.a(any_hr(hs), pats(canon.hyps(hs)), hls, canon(concl), dv, sts, rules, tab)

@unsafe def theorem.a(hr: Bool, +hs: List<&2, Term>, +hls: List<&2, U32>, +c: Term, +dv: List<&2, Pr>, +sts: List<&2, Step>, +rules: IMap<Rule>, +tab: IMap<List<&2, U32>>) -> Maybe<&2, Rule>:
  match hr:
    case True{}:
      None{}
    case False{}:
      theorem.b(names.l(c <> hs, Nil{}), vocc.l(c <> hs, Nil{}), aocc.l(c <> hs, Nil{}), hs, hls, c, dv, sts, rules, tab)

@unsafe def theorem.b(+sv: List<&2, U32>, +occ: List<&2, VK>, +ar: List<&2, AR>, +hs: List<&2, Term>, +hls: List<&2, U32>, +c: Term, +dv: List<&2, Pr>, +sts: List<&2, Step>, +rules: IMap<Rule>, +tab: IMap<List<&2, U32>>) -> Maybe<&2, Rule>:
  theorem.c(
    Bool.not(bad.l(c <> hs)) && Bool.not(vconf(occ, occ)) && Bool.not(aconf(ar, ar)) && all_closed(c <> hs)
      && dv_wf(dv_stated(dv, sv), vdedup(occ, Nil{}))
      && run_end(steps(sts, Go{init_lines(hls, hs, ITip{}), None{}}, rules, tab, dv, sv), c),
    hs, c, dv_stated(dv, sv))

@unsafe def theorem.c(ok: Bool, +hs: List<&2, Term>, +c: Term, +sdv: List<&2, Pr>) -> Maybe<&2, Rule>:
  match ok:
    case False{}:
      None{}
    case True{}:
      Some{make_rule(hts(hs), c, Nil{}, sdv)}

# ---------------------------------------------------------------- decoding the word stream

@unsafe def words(+bs: List<&2, U32>) -> List<&2, U32>:
  match bs:
    case Con{a, t1}:
      match t1:
        case Con{b, t2}:
          match t2:
            case Con{c, t3}:
              match t3:
                case Con{d, t4}:
                  (a + U32.shln(b, 8n) + U32.shln(c, 16n) + U32.shln(d, 24n) : U32) <> words(t4)
                case Nil{}:
                  Nil{}
            case Nil{}:
              Nil{}
        case Nil{}:
          Nil{}
    case Nil{}:
      Nil{}

@unsafe def hd(+ws: List<&2, U32>) -> U32:
  match ws:
    case Nil{}:
      0
    case Con{h, t}:
      h

@unsafe def tl(+ws: List<&2, U32>) -> List<&2, U32>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      t

@unsafe def tl2(+ws: List<&2, U32>) -> List<&2, U32>:
  tl(tl(ws))

type St is Data:
  St{rules: IMap<Rule>, tab: IMap<List<&2, U32>>, mode: U32, out: List<&2, U32>, work: U32}

@unsafe def consk(-A: Data, +x: A, +pr: List<&2, A> & List<&2, U32>) -> List<&2, A> & List<&2, U32>:
  (xs, r) = pr
  (x <> xs, r)

@unsafe def dterm(+ws: List<&2, U32>) -> Term & List<&2, U32>:
  dterm.k(U32.to_nat(hd(ws)), tl(ws))

@unsafe def dP(+pr: List<&2, Term> & List<&2, U32>) -> Term & List<&2, U32>:
  (cs, r) = pr
  (TP{cs}, r)

@unsafe def dT(+pr: List<&2, Term> & List<&2, U32>) -> Term & List<&2, U32>:
  (cs, r) = pr
  (TT{cs}, r)

@unsafe def dF(+id: U32, +pr: List<&2, Term> & List<&2, U32>) -> Term & List<&2, U32>:
  (cs, r) = pr
  (TF{id, cs}, r)

@unsafe def dC(+id: U32, +pr: Term & List<&2, U32>) -> Term & List<&2, U32>:
  (a, r) = pr
  (TC{id, a}, r)

@unsafe def dU(+pr: Term & List<&2, U32>) -> Term & List<&2, U32>:
  (a, r) = pr
  (TU{a}, r)

@unsafe def dterm.k(n: Nat, +ws: List<&2, U32>) -> Term & List<&2, U32>:
  match n:
    case 0n:
      (TA{hd(ws)}, tl(ws))
    case 1n+n1:
      match n1:
        case 0n:
          dP(dterms(U32.to_nat(hd(ws)), tl(ws)))
        case 1n+n2:
          match n2:
            case 0n:
              (TV{hd(ws)}, tl(ws))
            case 1n+n3:
              match n3:
                case 0n:
                  (TS{hd(ws)}, tl(ws))
                case 1n+n4:
                  match n4:
                    case 0n:
                      dC(hd(ws), dterm(tl(ws)))
                    case 1n+n5:
                      match n5:
                        case 0n:
                          dT(dterms(U32.to_nat(hd(ws)), tl(ws)))
                        case 1n+n6:
                          match n6:
                            case 0n:
                              (TB{hd(ws)}, tl(ws))
                            case 1n+n7:
                              match n7:
                                case 0n:
                                  (TH{hd(ws)}, tl(ws))
                                case 1n+n8:
                                  match n8:
                                    case 0n:
                                      dU(dterm(ws))
                                    case 1n+n9:
                                      dF(hd(ws), dterms(U32.to_nat(hd(tl(ws))), tl2(ws)))

@unsafe def dterms(n: Nat, +ws: List<&2, U32>) -> List<&2, Term> & List<&2, U32>:
  match n:
    case 0n:
      (Nil{}, ws)
    case 1n+p:
      dterms.k(p, dterm(ws))

@unsafe def dterms.k(p: Nat, +pr: Term & List<&2, U32>) -> List<&2, Term> & List<&2, U32>:
  (x, r) = pr
  consk(Term, x, dterms(p, r))

@unsafe def dids(n: Nat, +ws: List<&2, U32>) -> List<&2, U32> & List<&2, U32>:
  match n:
    case 0n:
      (Nil{}, ws)
    case 1n+p:
      consk(U32, hd(ws), dids(p, tl(ws)))

@unsafe def dpairs(n: Nat, +ws: List<&2, U32>) -> List<&2, Pr> & List<&2, U32>:
  match n:
    case 0n:
      (Nil{}, ws)
    case 1n+p:
      consk(Pr, Pr{hd(ws), hd(tl(ws))}, dpairs(p, tl2(ws)))

@unsafe def dhyp(+ws: List<&2, U32>) -> Hyp & List<&2, U32>:
  dhyp.k(U32.is_eq(hd(ws), 0), tl(ws))

@unsafe def dHT(+pr: Term & List<&2, U32>) -> Hyp & List<&2, U32>:
  (t, r) = pr
  (HT{t}, r)

@unsafe def dHR(+pr: List<&2, Term> & List<&2, U32>) -> Hyp & List<&2, U32>:
  (xs, r) = pr
  dHR.c(xs, dterm(r))

@unsafe def dHR.c(+xs: List<&2, Term>, +pr: Term & List<&2, U32>) -> Hyp & List<&2, U32>:
  (c, r) = pr
  (HR{xs, c}, r)

@unsafe def dhyp.k(isT: Bool, +ws: List<&2, U32>) -> Hyp & List<&2, U32>:
  match isT:
    case True{}:
      dHT(dterm(ws))
    case False{}:
      dHR(dterms(U32.to_nat(hd(ws)), tl(ws)))

@unsafe def dhyps(n: Nat, +ws: List<&2, U32>) -> List<&2, Hyp> & List<&2, U32>:
  match n:
    case 0n:
      (Nil{}, ws)
    case 1n+p:
      dhyps.k(p, dhyp(ws))

@unsafe def dhyps.k(p: Nat, +pr: Hyp & List<&2, U32>) -> List<&2, Hyp> & List<&2, U32>:
  (h, r) = pr
  consk(Hyp, h, dhyps(p, r))

# theorem hypotheses: each preceded by its line label
@unsafe def dlhyps(n: Nat, +ws: List<&2, U32>) -> List<&2, U32> & List<&2, Hyp> & List<&2, U32>:
  match n:
    case 0n:
      (Nil{}, Nil{}, ws)
    case 1n+p:
      dlhyps.k(p, hd(ws), dhyp(tl(ws)))

@unsafe def dlhyps.k(p: Nat, +lab: U32, +pr: Hyp & List<&2, U32>) -> List<&2, U32> & List<&2, Hyp> & List<&2, U32>:
  (h, r) = pr
  dlhyps.c(lab, h, dlhyps(p, r))

@unsafe def dlhyps.c(+lab: U32, +h: Hyp, +pr: List<&2, U32> & List<&2, Hyp> & List<&2, U32>) -> List<&2, U32> & List<&2, Hyp> & List<&2, U32>:
  (ls, hs, r) = pr
  (lab <> ls, h <> hs, r)

@unsafe def dval(+ws: List<&2, U32>) -> Val & List<&2, U32>:
  dval.k(U32.is_eq(hd(ws), 0), tl(ws))

@unsafe def dOne(+pr: Term & List<&2, U32>) -> Val & List<&2, U32>:
  (t, r) = pr
  (One{t}, r)

@unsafe def dMany(+pr: List<&2, Term> & List<&2, U32>) -> Val & List<&2, U32>:
  (t, r) = pr
  (Many{t}, r)

@unsafe def dval.k(one: Bool, +ws: List<&2, U32>) -> Val & List<&2, U32>:
  match one:
    case True{}:
      dOne(dterm(ws))
    case False{}:
      dMany(dterms(U32.to_nat(hd(ws)), tl(ws)))

@unsafe def dsub(n: Nat, +ws: List<&2, U32>) -> List<&2, SB> & List<&2, U32>:
  match n:
    case 0n:
      (Nil{}, ws)
    case 1n+p:
      dsub.k(p, hd(ws), dval(tl(ws)))

@unsafe def dsub.k(p: Nat, +id: U32, +pr: Val & List<&2, U32>) -> List<&2, SB> & List<&2, U32>:
  (v, r) = pr
  consk(SB, SB{id, v}, dsub(p, r))

@unsafe def dref(+ws: List<&2, U32>) -> Ref & List<&2, U32>:
  dref.k(U32.is_eq(hd(ws), 0), tl(ws))

@unsafe def dRT(+id: U32, +pr: List<&2, U32> & List<&2, U32>) -> Ref & List<&2, U32>:
  (ex, r) = pr
  (RT{id, ex}, r)

@unsafe def dref.k(line: Bool, +ws: List<&2, U32>) -> Ref & List<&2, U32>:
  match line:
    case True{}:
      (RL{hd(ws)}, tl(ws))
    case False{}:
      dRT(hd(ws), dids(U32.to_nat(hd(tl(ws))), tl2(ws)))

@unsafe def drefs(n: Nat, +ws: List<&2, U32>) -> List<&2, Ref> & List<&2, U32>:
  match n:
    case 0n:
      (Nil{}, ws)
    case 1n+p:
      drefs.k(p, dref(ws))

@unsafe def drefs.k(p: Nat, +pr: Ref & List<&2, U32>) -> List<&2, Ref> & List<&2, U32>:
  (x, r) = pr
  consk(Ref, x, drefs(p, r))

@unsafe def dstep(+ws: List<&2, U32>) -> Step & List<&2, U32>:
  dstep.k(hd(ws), hd(tl(ws)), dsub(U32.to_nat(hd(tl2(ws))), tl(tl2(ws))))

@unsafe def dstep.k(+label: U32, +rid: U32, +pr: List<&2, SB> & List<&2, U32>) -> Step & List<&2, U32>:
  (s, r) = pr
  dstep.r(label, rid, s, r)

@unsafe def dstep.r(+label: U32, +rid: U32, +s: List<&2, SB>, +r: List<&2, U32>) -> Step & List<&2, U32>:
  dstep.c(label, rid, s, drefs(U32.to_nat(hd(r)), tl(r)))

@unsafe def dstep.c(+label: U32, +rid: U32, +s: List<&2, SB>, +pr: List<&2, Ref> & List<&2, U32>) -> Step & List<&2, U32>:
  (refs, r) = pr
  (Step{label, rid, s, refs}, r)

@unsafe def dsteps(n: Nat, +ws: List<&2, U32>) -> List<&2, Step> & List<&2, U32>:
  match n:
    case 0n:
      (Nil{}, ws)
    case 1n+p:
      dsteps.k(p, dstep(ws))

@unsafe def dsteps.k(p: Nat, +pr: Step & List<&2, U32>) -> List<&2, Step> & List<&2, U32>:
  (x, r) = pr
  consk(Step, x, dsteps(p, r))

@unsafe def dtable(n: Nat, +ws: List<&2, U32>, +tab: IMap<List<&2, U32>>) -> IMap<List<&2, U32>> & List<&2, U32>:
  match n:
    case 0n:
      (tab, ws)
    case 1n+p:
      dtable.k(p, hd(ws), dids(U32.to_nat(hd(tl(ws))), tl2(ws)), tab)

@unsafe def dtable.k(p: Nat, +id: U32, +pr: List<&2, U32> & List<&2, U32>, +tab: IMap<List<&2, U32>>) -> IMap<List<&2, U32>> & List<&2, U32>:
  (codes, r) = pr
  dtable(p, r, mset(List<&2, U32>, tab, id, codes))

# ---------------------------------------------------------------- the event loop

# events: 1 rule, 2 theorem, 3 forget every rule, 0 end. mode 1 checks; mode 0 only decodes (timing).
@unsafe def events(+ws: List<&2, U32>, +st: St) -> St:
  events.k(U32.to_nat(hd(ws)), tl(ws), st)

@unsafe def events.k(n: Nat, +ws: List<&2, U32>, +st: St) -> St:
  match n:
    case 0n:
      st
    case 1n+n1:
      match n1:
        case 0n:
          er1(hd(ws), dhyps(U32.to_nat(hd(tl(ws))), tl2(ws)), st)
        case 1n+n2:
          match n2:
            case 0n:
              et1(hd(ws), dlhyps(U32.to_nat(hd(tl(ws))), tl2(ws)), st)
            case 1n+n3:
              match st:
                case St{rules, tab, mode, out, work}:
                  events(ws, St{ITip{}, tab, mode, out, work})

@unsafe def er1(+id: U32, +pr: List<&2, Hyp> & List<&2, U32>, +st: St) -> St:
  (hs, r) = pr
  er2(id, hs, dterm(r), st)

@unsafe def er2(+id: U32, +hs: List<&2, Hyp>, +pr: Term & List<&2, U32>, +st: St) -> St:
  (c, r) = pr
  er3(id, hs, c, r, st)

@unsafe def er3(+id: U32, +hs: List<&2, Hyp>, +c: Term, +r: List<&2, U32>, +st: St) -> St:
  er4(id, hs, c, dids(U32.to_nat(hd(r)), tl(r)), st)

@unsafe def er4(+id: U32, +hs: List<&2, Hyp>, +c: Term, +pr: List<&2, U32> & List<&2, U32>, +st: St) -> St:
  (fr, r) = pr
  er5(id, hs, c, fr, r, st)

@unsafe def er5(+id: U32, +hs: List<&2, Hyp>, +c: Term, +fr: List<&2, U32>, +r: List<&2, U32>, +st: St) -> St:
  er6(id, hs, c, fr, dpairs(U32.to_nat(hd(r)), tl(r)), st)

@unsafe def er6(+id: U32, +hs: List<&2, Hyp>, +c: Term, +fr: List<&2, U32>, +pr: List<&2, Pr> & List<&2, U32>, +st: St) -> St:
  (dv, r) = pr
  match st:
    case St{rules, tab, mode, out, work}:
      events(r, St{mset(Rule, rules, id, make_rule(hs, c, fr, dv)), tab, mode, out, work})

@unsafe def et1(+id: U32, +pr: List<&2, U32> & List<&2, Hyp> & List<&2, U32>, +st: St) -> St:
  (hls, hs, r) = pr
  et2(id, hls, hs, dterm(r), st)

@unsafe def et2(+id: U32, +hls: List<&2, U32>, +hs: List<&2, Hyp>, +pr: Term & List<&2, U32>, +st: St) -> St:
  (c, r) = pr
  et3(id, hls, hs, c, r, st)

@unsafe def et3(+id: U32, +hls: List<&2, U32>, +hs: List<&2, Hyp>, +c: Term, +r: List<&2, U32>, +st: St) -> St:
  et4(id, hls, hs, c, dpairs(U32.to_nat(hd(r)), tl(r)), st)

@unsafe def et4(+id: U32, +hls: List<&2, U32>, +hs: List<&2, Hyp>, +c: Term, +pr: List<&2, Pr> & List<&2, U32>, +st: St) -> St:
  (dv, r) = pr
  et5(id, hls, hs, c, dv, r, st)

@unsafe def et5(+id: U32, +hls: List<&2, U32>, +hs: List<&2, Hyp>, +c: Term, +dv: List<&2, Pr>, +r: List<&2, U32>, +st: St) -> St:
  et6(id, hls, hs, c, dv, dsteps(U32.to_nat(hd(r)), tl(r)), st)

@unsafe def et6(+id: U32, +hls: List<&2, U32>, +hs: List<&2, Hyp>, +c: Term, +dv: List<&2, Pr>, +pr: List<&2, Step> & List<&2, U32>, +st: St) -> St:
  (sts, r) = pr
  match st:
    case St{rules, tab, mode, out, work}:
      events.thm(U32.is_eq(mode, 1), id, hls, hs, c, dv, sts, r, rules, tab, mode, out, work)

@unsafe def events.thm(chk: Bool, +name: U32, +hls: List<&2, U32>, +hs: List<&2, Hyp>, +c: Term, +dv: List<&2, Pr>, +sts: List<&2, Step>, +ws: List<&2, U32>, +rules: IMap<Rule>, +tab: IMap<List<&2, U32>>, +mode: U32, +out: List<&2, U32>, +work: U32) -> St:
  match chk:
    case True{}:
      events.add(theorem(hs, hls, c, dv, sts, rules, tab), name, ws, rules, tab, mode, out, work)
    case False{}:
      events(ws, St{rules, tab, mode, out, (work + len(pats(hs)) + steps_len(sts) + 1 : U32)})

@unsafe def steps_len(+xs: List<&2, Step>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{h, t}:
      (1 + steps_len(t) : U32)

@unsafe def events.add(+m: Maybe<&2, Rule>, +name: U32, +ws: List<&2, U32>, +rules: IMap<Rule>, +tab: IMap<List<&2, U32>>, +mode: U32, +out: List<&2, U32>, +work: U32) -> St:
  match m:
    case None{}:
      events(ws, St{rules, tab, mode, 48 <> out, work})
    case Some{r}:
      events(ws, St{mset(Rule, rules, name, r), tab, mode, 49 <> out, work})

@unsafe def to_string(+xs: List<&2, U32>, +acc: String) -> String:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      to_string(t, SCon{Chr{h}, acc})

@unsafe def got(r: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(List<&2, U32>):
  (f, res) = r
  do IO<List<&2, U32>>:
    File.close(f)
    xs : List<&2, U32> <- IO.pass(List<&2, U32>, res)
    return xs

@unsafe def sized(r: File & Result<&1, &1, U32 & String, U32>) -> IO(List<&2, U32>):
  (f, res) = r
  match res:
    case Fail{e}:
      IO.die(List<&2, U32>, 1, "cannot size the input")
    case Done{n}:
      IO.bind(File & Result<&1, &1, U32 & String, List<&2, U32>>, List<&2, U32>, File.read_bytes(f, n), got)

@unsafe def read_all(path: String) -> IO(List<&2, U32>):
  do IO<List<&2, U32>>:
    f : File <- IO.try(File, File.open(path, "r"))
    r : File & Result<&1, &1, U32 & String, U32> <- File.size(f)
    xs : List<&2, U32> <- sized(r)
    return xs

@unsafe def arg_path(+xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      "golden.terms"
    case Con{h, t}:
      h

@unsafe def arg_mode(+xs: List<&2, String>) -> U32:
  match xs:
    case Nil{}:
      1
    case Con{h, t}:
      match t:
        case Nil{}:
          1
        case Con{m, r}:
          arg_mode.k(String.eq(m, "decode"))

@unsafe def arg_mode.k(b: Bool) -> U32:
  match b:
    case True{}:
      0
    case False{}:
      1

@unsafe def run(+ws: List<&2, U32>, +mode: U32) -> String:
  run.k(dtable(U32.to_nat(hd(ws)), tl(ws), ITip{}), mode)

@unsafe def run.k(+pr: IMap<List<&2, U32>> & List<&2, U32>, +mode: U32) -> String:
  (tab, r) = pr
  run.e(events(r, St{ITip{}, tab, mode, Nil{}, 0}))

@unsafe def run.e(+st: St) -> String:
  match st:
    case St{rules, tab, mode, out, work}:
      to_string(out, "") ++ "\nwork " ++ U32.show(work)

@unsafe def go(args: List<String>) -> IO(Unit):
  match args:
    case Nil{}:
      go.k("golden.terms", 1)
    case Con{p, t}:
      go.k(p, mode_of(t))

@unsafe def mode_of(xs: List<String>) -> U32:
  match xs:
    case Nil{}:
      1
    case Con{m, r}:
      arg_mode.k(String.eq(m, "decode"))

@unsafe def go.k(path: String, +mode: U32) -> IO(Unit):
  do IO<Unit>:
    bs : List<&2, U32> <- read_all(path)
    IO.print(run(words(bs), mode))

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go(args)
