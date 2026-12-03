import Base

# ============================================================================
# Scoped Superposition Collapse & Inversion Cut-Width Wall
# (Standalone Zero-Axiom Bend 2 Proof)
#
# ZERO external imports (only `Base`). ZERO axioms. ZERO `?TODO`. ZERO `@unsafe`.
# Mandatory structural termination. Verify with:
#   bend ScopedSupCollapse.bend --check-only
#
# Repo: https://github.com/near-research-org/N
#
# Resolves the exact soundness bug in global label-erasure commitment
# ("when &L{*, x} appears, commit L := right globally") for HVM5, proves the
# upgraded path-scoped fix unconditionally sound, and proves the exact
# complexity boundary (triangular linear collapse vs. coupled-bit wall):
#
#   ACT 1: Exact World Semantics, Path-Scoped Forcing Env, & Soundness:
#     - `SupTerm<V>` models choice superpositions `&L{lo, hi}`, erasure `*`,
#       strict guards `Guard{cond, body}` (`* ; body = *`), and non-strict
#       discards `Ignore{dead, keep}` (`(\_. keep)(dead) = keep`).
#     - `simplify(V, t)` carries a path-scoped partial assignment `rho : Env`
#       (Kripke forcing condition / DPLL trail) down the strict spine:
#         * Resolves any bound `&L` in O(1) with zero branching.
#         * Extends `rho` locally (`L := False` in `lo`, `L := True` in `hi`),
#           collapsing inner `&L`s by idempotence even WITHOUT erasure.
#         * On `Guard{cond, body}`: prunes `Era{}` without touching `body` and
#           propagates surviving label bindings into `body` locally in `rho`.
#     - `opt_go_sound` & `root_simplify_sound`:
#         For ALL types V, ALL terms t, ALL envs rho, and ALL compatible worlds w:
#           `eval_tree(w, simplify(V, t)) == eval_term(w, t)`.
#     - `root_unguarded_erasure_commits_label`:
#         Recovers global label commitment at split-depth 0 (strict, unguarded,
#         DUP-free root spine), explaining why triangular bijections pass tests.
#
#   ACT 2: Constructive Proof of ALL THREE Counterexamples to Global Commit:
#     1. `counterexample_nested_branch`:
#        On `&1{ &0{*, 10}, &0{20, *} }` (XOR relation), global commit from M=0
#        kills valid solution `20` at (M=1, L=0). `simplify` keeps BOTH `10` & `20`.
#     2. `counterexample_nonstrict_dead_code`:
#        On `Ignore{ &0{*, 99}, &0{0, 1} }`, global commit from unused argument
#        drops valid solution `0`. `simplify` preserves `0`.
#     3. `counterexample_same_label_dup_annihilation` + `dup_disjoint_preserves_worlds`:
#        In exact IC, `! &L{x0, x1} = &L{*, v}; x0` annihilates to `*`, whereas
#        collapsing `&L{*, v} -> v` first hallucinates `Val{v}` (`Val{v} != Era{}`).
#        For disjoint `M != L`, `DUP_M` commutes and preserves world semantics!
#
#   ACT 3: Exact Asymptotic Boundary for ALL n : Nat:
#     - Same constraint `parity_term(k, target)` (`x_0 ^ ... ^ x_k == target`):
#       * Unchained / coupled cut of width `k` (e.g. opposite-direction mixing
#         like LSB `* odd` + MSB `>> s` fused, or expander round):
#         `parity_wall_every_prefix_survives` and `parity_wall_exponential_blowup`
#         prove `live_leaves == 2^k` and `opt_splits == 2^{k+1} - 1`: ZERO early
#         label erasure fires across the first `k` bits even WITH the fixed fix!
#       * Chained triangularly (`i <= N`): `triangular_scoped_linear_collapse`
#         proves `opt_splits == n` (1 split/bit) and `live_leaves == 1` for
#         EVERY target bitstring `ts` of arbitrary length `n`!
# ============================================================================


# ----------------------------------------------------------------------------
# 0. Basic Helpers (BitList Worlds, Opt, Nat/Bool Lemmas)
# ----------------------------------------------------------------------------

type BitList is Data:
  BNil{}
  BCons{hd: Bool, tl: BitList}

type Opt<-V: Data> is Data:
  ONone{}
  OSome{val: V}

def pow2(+n: Nat) -> Nat:
  match n:
    case 0n:   1n
    case 1n+p: Nat.add(pow2(p), pow2(p))

def bl_len(xs: BitList) -> Nat:
  match xs:
    case BNil{}:       0n
    case BCons{_, tl}: 1n+bl_len(tl)

def bool_eq(a: Bool, b: Bool) -> Bool:
  Bool.not(Bool.xor(a, b))

def bool_false_ne_true(e: {False{} == True{} : Bool}) -> Empty:
  %e : Bool.pick(Type, _, Empty, Unit)
  Unit{}

def bool_true_ne_false(e: {True{} == False{} : Bool}) -> Empty:
  %e : Bool.pick(Type, _, Unit, Empty)
  Unit{}

def bool_eq_refl(a: Bool) -> {bool_eq(a, a) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}:  {==}

def bool_eq_sound(a: Bool, b: Bool, h: {bool_eq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b h:
    case False{} False{} _: {==}
    case False{} True{}  h: Empty.absurd({False{} == True{} : Bool}, bool_false_ne_true(h))
    case True{}  False{} h: Empty.absurd({True{} == False{} : Bool}, bool_false_ne_true(h))
    case True{}  True{}  _: {==}

def bool_and_fst(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a b h:
    case False{} _ h: h
    case True{}  _ _: {==}

def bool_and_snd(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a b h:
    case False{} b h: Empty.absurd({b == True{} : Bool}, bool_false_ne_true(h))
    case True{}  _ h: h

def bool_and_intro(a: Bool, b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a ha:
    case False{} ha: Empty.absurd({False{} == True{} : Bool}, bool_false_ne_true(ha))
    case True{}  _:  hb

def nat_eq(a: Nat, b: Nat) -> Bool:
  match a b:
    case 0n   0n:   True{}
    case 0n   1n+_: False{}
    case 1n+_ 0n:   False{}
    case 1n+p 1n+q: nat_eq(p, q)

law nat_eq_refl:
  for a: Nat
  {nat_eq(a, a) == True{} : Bool}

def nat_eq_refl(a):
  match a:
    case 0n:   {==}
    case 1n+p: nat_eq_refl(p)

law nat_eq_sound:
  for +a: Nat
  for +b: Nat
  for  h: {nat_eq(a, b) == True{} : Bool}
  {a == b : Nat}

def nat_eq_sound(a, b, h):
  match a b h:
    case 0n   0n   _: {==}
    case 0n   1n+q h: Empty.absurd({0n == 1n+q : Nat}, bool_false_ne_true(h))
    case 1n+p 0n   h: Empty.absurd({1n+p == 0n : Nat}, bool_false_ne_true(h))
    case 1n+p 1n+q h: Equal.cong(Nat, Nat, x => 1n+x, p, q, nat_eq_sound(p, q, h))

law nat_eq_sym_false:
  for a: Nat
  for b: Nat
  for h: {nat_eq(a, b) == False{} : Bool}
  {nat_eq(b, a) == False{} : Bool}

def nat_eq_sym_false(a, b, h):
  match a b h:
    case 0n   0n   h: h
    case 0n   1n+_ _: {==}
    case 1n+_ 0n   _: {==}
    case 1n+p 1n+q h: nat_eq_sym_false(p, q, h)

def nat_is_lt(a: Nat, b: Nat) -> Bool:
  match a b:
    case _    0n:   False{}
    case 0n   1n+_: True{}
    case 1n+p 1n+q: nat_is_lt(p, q)

def nat_max(+a: Nat, +b: Nat) -> Nat:
  match a b:
    case 0n   b:    b
    case 1n+p 0n:   1n+p
    case 1n+p 1n+q: 1n+nat_max(p, q)

law nat_lt_irrefl:
  for n: Nat
  {nat_is_lt(n, n) == False{} : Bool}

def nat_lt_irrefl(n):
  match n:
    case 0n:   {==}
    case 1n+p: nat_lt_irrefl(p)

law nat_lt_succ_self:
  for a: Nat
  {nat_is_lt(a, 1n+a) == True{} : Bool}

def nat_lt_succ_self(a):
  match a:
    case 0n:   {==}
    case 1n+p: nat_lt_succ_self(p)

law nat_lt_succ:
  for a: Nat
  for b: Nat
  for h: {nat_is_lt(a, b) == True{} : Bool}
  {nat_is_lt(a, 1n+b) == True{} : Bool}

def nat_lt_succ(a, b, h):
  match a b h:
    case 0n   0n   _: {==}
    case 0n   1n+_ _: {==}
    case 1n+p 0n   h: Empty.absurd({nat_is_lt(1n+p, 1n) == True{} : Bool}, bool_false_ne_true(h))
    case 1n+p 1n+q h: nat_lt_succ(p, q, h)

law nat_lt_trans_succ:
  for p: Nat
  for k: Nat
  for h: {nat_is_lt(1n+p, k) == True{} : Bool}
  {nat_is_lt(p, k) == True{} : Bool}

def nat_lt_trans_succ(p, k, h):
  match p k h:
    case 0n   0n   h: h
    case 0n   1n+_ _: {==}
    case 1n+q 0n   h: Empty.absurd({nat_is_lt(1n+q, 0n) == True{} : Bool}, bool_false_ne_true(h))
    case 1n+q 1n+r h: nat_lt_trans_succ(q, r, h)

def nat_lt_zero_false(a: Nat) -> {nat_is_lt(a, 0n) == False{} : Bool}:
  match a:
    case 0n:   {==}
    case 1n+_: {==}

def nat_lt_zero_absurd(a: Nat, h: {nat_is_lt(a, 0n) == True{} : Bool}) -> Empty:
  bool_false_ne_true(Equal.trans(Bool, False{}, nat_is_lt(a, 0n), True{},
    Equal.sym(Bool, nat_is_lt(a, 0n), False{}, nat_lt_zero_false(a)), h))

law nat_lt_max_l:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for  h: {nat_is_lt(nat_max(a, b), c) == True{} : Bool}
  {nat_is_lt(a, c) == True{} : Bool}

def nat_lt_max_l(a, b, c, h):
  match a b c h:
    case 0n   b    0n   h: Empty.absurd({False{} == True{} : Bool}, nat_lt_zero_absurd(b, h))
    case 0n   _    1n+_ _: {==}
    case 1n+p 0n   c    h: h
    case 1n+p 1n+q 0n   h: Empty.absurd({False{} == True{} : Bool}, bool_false_ne_true(h))
    case 1n+p 1n+q 1n+r h: nat_lt_max_l(p, q, r, h)

law nat_lt_max_r:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for  h: {nat_is_lt(nat_max(a, b), c) == True{} : Bool}
  {nat_is_lt(b, c) == True{} : Bool}

def nat_lt_max_r(a, b, c, h):
  match a b c h:
    case 0n   b    c    h: h
    case 1n+p 0n   0n   h: Empty.absurd({False{} == True{} : Bool}, bool_false_ne_true(h))
    case 1n+_ 0n   1n+_ _: {==}
    case 1n+p 1n+q 0n   h: Empty.absurd({False{} == True{} : Bool}, bool_false_ne_true(h))
    case 1n+p 1n+q 1n+r h: nat_lt_max_r(p, q, r, h)

law nat_eq_false_of_lt:
  for a: Nat
  for b: Nat
  for h: {nat_is_lt(a, b) == True{} : Bool}
  {nat_eq(b, a) == False{} : Bool}

def nat_eq_false_of_lt(a, b, h):
  match a b h:
    case 0n   0n   h: Empty.absurd({nat_eq(0n, 0n) == False{} : Bool}, bool_false_ne_true(h))
    case 0n   1n+_ _: {==}
    case 1n+p 0n   h: Empty.absurd({nat_eq(0n, 1n+p) == False{} : Bool}, bool_false_ne_true(h))
    case 1n+p 1n+q h: nat_eq_false_of_lt(p, q, h)

law nat_lt_ge_step:
  for j: Nat
  for p: Nat
  for h: {nat_is_lt(j, 1n+p) == False{} : Bool}
  ({nat_eq(p, j) == False{} : Bool} & {nat_is_lt(j, p) == False{} : Bool})

def nat_lt_ge_step(j, p, h):
  match j p h:
    case 0n   0n   h: Empty.absurd({nat_eq(0n, 0n) == False{} : Bool} & {nat_is_lt(0n, 0n) == False{} : Bool}, bool_true_ne_false(h))
    case 0n   1n+r h: Empty.absurd({nat_eq(1n+r, 0n) == False{} : Bool} & {nat_is_lt(0n, 1n+r) == False{} : Bool}, bool_true_ne_false(h))
    case 1n+_ 0n   _: ({==}, {==})
    case 1n+q 1n+r h: nat_lt_ge_step(q, r, h)

law nat_add_zero_r:
  for a: Nat
  {Nat.add(a, 0n) == a : Nat}

def nat_add_zero_r(a):
  match a:
    case 0n:   {==}
    case 1n+p: Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, nat_add_zero_r(p))

law nat_add_succ_r:
  for a: Nat
  for b: Nat
  {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}

def nat_add_succ_r(a, b):
  match a:
    case 0n:   {==}
    case 1n+p: Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+b), 1n+Nat.add(p, b), nat_add_succ_r(p, b))

law nat_add_assoc:
  for a: Nat
  for b: Nat
  for c: Nat
  {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}

def nat_add_assoc(a, b, c):
  match a:
    case 0n:   {==}
    case 1n+p: Equal.cong(Nat, Nat, x => 1n+x,
                 Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)),
                 nat_add_assoc(p, b, c))

def nat_add_congr(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat,
    ea: {a1 == a2 : Nat}, eb: {b1 == b2 : Nat}) -> {Nat.add(a1, b1) == Nat.add(a2, b2) : Nat}:
  Equal.trans(Nat, Nat.add(a1, b1), Nat.add(a2, b1), Nat.add(a2, b2),
    Equal.cong(Nat, Nat, x => Nat.add(x, b1), a1, a2, ea),
    Equal.cong(Nat, Nat, y => Nat.add(a2, y), b1, b2, eb))

def opt_is_some(-V: Data, o: Opt<V>) -> Type:
  match o:
    case ONone{}:  Empty
    case OSome{_}: Unit

def opt_some_ne_none(-V: Data, v: V, e: {OSome{v} == ONone{} : Opt<V>}) -> Empty:
  %e : opt_is_some(V, _)
  Unit{}

def nat_is_zero(n: Nat) -> Type:
  match n:
    case 0n:   Unit
    case 1n+_: Empty

def nat_0_ne_1(e: {0n == 1n : Nat}) -> Empty:
  %e : nat_is_zero(_)
  Unit{}

def opt_nat_get(o: Opt<Nat>) -> Nat:
  match o:
    case ONone{}:  0n
    case OSome{x}: x

def opt_some_val_inj(a: Nat, b: Nat, e: {OSome{a} == OSome{b} : Opt<Nat>}) -> {a == b : Nat}:
  Equal.cong(Opt<Nat>, Nat, o => opt_nat_get(o), OSome{a}, OSome{b}, e)

# Finite world w : BitList assigning Bool to each label lbl : Nat (default False)
def world_get(w: BitList, lbl: Nat) -> Bool:
  match w:
    case BNil{}:       False{}
    case BCons{hd, tl}:
      match lbl:
        case 0n:   hd
        case 1n+p: world_get(tl, p)

def world_set(w: BitList, lbl: Nat, b: Bool) -> BitList:
  match w lbl:
    case BNil{}        0n:   BCons{b, BNil{}}
    case BCons{_, tl}  0n:   BCons{b, tl}
    case BNil{}        1n+p: BCons{False{}, world_set(BNil{}, p, b)}
    case BCons{hd, tl} 1n+p: BCons{hd, world_set(tl, p, b)}

law world_get_set_same:
  for lbl: Nat
  for w: BitList
  for +b: Bool
  {world_get(world_set(w, lbl, b), lbl) == b : Bool}

def world_get_set_same(lbl, w, b):
  match lbl w:
    case 0n   BNil{}:        {==}
    case 0n   BCons{_, _}:   {==}
    case 1n+p BNil{}:        world_get_set_same(p, BNil{}, b)
    case 1n+p BCons{_, tl}:  world_get_set_same(p, tl, b)

law world_get_set_lt:
  for i: Nat
  for k: Nat
  for w: BitList
  for +b: Bool
  for h: {nat_is_lt(i, k) == True{} : Bool}
  {world_get(world_set(w, k, b), i) == world_get(w, i) : Bool}

def world_get_set_lt(i, k, w, b, h):
  match i k w h:
    case 0n   0n   w             h:
      Empty.absurd({world_get(world_set(w, 0n, b), 0n) == world_get(w, 0n) : Bool}, bool_false_ne_true(h))
    case 0n   1n+_ BNil{}        _: {==}
    case 0n   1n+_ BCons{_, _}   _: {==}
    case 1n+p 0n   w             h:
      Empty.absurd({world_get(world_set(w, 0n, b), 1n+p) == world_get(w, 1n+p) : Bool}, bool_false_ne_true(h))
    case 1n+p 1n+q BNil{}        h: world_get_set_lt(p, q, BNil{}, b, h)
    case 1n+p 1n+q BCons{_, tl}  h: world_get_set_lt(p, q, tl, b, h)


# ----------------------------------------------------------------------------
# ACT 1: Exact World Semantics, Path-Scoped Forcing Env, & Soundness
# ----------------------------------------------------------------------------

# DUP-free superposition terms with strict guards and non-strict discards
type SupTerm<-V: Data> is Data:
  Val{v: V}
  Era{}
  Sup{lbl: Nat, lo: SupTerm<V>, hi: SupTerm<V>}
  Guard{cond: SupTerm<V>, body: SupTerm<V>}
  Ignore{dead: SupTerm<V>, keep: SupTerm<V>}

# Exact structural AST height (canonical termination rank)
def term_depth(-V: Data, t: SupTerm<V>) -> Nat:
  match t:
    case Val{_}:            0n
    case Era{}:             0n
    case Ignore{_, keep}:   1n+term_depth(V, keep)
    case Guard{cond, body}: 1n+nat_max(term_depth(V, cond), term_depth(V, body))
    case Sup{_, lo, hi}:    1n+nat_max(term_depth(V, lo), term_depth(V, hi))

# Normalized choice-only decision tree
type SupTree<-V: Data> is Data:
  TVal{v: V}
  TEra{}
  TSup{lbl: Nat, lo: SupTree<V>, hi: SupTree<V>}

def opt_guard(-V: Data, c: Opt<V>, b: Opt<V>) -> Opt<V>:
  match c:
    case ONone{}:   ONone{}
    case OSome{_}:  b

def eval_term(-V: Data, +w: BitList, t: SupTerm<V>) -> Opt<V>:
  match t:
    case Val{v}:             OSome{v}
    case Era{}:              ONone{}
    case Sup{lbl, lo, hi}:   Bool.pick(Opt<V>, world_get(w, lbl), eval_term(V, w, hi), eval_term(V, w, lo))
    case Guard{cond, body}:  opt_guard(V, eval_term(V, w, cond), eval_term(V, w, body))
    case Ignore{_, keep}:    eval_term(V, w, keep)

def eval_tree(-V: Data, +w: BitList, tr: SupTree<V>) -> Opt<V>:
  match tr:
    case TVal{v}:            OSome{v}
    case TEra{}:             ONone{}
    case TSup{lbl, lo, hi}:  Bool.pick(Opt<V>, world_get(w, lbl), eval_tree(V, w, hi), eval_tree(V, w, lo))

# Smart constructor: collapses &L{*, *} -> * while preserving every world
def mk_tsup(-V: Data, lbl: Nat, lo: SupTree<V>, hi: SupTree<V>) -> SupTree<V>:
  match lo hi:
    case TEra{} TEra{}: TEra{}
    case lo     hi:     TSup{lbl, lo, hi}

def eval_mk_tsup_era(-V: Data, b: Bool) -> {ONone{} == Bool.pick(Opt<V>, b, ONone{}, ONone{}) : Opt<V>}:
  match b:
    case False{}: {==}
    case True{}:  {==}

law eval_mk_tsup:
  for -V: Data
  for +w: BitList
  for +lbl: Nat
  for +lo: SupTree<V>
  for +hi: SupTree<V>
  {eval_tree(V, w, mk_tsup(V, lbl, lo, hi)) ==
   Bool.pick(Opt<V>, world_get(w, lbl), eval_tree(V, w, hi), eval_tree(V, w, lo)) : Opt<V>}

def eval_mk_tsup(V, w, lbl, lo, hi):
  match lo hi:
    case TEra{} TEra{}:        eval_mk_tsup_era(V, world_get(w, lbl))
    case TEra{} TVal{_}:       {==}
    case TEra{} TSup{_, _, _}: {==}
    case TVal{_} _:            {==}
    case TSup{_, _, _} _:      {==}

# Path-scoped forcing environment: partial assignment rho : Nat -|-> Bool
type SideOpt is Data:
  Unbound{}
  Bound{side: Bool}

type Env is Data:
  ENil{}
  ECons{lbl: Nat, side: Bool, rest: Env}

def side_pick(eq: Bool, side: Bool, fallback: SideOpt) -> SideOpt:
  match eq:
    case True{}:  Bound{side}
    case False{}: fallback

def env_lookup(rho: Env, +target: Nat) -> SideOpt:
  match rho:
    case ENil{}:                  Unbound{}
    case ECons{lbl, side, rest}:  side_pick(nat_eq(lbl, target), side, env_lookup(rest, target))

# Kripke world compatibility: every (lbl := side) in rho holds in world w
def env_compat_b(rho: Env, +w: BitList) -> Bool:
  match rho:
    case ENil{}:                  True{}
    case ECons{lbl, side, rest}:  Bool.and(bool_eq(world_get(w, lbl), side), env_compat_b(rest, w))

def Compatible(rho: Env, +w: BitList) -> Data:
  {env_compat_b(rho, w) == True{} : Bool}

def compat_cons(+lbl: Nat, +side: Bool, +rest: Env, +w: BitList,
    he: {world_get(w, lbl) == side : Bool}, hc: Compatible(rest, w)) -> Compatible(ECons{lbl, side, rest}, w):
  eb = Equal.trans(Bool, bool_eq(world_get(w, lbl), side), bool_eq(side, side), True{},
         Equal.cong(Bool, Bool, x => bool_eq(x, side), world_get(w, lbl), side, he),
         bool_eq_refl(side))
  bool_and_intro(bool_eq(world_get(w, lbl), side), env_compat_b(rest, w), eb, hc)

def sideopt_get(s: SideOpt) -> Bool:
  match s:
    case Unbound{}: False{}
    case Bound{x}:  x

def sideopt_bound_inj(a: Bool, b: Bool, e: {Bound{a} == Bound{b} : SideOpt}) -> {a == b : Bool}:
  Equal.cong(SideOpt, Bool, s => sideopt_get(s), Bound{a}, Bound{b}, e)

def sideopt_is_unbound(s: SideOpt) -> Type:
  match s:
    case Unbound{}: Unit
    case Bound{_}:  Empty

def sideopt_unbound_ne_bound(b: Bool, e: {Unbound{} == Bound{b} : SideOpt}) -> Empty:
  %e : sideopt_is_unbound(_)
  Unit{}

def env_lookup_sound.step(
  +lbl: Nat, +side: Bool, +rest: Env, +target: Nat, +w: BitList, +eq: Bool, +b: Bool,
  heq: {nat_eq(lbl, target) == eq : Bool},
  hhd: {world_get(w, lbl) == side : Bool},
  hlu: {side_pick(eq, side, env_lookup(rest, target)) == Bound{b} : SideOpt},
  ih: {env_lookup(rest, target) == Bound{b} : SideOpt} -> {world_get(w, target) == b : Bool}
) -> {world_get(w, target) == b : Bool}:
  match eq heq hlu:
    case True{} heq hlu:
      eq_l = nat_eq_sound(lbl, target, heq)
      eq_w = Equal.cong(Nat, Bool, k => world_get(w, k), target, lbl, Equal.sym(Nat, lbl, target, eq_l))
      eq_s = sideopt_bound_inj(side, b, hlu)
      Equal.trans(Bool, world_get(w, target), world_get(w, lbl), b, eq_w,
        Equal.trans(Bool, world_get(w, lbl), side, b, hhd, eq_s))
    case False{} _ hlu:
      ih(hlu)

law env_lookup_sound:
  for +rho: Env
  for +target: Nat
  for +w: BitList
  for +b: Bool
  for +hc: Compatible(rho, w)
  for hl: {env_lookup(rho, target) == Bound{b} : SideOpt}
  {world_get(w, target) == b : Bool}

def env_lookup_sound(rho, target, w, b, hc, hl):
  match rho hc hl:
    case ENil{} _ hl:
      Empty.absurd({world_get(w, target) == b : Bool}, sideopt_unbound_ne_bound(b, hl))
    case ECons{lbl, side, rest} hc hl:
      hhd = bool_eq_sound(world_get(w, lbl), side,
              bool_and_fst(bool_eq(world_get(w, lbl), side), env_compat_b(rest, w), hc))
      htl = bool_and_snd(bool_eq(world_get(w, lbl), side), env_compat_b(rest, w), hc)
      env_lookup_sound.step(lbl, side, rest, target, w, nat_eq(lbl, target), b, {==}, hhd, hl,
        hl_r => env_lookup_sound(rest, target, w, b, htl, hl_r))

# Path-scoped optimizer with lexicographic structural termination on (d, is_bind, ct):
#   d       : structural rank strictly above term_depth(t)
#   is_bind = 0n : optimize term `t` under forcing environment `rho`
#   is_bind = 1n : strictly bind normalized condition tree `ct` onto continuation `t`
def sup_branch_pick(-V: Data, lbl: Nat, lu: SideOpt,
    lo_now: SupTree<V>, hi_now: SupTree<V>, lo_ext: SupTree<V>, hi_ext: SupTree<V>) -> SupTree<V>:
  match lu:
    case Bound{False{}}: lo_now
    case Bound{True{}}:  hi_now
    case Unbound{}:      mk_tsup(V, lbl, lo_ext, hi_ext)

def opt_go(-V: Data, +d: Nat, is_bind: Nat, +ct: SupTree<V>, +t: SupTerm<V>, +rho: Env) -> SupTree<V>:
  match d:
    case 0n: TEra{}
    case 1n+p:
      match is_bind:
        case 0n:
          match t:
            case Val{v}:             TVal{v}
            case Era{}:              TEra{}
            case Ignore{_, keep}:    opt_go(V, p, 0n, TEra{}, keep, rho)
            case Guard{cond, body}:
              opt_go(V, p, 1n, opt_go(V, p, 0n, TEra{}, cond, rho), body, rho)
            case Sup{lbl, lo, hi}:
              sup_branch_pick(V, lbl, env_lookup(rho, lbl),
                opt_go(V, p, 0n, TEra{}, lo, rho),
                opt_go(V, p, 0n, TEra{}, hi, rho),
                opt_go(V, p, 0n, TEra{}, lo, ECons{lbl, False{}, rho}),
                opt_go(V, p, 0n, TEra{}, hi, ECons{lbl, True{},  rho}))
        case 1n:
          match ct:
            case TEra{}:             TEra{}
            case TVal{_}:            opt_go(V, 1n+p, 0n, TEra{}, t, rho)
            case TSup{lbl, lo, hi}:
              sup_branch_pick(V, lbl, env_lookup(rho, lbl),
                opt_go(V, 1n+p, 1n, lo, t, rho),
                opt_go(V, 1n+p, 1n, hi, t, rho),
                opt_go(V, 1n+p, 1n, lo, t, ECons{lbl, False{}, rho}),
                opt_go(V, 1n+p, 1n, hi, t, ECons{lbl, True{},  rho}))
        case 2n+_:                   TEra{}

def opt_go.sup(-V: Data, +p: Nat, +lbl: Nat, +lo: SupTerm<V>, +hi: SupTerm<V>, +rho: Env, lu: SideOpt) -> SupTree<V>:
  sup_branch_pick(V, lbl, lu,
    opt_go(V, p, 0n, TEra{}, lo, rho), opt_go(V, p, 0n, TEra{}, hi, rho),
    opt_go(V, p, 0n, TEra{}, lo, ECons{lbl, False{}, rho}), opt_go(V, p, 0n, TEra{}, hi, ECons{lbl, True{}, rho}))

def opt_go.bind_sup(-V: Data, +p: Nat, +body: SupTerm<V>, +lbl: Nat, +lo: SupTree<V>, +hi: SupTree<V>, +rho: Env, lu: SideOpt) -> SupTree<V>:
  sup_branch_pick(V, lbl, lu,
    opt_go(V, 1n+p, 1n, lo, body, rho), opt_go(V, 1n+p, 1n, hi, body, rho),
    opt_go(V, 1n+p, 1n, lo, body, ECons{lbl, False{}, rho}), opt_go(V, 1n+p, 1n, hi, body, ECons{lbl, True{}, rho}))

def simplify(-V: Data, +t: SupTerm<V>) -> SupTree<V>:
  opt_go(V, 1n+term_depth(V, t), 0n, TEra{}, t, ENil{})

def OptGoal(-V: Data, +w: BitList, is_bind: Nat, +ct: SupTree<V>, +t: SupTerm<V>) -> Opt<V>:
  match is_bind:
    case 0n:   eval_term(V, w, t)
    case 1n:   opt_guard(V, eval_tree(V, w, ct), eval_term(V, w, t))
    case 2n+_: ONone{}

def opt_go_sound.split_bool(
  -V: Data, b: Bool,
  +l1: Opt<V>, +l2: Opt<V>, +r1: Opt<V>, +r2: Opt<V>,
  hl: {b == False{} : Bool} -> {l1 == l2 : Opt<V>},
  hr: {b == True{}  : Bool} -> {r1 == r2 : Opt<V>}
) -> {Bool.pick(Opt<V>, b, r1, l1) == Bool.pick(Opt<V>, b, r2, l2) : Opt<V>}:
  match b:
    case False{}: hl({==})
    case True{}:  hr({==})

def opt_go_sound.sup(
  -V: Data, +p: Nat, +lbl: Nat, +lo: SupTerm<V>, +hi: SupTerm<V>, +rho: Env, +w: BitList,
  +lu: SideOpt, hlu: {env_lookup(rho, lbl) == lu : SideOpt}, +hc: Compatible(rho, w),
  ih_lo: @+r: Env -> @+hr: Compatible(r, w) -> {eval_tree(V, w, opt_go(V, p, 0n, TEra{}, lo, r)) == eval_term(V, w, lo) : Opt<V>},
  ih_hi: @+r: Env -> @+hr: Compatible(r, w) -> {eval_tree(V, w, opt_go(V, p, 0n, TEra{}, hi, r)) == eval_term(V, w, hi) : Opt<V>}
) -> {eval_tree(V, w, sup_branch_pick(V, lbl, lu,
        opt_go(V, p, 0n, TEra{}, lo, rho), opt_go(V, p, 0n, TEra{}, hi, rho),
        opt_go(V, p, 0n, TEra{}, lo, ECons{lbl, False{}, rho}),
        opt_go(V, p, 0n, TEra{}, hi, ECons{lbl, True{},  rho}))) ==
      Bool.pick(Opt<V>, world_get(w, lbl), eval_term(V, w, hi), eval_term(V, w, lo)) : Opt<V>}:
  match lu hlu:
    case Bound{False{}} hlu:
      hw = env_lookup_sound(rho, lbl, w, False{}, hc, hlu)
      p1 = ih_lo(rho, hc)
      p2 = Equal.cong(Bool, Opt<V>, b => Bool.pick(Opt<V>, b, eval_term(V, w, hi), eval_term(V, w, lo)),
             False{}, world_get(w, lbl), Equal.sym(Bool, world_get(w, lbl), False{}, hw))
      Equal.trans(Opt<V>, eval_tree(V, w, opt_go(V, p, 0n, TEra{}, lo, rho)),
        eval_term(V, w, lo),
        Bool.pick(Opt<V>, world_get(w, lbl), eval_term(V, w, hi), eval_term(V, w, lo)), p1, p2)
    case Bound{True{}} hlu:
      hw = env_lookup_sound(rho, lbl, w, True{}, hc, hlu)
      p1 = ih_hi(rho, hc)
      p2 = Equal.cong(Bool, Opt<V>, b => Bool.pick(Opt<V>, b, eval_term(V, w, hi), eval_term(V, w, lo)),
             True{}, world_get(w, lbl), Equal.sym(Bool, world_get(w, lbl), True{}, hw))
      Equal.trans(Opt<V>, eval_tree(V, w, opt_go(V, p, 0n, TEra{}, hi, rho)),
        eval_term(V, w, hi),
        Bool.pick(Opt<V>, world_get(w, lbl), eval_term(V, w, hi), eval_term(V, w, lo)), p1, p2)
    case Unbound{} _:
      +lo_t = opt_go(V, p, 0n, TEra{}, lo, ECons{lbl, False{}, rho})
      +hi_t = opt_go(V, p, 0n, TEra{}, hi, ECons{lbl, True{},  rho})
      e_mk  = eval_mk_tsup(V, w, lbl, lo_t, hi_t)
      e_br  = opt_go_sound.split_bool(V, world_get(w, lbl),
                eval_tree(V, w, lo_t), eval_term(V, w, lo),
                eval_tree(V, w, hi_t), eval_term(V, w, hi),
                ef => ih_lo(ECons{lbl, False{}, rho}, compat_cons(lbl, False{}, rho, w, ef, hc)),
                et => ih_hi(ECons{lbl, True{},  rho}, compat_cons(lbl, True{},  rho, w, et, hc)))
      Equal.trans(Opt<V>,
        eval_tree(V, w, mk_tsup(V, lbl, lo_t, hi_t)),
        Bool.pick(Opt<V>, world_get(w, lbl), eval_tree(V, w, hi_t), eval_tree(V, w, lo_t)),
        Bool.pick(Opt<V>, world_get(w, lbl), eval_term(V, w, hi),   eval_term(V, w, lo)),
        e_mk, e_br)

def opt_guard_pick(-V: Data, b: Bool, +x: Opt<V>, +y: Opt<V>, +z: Opt<V>) ->
  {Bool.pick(Opt<V>, b, opt_guard(V, x, z), opt_guard(V, y, z)) ==
   opt_guard(V, Bool.pick(Opt<V>, b, x, y), z) : Opt<V>}:
  match b:
    case False{}: {==}
    case True{}:  {==}

def opt_go_sound.bind_sup(
  -V: Data, +p: Nat, +body: SupTerm<V>, +lbl: Nat, +lo: SupTree<V>, +hi: SupTree<V>, +rho: Env, +w: BitList,
  +lu: SideOpt, hlu: {env_lookup(rho, lbl) == lu : SideOpt}, +hc: Compatible(rho, w),
  ih_lo: @+r: Env -> @+hr: Compatible(r, w) -> {eval_tree(V, w, opt_go(V, 1n+p, 1n, lo, body, r)) == opt_guard(V, eval_tree(V, w, lo), eval_term(V, w, body)) : Opt<V>},
  ih_hi: @+r: Env -> @+hr: Compatible(r, w) -> {eval_tree(V, w, opt_go(V, 1n+p, 1n, hi, body, r)) == opt_guard(V, eval_tree(V, w, hi), eval_term(V, w, body)) : Opt<V>}
) -> {eval_tree(V, w, sup_branch_pick(V, lbl, lu,
        opt_go(V, 1n+p, 1n, lo, body, rho), opt_go(V, 1n+p, 1n, hi, body, rho),
        opt_go(V, 1n+p, 1n, lo, body, ECons{lbl, False{}, rho}),
        opt_go(V, 1n+p, 1n, hi, body, ECons{lbl, True{},  rho}))) ==
      opt_guard(V, Bool.pick(Opt<V>, world_get(w, lbl), eval_tree(V, w, hi), eval_tree(V, w, lo)), eval_term(V, w, body)) : Opt<V>}:
  match lu hlu:
    case Bound{False{}} hlu:
      hw = env_lookup_sound(rho, lbl, w, False{}, hc, hlu)
      p1 = ih_lo(rho, hc)
      p2 = Equal.cong(Bool, Opt<V>, b => opt_guard(V, Bool.pick(Opt<V>, b, eval_tree(V, w, hi), eval_tree(V, w, lo)), eval_term(V, w, body)),
             False{}, world_get(w, lbl), Equal.sym(Bool, world_get(w, lbl), False{}, hw))
      Equal.trans(Opt<V>, eval_tree(V, w, opt_go(V, 1n+p, 1n, lo, body, rho)),
        opt_guard(V, eval_tree(V, w, lo), eval_term(V, w, body)),
        opt_guard(V, Bool.pick(Opt<V>, world_get(w, lbl), eval_tree(V, w, hi), eval_tree(V, w, lo)), eval_term(V, w, body)),
        p1, p2)
    case Bound{True{}} hlu:
      hw = env_lookup_sound(rho, lbl, w, True{}, hc, hlu)
      p1 = ih_hi(rho, hc)
      p2 = Equal.cong(Bool, Opt<V>, b => opt_guard(V, Bool.pick(Opt<V>, b, eval_tree(V, w, hi), eval_tree(V, w, lo)), eval_term(V, w, body)),
             True{}, world_get(w, lbl), Equal.sym(Bool, world_get(w, lbl), True{}, hw))
      Equal.trans(Opt<V>, eval_tree(V, w, opt_go(V, 1n+p, 1n, hi, body, rho)),
        opt_guard(V, eval_tree(V, w, hi), eval_term(V, w, body)),
        opt_guard(V, Bool.pick(Opt<V>, world_get(w, lbl), eval_tree(V, w, hi), eval_tree(V, w, lo)), eval_term(V, w, body)),
        p1, p2)
    case Unbound{} _:
      +lo_t = opt_go(V, 1n+p, 1n, lo, body, ECons{lbl, False{}, rho})
      +hi_t = opt_go(V, 1n+p, 1n, hi, body, ECons{lbl, True{},  rho})
      e_mk  = eval_mk_tsup(V, w, lbl, lo_t, hi_t)
      e_br  = opt_go_sound.split_bool(V, world_get(w, lbl),
                eval_tree(V, w, lo_t), opt_guard(V, eval_tree(V, w, lo), eval_term(V, w, body)),
                eval_tree(V, w, hi_t), opt_guard(V, eval_tree(V, w, hi), eval_term(V, w, body)),
                ef => ih_lo(ECons{lbl, False{}, rho}, compat_cons(lbl, False{}, rho, w, ef, hc)),
                et => ih_hi(ECons{lbl, True{},  rho}, compat_cons(lbl, True{},  rho, w, et, hc)))
      e_pg  = opt_guard_pick(V, world_get(w, lbl), eval_tree(V, w, hi), eval_tree(V, w, lo), eval_term(V, w, body))
      Equal.trans(Opt<V>,
        eval_tree(V, w, mk_tsup(V, lbl, lo_t, hi_t)),
        Bool.pick(Opt<V>, world_get(w, lbl), eval_tree(V, w, hi_t), eval_tree(V, w, lo_t)),
        opt_guard(V, Bool.pick(Opt<V>, world_get(w, lbl), eval_tree(V, w, hi), eval_tree(V, w, lo)), eval_term(V, w, body)),
        e_mk,
        Equal.trans(Opt<V>,
          Bool.pick(Opt<V>, world_get(w, lbl), eval_tree(V, w, hi_t), eval_tree(V, w, lo_t)),
          Bool.pick(Opt<V>, world_get(w, lbl), opt_guard(V, eval_tree(V, w, hi), eval_term(V, w, body)),
                                               opt_guard(V, eval_tree(V, w, lo), eval_term(V, w, body))),
          opt_guard(V, Bool.pick(Opt<V>, world_get(w, lbl), eval_tree(V, w, hi), eval_tree(V, w, lo)), eval_term(V, w, body)),
          e_br, e_pg))

# UNIVERSAL SOUNDNESS THEOREM (ZERO AXIOMS):
# For every type V, every term t, every forcing env rho, and every compatible world w,
# path-scoped optimization preserves exact world semantics pointwise!
law opt_go_sound:
  for -V: Data
  for +d: Nat
  for +is_bind: Nat
  for +ct: SupTree<V>
  for +t: SupTerm<V>
  for +rho: Env
  for +w: BitList
  for +hd: {nat_is_lt(term_depth(V, t), d) == True{} : Bool}
  for +hc: Compatible(rho, w)
  {eval_tree(V, w, opt_go(V, d, is_bind, ct, t, rho)) == OptGoal(V, w, is_bind, ct, t) : Opt<V>}

def opt_go_sound(V, d, is_bind, ct, t, rho, w, hd, hc):
  match d hd:
    case 0n hd:
      Empty.absurd({ONone{} == OptGoal(V, w, is_bind, ct, t) : Opt<V>}, nat_lt_zero_absurd(term_depth(V, t), hd))
    case 1n+p hd:
      match is_bind:
        case 0n:
          match t hd:
            case Val{_} _: {==}
            case Era{}  _: {==}
            case Ignore{_, keep} hd:
              opt_go_sound(V, p, 0n, TEra{}, keep, rho, w, hd, hc)
            case Guard{cond, body} hd:
              +hc_d   = nat_lt_max_l(term_depth(V, cond), term_depth(V, body), p, hd)
              +hb_d   = nat_lt_max_r(term_depth(V, cond), term_depth(V, body), p, hd)
              +c_tree = opt_go(V, p, 0n, TEra{}, cond, rho)
              e1 = opt_go_sound(V, p, 0n, TEra{}, cond, rho, w, hc_d, hc)
              e2 = opt_go_sound(V, p, 1n, c_tree, body, rho, w, hb_d, hc)
              e3 = Equal.cong(Opt<V>, Opt<V>, o => opt_guard(V, o, eval_term(V, w, body)),
                     eval_tree(V, w, c_tree), eval_term(V, w, cond), e1)
              Equal.trans(Opt<V>,
                eval_tree(V, w, opt_go(V, p, 1n, c_tree, body, rho)),
                opt_guard(V, eval_tree(V, w, c_tree), eval_term(V, w, body)),
                opt_guard(V, eval_term(V, w, cond),   eval_term(V, w, body)),
                e2, e3)
            case Sup{lbl, lo, hi} hd:
              +hlo_d = nat_lt_max_l(term_depth(V, lo), term_depth(V, hi), p, hd)
              +hhi_d = nat_lt_max_r(term_depth(V, lo), term_depth(V, hi), p, hd)
              opt_go_sound.sup(V, p, lbl, lo, hi, rho, w, env_lookup(rho, lbl), {==}, hc,
                r => hr => opt_go_sound(V, p, 0n, TEra{}, lo, r, w, hlo_d, hr),
                r => hr => opt_go_sound(V, p, 0n, TEra{}, hi, r, w, hhi_d, hr))
        case 1n:
          match ct:
            case TEra{}: {==}
            case TVal{_}:
              opt_go_sound(V, 1n+p, 0n, TEra{}, t, rho, w, hd, hc)
            case TSup{lbl, lo, hi}:
              opt_go_sound.bind_sup(V, p, t, lbl, lo, hi, rho, w, env_lookup(rho, lbl), {==}, hc,
                r => hr => opt_go_sound(V, 1n+p, 1n, lo, t, r, w, hd, hr),
                r => hr => opt_go_sound(V, 1n+p, 1n, hi, t, r, w, hd, hr))
        case 2n+_: {==}

# Corollary 1: Root Soundness for EVERY term t and EVERY world w!
law root_simplify_sound:
  for -V: Data
  for +t: SupTerm<V>
  for +w: BitList
  {eval_tree(V, w, simplify(V, t)) == eval_term(V, w, t) : Opt<V>}

def root_simplify_sound(V, t, w):
  opt_go_sound(V, 1n+term_depth(V, t), 0n, TEra{}, t, ENil{}, w, nat_lt_succ_self(term_depth(V, t)), {==})

# Corollary 2: Exact recovery of Fable's global shortcut at split-depth 0!
# When &L{*, ok} sits unguarded on a strict root spine (and L is DUP-free),
# the dead side immediately collapses to TEra{} without touching `body`, and
# `body` runs ONCE with L := True permanently committed in `rho`!
law root_unguarded_erasure_commits_label:
  for -V: Data
  for +L: Nat
  for +ok: V
  for +body: SupTerm<V>
  ({simplify(V, Guard{Sup{L, Era{}, Val{ok}}, body}) ==
    mk_tsup(V, L, TEra{}, opt_go(V, 1n+nat_max(1n, term_depth(V, body)), 0n, TEra{}, body, ECons{L, True{}, ENil{}})) : SupTree<V>} &
   {simplify(V, Guard{Sup{L, Val{ok}, Era{}}, body}) ==
    mk_tsup(V, L, opt_go(V, 1n+nat_max(1n, term_depth(V, body)), 0n, TEra{}, body, ECons{L, False{}, ENil{}}), TEra{}) : SupTree<V>})

def nat_sub_one_succ(p: Nat) -> {p == Nat.sub(1n+p, 1n) : Nat}:
  match p:
    case 0n:   {==}
    case 1n+_: {==}

def nat_max_1_is_succ(m: Nat) -> {nat_max(1n, m) == 1n+Nat.sub(m, 1n) : Nat}:
  match m:
    case 0n:   {==}
    case 1n+p: Equal.cong(Nat, Nat, x => 1n+x, nat_max(0n, p), Nat.sub(1n+p, 1n), nat_sub_one_succ(p))

def root_unguarded_erasure_commits_label.go(
  -V: Data, +L: Nat, +ok: V, +body: SupTerm<V>, +d: Nat,
  hd: {1n+d == nat_max(1n, term_depth(V, body)) : Nat}
) -> ({simplify(V, Guard{Sup{L, Era{}, Val{ok}}, body}) ==
       mk_tsup(V, L, TEra{}, opt_go(V, 1n+nat_max(1n, term_depth(V, body)), 0n, TEra{}, body, ECons{L, True{}, ENil{}})) : SupTree<V>} &
      {simplify(V, Guard{Sup{L, Val{ok}, Era{}}, body}) ==
       mk_tsup(V, L, opt_go(V, 1n+nat_max(1n, term_depth(V, body)), 0n, TEra{}, body, ECons{L, False{}, ENil{}}), TEra{}) : SupTree<V>}):
  %hd : {opt_go(V, 1n+_, 1n, mk_tsup(V, L, opt_go(V, _, 0n, TEra{}, Era{}, ECons{L, False{}, ENil{}}), opt_go(V, _, 0n, TEra{}, Val{ok}, ECons{L, True{}, ENil{}})), body, ENil{}) ==
         mk_tsup(V, L, TEra{}, opt_go(V, 1n+_, 0n, TEra{}, body, ECons{L, True{}, ENil{}})) : SupTree<V>} &
        {opt_go(V, 1n+_, 1n, mk_tsup(V, L, opt_go(V, _, 0n, TEra{}, Val{ok}, ECons{L, False{}, ENil{}}), opt_go(V, _, 0n, TEra{}, Era{}, ECons{L, True{}, ENil{}})), body, ENil{}) ==
         mk_tsup(V, L, opt_go(V, 1n+_, 0n, TEra{}, body, ECons{L, False{}, ENil{}}), TEra{}) : SupTree<V>}
  ({==}, {==})

def root_unguarded_erasure_commits_label(V, L, ok, body):
  root_unguarded_erasure_commits_label.go(V, L, ok, body, Nat.sub(term_depth(V, body), 1n),
    Equal.sym(Nat, nat_max(1n, term_depth(V, body)), 1n+Nat.sub(term_depth(V, body), 1n),
      nat_max_1_is_succ(term_depth(V, body))))


# ----------------------------------------------------------------------------
# ACT 2: ALL THREE Constructive Counterexamples to Naive Global Commitment
# ----------------------------------------------------------------------------

# Explicit model of Fable's naive global rule: scans anywhere in the term,
# records the first `&L{*, _}` (or `&L{_, *}`) into a global table, and
# collapses every `&L` globally across the whole term!
def env_or(a: Env, b: Env) -> Env:
  match a:
    case ENil{}:          b
    case ECons{l, s, r}:  ECons{l, s, r}

def find_global_fact(-V: Data, t: SupTerm<V>) -> Env:
  match t:
    case Val{_}:                      ENil{}
    case Era{}:                       ENil{}
    case Sup{lbl, Era{}, Val{_}}:     ECons{lbl, True{},  ENil{}}
    case Sup{lbl, Val{_}, Era{}}:     ECons{lbl, False{}, ENil{}}
    case Sup{_, lo, hi}:              env_or(find_global_fact(V, lo), find_global_fact(V, hi))
    case Guard{cond, body}:           env_or(find_global_fact(V, cond), find_global_fact(V, body))
    case Ignore{dead, keep}:          env_or(find_global_fact(V, dead), find_global_fact(V, keep))

def global_sup_pick(-V: Data, lbl: Nat, lu: SideOpt, lo_r: SupTerm<V>, hi_r: SupTerm<V>) -> SupTerm<V>:
  match lu:
    case Bound{False{}}: lo_r
    case Bound{True{}}:  hi_r
    case Unbound{}:      Sup{lbl, lo_r, hi_r}

def apply_global_env(-V: Data, +g: Env, t: SupTerm<V>) -> SupTerm<V>:
  match t:
    case Val{v}:            Val{v}
    case Era{}:             Era{}
    case Guard{c, b}:       Guard{apply_global_env(V, g, c), apply_global_env(V, g, b)}
    case Ignore{d, k}:      Ignore{apply_global_env(V, g, d), apply_global_env(V, g, k)}
    case Sup{+lbl, lo, hi}:
      global_sup_pick(V, lbl, env_lookup(g, lbl),
        apply_global_env(V, g, lo), apply_global_env(V, g, hi))

def naive_global_opt(-V: Data, +t: SupTerm<V>) -> SupTerm<V>:
  apply_global_env(V, find_global_fact(V, t), t)

# Counterexample 1: Nested / Guarded Superposition (XOR constraint L0 != L1)
#   t_xor = &1{ &0{*, 10}, &0{20, *} }
# World (L0=False, L1=True) validly produces Some{20}.
# Naive global commits L0 := True from branch L1=False and KILLS Some{20} -> None!
# Scoped `simplify` preserves BOTH Some{10} and Some{20}.
def t_xor() -> SupTerm<Nat>:
  Sup{1n, Sup{0n, Era{}, Val{10n}}, Sup{0n, Val{20n}, Era{}}}

def w_xor_01() -> BitList:
  BCons{True{}, BCons{False{}, BNil{}}}   # L0 = True,  L1 = False -> 10

def w_xor_10() -> BitList:
  BCons{False{}, BCons{True{}, BNil{}}}   # L0 = False, L1 = True  -> 20

law counterexample_nested_branch:
  ({eval_term(Nat, w_xor_10(), t_xor()) == OSome{20n} : Opt<Nat>} &
   {eval_term(Nat, w_xor_10(), naive_global_opt(Nat, t_xor())) == ONone{} : Opt<Nat>} &
   {eval_term(Nat, w_xor_10(), t_xor()) != eval_term(Nat, w_xor_10(), naive_global_opt(Nat, t_xor())) : Opt<Nat>} &
   {eval_tree(Nat, w_xor_01(), simplify(Nat, t_xor())) == OSome{10n} : Opt<Nat>} &
   {eval_tree(Nat, w_xor_10(), simplify(Nat, t_xor())) == OSome{20n} : Opt<Nat>})

def counterexample_nested_branch():
  ({==}, ({==}, (e => opt_some_ne_none(Nat, 20n, e), ({==}, {==}))))

# Counterexample 2: Non-Strict / Discarded Subterm (`(\_. &0{0, 1})(&0{*, 99})`)
# World (L0=False) validly produces Some{0}.
# Naive global sees &0{*, 99} inside the unused argument and turns it into Some{1}!
def t_dead() -> SupTerm<Nat>:
  Ignore{Sup{0n, Era{}, Val{99n}}, Sup{0n, Val{0n}, Val{1n}}}

def w_zero() -> BitList:
  BCons{False{}, BNil{}}

law counterexample_nonstrict_dead_code:
  ({eval_term(Nat, w_zero(), t_dead()) == OSome{0n} : Opt<Nat>} &
   {eval_term(Nat, w_zero(), naive_global_opt(Nat, t_dead())) == OSome{1n} : Opt<Nat>} &
   {eval_term(Nat, w_zero(), t_dead()) != eval_term(Nat, w_zero(), naive_global_opt(Nat, t_dead())) : Opt<Nat>} &
   {eval_tree(Nat, w_zero(), simplify(Nat, t_dead())) == OSome{0n} : Opt<Nat>})

def counterexample_nonstrict_dead_code():
  ({==}, ({==}, (e => nat_0_ne_1(opt_some_val_inj(0n, 1n, e)), {==})))

# Counterexample 3: Interaction Calculus Same-Label `DUP` Annihilation
# Exact HVM DUP-SUP rule:
#   ! &M{x0, x1} = &L{a, b}
#     if M == L -> ANNIHILATE: (a, b)               [extracts BOTH branches; NOT a choice!]
#     if M != L -> COMMUTE:    (&L{a0,b0}, &L{a1,b1}) [preserves entangled choice!]
type TreePair<-V: Data> is Data:
  TPair{fst: SupTree<V>, snd: SupTree<V>}

def tp_fst(-V: Data, p: TreePair<V>) -> SupTree<V>:
  match p:
    case TPair{a, _}: a

def tp_snd(-V: Data, p: TreePair<V>) -> SupTree<V>:
  match p:
    case TPair{_, b}: b

def dup_ic.combine(-V: Data, +L: Nat, pl: TreePair<V>, ph: TreePair<V>) -> TreePair<V>:
  match pl ph:
    case TPair{l0, l1} TPair{h0, h1}:
      TPair{TSup{L, l0, h0}, TSup{L, l1, h1}}

def dup_ic.pick(-V: Data, +L: Nat, same: Bool, lo: SupTree<V>, hi: SupTree<V>, pl: TreePair<V>, ph: TreePair<V>) -> TreePair<V>:
  match same:
    case True{}:  TPair{lo, hi}
    case False{}: dup_ic.combine(V, L, pl, ph)

def dup_ic(-V: Data, +M: Nat, tr: SupTree<V>) -> TreePair<V>:
  match tr:
    case TVal{+v}:          TPair{TVal{v}, TVal{v}}
    case TEra{}:            TPair{TEra{}, TEra{}}
    case TSup{+L, +lo, +hi}:
      dup_ic.pick(V, L, nat_eq(M, L), lo, hi, dup_ic(V, M, lo), dup_ic(V, M, hi))

def tree_is_era(-V: Data, tr: SupTree<V>) -> Type:
  match tr:
    case TEra{}:          Unit
    case TVal{_}:         Empty
    case TSup{_, _, _}:   Empty

def era_ne_tval(-V: Data, v: V, e: {TEra{} == TVal{v} : SupTree<V>}) -> Empty:
  %e : tree_is_era(V, _)
  Unit{}

# If you collapse &L{*, v} -> v BEFORE `! &L{x0, x1}` meets it,
# x0 changes from `*` (TEra) to `v` (TVal{v}): a hallucinated value!
law counterexample_same_label_dup_annihilation:
  for -V: Data
  for +L: Nat
  for +v: V
  ({tp_fst(V, dup_ic(V, L, TSup{L, TEra{}, TVal{v}})) == TEra{} : SupTree<V>} &
   {tp_fst(V, dup_ic(V, L, TVal{v})) == TVal{v} : SupTree<V>} &
   {tp_fst(V, dup_ic(V, L, TSup{L, TEra{}, TVal{v}})) != tp_fst(V, dup_ic(V, L, TVal{v})) : SupTree<V>})

def counterexample_same_label_dup_annihilation(V, L, v):
  e_eq = nat_eq_refl(L)
  +e_ann : {tp_fst(V, dup_ic.pick(V, L, nat_eq(L, L), TEra{}, TVal{v}, TPair{TEra{}, TEra{}}, TPair{TVal{v}, TVal{v}})) == TEra{} : SupTree<V>} =
    Equal.cong(Bool, SupTree<V>,
      b => tp_fst(V, dup_ic.pick(V, L, b, TEra{}, TVal{v}, TPair{TEra{}, TEra{}}, TPair{TVal{v}, TVal{v}})),
      nat_eq(L, L), True{}, e_eq)
  (e_ann, ({==}, e => era_ne_tval(V, v, Equal.trans(SupTree<V>, TEra{},
    tp_fst(V, dup_ic(V, L, TSup{L, TEra{}, TVal{v}})), TVal{v},
    Equal.sym(SupTree<V>, tp_fst(V, dup_ic(V, L, TSup{L, TEra{}, TVal{v}})), TEra{}, e_ann), e))))

# Conversely, when DUP label M is DISJOINT from all choice labels in tr,
# DUP_M commutes cleanly and BOTH outputs preserve exact world semantics!
def disjoint_label_b(-V: Data, +M: Nat, tr: SupTree<V>) -> Bool:
  match tr:
    case TVal{_}:          True{}
    case TEra{}:           True{}
    case TSup{L, lo, hi}:  Bool.and(Bool.not(nat_eq(M, L)), Bool.and(disjoint_label_b(V, M, lo), disjoint_label_b(V, M, hi)))

def DisjointLabel(-V: Data, +M: Nat, tr: SupTree<V>) -> Data:
  {disjoint_label_b(V, M, tr) == True{} : Bool}

def bool_not_true_is_false(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b h:
    case False{} _: {==}
    case True{}  h: Empty.absurd({True{} == False{} : Bool}, bool_false_ne_true(h))

def dup_disjoint_preserves_worlds.pick(
  -V: Data, b: Bool,
  +l0: Opt<V>, +lo: Opt<V>, +h0: Opt<V>, +hi: Opt<V>, +l1: Opt<V>, +h1: Opt<V>,
  e_l0: {l0 == lo : Opt<V>}, e_l1: {l1 == lo : Opt<V>},
  e_h0: {h0 == hi : Opt<V>}, e_h1: {h1 == hi : Opt<V>}
) -> ({Bool.pick(Opt<V>, b, h0, l0) == Bool.pick(Opt<V>, b, hi, lo) : Opt<V>} &
      {Bool.pick(Opt<V>, b, h1, l1) == Bool.pick(Opt<V>, b, hi, lo) : Opt<V>}):
  match b:
    case False{}: (e_l0, e_l1)
    case True{}:  (e_h0, e_h1)

def dup_disjoint_preserves_worlds.join(
  -V: Data, +L: Nat, +pl: TreePair<V>, +ph: TreePair<V>, +w: BitList,
  +lo: SupTree<V>, +hi: SupTree<V>,
  e_l0: {eval_tree(V, w, tp_fst(V, pl)) == eval_tree(V, w, lo) : Opt<V>},
  e_l1: {eval_tree(V, w, tp_snd(V, pl)) == eval_tree(V, w, lo) : Opt<V>},
  e_h0: {eval_tree(V, w, tp_fst(V, ph)) == eval_tree(V, w, hi) : Opt<V>},
  e_h1: {eval_tree(V, w, tp_snd(V, ph)) == eval_tree(V, w, hi) : Opt<V>}
) -> ({eval_tree(V, w, tp_fst(V, dup_ic.combine(V, L, pl, ph))) ==
       Bool.pick(Opt<V>, world_get(w, L), eval_tree(V, w, hi), eval_tree(V, w, lo)) : Opt<V>} &
      {eval_tree(V, w, tp_snd(V, dup_ic.combine(V, L, pl, ph))) ==
       Bool.pick(Opt<V>, world_get(w, L), eval_tree(V, w, hi), eval_tree(V, w, lo)) : Opt<V>}):
  match pl ph e_l0 e_l1 e_h0 e_h1:
    case TPair{l0, l1} TPair{h0, h1} e_l0 e_l1 e_h0 e_h1:
      dup_disjoint_preserves_worlds.pick(V, world_get(w, L),
        eval_tree(V, w, l0), eval_tree(V, w, lo),
        eval_tree(V, w, h0), eval_tree(V, w, hi),
        eval_tree(V, w, l1), eval_tree(V, w, h1),
        e_l0, e_l1, e_h0, e_h1)

def dup_disjoint_preserves_worlds.sup(
  -V: Data, +M: Nat, +L: Nat, +lo: SupTree<V>, +hi: SupTree<V>, +w: BitList,
  +same: Bool, hsame: {nat_eq(M, L) == same : Bool}, hne: {nat_eq(M, L) == False{} : Bool},
  el: ({eval_tree(V, w, tp_fst(V, dup_ic(V, M, lo))) == eval_tree(V, w, lo) : Opt<V>} &
       {eval_tree(V, w, tp_snd(V, dup_ic(V, M, lo))) == eval_tree(V, w, lo) : Opt<V>}),
  eh: ({eval_tree(V, w, tp_fst(V, dup_ic(V, M, hi))) == eval_tree(V, w, hi) : Opt<V>} &
       {eval_tree(V, w, tp_snd(V, dup_ic(V, M, hi))) == eval_tree(V, w, hi) : Opt<V>})
) -> ({eval_tree(V, w, tp_fst(V, dup_ic.pick(V, L, same, lo, hi, dup_ic(V, M, lo), dup_ic(V, M, hi)))) ==
       Bool.pick(Opt<V>, world_get(w, L), eval_tree(V, w, hi), eval_tree(V, w, lo)) : Opt<V>} &
      {eval_tree(V, w, tp_snd(V, dup_ic.pick(V, L, same, lo, hi, dup_ic(V, M, lo), dup_ic(V, M, hi)))) ==
       Bool.pick(Opt<V>, world_get(w, L), eval_tree(V, w, hi), eval_tree(V, w, lo)) : Opt<V>}):
  match same hsame:
    case True{} hsame:
      Empty.absurd(
        {eval_tree(V, w, tp_fst(V, dup_ic.pick(V, L, True{}, lo, hi, dup_ic(V, M, lo), dup_ic(V, M, hi)))) ==
         Bool.pick(Opt<V>, world_get(w, L), eval_tree(V, w, hi), eval_tree(V, w, lo)) : Opt<V>} &
        {eval_tree(V, w, tp_snd(V, dup_ic.pick(V, L, True{}, lo, hi, dup_ic(V, M, lo), dup_ic(V, M, hi)))) ==
         Bool.pick(Opt<V>, world_get(w, L), eval_tree(V, w, hi), eval_tree(V, w, lo)) : Opt<V>},
        bool_false_ne_true(Equal.trans(Bool, False{}, nat_eq(M, L), True{},
          Equal.sym(Bool, nat_eq(M, L), False{}, hne), hsame)))
    case False{} _:
      (e_l0, e_l1) = el
      (e_h0, e_h1) = eh
      dup_disjoint_preserves_worlds.join(V, L,
        dup_ic(V, M, lo), dup_ic(V, M, hi), w, lo, hi, e_l0, e_l1, e_h0, e_h1)

law dup_disjoint_preserves_worlds:
  for -V: Data
  for +M: Nat
  for +tr: SupTree<V>
  for +w: BitList
  for +hd: DisjointLabel(V, M, tr)
  ({eval_tree(V, w, tp_fst(V, dup_ic(V, M, tr))) == eval_tree(V, w, tr) : Opt<V>} &
   {eval_tree(V, w, tp_snd(V, dup_ic(V, M, tr))) == eval_tree(V, w, tr) : Opt<V>})

def dup_disjoint_preserves_worlds(V, M, tr, w, hd):
  match tr hd:
    case TVal{_} _: ({==}, {==})
    case TEra{}  _: ({==}, {==})
    case TSup{L, lo, hi} hd:
      hnot  = bool_and_fst(Bool.not(nat_eq(M, L)), Bool.and(disjoint_label_b(V, M, lo), disjoint_label_b(V, M, hi)), hd)
      +hsub = bool_and_snd(Bool.not(nat_eq(M, L)), Bool.and(disjoint_label_b(V, M, lo), disjoint_label_b(V, M, hi)), hd)
      hne   = bool_not_true_is_false(nat_eq(M, L), hnot)
      hlo   = bool_and_fst(disjoint_label_b(V, M, lo), disjoint_label_b(V, M, hi), hsub)
      hhi   = bool_and_snd(disjoint_label_b(V, M, lo), disjoint_label_b(V, M, hi), hsub)
      dup_disjoint_preserves_worlds.sup(V, M, L, lo, hi, w, nat_eq(M, L), {==}, hne,
        dup_disjoint_preserves_worlds(V, M, lo, w, hlo),
        dup_disjoint_preserves_worlds(V, M, hi, w, hhi))


# ----------------------------------------------------------------------------
# ACT 3: Asymptotic Separation for ALL n : Nat:
#         Coupled-Bit Exponential Wall vs. Triangular (i <= N) Linear Collapse
# ----------------------------------------------------------------------------

# Exact branch-split counter of `opt_go` (counts every Unbound Sup split!)
def split_sup_pick(lu: SideOpt, s_lo_now: Nat, s_hi_now: Nat, s_lo_ext: Nat, s_hi_ext: Nat) -> Nat:
  match lu:
    case Bound{False{}}: s_lo_now
    case Bound{True{}}:  s_hi_now
    case Unbound{}:      1n+Nat.add(s_lo_ext, s_hi_ext)

def split_bind_pick(lu: SideOpt, s_lo_now: Nat, s_hi_now: Nat, s_lo_ext: Nat, s_hi_ext: Nat) -> Nat:
  match lu:
    case Bound{False{}}: s_lo_now
    case Bound{True{}}:  s_hi_now
    case Unbound{}:      Nat.add(s_lo_ext, s_hi_ext)

def opt_splits(-V: Data, +d: Nat, is_bind: Nat, +ct: SupTree<V>, +t: SupTerm<V>, +rho: Env) -> Nat:
  match d:
    case 0n: 0n
    case 1n+p:
      match is_bind:
        case 0n:
          match t:
            case Val{_}:             0n
            case Era{}:              0n
            case Ignore{_, keep}:    opt_splits(V, p, 0n, TEra{}, keep, rho)
            case Guard{cond, body}:
              Nat.add(
                opt_splits(V, p, 0n, TEra{}, cond, rho),
                opt_splits(V, p, 1n, opt_go(V, p, 0n, TEra{}, cond, rho), body, rho))
            case Sup{lbl, lo, hi}:
              split_sup_pick(env_lookup(rho, lbl),
                opt_splits(V, p, 0n, TEra{}, lo, rho),
                opt_splits(V, p, 0n, TEra{}, hi, rho),
                opt_splits(V, p, 0n, TEra{}, lo, ECons{lbl, False{}, rho}),
                opt_splits(V, p, 0n, TEra{}, hi, ECons{lbl, True{},  rho}))
        case 1n:
          match ct:
            case TEra{}:             0n
            case TVal{_}:            opt_splits(V, 1n+p, 0n, TEra{}, t, rho)
            case TSup{lbl, lo, hi}:
              split_bind_pick(env_lookup(rho, lbl),
                opt_splits(V, 1n+p, 1n, lo, t, rho),
                opt_splits(V, 1n+p, 1n, hi, t, rho),
                opt_splits(V, 1n+p, 1n, lo, t, ECons{lbl, False{}, rho}),
                opt_splits(V, 1n+p, 1n, hi, t, ECons{lbl, True{},  rho}))
        case 2n+_:                   0n

def opt_splits.sup(-V: Data, +p: Nat, +lbl: Nat, +lo: SupTerm<V>, +hi: SupTerm<V>, +rho: Env, lu: SideOpt) -> Nat:
  split_sup_pick(lu,
    opt_splits(V, p, 0n, TEra{}, lo, rho), opt_splits(V, p, 0n, TEra{}, hi, rho),
    opt_splits(V, p, 0n, TEra{}, lo, ECons{lbl, False{}, rho}), opt_splits(V, p, 0n, TEra{}, hi, ECons{lbl, True{}, rho}))

def opt_splits.bind_sup(-V: Data, +p: Nat, +body: SupTerm<V>, +lbl: Nat, +lo: SupTree<V>, +hi: SupTree<V>, +rho: Env, lu: SideOpt) -> Nat:
  split_bind_pick(lu,
    opt_splits(V, 1n+p, 1n, lo, body, rho), opt_splits(V, 1n+p, 1n, hi, body, rho),
    opt_splits(V, 1n+p, 1n, lo, body, ECons{lbl, False{}, rho}), opt_splits(V, 1n+p, 1n, hi, body, ECons{lbl, True{}, rho}))

def simplify_splits(-V: Data, +t: SupTerm<V>) -> Nat:
  opt_splits(V, 1n+term_depth(V, t), 0n, TEra{}, t, ENil{})

def live_leaves(-V: Data, tr: SupTree<V>) -> Nat:
  match tr:
    case TVal{_}:         1n
    case TEra{}:          0n
    case TSup{_, lo, hi}: Nat.add(live_leaves(V, lo), live_leaves(V, hi))

law live_leaves_mk_tsup:
  for -V: Data
  for +lbl: Nat
  for +lo: SupTree<V>
  for +hi: SupTree<V>
  {live_leaves(V, mk_tsup(V, lbl, lo, hi)) == Nat.add(live_leaves(V, lo), live_leaves(V, hi)) : Nat}

def live_leaves_mk_tsup(V, lbl, lo, hi):
  match lo hi:
    case TEra{} TEra{}:        {==}
    case TEra{} TVal{_}:       {==}
    case TEra{} TSup{_, _, _}: {==}
    case TVal{_} _:            {==}
    case TSup{_, _, _} _:      {==}

# Single (k+1)-bit parity check: x_0 ^ x_1 ^ ... ^ x_k == target
def bit_ok(a: Bool, b: Bool) -> SupTerm<Unit>:
  Bool.pick(SupTerm<Unit>, bool_eq(a, b), Val{Unit{}}, Era{})

def parity_term(+k: Nat, +target: Bool) -> SupTerm<Unit>:
  match k:
    case 0n:
      Sup{0n, bit_ok(False{}, target), bit_ok(True{}, target)}
    case 1n+p:
      Sup{1n+p, parity_term(p, target), parity_term(p, Bool.not(target))}

def nat_max_self(+n: Nat) -> {nat_max(n, n) == n : Nat}:
  match n:
    case 0n:   {==}
    case 1n+p: Equal.cong(Nat, Nat, x => 1n+x, nat_max(p, p), p, nat_max_self(p))

def bit_ok_depth(a: Bool, b: Bool) -> {term_depth(Unit, bit_ok(a, b)) == 0n : Nat}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}:  {==}
    case True{}  False{}: {==}
    case True{}  True{}:  {==}

law parity_term_depth:
  for +k: Nat
  for +target: Bool
  {term_depth(Unit, parity_term(k, target)) == 1n+k : Nat}

def parity_term_depth(k, target):
  match k:
    case 0n:
      e1 = Equal.cong(Nat, Nat, x => 1n+nat_max(x, term_depth(Unit, bit_ok(True{}, target))),
             term_depth(Unit, bit_ok(False{}, target)), 0n, bit_ok_depth(False{}, target))
      e2 = Equal.cong(Nat, Nat, y => 1n+nat_max(0n, y),
             term_depth(Unit, bit_ok(True{}, target)), 0n, bit_ok_depth(True{}, target))
      Equal.trans(Nat,
        1n+nat_max(term_depth(Unit, bit_ok(False{}, target)), term_depth(Unit, bit_ok(True{}, target))),
        1n+nat_max(0n, term_depth(Unit, bit_ok(True{}, target))), 1n, e1, e2)
    case 1n+p:
      e_lo = parity_term_depth(p, target)
      e_hi = parity_term_depth(p, Bool.not(target))
      e1   = Equal.cong(Nat, Nat, x => 1n+nat_max(x, term_depth(Unit, parity_term(p, Bool.not(target)))),
               term_depth(Unit, parity_term(p, target)), 1n+p, e_lo)
      e2   = Equal.cong(Nat, Nat, y => 1n+nat_max(1n+p, y),
               term_depth(Unit, parity_term(p, Bool.not(target))), 1n+p, e_hi)
      e3   = Equal.cong(Nat, Nat, z => 1n+z, nat_max(1n+p, 1n+p), 1n+p, nat_max_self(1n+p))
      Equal.trans(Nat,
        1n+nat_max(term_depth(Unit, parity_term(p, target)), term_depth(Unit, parity_term(p, Bool.not(target)))),
        1n+nat_max(1n+p, 1n+p), 2n+p,
        Equal.trans(Nat,
          1n+nat_max(term_depth(Unit, parity_term(p, target)), term_depth(Unit, parity_term(p, Bool.not(target)))),
          1n+nat_max(1n+p, term_depth(Unit, parity_term(p, Bool.not(target)))),
          1n+nat_max(1n+p, 1n+p), e1, e2),
        e3)

def prefix_xor(+w: BitList, +k: Nat) -> Bool:
  match k:
    case 0n:   world_get(w, 0n)
    case 1n+p: Bool.xor(prefix_xor(w, p), world_get(w, 1n+p))

law eval_bit_ok:
  for a: Bool
  for b: Bool
  for w: BitList
  {eval_term(Unit, w, bit_ok(a, b)) ==
   Bool.pick(Opt<Unit>, bool_eq(a, b), OSome{Unit{}}, ONone{}) : Opt<Unit>}

def eval_bit_ok(a, b, w):
  match a b:
    case False{} False{}: {==}
    case False{} True{}:  {==}
    case True{}  False{}: {==}
    case True{}  True{}:  {==}

law bool_eq_xor_r:
  for a: Bool
  for b: Bool
  for t: Bool
  {Bool.pick(Opt<Unit>, b,
     Bool.pick(Opt<Unit>, bool_eq(a, Bool.not(t)), OSome{Unit{}}, ONone{}),
     Bool.pick(Opt<Unit>, bool_eq(a, t),           OSome{Unit{}}, ONone{})) ==
   Bool.pick(Opt<Unit>, bool_eq(Bool.xor(a, b), t), OSome{Unit{}}, ONone{}) : Opt<Unit>}

def bool_eq_xor_r(a, b, t):
  match a b t:
    case False{} False{} False{}: {==}
    case False{} False{} True{}:  {==}
    case False{} True{}  False{}: {==}
    case False{} True{}  True{}:  {==}
    case True{}  False{} False{}: {==}
    case True{}  False{} True{}:  {==}
    case True{}  True{}  False{}: {==}
    case True{}  True{}  True{}:  {==}

def eval_parity_term.step(+b: Bool, +l1: Opt<Unit>, +l2: Opt<Unit>, +r1: Opt<Unit>, +r2: Opt<Unit>,
    el: {l1 == l2 : Opt<Unit>}, er: {r1 == r2 : Opt<Unit>}) ->
    {Bool.pick(Opt<Unit>, b, r1, l1) == Bool.pick(Opt<Unit>, b, r2, l2) : Opt<Unit>}:
  match b:
    case False{}: el
    case True{}:  er

def eval_parity_term.base_pick(b: Bool, t: Bool) ->
  {Bool.pick(Opt<Unit>, b,
     Bool.pick(Opt<Unit>, bool_eq(True{}, t),  OSome{Unit{}}, ONone{}),
     Bool.pick(Opt<Unit>, bool_eq(False{}, t), OSome{Unit{}}, ONone{})) ==
   Bool.pick(Opt<Unit>, bool_eq(b, t), OSome{Unit{}}, ONone{}) : Opt<Unit>}:
  match b t:
    case False{} False{}: {==}
    case False{} True{}:  {==}
    case True{}  False{}: {==}
    case True{}  True{}:  {==}

law eval_parity_term:
  for +k: Nat
  for +target: Bool
  for +w: BitList
  {eval_term(Unit, w, parity_term(k, target)) ==
   Bool.pick(Opt<Unit>, bool_eq(prefix_xor(w, k), target), OSome{Unit{}}, ONone{}) : Opt<Unit>}

def eval_parity_term(k, target, w):
  match k:
    case 0n:
      e0 = eval_parity_term.step(world_get(w, 0n),
             eval_term(Unit, w, bit_ok(False{}, target)),
             Bool.pick(Opt<Unit>, bool_eq(False{}, target), OSome{Unit{}}, ONone{}),
             eval_term(Unit, w, bit_ok(True{}, target)),
             Bool.pick(Opt<Unit>, bool_eq(True{}, target), OSome{Unit{}}, ONone{}),
             eval_bit_ok(False{}, target, w), eval_bit_ok(True{}, target, w))
      e1 = eval_parity_term.base_pick(world_get(w, 0n), target)
      Equal.trans(Opt<Unit>,
        eval_term(Unit, w, parity_term(0n, target)),
        Bool.pick(Opt<Unit>, world_get(w, 0n),
          Bool.pick(Opt<Unit>, bool_eq(True{}, target),  OSome{Unit{}}, ONone{}),
          Bool.pick(Opt<Unit>, bool_eq(False{}, target), OSome{Unit{}}, ONone{})),
        Bool.pick(Opt<Unit>, bool_eq(world_get(w, 0n), target), OSome{Unit{}}, ONone{}),
        e0, e1)
    case 1n+p:
      e_lo = eval_parity_term(p, target, w)
      e_hi = eval_parity_term(p, Bool.not(target), w)
      e_sp = eval_parity_term.step(world_get(w, 1n+p),
               eval_term(Unit, w, parity_term(p, target)),
               Bool.pick(Opt<Unit>, bool_eq(prefix_xor(w, p), target), OSome{Unit{}}, ONone{}),
               eval_term(Unit, w, parity_term(p, Bool.not(target))),
               Bool.pick(Opt<Unit>, bool_eq(prefix_xor(w, p), Bool.not(target)), OSome{Unit{}}, ONone{}),
               e_lo, e_hi)
      Equal.trans(Opt<Unit>,
        eval_term(Unit, w, parity_term(1n+p, target)),
        Bool.pick(Opt<Unit>, world_get(w, 1n+p),
          Bool.pick(Opt<Unit>, bool_eq(prefix_xor(w, p), Bool.not(target)), OSome{Unit{}}, ONone{}),
          Bool.pick(Opt<Unit>, bool_eq(prefix_xor(w, p), target),           OSome{Unit{}}, ONone{})),
        Bool.pick(Opt<Unit>, bool_eq(Bool.xor(prefix_xor(w, p), world_get(w, 1n+p)), target), OSome{Unit{}}, ONone{}),
        e_sp, bool_eq_xor_r(prefix_xor(w, p), world_get(w, 1n+p), target))

# --- PART 3A: Coupled-Bit Exponential Wall (ALL k : Nat, ALL targets) ---

law prefix_xor_set_gt:
  for +j: Nat
  for +k: Nat
  for +w: BitList
  for +b: Bool
  for +h: {nat_is_lt(j, k) == True{} : Bool}
  {prefix_xor(world_set(w, k, b), j) == prefix_xor(w, j) : Bool}

def prefix_xor_set_gt(j, k, w, b, h):
  match j h:
    case 0n h: world_get_set_lt(0n, k, w, b, h)
    case 1n+p h:
      e_p = prefix_xor_set_gt(p, k, w, b, nat_lt_trans_succ(p, k, h))
      e_c = world_get_set_lt(1n+p, k, w, b, h)
      e1  = Equal.cong(Bool, Bool, x => Bool.xor(x, world_get(world_set(w, k, b), 1n+p)),
              prefix_xor(world_set(w, k, b), p), prefix_xor(w, p), e_p)
      e2  = Equal.cong(Bool, Bool, y => Bool.xor(prefix_xor(w, p), y),
              world_get(world_set(w, k, b), 1n+p), world_get(w, 1n+p), e_c)
      Equal.trans(Bool,
        Bool.xor(prefix_xor(world_set(w, k, b), p), world_get(world_set(w, k, b), 1n+p)),
        Bool.xor(prefix_xor(w, p), world_get(world_set(w, k, b), 1n+p)),
        Bool.xor(prefix_xor(w, p), world_get(w, 1n+p)), e1, e2)

law bool_xor_self_cancel:
  for a: Bool
  for t: Bool
  {bool_eq(Bool.xor(a, Bool.xor(a, t)), t) == True{} : Bool}

def bool_xor_self_cancel(a, t):
  match a t:
    case False{} False{}: {==}
    case False{} True{}:  {==}
    case True{}  False{}: {==}
    case True{}  True{}:  {==}

def parity_wall_bool_eq_refl(t: Bool) ->
  {Bool.pick(Opt<Unit>, bool_eq(t, t), OSome{Unit{}}, ONone{}) == OSome{Unit{}} : Opt<Unit>}:
  match t:
    case False{}: {==}
    case True{}:  {==}

# THEOREM 3A.1: For EVERY k, EVERY target t, and EVERY prefix world w on bits 0..k-1,
# there exists a value b_k for bit k making parity_term(k, t) SUCCEED (Some{Unit{}}).
# Hence NO partial assignment of bits 0..k-1 is ever dead!
law parity_wall_every_prefix_survives:
  for +k: Nat
  for +target: Bool
  for +w: BitList
  exs bk: Bool
  {eval_term(Unit, world_set(w, k, bk), parity_term(k, target)) == OSome{Unit{}} : Opt<Unit>}

def parity_wall_every_prefix_survives(k, target, w):
  match k:
    case 0n:
      +w1 = world_set(w, 0n, target)
      e1  = eval_parity_term(0n, target, w1)
      e2  = Equal.cong(Bool, Opt<Unit>, x => Bool.pick(Opt<Unit>, bool_eq(x, target), OSome{Unit{}}, ONone{}),
              world_get(w1, 0n), target, world_get_set_same(0n, w, target))
      e3  = parity_wall_bool_eq_refl(target)
      (target, Equal.trans(Opt<Unit>,
        eval_term(Unit, w1, parity_term(0n, target)),
        Bool.pick(Opt<Unit>, bool_eq(world_get(w1, 0n), target), OSome{Unit{}}, ONone{}),
        OSome{Unit{}}, e1, Equal.trans(Opt<Unit>,
          Bool.pick(Opt<Unit>, bool_eq(world_get(w1, 0n), target), OSome{Unit{}}, ONone{}),
          Bool.pick(Opt<Unit>, bool_eq(target, target), OSome{Unit{}}, ONone{}),
          OSome{Unit{}}, e2, e3)))
    case 1n+p:
      +pre = prefix_xor(w, p)
      +bk  = Bool.xor(pre, target)
      +w1  = world_set(w, 1n+p, bk)
      e1   = eval_parity_term(1n+p, target, w1)
      ep   = prefix_xor_set_gt(p, 1n+p, w, bk, nat_lt_succ_self(p))
      ec   = world_get_set_same(1n+p, w, bk)
      ex1  = Equal.cong(Bool, Bool, x => Bool.xor(x, world_get(w1, 1n+p)), prefix_xor(w1, p), pre, ep)
      ex2  = Equal.cong(Bool, Bool, y => Bool.xor(pre, y), world_get(w1, 1n+p), bk, ec)
      ex   = Equal.trans(Bool, Bool.xor(prefix_xor(w1, p), world_get(w1, 1n+p)),
               Bool.xor(pre, world_get(w1, 1n+p)), Bool.xor(pre, bk), ex1, ex2)
      e_eq = Equal.trans(Bool,
               bool_eq(Bool.xor(prefix_xor(w1, p), world_get(w1, 1n+p)), target),
               bool_eq(Bool.xor(pre, bk), target),
               True{},
               Equal.cong(Bool, Bool, z => bool_eq(z, target),
                 Bool.xor(prefix_xor(w1, p), world_get(w1, 1n+p)), Bool.xor(pre, bk), ex),
               bool_xor_self_cancel(pre, target))
      e_pk = Equal.cong(Bool, Opt<Unit>, c => Bool.pick(Opt<Unit>, c, OSome{Unit{}}, ONone{}),
               bool_eq(Bool.xor(prefix_xor(w1, p), world_get(w1, 1n+p)), target), True{}, e_eq)
      (bk, Equal.trans(Opt<Unit>,
        eval_term(Unit, w1, parity_term(1n+p, target)),
        Bool.pick(Opt<Unit>, bool_eq(Bool.xor(prefix_xor(w1, p), world_get(w1, 1n+p)), target), OSome{Unit{}}, ONone{}),
        OSome{Unit{}}, e1, e_pk))

# Data-copyable predicate: every label bound in `rho` is strictly > k
def all_above_b(rho: Env, +k: Nat) -> Bool:
  match rho:
    case ENil{}:               True{}
    case ECons{lbl, _, rest}:  Bool.and(nat_is_lt(k, lbl), all_above_b(rest, k))

def AllAbove(rho: Env, +k: Nat) -> Data:
  {all_above_b(rho, k) == True{} : Bool}

law all_above_down:
  for +rho: Env
  for +p: Nat
  for +h: AllAbove(rho, 1n+p)
  AllAbove(rho, p)

def all_above_down(rho, p, h):
  match rho h:
    case ENil{} _: {==}
    case ECons{lbl, _, rest} h:
      hl = bool_and_fst(nat_is_lt(1n+p, lbl), all_above_b(rest, 1n+p), h)
      hr = bool_and_snd(nat_is_lt(1n+p, lbl), all_above_b(rest, 1n+p), h)
      bool_and_intro(nat_is_lt(p, lbl), all_above_b(rest, p),
        nat_lt_trans_succ(p, lbl, hl), all_above_down(rest, p, hr))

def env_lookup_unbound_of_above.step(+lbl: Nat, +side: Bool, +rest: Env, +k: Nat,
    +eq: Bool, heq: {nat_eq(lbl, k) == eq : Bool}, hlt: {nat_is_lt(k, lbl) == True{} : Bool},
    hrest: {env_lookup(rest, k) == Unbound{} : SideOpt}) ->
    {side_pick(eq, side, env_lookup(rest, k)) == Unbound{} : SideOpt}:
  match eq heq:
    case True{} heq:
      hf = nat_eq_false_of_lt(k, lbl, hlt)
      Empty.absurd({Bound{side} == Unbound{} : SideOpt},
        bool_false_ne_true(Equal.trans(Bool, False{}, nat_eq(lbl, k), True{},
          Equal.sym(Bool, nat_eq(lbl, k), False{}, hf), heq)))
    case False{} _: hrest

law env_lookup_unbound_of_above:
  for +rho: Env
  for +k: Nat
  for +h: AllAbove(rho, k)
  {env_lookup(rho, k) == Unbound{} : SideOpt}

def env_lookup_unbound_of_above(rho, k, h):
  match rho h:
    case ENil{} _: {==}
    case ECons{lbl, side, rest} h:
      hlt   = bool_and_fst(nat_is_lt(k, lbl), all_above_b(rest, k), h)
      hrest = bool_and_snd(nat_is_lt(k, lbl), all_above_b(rest, k), h)
      env_lookup_unbound_of_above.step(lbl, side, rest, k, nat_eq(lbl, k), {==}, hlt,
        env_lookup_unbound_of_above(rest, k, hrest))

def split_sum_double(+s1: Nat, +s2: Nat, +p: Nat,
    e1: {Nat.add(s1, 1n) == p : Nat}, e2: {Nat.add(s2, 1n) == p : Nat}) ->
    {Nat.add(1n+Nat.add(s1, s2), 1n) == Nat.add(p, p) : Nat}:
  step1 : {Nat.add(1n+Nat.add(s1, s2), 1n) == 1n+Nat.add(s1, Nat.add(s2, 1n)) : Nat} =
    Equal.cong(Nat, Nat, x => 1n+x,
      Nat.add(Nat.add(s1, s2), 1n), Nat.add(s1, Nat.add(s2, 1n)),
      nat_add_assoc(s1, s2, 1n))
  step2 : {1n+Nat.add(s1, Nat.add(s2, 1n)) == Nat.add(Nat.add(s1, 1n), Nat.add(s2, 1n)) : Nat} =
    Equal.trans(Nat,
      1n+Nat.add(s1, Nat.add(s2, 1n)),
      Nat.add(s1, 1n+Nat.add(s2, 1n)),
      Nat.add(Nat.add(s1, 1n), Nat.add(s2, 1n)),
      Equal.sym(Nat, Nat.add(s1, 1n+Nat.add(s2, 1n)), 1n+Nat.add(s1, Nat.add(s2, 1n)),
        nat_add_succ_r(s1, Nat.add(s2, 1n))),
      Equal.sym(Nat, Nat.add(Nat.add(s1, 1n), Nat.add(s2, 1n)), Nat.add(s1, 1n+Nat.add(s2, 1n)),
        nat_add_assoc(s1, 1n, Nat.add(s2, 1n))))
  Equal.trans(Nat,
    Nat.add(1n+Nat.add(s1, s2), 1n),
    Nat.add(Nat.add(s1, 1n), Nat.add(s2, 1n)),
    Nat.add(p, p),
    Equal.trans(Nat,
      Nat.add(1n+Nat.add(s1, s2), 1n),
      1n+Nat.add(s1, Nat.add(s2, 1n)),
      Nat.add(Nat.add(s1, 1n), Nat.add(s2, 1n)),
      step1, step2),
    nat_add_congr(Nat.add(s1, 1n), p, Nat.add(s2, 1n), p, e1, e2))

def parity_wall_exp_base_env(+q: Nat, target: Bool, +rho: Env) ->
  ({live_leaves(Unit, mk_tsup(Unit, 0n,
       opt_go(Unit, 1n+q, 0n, TEra{}, bit_ok(False{}, target), ECons{0n, False{}, rho}),
       opt_go(Unit, 1n+q, 0n, TEra{}, bit_ok(True{},  target), ECons{0n, True{},  rho}))) == 1n : Nat} &
   {Nat.add(1n+Nat.add(
       opt_splits(Unit, 1n+q, 0n, TEra{}, bit_ok(False{}, target), ECons{0n, False{}, rho}),
       opt_splits(Unit, 1n+q, 0n, TEra{}, bit_ok(True{},  target), ECons{0n, True{},  rho})), 1n) == 2n : Nat}):
  match target:
    case False{}: ({==}, {==})
    case True{}:  ({==}, {==})

def parity_wall_exp_go.base_fin(
  +q: Nat, +target: Bool, +rho: Env,
  +eu: {env_lookup(rho, 0n) == Unbound{} : SideOpt},
  eb: ({live_leaves(Unit, mk_tsup(Unit, 0n,
          opt_go(Unit, 1n+q, 0n, TEra{}, bit_ok(False{}, target), ECons{0n, False{}, rho}),
          opt_go(Unit, 1n+q, 0n, TEra{}, bit_ok(True{},  target), ECons{0n, True{},  rho}))) == 1n : Nat} &
       {Nat.add(1n+Nat.add(
          opt_splits(Unit, 1n+q, 0n, TEra{}, bit_ok(False{}, target), ECons{0n, False{}, rho}),
          opt_splits(Unit, 1n+q, 0n, TEra{}, bit_ok(True{},  target), ECons{0n, True{},  rho})), 1n) == 2n : Nat})
) -> ({live_leaves(Unit, opt_go(Unit, 2n+q, 0n, TEra{}, parity_term(0n, target), rho)) == 1n : Nat} &
      {Nat.add(opt_splits(Unit, 2n+q, 0n, TEra{}, parity_term(0n, target), rho), 1n) == 2n : Nat}):
  (el, es) = eb
  e_live = Equal.trans(Nat,
    live_leaves(Unit, opt_go.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, env_lookup(rho, 0n))),
    live_leaves(Unit, opt_go.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, Unbound{})),
    1n,
    Equal.cong(SideOpt, Nat, lu => live_leaves(Unit, opt_go.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, lu)),
      env_lookup(rho, 0n), Unbound{}, eu),
    el)
  e_spl = Equal.trans(Nat,
    Nat.add(opt_splits.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, env_lookup(rho, 0n)), 1n),
    Nat.add(opt_splits.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, Unbound{}), 1n),
    2n,
    Equal.cong(SideOpt, Nat, lu => Nat.add(opt_splits.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, lu), 1n),
      env_lookup(rho, 0n), Unbound{}, eu),
    es)
  (e_live, e_spl)

def parity_wall_exp_go.step_fin(
  +p: Nat, +d_sub: Nat, +target: Bool, +rho: Env,
  +eu: {env_lookup(rho, 1n+p) == Unbound{} : SideOpt},
  ih_lo: ({live_leaves(Unit, opt_go(Unit, d_sub, 0n, TEra{}, parity_term(p, target), ECons{1n+p, False{}, rho})) == pow2(p) : Nat} &
          {Nat.add(opt_splits(Unit, d_sub, 0n, TEra{}, parity_term(p, target), ECons{1n+p, False{}, rho}), 1n) == pow2(1n+p) : Nat}),
  ih_hi: ({live_leaves(Unit, opt_go(Unit, d_sub, 0n, TEra{}, parity_term(p, Bool.not(target)), ECons{1n+p, True{}, rho})) == pow2(p) : Nat} &
          {Nat.add(opt_splits(Unit, d_sub, 0n, TEra{}, parity_term(p, Bool.not(target)), ECons{1n+p, True{}, rho}), 1n) == pow2(1n+p) : Nat})
) -> ({live_leaves(Unit, opt_go(Unit, 1n+d_sub, 0n, TEra{}, parity_term(1n+p, target), rho)) == pow2(1n+p) : Nat} &
      {Nat.add(opt_splits(Unit, 1n+d_sub, 0n, TEra{}, parity_term(1n+p, target), rho), 1n) == pow2(2n+p) : Nat}):
  (el_lo, es_lo) = ih_lo
  (el_hi, es_hi) = ih_hi
  +t_lo = opt_go(Unit, d_sub, 0n, TEra{}, parity_term(p, target),           ECons{1n+p, False{}, rho})
  +t_hi = opt_go(Unit, d_sub, 0n, TEra{}, parity_term(p, Bool.not(target)), ECons{1n+p, True{},  rho})
  e_mk  = live_leaves_mk_tsup(Unit, 1n+p, t_lo, t_hi)
  e_l1  = Equal.trans(Nat,
    live_leaves(Unit, mk_tsup(Unit, 1n+p, t_lo, t_hi)),
    Nat.add(live_leaves(Unit, t_lo), live_leaves(Unit, t_hi)),
    Nat.add(pow2(p), pow2(p)),
    e_mk, nat_add_congr(live_leaves(Unit, t_lo), pow2(p), live_leaves(Unit, t_hi), pow2(p), el_lo, el_hi))
  e_live = Equal.trans(Nat,
    live_leaves(Unit, opt_go.sup(Unit, d_sub, 1n+p, parity_term(p, target), parity_term(p, Bool.not(target)), rho, env_lookup(rho, 1n+p))),
    live_leaves(Unit, mk_tsup(Unit, 1n+p, t_lo, t_hi)),
    pow2(1n+p),
    Equal.cong(SideOpt, Nat, lu => live_leaves(Unit, opt_go.sup(Unit, d_sub, 1n+p, parity_term(p, target), parity_term(p, Bool.not(target)), rho, lu)),
      env_lookup(rho, 1n+p), Unbound{}, eu),
    e_l1)
  e_s1 = split_sum_double(
    opt_splits(Unit, d_sub, 0n, TEra{}, parity_term(p, target),           ECons{1n+p, False{}, rho}),
    opt_splits(Unit, d_sub, 0n, TEra{}, parity_term(p, Bool.not(target)), ECons{1n+p, True{},  rho}),
    pow2(1n+p), es_lo, es_hi)
  e_spl = Equal.trans(Nat,
    Nat.add(opt_splits.sup(Unit, d_sub, 1n+p, parity_term(p, target), parity_term(p, Bool.not(target)), rho, env_lookup(rho, 1n+p)), 1n),
    Nat.add(1n+Nat.add(
      opt_splits(Unit, d_sub, 0n, TEra{}, parity_term(p, target),           ECons{1n+p, False{}, rho}),
      opt_splits(Unit, d_sub, 0n, TEra{}, parity_term(p, Bool.not(target)), ECons{1n+p, True{},  rho})), 1n),
    pow2(2n+p),
    Equal.cong(SideOpt, Nat, lu => Nat.add(opt_splits.sup(Unit, d_sub, 1n+p, parity_term(p, target), parity_term(p, Bool.not(target)), rho, lu), 1n),
      env_lookup(rho, 1n+p), Unbound{}, eu),
    e_s1)
  (e_live, e_spl)

# THEOREM 3A.2: Even WITH the fixed scoped optimizer, `parity_term(k, target)`
# expands into `2^k` surviving leaves and `2^{k+1} - 1` Unbound splits for ALL k!
law parity_wall_exp_go:
  for +k: Nat
  for +d: Nat
  for +target: Bool
  for +rho: Env
  for +hd: {nat_is_lt(1n+k, d) == True{} : Bool}
  for +ha: AllAbove(rho, k)
  ({live_leaves(Unit, opt_go(Unit, d, 0n, TEra{}, parity_term(k, target), rho)) == pow2(k) : Nat} &
   {Nat.add(opt_splits(Unit, d, 0n, TEra{}, parity_term(k, target), rho), 1n) == pow2(1n+k) : Nat})

def parity_wall_exp_go(k, d, target, rho, hd, ha):
  match k d hd:
    case 0n   0n    hd:
      Empty.absurd(
        {live_leaves(Unit, opt_go(Unit, 0n, 0n, TEra{}, parity_term(0n, target), rho)) == 1n : Nat} &
        {Nat.add(opt_splits(Unit, 0n, 0n, TEra{}, parity_term(0n, target), rho), 1n) == 2n : Nat},
        bool_false_ne_true(hd))
    case 0n   1n    hd:
      Empty.absurd(
        {live_leaves(Unit, opt_go(Unit, 1n, 0n, TEra{}, parity_term(0n, target), rho)) == 1n : Nat} &
        {Nat.add(opt_splits(Unit, 1n, 0n, TEra{}, parity_term(0n, target), rho), 1n) == 2n : Nat},
        bool_false_ne_true(hd))
    case 0n   2n+q  _:
      parity_wall_exp_go.base_fin(q, target, rho,
        env_lookup_unbound_of_above(rho, 0n, ha),
        parity_wall_exp_base_env(q, target, rho))
    case 1n+p 0n    hd:
      Empty.absurd(
        {live_leaves(Unit, opt_go(Unit, 0n, 0n, TEra{}, parity_term(1n+p, target), rho)) == pow2(1n+p) : Nat} &
        {Nat.add(opt_splits(Unit, 0n, 0n, TEra{}, parity_term(1n+p, target), rho), 1n) == pow2(2n+p) : Nat},
        bool_false_ne_true(hd))
    case 1n+p 1n+d1 hd:
      eu    = env_lookup_unbound_of_above(rho, 1n+p, ha)
      +hdn  = all_above_down(rho, p, ha)
      +ha_1 = bool_and_intro(nat_is_lt(p, 1n+p), all_above_b(rho, p), nat_lt_succ_self(p), hdn)
      parity_wall_exp_go.step_fin(p, d1, target, rho, eu,
        parity_wall_exp_go(p, d1, target,           ECons{1n+p, False{}, rho}, hd, ha_1),
        parity_wall_exp_go(p, d1, Bool.not(target), ECons{1n+p, True{},  rho}, hd, ha_1))

def parity_wall_exponential_blowup.fin(
  +k: Nat, +target: Bool,
  +ed: {term_depth(Unit, parity_term(k, target)) == 1n+k : Nat},
  ep: ({live_leaves(Unit, opt_go(Unit, 2n+k, 0n, TEra{}, parity_term(k, target), ENil{})) == pow2(k) : Nat} &
       {Nat.add(opt_splits(Unit, 2n+k, 0n, TEra{}, parity_term(k, target), ENil{}), 1n) == pow2(1n+k) : Nat})
) -> ({live_leaves(Unit, simplify(Unit, parity_term(k, target))) == pow2(k) : Nat} &
      {Nat.add(simplify_splits(Unit, parity_term(k, target)), 1n) == pow2(1n+k) : Nat}):
  (el, es) = ep
  e_l = Equal.trans(Nat,
          live_leaves(Unit, opt_go(Unit, 1n+term_depth(Unit, parity_term(k, target)), 0n, TEra{}, parity_term(k, target), ENil{})),
          live_leaves(Unit, opt_go(Unit, 2n+k, 0n, TEra{}, parity_term(k, target), ENil{})),
          pow2(k),
          Equal.cong(Nat, Nat, d => live_leaves(Unit, opt_go(Unit, 1n+d, 0n, TEra{}, parity_term(k, target), ENil{})),
            term_depth(Unit, parity_term(k, target)), 1n+k, ed),
          el)
  e_s = Equal.trans(Nat,
          Nat.add(opt_splits(Unit, 1n+term_depth(Unit, parity_term(k, target)), 0n, TEra{}, parity_term(k, target), ENil{}), 1n),
          Nat.add(opt_splits(Unit, 2n+k, 0n, TEra{}, parity_term(k, target), ENil{}), 1n),
          pow2(1n+k),
          Equal.cong(Nat, Nat, d => Nat.add(opt_splits(Unit, 1n+d, 0n, TEra{}, parity_term(k, target), ENil{}), 1n),
            term_depth(Unit, parity_term(k, target)), 1n+k, ed),
          es)
  (e_l, e_s)

# Root statement of the Coupled-Bit Exponential Wall (ALL k : Nat, ALL target : Bool):
#   live_leaves == 2^k   AND   simplify_splits + 1 == 2^{k+1}
law parity_wall_exponential_blowup:
  for +k: Nat
  for +target: Bool
  ({live_leaves(Unit, simplify(Unit, parity_term(k, target))) == pow2(k) : Nat} &
   {Nat.add(simplify_splits(Unit, parity_term(k, target)), 1n) == pow2(1n+k) : Nat})

def parity_wall_exponential_blowup(k, target):
  parity_wall_exponential_blowup.fin(k, target,
    parity_term_depth(k, target),
    parity_wall_exp_go(k, 2n+k, target, ENil{}, nat_lt_succ_self(1n+k), {==}))


# --- PART 3B: Triangular (i <= N) Linear Collapse (ALL target bitstrings!) ---

# Triangular causal chain for targets [t_k, t_{k+1}, ..., t_{n-1}] starting at bit index k:
#   Guard{ parity_term(k, t_k), Guard{ parity_term(k+1, t_{k+1}), ... Val{Unit{}} } }
# Every step j genuinely queries ALL bits 0..j (`x_0 ^ ... ^ x_j == t_j`)!
def tri_chain(ts: BitList, +k: Nat) -> SupTerm<Unit>:
  match ts:
    case BNil{}:          Val{Unit{}}
    case BCons{t, rest}:  Guard{parity_term(k, t), tri_chain(rest, 1n+k)}

# Clean Data-copyable prefix XOR accumulator on `rho`:
#   prefix_acc(rho, k) == Bound{acc} iff labels 0..k-1 are all bound with XOR `acc`!
def side_xor(a: SideOpt, b: SideOpt) -> SideOpt:
  match a b:
    case Bound{x} Bound{y}: Bound{Bool.xor(x, y)}
    case _        _:        Unbound{}

def prefix_acc(+rho: Env, +k: Nat) -> SideOpt:
  match k:
    case 0n:   Bound{False{}}
    case 1n+p: side_xor(prefix_acc(rho, p), env_lookup(rho, p))

def bool_check_tree(eq: Bool) -> SupTree<Unit>:
  Bool.pick(SupTree<Unit>, eq, TVal{Unit{}}, TEra{})

def bool_eq_xor_step(prev: Bool, b: Bool, target: Bool) ->
  {Bool.pick(SupTree<Unit>, b,
     bool_check_tree(bool_eq(prev, Bool.not(target))),
     bool_check_tree(bool_eq(prev, target))) ==
   bool_check_tree(bool_eq(Bool.xor(prev, b), target)) : SupTree<Unit>}:
  match prev b target:
    case False{} False{} False{}: {==}
    case False{} False{} True{}:  {==}
    case False{} True{}  False{}: {==}
    case False{} True{}  True{}:  {==}
    case True{}  False{} False{}: {==}
    case True{}  False{} True{}:  {==}
    case True{}  True{}  False{}: {==}
    case True{}  True{}  True{}:  {==}

def env_lookup_cons_ne(+j: Nat, +side: Bool, +rho: Env, +p: Nat,
    +eq: Bool, heq: {nat_eq(j, p) == eq : Bool}, hne: {nat_eq(j, p) == False{} : Bool}) ->
    {side_pick(eq, side, env_lookup(rho, p)) == env_lookup(rho, p) : SideOpt}:
  match eq heq:
    case True{} heq:
      Empty.absurd({Bound{side} == env_lookup(rho, p) : SideOpt},
        bool_false_ne_true(Equal.trans(Bool, False{}, nat_eq(j, p), True{},
          Equal.sym(Bool, nat_eq(j, p), False{}, hne), heq)))
    case False{} _: {==}

def prefix_acc_push_ge.fin(
  +rho: Env, +p: Nat, +j: Nat, +side: Bool,
  hstep: ({nat_eq(p, j) == False{} : Bool} & {nat_is_lt(j, p) == False{} : Bool}),
  ih: {nat_is_lt(j, p) == False{} : Bool} -> {prefix_acc(ECons{j, side, rho}, p) == prefix_acc(rho, p) : SideOpt}
) -> {side_xor(prefix_acc(ECons{j, side, rho}, p), env_lookup(ECons{j, side, rho}, p)) ==
      side_xor(prefix_acc(rho, p), env_lookup(rho, p)) : SideOpt}:
  (hne_pj, hge_p) = hstep
  hne_jp = nat_eq_sym_false(p, j, hne_pj)
  e_rec  = ih(hge_p)
  e_lu   = env_lookup_cons_ne(j, side, rho, p, nat_eq(j, p), {==}, hne_jp)
  Equal.trans(SideOpt,
    side_xor(prefix_acc(ECons{j, side, rho}, p), env_lookup(ECons{j, side, rho}, p)),
    side_xor(prefix_acc(rho, p), env_lookup(ECons{j, side, rho}, p)),
    side_xor(prefix_acc(rho, p), env_lookup(rho, p)),
    Equal.cong(SideOpt, SideOpt, x => side_xor(x, env_lookup(ECons{j, side, rho}, p)),
      prefix_acc(ECons{j, side, rho}, p), prefix_acc(rho, p), e_rec),
    Equal.cong(SideOpt, SideOpt, y => side_xor(prefix_acc(rho, p), y),
      env_lookup(ECons{j, side, rho}, p), env_lookup(rho, p), e_lu))

law prefix_acc_push_ge:
  for +rho: Env
  for +k: Nat
  for +j: Nat
  for +side: Bool
  for +hge: {nat_is_lt(j, k) == False{} : Bool}
  {prefix_acc(ECons{j, side, rho}, k) == prefix_acc(rho, k) : SideOpt}

def prefix_acc_push_ge(rho, k, j, side, hge):
  match k hge:
    case 0n _: {==}
    case 1n+p hge:
      prefix_acc_push_ge.fin(rho, p, j, side, nat_lt_ge_step(j, p, hge),
        h => prefix_acc_push_ge(rho, p, j, side, h))

law prefix_acc_extend:
  for +rho: Env
  for +k: Nat
  for +acc: Bool
  for +b: Bool
  for +hb: {prefix_acc(rho, k) == Bound{acc} : SideOpt}
  {prefix_acc(ECons{k, b, rho}, 1n+k) == Bound{Bool.xor(acc, b)} : SideOpt}

def prefix_acc_extend(rho, k, acc, b, hb):
  e_p   = Equal.trans(SideOpt, prefix_acc(ECons{k, b, rho}, k), prefix_acc(rho, k), Bound{acc},
            prefix_acc_push_ge(rho, k, k, b, nat_lt_irrefl(k)), hb)
  e_top = Equal.cong(Bool, SideOpt, eq => side_pick(eq, b, env_lookup(rho, k)),
            nat_eq(k, k), True{}, nat_eq_refl(k))
  Equal.trans(SideOpt,
    side_xor(prefix_acc(ECons{k, b, rho}, k), env_lookup(ECons{k, b, rho}, k)),
    side_xor(Bound{acc}, env_lookup(ECons{k, b, rho}, k)),
    Bound{Bool.xor(acc, b)},
    Equal.cong(SideOpt, SideOpt, x => side_xor(x, env_lookup(ECons{k, b, rho}, k)),
      prefix_acc(ECons{k, b, rho}, k), Bound{acc}, e_p),
    Equal.cong(SideOpt, SideOpt, y => side_xor(Bound{acc}, y),
      env_lookup(ECons{k, b, rho}, k), Bound{b}, e_top))

type SideXorWitness<-a: SideOpt, -b: SideOpt, -acc: Bool> is Type:
  MkSideXor{
    x: Bool,
    y: Bool,
    ea: {a == Bound{x} : SideOpt},
    eb: {b == Bound{y} : SideOpt},
    exor: {Bool.xor(x, y) == acc : Bool}
  }

def side_xor_bound_inv(+a: SideOpt, +b: SideOpt, +acc: Bool,
    h: {side_xor(a, b) == Bound{acc} : SideOpt}) -> SideXorWitness<a, b, acc>:
  match a b h:
    case Unbound{} _ h:
      Empty.absurd(SideXorWitness<Unbound{}, b, acc>, sideopt_unbound_ne_bound(acc, h))
    case Bound{x} Unbound{} h:
      Empty.absurd(SideXorWitness<Bound{x}, Unbound{}, acc>, sideopt_unbound_ne_bound(acc, h))
    case Bound{x} Bound{y} h:
      MkSideXor{x, y, {==}, {==}, sideopt_bound_inj(Bool.xor(x, y), acc, h)}

def parity_bound_resolves.base(+q: Nat, b: Bool, target: Bool, +rho: Env) ->
  ({opt_go.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, Bound{b}) ==
    bool_check_tree(bool_eq(Bool.xor(False{}, b), target)) : SupTree<Unit>} &
   {opt_splits.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, Bound{b}) ==
    0n : Nat}):
  match b target:
    case False{} False{}: ({==}, {==})
    case False{} True{}:  ({==}, {==})
    case True{}  False{}: ({==}, {==})
    case True{}  True{}:  ({==}, {==})

def parity_bound_resolves.base_fin(
  +q: Nat, +target: Bool, +rho: Env, +acc: Bool, +b: Bool,
  +hlu: {env_lookup(rho, 0n) == Bound{b} : SideOpt},
  eacc: {Bool.xor(False{}, b) == acc : Bool},
  eb: ({opt_go.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, Bound{b}) ==
        bool_check_tree(bool_eq(Bool.xor(False{}, b), target)) : SupTree<Unit>} &
       {opt_splits.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, Bound{b}) ==
        0n : Nat})
) -> ({opt_go(Unit, 2n+q, 0n, TEra{}, parity_term(0n, target), rho) == bool_check_tree(bool_eq(acc, target)) : SupTree<Unit>} &
      {opt_splits(Unit, 2n+q, 0n, TEra{}, parity_term(0n, target), rho) == 0n : Nat}):
  (eb_t, eb_s) = eb
  e_t1 = Equal.cong(SideOpt, SupTree<Unit>, lu => opt_go.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, lu),
           env_lookup(rho, 0n), Bound{b}, hlu)
  e_s1 = Equal.cong(SideOpt, Nat, lu => opt_splits.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, lu),
           env_lookup(rho, 0n), Bound{b}, hlu)
  e_tr = Equal.trans(SupTree<Unit>,
           opt_go(Unit, 2n+q, 0n, TEra{}, parity_term(0n, target), rho),
           bool_check_tree(bool_eq(Bool.xor(False{}, b), target)),
           bool_check_tree(bool_eq(acc, target)),
           Equal.trans(SupTree<Unit>,
             opt_go(Unit, 2n+q, 0n, TEra{}, parity_term(0n, target), rho),
             opt_go.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, Bound{b}),
             bool_check_tree(bool_eq(Bool.xor(False{}, b), target)), e_t1, eb_t),
           Equal.cong(Bool, SupTree<Unit>, x => bool_check_tree(bool_eq(x, target)),
             Bool.xor(False{}, b), acc, eacc))
  (e_tr, Equal.trans(Nat,
           opt_splits(Unit, 2n+q, 0n, TEra{}, parity_term(0n, target), rho),
           opt_splits.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, Bound{b}),
           0n, e_s1, eb_s))

def parity_bound_resolves.step(
  +p: Nat, +d1: Nat, +target: Bool, +rho: Env, +prev_acc: Bool, +b: Bool,
  ef: ({opt_go(Unit, d1, 0n, TEra{}, parity_term(p, target), rho) == bool_check_tree(bool_eq(prev_acc, target)) : SupTree<Unit>} &
       {opt_splits(Unit, d1, 0n, TEra{}, parity_term(p, target), rho) == 0n : Nat}),
  et: ({opt_go(Unit, d1, 0n, TEra{}, parity_term(p, Bool.not(target)), rho) == bool_check_tree(bool_eq(prev_acc, Bool.not(target))) : SupTree<Unit>} &
       {opt_splits(Unit, d1, 0n, TEra{}, parity_term(p, Bool.not(target)), rho) == 0n : Nat})
) -> ({opt_go.sup(Unit, d1, 1n+p, parity_term(p, target), parity_term(p, Bool.not(target)), rho, Bound{b}) ==
       bool_check_tree(bool_eq(Bool.xor(prev_acc, b), target)) : SupTree<Unit>} &
      {opt_splits.sup(Unit, d1, 1n+p, parity_term(p, target), parity_term(p, Bool.not(target)), rho, Bound{b}) ==
       0n : Nat}):
  match b:
    case False{}:
      (et_f, es_f) = ef
      (Equal.trans(SupTree<Unit>,
         opt_go(Unit, d1, 0n, TEra{}, parity_term(p, target), rho),
         bool_check_tree(bool_eq(prev_acc, target)),
         bool_check_tree(bool_eq(Bool.xor(prev_acc, False{}), target)),
         et_f, bool_eq_xor_step(prev_acc, False{}, target)),
       es_f)
    case True{}:
      (et_t, es_t) = et
      (Equal.trans(SupTree<Unit>,
         opt_go(Unit, d1, 0n, TEra{}, parity_term(p, Bool.not(target)), rho),
         bool_check_tree(bool_eq(prev_acc, Bool.not(target))),
         bool_check_tree(bool_eq(Bool.xor(prev_acc, True{}), target)),
         et_t, bool_eq_xor_step(prev_acc, True{}, target)),
       es_t)

def parity_bound_resolves.step_fin(
  +q: Nat, +d1: Nat, +target: Bool, +rho: Env, +acc: Bool, +b: Bool, +prev_acc: Bool,
  +hlu: {env_lookup(rho, 1n+q) == Bound{b} : SideOpt},
  eacc: {Bool.xor(prev_acc, b) == acc : Bool},
  st: ({opt_go.sup(Unit, d1, 1n+q, parity_term(q, target), parity_term(q, Bool.not(target)), rho, Bound{b}) ==
        bool_check_tree(bool_eq(Bool.xor(prev_acc, b), target)) : SupTree<Unit>} &
       {opt_splits.sup(Unit, d1, 1n+q, parity_term(q, target), parity_term(q, Bool.not(target)), rho, Bound{b}) ==
        0n : Nat})
) -> ({opt_go(Unit, 1n+d1, 0n, TEra{}, parity_term(1n+q, target), rho) == bool_check_tree(bool_eq(acc, target)) : SupTree<Unit>} &
      {opt_splits(Unit, 1n+d1, 0n, TEra{}, parity_term(1n+q, target), rho) == 0n : Nat}):
  (st_t, st_s) = st
  e_t1 = Equal.cong(SideOpt, SupTree<Unit>,
           lu => opt_go.sup(Unit, d1, 1n+q, parity_term(q, target), parity_term(q, Bool.not(target)), rho, lu),
           env_lookup(rho, 1n+q), Bound{b}, hlu)
  e_s1 = Equal.cong(SideOpt, Nat,
           lu => opt_splits.sup(Unit, d1, 1n+q, parity_term(q, target), parity_term(q, Bool.not(target)), rho, lu),
           env_lookup(rho, 1n+q), Bound{b}, hlu)
  e_tr = Equal.trans(SupTree<Unit>,
           opt_go(Unit, 1n+d1, 0n, TEra{}, parity_term(1n+q, target), rho),
           bool_check_tree(bool_eq(Bool.xor(prev_acc, b), target)),
           bool_check_tree(bool_eq(acc, target)),
           Equal.trans(SupTree<Unit>,
             opt_go(Unit, 1n+d1, 0n, TEra{}, parity_term(1n+q, target), rho),
             opt_go.sup(Unit, d1, 1n+q, parity_term(q, target), parity_term(q, Bool.not(target)), rho, Bound{b}),
             bool_check_tree(bool_eq(Bool.xor(prev_acc, b), target)), e_t1, st_t),
           Equal.cong(Bool, SupTree<Unit>, x => bool_check_tree(bool_eq(x, target)),
             Bool.xor(prev_acc, b), acc, eacc))
  (e_tr, Equal.trans(Nat,
           opt_splits(Unit, 1n+d1, 0n, TEra{}, parity_term(1n+q, target), rho),
           opt_splits.sup(Unit, d1, 1n+q, parity_term(q, target), parity_term(q, Bool.not(target)), rho, Bound{b}),
           0n, e_s1, st_s))

# Zero-split resolution of parity_term(p, target) whenever 0..p are ALREADY bound in `rho`!
def parity_bound_resolves.unpack0(
  +q: Nat, +target: Bool, +rho: Env, +acc: Bool,
  ex: SideXorWitness<Bound{False{}}, env_lookup(rho, 0n), acc>
) -> ({opt_go(Unit, 2n+q, 0n, TEra{}, parity_term(0n, target), rho) == bool_check_tree(bool_eq(acc, target)) : SupTree<Unit>} &
      {opt_splits(Unit, 2n+q, 0n, TEra{}, parity_term(0n, target), rho) == 0n : Nat}):
  match ex:
    case MkSideXor{+x, +y, ex0, hlu, eacc}:
      ex_f = sideopt_bound_inj(False{}, x, ex0)
      e_a  = Equal.trans(Bool, Bool.xor(False{}, y), Bool.xor(x, y), acc,
               Equal.cong(Bool, Bool, u => Bool.xor(u, y), False{}, x, ex_f), eacc)
      parity_bound_resolves.base_fin(q, target, rho, acc, y, hlu, e_a,
        parity_bound_resolves.base(q, y, target, rho))

def parity_bound_resolves.unpack_step(
  +p: Nat, +d1: Nat, +target: Bool, +rho: Env, +acc: Bool,
  ex: SideXorWitness<prefix_acc(rho, 1n+p), env_lookup(rho, 1n+p), acc>,
  ih_f: @+pa: Bool -> @+hb: {prefix_acc(rho, 1n+p) == Bound{pa} : SideOpt} ->
          ({opt_go(Unit, d1, 0n, TEra{}, parity_term(p, target), rho) == bool_check_tree(bool_eq(pa, target)) : SupTree<Unit>} &
           {opt_splits(Unit, d1, 0n, TEra{}, parity_term(p, target), rho) == 0n : Nat}),
  ih_t: @+pa: Bool -> @+hb: {prefix_acc(rho, 1n+p) == Bound{pa} : SideOpt} ->
          ({opt_go(Unit, d1, 0n, TEra{}, parity_term(p, Bool.not(target)), rho) == bool_check_tree(bool_eq(pa, Bool.not(target))) : SupTree<Unit>} &
           {opt_splits(Unit, d1, 0n, TEra{}, parity_term(p, Bool.not(target)), rho) == 0n : Nat})
) -> ({opt_go(Unit, 1n+d1, 0n, TEra{}, parity_term(1n+p, target), rho) == bool_check_tree(bool_eq(acc, target)) : SupTree<Unit>} &
      {opt_splits(Unit, 1n+d1, 0n, TEra{}, parity_term(1n+p, target), rho) == 0n : Nat}):
  match ex:
    case MkSideXor{+prev_acc, +b, +hb_p, hlu, eacc}:
      parity_bound_resolves.step_fin(p, d1, target, rho, acc, b, prev_acc, hlu, eacc,
        parity_bound_resolves.step(p, d1, target, rho, prev_acc, b,
          ih_f(prev_acc, hb_p), ih_t(prev_acc, hb_p)))

law parity_bound_resolves:
  for +p: Nat
  for +d: Nat
  for +target: Bool
  for +rho: Env
  for +acc: Bool
  for +hd: {nat_is_lt(1n+p, d) == True{} : Bool}
  for +hb: {prefix_acc(rho, 1n+p) == Bound{acc} : SideOpt}
  ({opt_go(Unit, d, 0n, TEra{}, parity_term(p, target), rho) == bool_check_tree(bool_eq(acc, target)) : SupTree<Unit>} &
   {opt_splits(Unit, d, 0n, TEra{}, parity_term(p, target), rho) == 0n : Nat})

def parity_bound_resolves(p, d, target, rho, acc, hd, hb):
  match p d hd:
    case 0n   0n   hd:
      Empty.absurd(
        {opt_go(Unit, 0n, 0n, TEra{}, parity_term(0n, target), rho) == bool_check_tree(bool_eq(acc, target)) : SupTree<Unit>} &
        {opt_splits(Unit, 0n, 0n, TEra{}, parity_term(0n, target), rho) == 0n : Nat},
        bool_false_ne_true(hd))
    case 0n   1n   hd:
      Empty.absurd(
        {opt_go(Unit, 1n, 0n, TEra{}, parity_term(0n, target), rho) == bool_check_tree(bool_eq(acc, target)) : SupTree<Unit>} &
        {opt_splits(Unit, 1n, 0n, TEra{}, parity_term(0n, target), rho) == 0n : Nat},
        bool_false_ne_true(hd))
    case 0n   2n+q _:
      parity_bound_resolves.unpack0(q, target, rho, acc,
        side_xor_bound_inv(Bound{False{}}, env_lookup(rho, 0n), acc, hb))
    case 1n+q 0n   hd:
      Empty.absurd(
        {opt_go(Unit, 0n, 0n, TEra{}, parity_term(1n+q, target), rho) == bool_check_tree(bool_eq(acc, target)) : SupTree<Unit>} &
        {opt_splits(Unit, 0n, 0n, TEra{}, parity_term(1n+q, target), rho) == 0n : Nat},
        bool_false_ne_true(hd))
    case 1n+q 1n+d1 hd:
      parity_bound_resolves.unpack_step(q, d1, target, rho, acc,
        side_xor_bound_inv(prefix_acc(rho, 1n+q), env_lookup(rho, 1n+q), acc, hb),
        pa => hbp => parity_bound_resolves(q, d1, target,           rho, pa, hd, hbp),
        pa => hbp => parity_bound_resolves(q, d1, Bool.not(target), rho, pa, hd, hbp))

# Data-copyable predicate: every label bound in `rho` is strictly < k
def all_below_b(rho: Env, +k: Nat) -> Bool:
  match rho:
    case ENil{}:               True{}
    case ECons{lbl, _, rest}:  Bool.and(nat_is_lt(lbl, k), all_below_b(rest, k))

def AllBelow(rho: Env, +k: Nat) -> Data:
  {all_below_b(rho, k) == True{} : Bool}

law all_below_weaken:
  for +rho: Env
  for +k: Nat
  for +h: AllBelow(rho, k)
  AllBelow(rho, 1n+k)

def all_below_weaken(rho, k, h):
  match rho h:
    case ENil{} _: {==}
    case ECons{lbl, _, rest} h:
      hl = bool_and_fst(nat_is_lt(lbl, k), all_below_b(rest, k), h)
      hr = bool_and_snd(nat_is_lt(lbl, k), all_below_b(rest, k), h)
      bool_and_intro(nat_is_lt(lbl, 1n+k), all_below_b(rest, 1n+k),
        nat_lt_succ(lbl, k, hl), all_below_weaken(rest, k, hr))

def all_below_extend(+rho: Env, +k: Nat, +b: Bool, +h: AllBelow(rho, k)) -> AllBelow(ECons{k, b, rho}, 1n+k):
  bool_and_intro(nat_is_lt(k, 1n+k), all_below_b(rho, 1n+k), nat_lt_succ_self(k), all_below_weaken(rho, k, h))

def env_lookup_unbound_of_below.step(+lbl: Nat, +side: Bool, +rest: Env, +k: Nat,
    +eq: Bool, heq: {nat_eq(lbl, k) == eq : Bool}, hlt: {nat_is_lt(lbl, k) == True{} : Bool},
    hrest: {env_lookup(rest, k) == Unbound{} : SideOpt}) ->
    {side_pick(eq, side, env_lookup(rest, k)) == Unbound{} : SideOpt}:
  match eq heq:
    case True{} heq:
      hf = nat_eq_sym_false(k, lbl, nat_eq_false_of_lt(lbl, k, hlt))
      Empty.absurd({Bound{side} == Unbound{} : SideOpt},
        bool_false_ne_true(Equal.trans(Bool, False{}, nat_eq(lbl, k), True{},
          Equal.sym(Bool, nat_eq(lbl, k), False{}, hf), heq)))
    case False{} _: hrest

law env_lookup_unbound_of_below:
  for +rho: Env
  for +k: Nat
  for +h: AllBelow(rho, k)
  {env_lookup(rho, k) == Unbound{} : SideOpt}

def env_lookup_unbound_of_below(rho, k, h):
  match rho h:
    case ENil{} _: {==}
    case ECons{lbl, side, rest} h:
      hlt   = bool_and_fst(nat_is_lt(lbl, k), all_below_b(rest, k), h)
      hrest = bool_and_snd(nat_is_lt(lbl, k), all_below_b(rest, k), h)
      env_lookup_unbound_of_below.step(lbl, side, rest, k, nat_eq(lbl, k), {==}, hlt,
        env_lookup_unbound_of_below(rest, k, hrest))

# At step k (with 0..k-1 bound in `rho` and k unbound), parity_term(k, t) does
# EXACTLY 1 Unbound split and returns TSup{k, TVal, TEra} or TSup{k, TEra, TVal}!
def one_bit_tree(+k: Nat, bit: Bool) -> SupTree<Unit>:
  Bool.pick(SupTree<Unit>, bit, TSup{k, TEra{}, TVal{Unit{}}}, TSup{k, TVal{Unit{}}, TEra{}})

def parity_next_bit_base(+q: Nat, target: Bool, +rho: Env) ->
  ({opt_go.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, Unbound{}) ==
    one_bit_tree(0n, Bool.xor(False{}, target)) : SupTree<Unit>} &
   {opt_splits.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, Unbound{}) ==
    1n : Nat}):
  match target:
    case False{}: ({==}, {==})
    case True{}:  ({==}, {==})

def one_bit_mk_tsup(k: Nat, acc: Bool, target: Bool) ->
  {mk_tsup(Unit, k,
     bool_check_tree(bool_eq(acc, target)),
     bool_check_tree(bool_eq(acc, Bool.not(target)))) ==
   one_bit_tree(k, Bool.xor(acc, target)) : SupTree<Unit>}:
  match acc target:
    case False{} False{}: {==}
    case False{} True{}:  {==}
    case True{}  False{}: {==}
    case True{}  True{}:  {==}

def parity_next_bit_single_split.base_fin(
  +q: Nat, +target: Bool, +rho: Env, +acc: Bool,
  eacc: {False{} == acc : Bool},
  +eu: {env_lookup(rho, 0n) == Unbound{} : SideOpt},
  eb: ({opt_go.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, Unbound{}) ==
        one_bit_tree(0n, Bool.xor(False{}, target)) : SupTree<Unit>} &
       {opt_splits.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, Unbound{}) ==
        1n : Nat})
) -> ({opt_go(Unit, 2n+q, 0n, TEra{}, parity_term(0n, target), rho) == one_bit_tree(0n, Bool.xor(acc, target)) : SupTree<Unit>} &
      {opt_splits(Unit, 2n+q, 0n, TEra{}, parity_term(0n, target), rho) == 1n : Nat}):
  (et0, es0) = eb
  e_t1 = Equal.cong(SideOpt, SupTree<Unit>,
           lu => opt_go.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, lu),
           env_lookup(rho, 0n), Unbound{}, eu)
  e_s1 = Equal.cong(SideOpt, Nat,
           lu => opt_splits.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, lu),
           env_lookup(rho, 0n), Unbound{}, eu)
  e_ac = Equal.cong(Bool, SupTree<Unit>, x => one_bit_tree(0n, Bool.xor(x, target)),
           False{}, acc, eacc)
  (Equal.trans(SupTree<Unit>,
     opt_go(Unit, 2n+q, 0n, TEra{}, parity_term(0n, target), rho),
     one_bit_tree(0n, Bool.xor(False{}, target)),
     one_bit_tree(0n, Bool.xor(acc, target)),
     Equal.trans(SupTree<Unit>,
       opt_go(Unit, 2n+q, 0n, TEra{}, parity_term(0n, target), rho),
       opt_go.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, Unbound{}),
       one_bit_tree(0n, Bool.xor(False{}, target)), e_t1, et0),
     e_ac),
   Equal.trans(Nat,
     opt_splits(Unit, 2n+q, 0n, TEra{}, parity_term(0n, target), rho),
     opt_splits.sup(Unit, 1n+q, 0n, bit_ok(False{}, target), bit_ok(True{}, target), rho, Unbound{}),
     1n, e_s1, es0))

def parity_next_bit_single_split.step_fin(
  +p: Nat, +d1: Nat, +target: Bool, +rho: Env, +acc: Bool,
  +eu: {env_lookup(rho, 1n+p) == Unbound{} : SideOpt},
  elo: ({opt_go(Unit, d1, 0n, TEra{}, parity_term(p, target), ECons{1n+p, False{}, rho}) == bool_check_tree(bool_eq(acc, target)) : SupTree<Unit>} &
        {opt_splits(Unit, d1, 0n, TEra{}, parity_term(p, target), ECons{1n+p, False{}, rho}) == 0n : Nat}),
  ehi: ({opt_go(Unit, d1, 0n, TEra{}, parity_term(p, Bool.not(target)), ECons{1n+p, True{}, rho}) == bool_check_tree(bool_eq(acc, Bool.not(target))) : SupTree<Unit>} &
        {opt_splits(Unit, d1, 0n, TEra{}, parity_term(p, Bool.not(target)), ECons{1n+p, True{}, rho}) == 0n : Nat})
) -> ({opt_go(Unit, 1n+d1, 0n, TEra{}, parity_term(1n+p, target), rho) == one_bit_tree(1n+p, Bool.xor(acc, target)) : SupTree<Unit>} &
      {opt_splits(Unit, 1n+d1, 0n, TEra{}, parity_term(1n+p, target), rho) == 1n : Nat}):
  (et_lo, es_lo) = elo
  (et_hi, es_hi) = ehi
  e_t1 = Equal.cong(SideOpt, SupTree<Unit>,
           lu => opt_go.sup(Unit, d1, 1n+p, parity_term(p, target), parity_term(p, Bool.not(target)), rho, lu),
           env_lookup(rho, 1n+p), Unbound{}, eu)
  e_s1 = Equal.cong(SideOpt, Nat,
           lu => opt_splits.sup(Unit, d1, 1n+p, parity_term(p, target), parity_term(p, Bool.not(target)), rho, lu),
           env_lookup(rho, 1n+p), Unbound{}, eu)
  +lo_t = opt_go(Unit, d1, 0n, TEra{}, parity_term(p, target),           ECons{1n+p, False{}, rho})
  +hi_t = opt_go(Unit, d1, 0n, TEra{}, parity_term(p, Bool.not(target)), ECons{1n+p, True{},  rho})
  e_mk1 = Equal.cong(SupTree<Unit>, SupTree<Unit>, x => mk_tsup(Unit, 1n+p, x, hi_t),
            lo_t, bool_check_tree(bool_eq(acc, target)), et_lo)
  e_mk2 = Equal.cong(SupTree<Unit>, SupTree<Unit>, y => mk_tsup(Unit, 1n+p, bool_check_tree(bool_eq(acc, target)), y),
            hi_t, bool_check_tree(bool_eq(acc, Bool.not(target))), et_hi)
  e_tr = Equal.trans(SupTree<Unit>,
           opt_go(Unit, 1n+d1, 0n, TEra{}, parity_term(1n+p, target), rho),
           mk_tsup(Unit, 1n+p, bool_check_tree(bool_eq(acc, target)), bool_check_tree(bool_eq(acc, Bool.not(target)))),
           one_bit_tree(1n+p, Bool.xor(acc, target)),
           Equal.trans(SupTree<Unit>,
             opt_go(Unit, 1n+d1, 0n, TEra{}, parity_term(1n+p, target), rho),
             mk_tsup(Unit, 1n+p, lo_t, hi_t),
             mk_tsup(Unit, 1n+p, bool_check_tree(bool_eq(acc, target)), bool_check_tree(bool_eq(acc, Bool.not(target)))),
             e_t1,
             Equal.trans(SupTree<Unit>,
               mk_tsup(Unit, 1n+p, lo_t, hi_t),
               mk_tsup(Unit, 1n+p, bool_check_tree(bool_eq(acc, target)), hi_t),
               mk_tsup(Unit, 1n+p, bool_check_tree(bool_eq(acc, target)), bool_check_tree(bool_eq(acc, Bool.not(target)))),
               e_mk1, e_mk2)),
           one_bit_mk_tsup(1n+p, acc, target))
  e_sp = Equal.trans(Nat,
           opt_splits(Unit, 1n+d1, 0n, TEra{}, parity_term(1n+p, target), rho),
           1n+Nat.add(
             opt_splits(Unit, d1, 0n, TEra{}, parity_term(p, target),           ECons{1n+p, False{}, rho}),
             opt_splits(Unit, d1, 0n, TEra{}, parity_term(p, Bool.not(target)), ECons{1n+p, True{},  rho})),
           1n,
           e_s1,
           Equal.cong(Nat, Nat, x => 1n+x,
             Nat.add(opt_splits(Unit, d1, 0n, TEra{}, parity_term(p, target),           ECons{1n+p, False{}, rho}),
                     opt_splits(Unit, d1, 0n, TEra{}, parity_term(p, Bool.not(target)), ECons{1n+p, True{},  rho})),
             0n,
             nat_add_congr(
               opt_splits(Unit, d1, 0n, TEra{}, parity_term(p, target),           ECons{1n+p, False{}, rho}), 0n,
               opt_splits(Unit, d1, 0n, TEra{}, parity_term(p, Bool.not(target)), ECons{1n+p, True{},  rho}), 0n,
               es_lo, es_hi)))
  (e_tr, e_sp)

law parity_next_bit_single_split:
  for +k: Nat
  for +d: Nat
  for +target: Bool
  for +rho: Env
  for +acc: Bool
  for +hd: {nat_is_lt(1n+k, d) == True{} : Bool}
  for +hb: {prefix_acc(rho, k) == Bound{acc} : SideOpt}
  for +hu: AllBelow(rho, k)
  ({opt_go(Unit, d, 0n, TEra{}, parity_term(k, target), rho) == one_bit_tree(k, Bool.xor(acc, target)) : SupTree<Unit>} &
   {opt_splits(Unit, d, 0n, TEra{}, parity_term(k, target), rho) == 1n : Nat})

def parity_next_bit_single_split(k, d, target, rho, acc, hd, hb, hu):
  match k d hd:
    case 0n   0n    hd:
      Empty.absurd(
        {opt_go(Unit, 0n, 0n, TEra{}, parity_term(0n, target), rho) == one_bit_tree(0n, Bool.xor(acc, target)) : SupTree<Unit>} &
        {opt_splits(Unit, 0n, 0n, TEra{}, parity_term(0n, target), rho) == 1n : Nat},
        bool_false_ne_true(hd))
    case 0n   1n    hd:
      Empty.absurd(
        {opt_go(Unit, 1n, 0n, TEra{}, parity_term(0n, target), rho) == one_bit_tree(0n, Bool.xor(acc, target)) : SupTree<Unit>} &
        {opt_splits(Unit, 1n, 0n, TEra{}, parity_term(0n, target), rho) == 1n : Nat},
        bool_false_ne_true(hd))
    case 0n   2n+q  _:
      parity_next_bit_single_split.base_fin(q, target, rho, acc,
        sideopt_bound_inj(False{}, acc, hb),
        env_lookup_unbound_of_below(rho, 0n, hu),
        parity_next_bit_base(q, target, rho))
    case 1n+p 0n    hd:
      Empty.absurd(
        {opt_go(Unit, 0n, 0n, TEra{}, parity_term(1n+p, target), rho) == one_bit_tree(1n+p, Bool.xor(acc, target)) : SupTree<Unit>} &
        {opt_splits(Unit, 0n, 0n, TEra{}, parity_term(1n+p, target), rho) == 1n : Nat},
        bool_false_ne_true(hd))
    case 1n+p 1n+d1 hd:
      eu    = env_lookup_unbound_of_below(rho, 1n+p, hu)
      hb_lo = Equal.trans(SideOpt, prefix_acc(ECons{1n+p, False{}, rho}, 1n+p), prefix_acc(rho, 1n+p), Bound{acc},
                prefix_acc_push_ge(rho, 1n+p, 1n+p, False{}, nat_lt_irrefl(1n+p)), hb)
      hb_hi = Equal.trans(SideOpt, prefix_acc(ECons{1n+p, True{}, rho}, 1n+p), prefix_acc(rho, 1n+p), Bound{acc},
                prefix_acc_push_ge(rho, 1n+p, 1n+p, True{}, nat_lt_irrefl(1n+p)), hb)
      parity_next_bit_single_split.step_fin(p, d1, target, rho, acc, eu,
        parity_bound_resolves(p, d1, target,           ECons{1n+p, False{}, rho}, acc, hd, hb_lo),
        parity_bound_resolves(p, d1, Bool.not(target), ECons{1n+p, True{},  rho}, acc, hd, hb_hi))

def bind_one_bit_step(
  +d1: Nat, +k: Nat, +bit: Bool, +body: SupTerm<Unit>, +rho: Env, +n_rem: Nat,
  +eu: {env_lookup(rho, k) == Unbound{} : SideOpt},
  ih: ({live_leaves(Unit, opt_go(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, bit, rho})) == 1n : Nat} &
       {opt_splits(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, bit, rho}) == n_rem : Nat})
) -> ({live_leaves(Unit, opt_go(Unit, 1n+d1, 1n, one_bit_tree(k, bit), body, rho)) == 1n : Nat} &
      {opt_splits(Unit, 1n+d1, 1n, one_bit_tree(k, bit), body, rho) == n_rem : Nat}):
  match bit ih:
    case False{} ih:
      (ih_l, ih_s) = ih
      e_l1 = Equal.cong(SideOpt, Nat,
               lu => live_leaves(Unit, opt_go.bind_sup(Unit, d1, body, k, TVal{Unit{}}, TEra{}, rho, lu)),
               env_lookup(rho, k), Unbound{}, eu)
      e_mk = live_leaves_mk_tsup(Unit, k, opt_go(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, False{}, rho}), TEra{})
      e_l  = Equal.trans(Nat,
               live_leaves(Unit, opt_go(Unit, 1n+d1, 1n, TSup{k, TVal{Unit{}}, TEra{}}, body, rho)),
               Nat.add(live_leaves(Unit, opt_go(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, False{}, rho})), 0n),
               1n,
               Equal.trans(Nat,
                 live_leaves(Unit, opt_go(Unit, 1n+d1, 1n, TSup{k, TVal{Unit{}}, TEra{}}, body, rho)),
                 live_leaves(Unit, mk_tsup(Unit, k, opt_go(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, False{}, rho}), TEra{})),
                 Nat.add(live_leaves(Unit, opt_go(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, False{}, rho})), 0n),
                 e_l1, e_mk),
               Equal.trans(Nat,
                 Nat.add(live_leaves(Unit, opt_go(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, False{}, rho})), 0n),
                 live_leaves(Unit, opt_go(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, False{}, rho})),
                 1n,
                 nat_add_zero_r(live_leaves(Unit, opt_go(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, False{}, rho}))),
                 ih_l))
      e_s1 = Equal.cong(SideOpt, Nat,
               lu => opt_splits.bind_sup(Unit, d1, body, k, TVal{Unit{}}, TEra{}, rho, lu),
               env_lookup(rho, k), Unbound{}, eu)
      e_s  = Equal.trans(Nat,
               opt_splits(Unit, 1n+d1, 1n, TSup{k, TVal{Unit{}}, TEra{}}, body, rho),
               Nat.add(opt_splits(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, False{}, rho}), 0n),
               n_rem,
               e_s1,
               Equal.trans(Nat,
                 Nat.add(opt_splits(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, False{}, rho}), 0n),
                 opt_splits(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, False{}, rho}),
                 n_rem,
                 nat_add_zero_r(opt_splits(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, False{}, rho})),
                 ih_s))
      (e_l, e_s)
    case True{} ih:
      (ih_l, ih_s) = ih
      e_l1 = Equal.cong(SideOpt, Nat,
               lu => live_leaves(Unit, opt_go.bind_sup(Unit, d1, body, k, TEra{}, TVal{Unit{}}, rho, lu)),
               env_lookup(rho, k), Unbound{}, eu)
      e_mk = live_leaves_mk_tsup(Unit, k, TEra{}, opt_go(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, True{}, rho}))
      e_l  = Equal.trans(Nat,
               live_leaves(Unit, opt_go(Unit, 1n+d1, 1n, TSup{k, TEra{}, TVal{Unit{}}}, body, rho)),
               live_leaves(Unit, opt_go(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, True{}, rho})),
               1n,
               Equal.trans(Nat,
                 live_leaves(Unit, opt_go(Unit, 1n+d1, 1n, TSup{k, TEra{}, TVal{Unit{}}}, body, rho)),
                 live_leaves(Unit, mk_tsup(Unit, k, TEra{}, opt_go(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, True{}, rho}))),
                 live_leaves(Unit, opt_go(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, True{}, rho})),
                 e_l1, e_mk),
               ih_l)
      e_s1 = Equal.cong(SideOpt, Nat,
               lu => opt_splits.bind_sup(Unit, d1, body, k, TEra{}, TVal{Unit{}}, rho, lu),
               env_lookup(rho, k), Unbound{}, eu)
      e_s  = Equal.trans(Nat,
               opt_splits(Unit, 1n+d1, 1n, TSup{k, TEra{}, TVal{Unit{}}}, body, rho),
               opt_splits(Unit, 1n+d1, 0n, TEra{}, body, ECons{k, True{}, rho}),
               n_rem, e_s1, ih_s)
      (e_l, e_s)

def triangular_chain_linear_go.fin(
  +d1: Nat, +t: Bool, +rest: BitList, +k: Nat, +rho: Env, +acc: Bool,
  ec: ({opt_go(Unit, 1n+d1, 0n, TEra{}, parity_term(k, t), rho) == one_bit_tree(k, Bool.xor(acc, t)) : SupTree<Unit>} &
       {opt_splits(Unit, 1n+d1, 0n, TEra{}, parity_term(k, t), rho) == 1n : Nat}),
  eb: ({live_leaves(Unit, opt_go(Unit, 1n+d1, 1n, one_bit_tree(k, Bool.xor(acc, t)), tri_chain(rest, 1n+k), rho)) == 1n : Nat} &
       {opt_splits(Unit, 1n+d1, 1n, one_bit_tree(k, Bool.xor(acc, t)), tri_chain(rest, 1n+k), rho) == bl_len(rest) : Nat})
) -> ({live_leaves(Unit, opt_go(Unit, 2n+d1, 0n, TEra{}, tri_chain(BCons{t, rest}, k), rho)) == 1n : Nat} &
      {opt_splits(Unit, 2n+d1, 0n, TEra{}, tri_chain(BCons{t, rest}, k), rho) == 1n+bl_len(rest) : Nat}):
  (+ec_tr, ec_sp) = ec
  (eb_l, eb_s)    = eb
  +bit  = Bool.xor(acc, t)
  +body = tri_chain(rest, 1n+k)
  e_live = Equal.trans(Nat,
    live_leaves(Unit, opt_go(Unit, 1n+d1, 1n, opt_go(Unit, 1n+d1, 0n, TEra{}, parity_term(k, t), rho), body, rho)),
    live_leaves(Unit, opt_go(Unit, 1n+d1, 1n, one_bit_tree(k, bit), body, rho)),
    1n,
    Equal.cong(SupTree<Unit>, Nat, ct => live_leaves(Unit, opt_go(Unit, 1n+d1, 1n, ct, body, rho)),
      opt_go(Unit, 1n+d1, 0n, TEra{}, parity_term(k, t), rho), one_bit_tree(k, bit), ec_tr),
    eb_l)
  e_bs = Equal.trans(Nat,
    opt_splits(Unit, 1n+d1, 1n, opt_go(Unit, 1n+d1, 0n, TEra{}, parity_term(k, t), rho), body, rho),
    opt_splits(Unit, 1n+d1, 1n, one_bit_tree(k, bit), body, rho),
    bl_len(rest),
    Equal.cong(SupTree<Unit>, Nat, ct => opt_splits(Unit, 1n+d1, 1n, ct, body, rho),
      opt_go(Unit, 1n+d1, 0n, TEra{}, parity_term(k, t), rho), one_bit_tree(k, bit), ec_tr),
    eb_s)
  e_spl = nat_add_congr(
    opt_splits(Unit, 1n+d1, 0n, TEra{}, parity_term(k, t), rho), 1n,
    opt_splits(Unit, 1n+d1, 1n, opt_go(Unit, 1n+d1, 0n, TEra{}, parity_term(k, t), rho), body, rho), bl_len(rest),
    ec_sp, e_bs)
  (e_live, e_spl)

# Main induction for ALL triangular target bitstrings `ts`!
law triangular_chain_linear_go:
  for +ts: BitList
  for +d: Nat
  for +k: Nat
  for +rho: Env
  for +acc: Bool
  for +hd: {nat_is_lt(term_depth(Unit, tri_chain(ts, k)), d) == True{} : Bool}
  for +hb: {prefix_acc(rho, k) == Bound{acc} : SideOpt}
  for +hu: AllBelow(rho, k)
  ({live_leaves(Unit, opt_go(Unit, d, 0n, TEra{}, tri_chain(ts, k), rho)) == 1n : Nat} &
   {opt_splits(Unit, d, 0n, TEra{}, tri_chain(ts, k), rho) == bl_len(ts) : Nat})

def triangular_chain_linear_go(ts, d, k, rho, acc, hd, hb, hu):
  match ts d hd:
    case BNil{} 0n hd:
      Empty.absurd(
        {live_leaves(Unit, opt_go(Unit, 0n, 0n, TEra{}, Val{Unit{}}, rho)) == 1n : Nat} &
        {opt_splits(Unit, 0n, 0n, TEra{}, Val{Unit{}}, rho) == 0n : Nat},
        bool_false_ne_true(hd))
    case BNil{} 1n+_ _:
      ({==}, {==})
    case BCons{t, rest} 0n hd:
      Empty.absurd(
        {live_leaves(Unit, opt_go(Unit, 0n, 0n, TEra{}, tri_chain(BCons{t, rest}, k), rho)) == 1n : Nat} &
        {opt_splits(Unit, 0n, 0n, TEra{}, tri_chain(BCons{t, rest}, k), rho) == 1n+bl_len(rest) : Nat},
        bool_false_ne_true(hd))
    case BCons{t, rest} 1n hd:
      Empty.absurd(
        {live_leaves(Unit, opt_go(Unit, 1n, 0n, TEra{}, tri_chain(BCons{t, rest}, k), rho)) == 1n : Nat} &
        {opt_splits(Unit, 1n, 0n, TEra{}, tri_chain(BCons{t, rest}, k), rho) == 1n+bl_len(rest) : Nat},
        nat_lt_zero_absurd(nat_max(term_depth(Unit, parity_term(k, t)), term_depth(Unit, tri_chain(rest, 1n+k))), hd))
    case BCons{t, rest} 2n+d1 hd:
      +bit   = Bool.xor(acc, t)
      +body  = tri_chain(rest, 1n+k)
      +hd_c0 = nat_lt_max_l(term_depth(Unit, parity_term(k, t)), term_depth(Unit, body), 1n+d1, hd)
      +hd_c  = Equal.trans(Bool, nat_is_lt(1n+k, 1n+d1), nat_is_lt(term_depth(Unit, parity_term(k, t)), 1n+d1), True{},
                 Equal.cong(Nat, Bool, x => nat_is_lt(x, 1n+d1), 1n+k, term_depth(Unit, parity_term(k, t)),
                   Equal.sym(Nat, term_depth(Unit, parity_term(k, t)), 1n+k, parity_term_depth(k, t))),
                 hd_c0)
      +hd_b  = nat_lt_max_r(term_depth(Unit, parity_term(k, t)), term_depth(Unit, body), 1n+d1, hd)
      eu     = env_lookup_unbound_of_below(rho, k, hu)
      hb1    = prefix_acc_extend(rho, k, acc, bit, hb)
      hu1    = all_below_extend(rho, k, bit, hu)
      triangular_chain_linear_go.fin(d1, t, rest, k, rho, acc,
        parity_next_bit_single_split(k, 1n+d1, t, rho, acc, hd_c, hb, hu),
        bind_one_bit_step(d1, k, bit, body, rho, bl_len(rest), eu,
          triangular_chain_linear_go(rest, 1n+d1, 1n+k, ECons{k, bit, rho}, Bool.xor(acc, bit), hd_b, hb1, hu1)))

# THEOREM 3B: For EVERY n-bit target string `ts`, scoped commitment inverts the
# triangular prefix-XOR chain in EXACTLY `n` splits (1 per bit) & 1 live leaf!
law triangular_scoped_linear_collapse:
  for +ts: BitList
  ({live_leaves(Unit, simplify(Unit, tri_chain(ts, 0n))) == 1n : Nat} &
   {simplify_splits(Unit, tri_chain(ts, 0n)) == bl_len(ts) : Nat})

def triangular_scoped_linear_collapse(ts):
  triangular_chain_linear_go(ts, 1n+term_depth(Unit, tri_chain(ts, 0n)), 0n, ENil{}, False{},
    nat_lt_succ_self(term_depth(Unit, tri_chain(ts, 0n))), {==}, {==})
