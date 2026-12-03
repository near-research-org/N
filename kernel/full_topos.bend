import Base
import ./rationals.bend as B
import ./naturals.bend as N
import ./equidynamics.bend as EC
import ./topos_core.bend as TC

# ============================================================================
# Theory of N (`ToN`) - Full Constructive Setoid Heyting Category, Power
# Objects, Full & Faithful Yoneda Embedding & Canonical NNO Initiality
# (`kernel/full_topos.bend`)
#
# 100% pure constructive Bend 2: ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`,
# ZERO Classical, ZERO `propext`, mandatory termination.
# Upgrades `topos_core.bend` from syntactic `TObj`/decidable `DecMono` to:
#   1. Arbitrary Constructive Setoids (`GenSetoid` + universe-stratified
#      `TypeSetoid`) & Extensional Morphisms (`GenHom`, `Hom01`, `Hom11`) with
#      pointwise equivalence, identity, associative composition, congruence.
#   2. Full Finite Limits + CCC + NNO on `GenSetoid`:
#      - Terminal `UnitSetoid`, Binary Products `ProdSetoid`, Equalizers
#        `EqSetoid` (Sigma subset), Arbitrary Pullbacks `PullbackSetoid`,
#      - Exponentials `ExpSetoid` / `ExpSetoid1` with `eval`, `curry`, β/η UP,
#      - Natural Numbers Object `NatSetoid` with `zero`, `succ`, unique
#        primitive recursion, and categoricity (`NatSetoid ≅ BNatSetoid` &
#        unique isomorphism against ANY other NNO in `GenSetoid`).
#   3. Constructive Heyting Propositional Classifier `PropSetoid` (Ω = Type
#      modulo `Iff`, ZERO `propext`!), arbitrary extensional subobject
#      classification (`SubSetoid(X, P)` pullback + `chi_mono` unique
#      classification of ANY monomorphism — NOT restricted to `DecMono`!),
#      full Power Objects `PowerSetoid(X) := ExpSetoid1(X, PropSetoid)` with
#      membership `∈` and universal property, plus explicit infinite subsets
#      (`even_subset`, `prime_subset` in `P(Nat)`) & constructive Dedekind
#      rational cut (`dedekind_sqrt2_cut` in `P(Q)`).
#   4. Full & Faithful Yoneda Embedding (`SmallCat` -> `Presheaf`, AND
#      `EC.EquiCat` -> `SmallCat` -> `Presheaf`): `YonedaObj`, `yoneda_map`,
#      `yoneda_lemma_iso` (`NatTrans(y(X), F) ≅ F(X)`), `yoneda_preserves_id`,
#      `yoneda_preserves_comp`, `yoneda_faithful`, `yoneda_full`, and
#      `equicat_embeds_via_yoneda`.
#   5. Canonical NNO Initiality across ANY `TC.ElementaryToposNNO`: numeral
#      interpretation, `thm_nno_rec_numeral`, `thm_nno_iso_unique`, and
#      `thm_nno_iso_cross_terminal`.
#   6. Top-level certificate `FullToposUniversalityCert` and zero-axiom
#      witness `ton_full_topos_universality()`.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Arbitrary Constructive Setoids (`GenSetoid`, `TypeSetoid`) & Morphisms
# ----------------------------------------------------------------------------

type GenSetoid is Type:
  GenSetoid{
    Carrier: Data,
    eq: Carrier -> Carrier -> Data,
    eq_refl: @+a: Carrier -> eq(a, a),
    eq_sym: @+a: Carrier -> @+b: Carrier -> eq(a, b) -> eq(b, a),
    eq_trans: @+a: Carrier -> @+b: Carrier -> @+c: Carrier -> eq(a, b) -> eq(b, c) -> eq(a, c)
  }

def GenSetoid.Carrier(S: GenSetoid) -> Data:
  GenSetoid{C, _, _, _, _} = S; C

def GenSetoid.eq(S: GenSetoid, a: GenSetoid.Carrier(S), b: GenSetoid.Carrier(S)) -> Data:
  GenSetoid{_, eq, _, _, _} = S; eq(a, b)

def GenSetoid.eq_refl(S: GenSetoid, +a: GenSetoid.Carrier(S)) -> GenSetoid.eq(S, a, a):
  GenSetoid{_, _, r, _, _} = S; r(a)

def GenSetoid.eq_sym(S: GenSetoid, +a: GenSetoid.Carrier(S), +b: GenSetoid.Carrier(S), h: GenSetoid.eq(S, a, b)) -> GenSetoid.eq(S, b, a):
  GenSetoid{_, _, _, s, _} = S; s(a, b, h)

def GenSetoid.eq_trans(S: GenSetoid, +a: GenSetoid.Carrier(S), +b: GenSetoid.Carrier(S), +c: GenSetoid.Carrier(S), h1: GenSetoid.eq(S, a, b), h2: GenSetoid.eq(S, b, c)) -> GenSetoid.eq(S, a, c):
  GenSetoid{_, _, _, _, t} = S; t(a, b, c, h1, h2)

def gen_eq_trans3(~S: GenSetoid, +a: GenSetoid.Carrier(S), +b: GenSetoid.Carrier(S), +c: GenSetoid.Carrier(S), +d: GenSetoid.Carrier(S), h1: GenSetoid.eq(S, a, b), h2: GenSetoid.eq(S, b, c), h3: GenSetoid.eq(S, c, d)) -> GenSetoid.eq(S, a, d):
  GenSetoid.eq_trans(S, a, b, d, h1, GenSetoid.eq_trans(S, b, c, d, h2, h3))

# Universe-stratified Level-1 Setoid (`Carrier : Type`, `eq : Type`) for
# Exponentials, `PropSetoid`, arbitrary `SubSetoid`, `PowerSetoid`, etc.
type TypeSetoid is Type:
  TypeSetoid{
    Carrier: Type,
    eq: Carrier -> Carrier -> Type,
    eq_refl: @a: Carrier -> eq(a, a),
    eq_sym: @a: Carrier -> @b: Carrier -> eq(a, b) -> eq(b, a),
    eq_trans: @a: Carrier -> @b: Carrier -> @c: Carrier -> eq(a, b) -> eq(b, c) -> eq(a, c)
  }

def TypeSetoid.Carrier(S: TypeSetoid) -> Type:
  TypeSetoid{C, _, _, _, _} = S; C

def TypeSetoid.eq(S: TypeSetoid, a: TypeSetoid.Carrier(S), b: TypeSetoid.Carrier(S)) -> Type:
  TypeSetoid{_, eq, _, _, _} = S; eq(a, b)

def TypeSetoid.eq_refl(S: TypeSetoid, a: TypeSetoid.Carrier(S)) -> TypeSetoid.eq(S, a, a):
  TypeSetoid{_, _, r, _, _} = S; r(a)

def TypeSetoid.eq_sym(S: TypeSetoid, a: TypeSetoid.Carrier(S), b: TypeSetoid.Carrier(S), h: TypeSetoid.eq(S, a, b)) -> TypeSetoid.eq(S, b, a):
  TypeSetoid{_, _, _, s, _} = S; s(a, b, h)

def TypeSetoid.eq_trans(S: TypeSetoid, a: TypeSetoid.Carrier(S), b: TypeSetoid.Carrier(S), c: TypeSetoid.Carrier(S), h1: TypeSetoid.eq(S, a, b), h2: TypeSetoid.eq(S, b, c)) -> TypeSetoid.eq(S, a, c):
  TypeSetoid{_, _, _, _, t} = S; t(a, b, c, h1, h2)

def lift_setoid(~A: GenSetoid) -> TypeSetoid:
  TypeSetoid{
    GenSetoid.Carrier(A),
    a => b => GenSetoid.eq(A, a, b),
    +a => GenSetoid.eq_refl(A, a),
    +a => +b => h => GenSetoid.eq_sym(A, a, b, h),
    +a => +b => +c => h1 => h2 => GenSetoid.eq_trans(A, a, b, c, h1, h2)
  }

# Extensional morphisms between `GenSetoid`s
type GenHom<-A: GenSetoid, -B: GenSetoid> is Type:
  GenHom{
    fn: GenSetoid.Carrier(A) -> GenSetoid.Carrier(B),
    resp: @+a1: GenSetoid.Carrier(A) -> @+a2: GenSetoid.Carrier(A) ->
          GenSetoid.eq(A, a1, a2) -> GenSetoid.eq(B, fn(a1), fn(a2))
  }

def GenHom.fn(-A: GenSetoid, -B: GenSetoid, f: GenHom<A, B>, a: GenSetoid.Carrier(A)) -> GenSetoid.Carrier(B):
  GenHom{fn, _} = f; fn(a)

def GenHom.resp(-A: GenSetoid, -B: GenSetoid, f: GenHom<A, B>, +a1: GenSetoid.Carrier(A), +a2: GenSetoid.Carrier(A), e: GenSetoid.eq(A, a1, a2)) -> GenSetoid.eq(B, GenHom.fn(A, B, f, a1), GenHom.fn(A, B, f, a2)):
  GenHom{_, resp} = f; resp(a1, a2, e)

# Pointwise morphism equivalence
def GenHom.eq(-A: GenSetoid, -B: GenSetoid, f: GenHom<A, B>, g: GenHom<A, B>) -> Type:
  @+x: GenSetoid.Carrier(A) -> GenSetoid.eq(B, GenHom.fn(A, B, f, x), GenHom.fn(A, B, g, x))

def gen_hom_eq_refl(~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<A, B>) -> GenHom.eq(A, B, f, f):
  +x => GenSetoid.eq_refl(B, GenHom.fn(A, B, f, x))

def gen_hom_eq_sym(~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<A, B>, ~g: GenHom<A, B>, e: GenHom.eq(A, B, f, g)) -> GenHom.eq(A, B, g, f):
  +x => GenSetoid.eq_sym(B, GenHom.fn(A, B, f, x), GenHom.fn(A, B, g, x), e(x))

def gen_hom_eq_trans(~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<A, B>, ~g: GenHom<A, B>, ~h: GenHom<A, B>, e1: GenHom.eq(A, B, f, g), e2: GenHom.eq(A, B, g, h)) -> GenHom.eq(A, B, f, h):
  +x => GenSetoid.eq_trans(B, GenHom.fn(A, B, f, x), GenHom.fn(A, B, g, x), GenHom.fn(A, B, h, x), e1(x), e2(x))

# Identity, composition, congruence, associativity & unit laws
def gen_id(~A: GenSetoid) -> GenHom<A, A>:
  GenHom{x => x, _ => _ => e => e}

def gen_comp(~A: GenSetoid, ~B: GenSetoid, ~C: GenSetoid, ~g: GenHom<B, C>, ~f: GenHom<A, B>) -> GenHom<A, C>:
  GenHom{
    x => GenHom.fn(B, C, g, GenHom.fn(A, B, f, x)),
    +a1 => +a2 => e => GenHom.resp(B, C, g, GenHom.fn(A, B, f, a1), GenHom.fn(A, B, f, a2), GenHom.resp(A, B, f, a1, a2, e))
  }

def gen_id_left(~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<A, B>) -> GenHom.eq(A, B, gen_comp(~A, ~B, ~B, ~gen_id(~B), ~f), f):
  +x => GenSetoid.eq_refl(B, GenHom.fn(A, B, f, x))

def gen_id_right(~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<A, B>) -> GenHom.eq(A, B, gen_comp(~A, ~A, ~B, ~f, ~gen_id(~A)), f):
  +x => GenSetoid.eq_refl(B, GenHom.fn(A, B, f, x))

def gen_comp_assoc(~A: GenSetoid, ~B: GenSetoid, ~C: GenSetoid, ~D: GenSetoid, ~h: GenHom<C, D>, ~g: GenHom<B, C>, ~f: GenHom<A, B>) ->
  GenHom.eq(A, D,
    gen_comp(~A, ~B, ~D, ~gen_comp(~B, ~C, ~D, ~h, ~g), ~f),
    gen_comp(~A, ~C, ~D, ~h, ~gen_comp(~A, ~B, ~C, ~g, ~f))):
  +x => GenSetoid.eq_refl(D, GenHom.fn(C, D, h, GenHom.fn(B, C, g, GenHom.fn(A, B, f, x))))

def gen_comp_congr(~A: GenSetoid, ~B: GenSetoid, ~C: GenSetoid, ~g1: GenHom<B, C>, ~g2: GenHom<B, C>, ~f1: GenHom<A, B>, ~f2: GenHom<A, B>, eg: GenHom.eq(B, C, g1, g2), ef: GenHom.eq(A, B, f1, f2)) ->
  GenHom.eq(A, C, gen_comp(~A, ~B, ~C, ~g1, ~f1), gen_comp(~A, ~B, ~C, ~g2, ~f2)):
  +x => GenSetoid.eq_trans(C,
    GenHom.fn(B, C, g1, GenHom.fn(A, B, f1, x)),
    GenHom.fn(B, C, g1, GenHom.fn(A, B, f2, x)),
    GenHom.fn(B, C, g2, GenHom.fn(A, B, f2, x)),
    GenHom.resp(B, C, g1, GenHom.fn(A, B, f1, x), GenHom.fn(A, B, f2, x), ef(x)),
    eg(GenHom.fn(A, B, f2, x)))

# Isomorphism and Monomorphism predicates on `GenSetoid`
type GenIso<-A: GenSetoid, -B: GenSetoid> is Type:
  GenIso{
    fwd: GenHom<A, B>,
    bwd: GenHom<B, A>,
    bwd_fwd: @+a: GenSetoid.Carrier(A) -> GenSetoid.eq(A, GenHom.fn(B, A, bwd, GenHom.fn(A, B, fwd, a)), a),
    fwd_bwd: @+b: GenSetoid.Carrier(B) -> GenSetoid.eq(B, GenHom.fn(A, B, fwd, GenHom.fn(B, A, bwd, b)), b)
  }

def GenIso.fwd(-A: GenSetoid, -B: GenSetoid, I: GenIso<A, B>) -> GenHom<A, B>: GenIso{fwd, _, _, _} = I; fwd
def GenIso.bwd(-A: GenSetoid, -B: GenSetoid, I: GenIso<A, B>) -> GenHom<B, A>: GenIso{_, bwd, _, _} = I; bwd

# Elementwise injectivity (= monicity in setoids, proved equivalent below!)
def GenMonic(-A: GenSetoid, -B: GenSetoid, m: GenHom<A, B>) -> Type:
  @+a1: GenSetoid.Carrier(A) -> @+a2: GenSetoid.Carrier(A) ->
  GenSetoid.eq(B, GenHom.fn(A, B, m, a1), GenHom.fn(A, B, m, a2)) -> GenSetoid.eq(A, a1, a2)

def gen_monic_cancel(~A: GenSetoid, ~B: GenSetoid, ~m: GenHom<A, B>, ~X: GenSetoid, ~f: GenHom<X, A>, ~g: GenHom<X, A>, hm: GenMonic(A, B, m),
  h: GenHom.eq(X, B, gen_comp(~X, ~A, ~B, ~m, ~f), gen_comp(~X, ~A, ~B, ~m, ~g))) -> GenHom.eq(X, A, f, g):
  +x => hm(GenHom.fn(X, A, f, x), GenHom.fn(X, A, g, x), h(x))

# Higher-order morphisms: `Hom01` (`GenSetoid -> TypeSetoid`) and `Hom11` (`TypeSetoid -> TypeSetoid`)
type Hom01<-A: GenSetoid, -B: TypeSetoid> is Type:
  Hom01{
    fn: GenSetoid.Carrier(A) -> TypeSetoid.Carrier(B),
    resp: @+a1: GenSetoid.Carrier(A) -> @+a2: GenSetoid.Carrier(A) ->
          GenSetoid.eq(A, a1, a2) -> TypeSetoid.eq(B, fn(a1), fn(a2))
  }

def Hom01.fn(-A: GenSetoid, -B: TypeSetoid, f: Hom01<A, B>, a: GenSetoid.Carrier(A)) -> TypeSetoid.Carrier(B):
  Hom01{fn, _} = f; fn(a)

def Hom01.resp(-A: GenSetoid, -B: TypeSetoid, f: Hom01<A, B>, +a1: GenSetoid.Carrier(A), +a2: GenSetoid.Carrier(A), e: GenSetoid.eq(A, a1, a2)) -> TypeSetoid.eq(B, Hom01.fn(A, B, f, a1), Hom01.fn(A, B, f, a2)):
  Hom01{_, resp} = f; resp(a1, a2, e)

def Hom01.eq(-A: GenSetoid, -B: TypeSetoid, f: Hom01<A, B>, g: Hom01<A, B>) -> Type:
  @+x: GenSetoid.Carrier(A) -> TypeSetoid.eq(B, Hom01.fn(A, B, f, x), Hom01.fn(A, B, g, x))

type Hom11<-A: TypeSetoid, -B: TypeSetoid> is Type:
  Hom11{
    fn: TypeSetoid.Carrier(A) -> TypeSetoid.Carrier(B),
    resp: @a1: TypeSetoid.Carrier(A) -> @a2: TypeSetoid.Carrier(A) ->
          TypeSetoid.eq(A, a1, a2) -> TypeSetoid.eq(B, fn(a1), fn(a2))
  }

def Hom11.fn(-A: TypeSetoid, -B: TypeSetoid, f: Hom11<A, B>, a: TypeSetoid.Carrier(A)) -> TypeSetoid.Carrier(B):
  Hom11{fn, _} = f; fn(a)

def Hom11.resp(-A: TypeSetoid, -B: TypeSetoid, f: Hom11<A, B>, a1: TypeSetoid.Carrier(A), a2: TypeSetoid.Carrier(A), e: TypeSetoid.eq(A, a1, a2)) -> TypeSetoid.eq(B, Hom11.fn(A, B, f, a1), Hom11.fn(A, B, f, a2)):
  Hom11{_, resp} = f; resp(a1, a2, e)

def Hom11.eq(-A: TypeSetoid, -B: TypeSetoid, f: Hom11<A, B>, g: Hom11<A, B>) -> Type:
  @x: TypeSetoid.Carrier(A) -> TypeSetoid.eq(B, Hom11.fn(A, B, f, x), Hom11.fn(A, B, g, x))

def hom01_of_gen(~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<A, B>) -> Hom01<A, lift_setoid(~B)>:
  Hom01{
    x => GenHom.fn(A, B, f, x),
    +a1 => +a2 => e => GenHom.resp(A, B, f, a1, a2, e)
  }

def hom01_comp01(~A: GenSetoid, ~B: GenSetoid, ~C: TypeSetoid, ~g: Hom01<B, C>, ~f: GenHom<A, B>) -> Hom01<A, C>:
  Hom01{
    x => Hom01.fn(B, C, g, GenHom.fn(A, B, f, x)),
    +a1 => +a2 => e => Hom01.resp(B, C, g, GenHom.fn(A, B, f, a1), GenHom.fn(A, B, f, a2), GenHom.resp(A, B, f, a1, a2, e))
  }

def hom01_comp11(~A: GenSetoid, ~B: TypeSetoid, ~C: TypeSetoid, ~g: Hom11<B, C>, ~f: Hom01<A, B>) -> Hom01<A, C>:
  Hom01{
    x => Hom11.fn(B, C, g, Hom01.fn(A, B, f, x)),
    +a1 => +a2 => e => Hom11.resp(B, C, g, Hom01.fn(A, B, f, a1), Hom01.fn(A, B, f, a2), Hom01.resp(A, B, f, a1, a2, e))
  }

def hom11_of_hom01(~A: GenSetoid, ~B: TypeSetoid, ~f: Hom01<A, B>) -> Hom11<lift_setoid(~A), B>:
  Hom11{
    x => Hom01.fn(A, B, f, x),
    a1 => a2 => e => Hom01.resp(A, B, f, a1, a2, e)
  }

# Concrete non-trivial `GenSetoid`s (beyond finite `SimpleTy`!)
def UnitSetoid() -> GenSetoid:
  GenSetoid{
    Unit,
    a => b => {a == b : Unit},
    _ => {==},
    +a => +b => h => Equal.sym(Unit, a, b, h),
    +a => +b => +c => h1 => h2 => Equal.trans(Unit, a, b, c, h1, h2)
  }

def BoolSetoid() -> GenSetoid:
  GenSetoid{
    Bool,
    a => b => {a == b : Bool},
    _ => {==},
    +a => +b => h => Equal.sym(Bool, a, b, h),
    +a => +b => +c => h1 => h2 => Equal.trans(Bool, a, b, c, h1, h2)
  }

def NatSetoid() -> GenSetoid:
  GenSetoid{
    Nat,
    a => b => {a == b : Nat},
    _ => {==},
    +a => +b => h => Equal.sym(Nat, a, b, h),
    +a => +b => +c => h1 => h2 => Equal.trans(Nat, a, b, c, h1, h2)
  }

# Non-discrete quotient setoid of exact rationals `B.Q` modulo `B.Q.eq`
def QSetoid() -> GenSetoid:
  GenSetoid{
    B.Q,
    a => b => B.Q.eq(a, b),
    +a => B.Q.eq_refl(a),
    +a => +b => h => B.Q.eq_sym(a, b, h),
    +a => +b => +c => h1 => h2 => B.Q.eq_trans(a, b, c, h1, h2)
  }

# Binary natural numbers setoid `B.BNat` (used for NNO categoricity witness!)
def BNatSetoid() -> GenSetoid:
  GenSetoid{
    B.BNat,
    a => b => {a == b : B.BNat},
    _ => {==},
    +a => +b => h => Equal.sym(B.BNat, a, b, h),
    +a => +b => +c => h1 => h2 => Equal.trans(B.BNat, a, b, c, h1, h2)
  }

# ----------------------------------------------------------------------------
# 2. Full Finite Limits + CCC + NNO Structure on `GenSetoid`
# ----------------------------------------------------------------------------

# --- 2.1 Terminal Object (`UnitSetoid`) ---

def unit_eq_all(u: Unit) -> {u == Unit{} : Unit}:
  match u:
    case Unit{}: {==}

def unit_bang(~A: GenSetoid) -> GenHom<A, UnitSetoid()>:
  GenHom{_ => Unit{}, _ => _ => _ => {==}}

def unit_bang_uniq(~A: GenSetoid, ~f: GenHom<A, UnitSetoid()>) -> GenHom.eq(A, UnitSetoid(), f, unit_bang(~A)):
  +x => unit_eq_all(GenHom.fn(A, UnitSetoid(), f, x))

def unit_const(~A: GenSetoid, +a: GenSetoid.Carrier(A)) -> GenHom<UnitSetoid(), A>:
  GenHom{_ => a, _ => _ => _ => GenSetoid.eq_refl(A, a)}

# Monicity from categorical cancellation <=> elementwise injectivity
def gen_monic_of_cat_monic(~A: GenSetoid, ~B: GenSetoid, ~m: GenHom<A, B>,
  hcat: @+a1: GenSetoid.Carrier(A) -> @+a2: GenSetoid.Carrier(A) ->
        GenHom.eq(UnitSetoid(), B, gen_comp(~UnitSetoid(), ~A, ~B, ~m, ~unit_const(~A, a1)), gen_comp(~UnitSetoid(), ~A, ~B, ~m, ~unit_const(~A, a2))) ->
        GenHom.eq(UnitSetoid(), A, unit_const(~A, a1), unit_const(~A, a2))) -> GenMonic(A, B, m):
  +a1 => +a2 => h => hcat(a1, a2, _ => h)(Unit{})

# --- 2.2 Binary Products (`ProdSetoid`) ---

def prod_eq(~A: GenSetoid, ~B: GenSetoid, p: TC.Prod2<GenSetoid.Carrier(A), GenSetoid.Carrier(B)>, q: TC.Prod2<GenSetoid.Carrier(A), GenSetoid.Carrier(B)>) -> Data:
  TC.Prod2{a1, b1} = p
  TC.Prod2{a2, b2} = q
  B.PAnd<&2, &2, GenSetoid.eq(A, a1, a2), GenSetoid.eq(B, b1, b2)>

def prod_eq_refl(~A: GenSetoid, ~B: GenSetoid, +p: TC.Prod2<GenSetoid.Carrier(A), GenSetoid.Carrier(B)>) -> prod_eq(~A, ~B, p, p):
  match p:
    case TC.Prod2{+a, +b}: B.AndIntro{GenSetoid.eq_refl(A, a), GenSetoid.eq_refl(B, b)}

def prod_eq_sym(~A: GenSetoid, ~B: GenSetoid, +p: TC.Prod2<GenSetoid.Carrier(A), GenSetoid.Carrier(B)>, +q: TC.Prod2<GenSetoid.Carrier(A), GenSetoid.Carrier(B)>, h: prod_eq(~A, ~B, p, q)) -> prod_eq(~A, ~B, q, p):
  match p q h:
    case TC.Prod2{+a1, +b1} TC.Prod2{+a2, +b2} B.AndIntro{ha, hb}:
      B.AndIntro{GenSetoid.eq_sym(A, a1, a2, ha), GenSetoid.eq_sym(B, b1, b2, hb)}

def prod_eq_trans(~A: GenSetoid, ~B: GenSetoid, +p: TC.Prod2<GenSetoid.Carrier(A), GenSetoid.Carrier(B)>, +q: TC.Prod2<GenSetoid.Carrier(A), GenSetoid.Carrier(B)>, +r: TC.Prod2<GenSetoid.Carrier(A), GenSetoid.Carrier(B)>, h1: prod_eq(~A, ~B, p, q), h2: prod_eq(~A, ~B, q, r)) -> prod_eq(~A, ~B, p, r):
  match p q r h1 h2:
    case TC.Prod2{+a1, +b1} TC.Prod2{+a2, +b2} TC.Prod2{+a3, +b3} B.AndIntro{ha1, hb1} B.AndIntro{ha2, hb2}:
      B.AndIntro{GenSetoid.eq_trans(A, a1, a2, a3, ha1, ha2), GenSetoid.eq_trans(B, b1, b2, b3, hb1, hb2)}

def ProdSetoid(~A: GenSetoid, ~B: GenSetoid) -> GenSetoid:
  GenSetoid{
    TC.Prod2<GenSetoid.Carrier(A), GenSetoid.Carrier(B)>,
    p => q => prod_eq(~A, ~B, p, q),
    +p => prod_eq_refl(~A, ~B, p),
    +p => +q => h => prod_eq_sym(~A, ~B, p, q, h),
    +p => +q => +r => h1 => h2 => prod_eq_trans(~A, ~B, p, q, r, h1, h2)
  }

def prod_fst_resp(~A: GenSetoid, ~B: GenSetoid, +p: TC.Prod2<GenSetoid.Carrier(A), GenSetoid.Carrier(B)>, +q: TC.Prod2<GenSetoid.Carrier(A), GenSetoid.Carrier(B)>, h: prod_eq(~A, ~B, p, q)) -> GenSetoid.eq(A, TC.Prod2.fst(GenSetoid.Carrier(A), GenSetoid.Carrier(B), p), TC.Prod2.fst(GenSetoid.Carrier(A), GenSetoid.Carrier(B), q)):
  match p q h:
    case TC.Prod2{_, _} TC.Prod2{_, _} B.AndIntro{ha, _}: ha

def prod_snd_resp(~A: GenSetoid, ~B: GenSetoid, +p: TC.Prod2<GenSetoid.Carrier(A), GenSetoid.Carrier(B)>, +q: TC.Prod2<GenSetoid.Carrier(A), GenSetoid.Carrier(B)>, h: prod_eq(~A, ~B, p, q)) -> GenSetoid.eq(B, TC.Prod2.snd(GenSetoid.Carrier(A), GenSetoid.Carrier(B), p), TC.Prod2.snd(GenSetoid.Carrier(A), GenSetoid.Carrier(B), q)):
  match p q h:
    case TC.Prod2{_, _} TC.Prod2{_, _} B.AndIntro{_, hb}: hb

def prod_fst(~A: GenSetoid, ~B: GenSetoid) -> GenHom<ProdSetoid(~A, ~B), A>:
  GenHom{
    p => TC.Prod2.fst(GenSetoid.Carrier(A), GenSetoid.Carrier(B), p),
    +p => +q => h => prod_fst_resp(~A, ~B, p, q, h)
  }

def prod_snd(~A: GenSetoid, ~B: GenSetoid) -> GenHom<ProdSetoid(~A, ~B), B>:
  GenHom{
    p => TC.Prod2.snd(GenSetoid.Carrier(A), GenSetoid.Carrier(B), p),
    +p => +q => h => prod_snd_resp(~A, ~B, p, q, h)
  }

def prod_pair(~X: GenSetoid, ~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<X, A>, ~g: GenHom<X, B>) -> GenHom<X, ProdSetoid(~A, ~B)>:
  GenHom{
    +x => TC.Prod2{GenHom.fn(X, A, f, x), GenHom.fn(X, B, g, x)},
    +x1 => +x2 => +ex => B.AndIntro{GenHom.resp(X, A, f, x1, x2, ex), GenHom.resp(X, B, g, x1, x2, ex)}
  }

def prod_fst_pair(~X: GenSetoid, ~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<X, A>, ~g: GenHom<X, B>) ->
  GenHom.eq(X, A, gen_comp(~X, ~ProdSetoid(~A, ~B), ~A, ~prod_fst(~A, ~B), ~prod_pair(~X, ~A, ~B, ~f, ~g)), f):
  +x => GenSetoid.eq_refl(A, GenHom.fn(X, A, f, x))

def prod_snd_pair(~X: GenSetoid, ~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<X, A>, ~g: GenHom<X, B>) ->
  GenHom.eq(X, B, gen_comp(~X, ~ProdSetoid(~A, ~B), ~B, ~prod_snd(~A, ~B), ~prod_pair(~X, ~A, ~B, ~f, ~g)), g):
  +x => GenSetoid.eq_refl(B, GenHom.fn(X, B, g, x))

def prod_pair_uniq.at(~A: GenSetoid, ~B: GenSetoid, +p: TC.Prod2<GenSetoid.Carrier(A), GenSetoid.Carrier(B)>, +a: GenSetoid.Carrier(A), +b: GenSetoid.Carrier(B), ha: GenSetoid.eq(A, TC.Prod2.fst(GenSetoid.Carrier(A), GenSetoid.Carrier(B), p), a), hb: GenSetoid.eq(B, TC.Prod2.snd(GenSetoid.Carrier(A), GenSetoid.Carrier(B), p), b)) -> prod_eq(~A, ~B, p, TC.Prod2{a, b}):
  match p ha hb:
    case TC.Prod2{_, _} ha hb: B.AndIntro{ha, hb}

def prod_pair_uniq(~X: GenSetoid, ~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<X, A>, ~g: GenHom<X, B>, ~h: GenHom<X, ProdSetoid(~A, ~B)>,
  hf: GenHom.eq(X, A, gen_comp(~X, ~ProdSetoid(~A, ~B), ~A, ~prod_fst(~A, ~B), ~h), f),
  hg: GenHom.eq(X, B, gen_comp(~X, ~ProdSetoid(~A, ~B), ~B, ~prod_snd(~A, ~B), ~h), g)) ->
  GenHom.eq(X, ProdSetoid(~A, ~B), h, prod_pair(~X, ~A, ~B, ~f, ~g)):
  +x => prod_pair_uniq.at(~A, ~B, GenHom.fn(X, ProdSetoid(~A, ~B), h, x), GenHom.fn(X, A, f, x), GenHom.fn(X, B, g, x), hf(x), hg(x))

# --- 2.3 Equalizers (`EqSetoid`) & Arbitrary Pullbacks (`PullbackSetoid`) ---

type EqElem<-A: GenSetoid, -B: GenSetoid, -f: GenHom<A, B>, -g: GenHom<A, B>> is Data:
  EqElem{val: GenSetoid.Carrier(A), eq_proof: GenSetoid.eq(B, GenHom.fn(A, B, f, val), GenHom.fn(A, B, g, val))}

def EqElem.val(-A: GenSetoid, -B: GenSetoid, -f: GenHom<A, B>, -g: GenHom<A, B>, e: EqElem<A, B, f, g>) -> GenSetoid.Carrier(A):
  EqElem{v, _} = e; v

def EqElem.eq_proof(-A: GenSetoid, -B: GenSetoid, -f: GenHom<A, B>, -g: GenHom<A, B>, e: EqElem<A, B, f, g>) -> GenSetoid.eq(B, GenHom.fn(A, B, f, EqElem.val(A, B, f, g, e)), GenHom.fn(A, B, g, EqElem.val(A, B, f, g, e))):
  match e:
    case EqElem{_, pf}: pf

def EqSetoid(~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<A, B>, ~g: GenHom<A, B>) -> GenSetoid:
  GenSetoid{
    EqElem<A, B, f, g>,
    e1 => e2 => GenSetoid.eq(A, EqElem.val(A, B, f, g, e1), EqElem.val(A, B, f, g, e2)),
    +e => GenSetoid.eq_refl(A, EqElem.val(A, B, f, g, e)),
    +e1 => +e2 => h => GenSetoid.eq_sym(A, EqElem.val(A, B, f, g, e1), EqElem.val(A, B, f, g, e2), h),
    +e1 => +e2 => +e3 => h1 => h2 => GenSetoid.eq_trans(A, EqElem.val(A, B, f, g, e1), EqElem.val(A, B, f, g, e2), EqElem.val(A, B, f, g, e3), h1, h2)
  }

def eq_arr(~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<A, B>, ~g: GenHom<A, B>) -> GenHom<EqSetoid(~A, ~B, ~f, ~g), A>:
  GenHom{e => EqElem.val(A, B, f, g, e), _ => _ => h => h}

def eq_comm(~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<A, B>, ~g: GenHom<A, B>) ->
  GenHom.eq(EqSetoid(~A, ~B, ~f, ~g), B,
    gen_comp(~EqSetoid(~A, ~B, ~f, ~g), ~A, ~B, ~f, ~eq_arr(~A, ~B, ~f, ~g)),
    gen_comp(~EqSetoid(~A, ~B, ~f, ~g), ~A, ~B, ~g, ~eq_arr(~A, ~B, ~f, ~g))):
  +e => EqElem.eq_proof(A, B, f, g, e)

def eq_arr_monic(~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<A, B>, ~g: GenHom<A, B>) -> GenMonic(EqSetoid(~A, ~B, ~f, ~g), A, eq_arr(~A, ~B, ~f, ~g)):
  _ => _ => h => h

def eq_lift(~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<A, B>, ~g: GenHom<A, B>, ~X: GenSetoid, ~h: GenHom<X, A>,
  pf: GenHom.eq(X, B, gen_comp(~X, ~A, ~B, ~f, ~h), gen_comp(~X, ~A, ~B, ~g, ~h))) -> GenHom<X, EqSetoid(~A, ~B, ~f, ~g)>:
  GenHom{
    +x => EqElem{GenHom.fn(X, A, h, x), pf(x)},
    +x1 => +x2 => ex => GenHom.resp(X, A, h, x1, x2, ex)
  }

def eq_lift_comm(~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<A, B>, ~g: GenHom<A, B>, ~X: GenSetoid, ~h: GenHom<X, A>,
  ~pf: GenHom.eq(X, B, gen_comp(~X, ~A, ~B, ~f, ~h), gen_comp(~X, ~A, ~B, ~g, ~h))) ->
  GenHom.eq(X, A, gen_comp(~X, ~EqSetoid(~A, ~B, ~f, ~g), ~A, ~eq_arr(~A, ~B, ~f, ~g), ~eq_lift(~A, ~B, ~f, ~g, ~X, ~h, pf)), h):
  +x => GenSetoid.eq_refl(A, GenHom.fn(X, A, h, x))

def eq_uniq(~A: GenSetoid, ~B: GenSetoid, ~f: GenHom<A, B>, ~g: GenHom<A, B>, ~X: GenSetoid, ~h: GenHom<X, A>,
  ~pf: GenHom.eq(X, B, gen_comp(~X, ~A, ~B, ~f, ~h), gen_comp(~X, ~A, ~B, ~g, ~h)),
  ~k: GenHom<X, EqSetoid(~A, ~B, ~f, ~g)>,
  hk: GenHom.eq(X, A, gen_comp(~X, ~EqSetoid(~A, ~B, ~f, ~g), ~A, ~eq_arr(~A, ~B, ~f, ~g), ~k), h)) ->
  GenHom.eq(X, EqSetoid(~A, ~B, ~f, ~g), k, eq_lift(~A, ~B, ~f, ~g, ~X, ~h, pf)):
  +x => hk(x)

# Arbitrary Pullbacks from Products + Equalizers
def pb_leg_f(~A: GenSetoid, ~B: GenSetoid, ~D: GenSetoid, ~f: GenHom<A, D>) -> GenHom<ProdSetoid(~A, ~B), D>:
  gen_comp(~ProdSetoid(~A, ~B), ~A, ~D, ~f, ~prod_fst(~A, ~B))

def pb_leg_g(~A: GenSetoid, ~B: GenSetoid, ~D: GenSetoid, ~g: GenHom<B, D>) -> GenHom<ProdSetoid(~A, ~B), D>:
  gen_comp(~ProdSetoid(~A, ~B), ~B, ~D, ~g, ~prod_snd(~A, ~B))

def PullbackSetoid(~A: GenSetoid, ~B: GenSetoid, ~D: GenSetoid, ~f: GenHom<A, D>, ~g: GenHom<B, D>) -> GenSetoid:
  EqSetoid(~ProdSetoid(~A, ~B), ~D, ~pb_leg_f(~A, ~B, ~D, ~f), ~pb_leg_g(~A, ~B, ~D, ~g))

def pb_l(~A: GenSetoid, ~B: GenSetoid, ~D: GenSetoid, ~f: GenHom<A, D>, ~g: GenHom<B, D>) -> GenHom<PullbackSetoid(~A, ~B, ~D, ~f, ~g), A>:
  gen_comp(~PullbackSetoid(~A, ~B, ~D, ~f, ~g), ~ProdSetoid(~A, ~B), ~A, ~prod_fst(~A, ~B), ~eq_arr(~ProdSetoid(~A, ~B), ~D, ~pb_leg_f(~A, ~B, ~D, ~f), ~pb_leg_g(~A, ~B, ~D, ~g)))

def pb_r(~A: GenSetoid, ~B: GenSetoid, ~D: GenSetoid, ~f: GenHom<A, D>, ~g: GenHom<B, D>) -> GenHom<PullbackSetoid(~A, ~B, ~D, ~f, ~g), B>:
  gen_comp(~PullbackSetoid(~A, ~B, ~D, ~f, ~g), ~ProdSetoid(~A, ~B), ~B, ~prod_snd(~A, ~B), ~eq_arr(~ProdSetoid(~A, ~B), ~D, ~pb_leg_f(~A, ~B, ~D, ~f), ~pb_leg_g(~A, ~B, ~D, ~g)))

def pb_comm(~A: GenSetoid, ~B: GenSetoid, ~D: GenSetoid, ~f: GenHom<A, D>, ~g: GenHom<B, D>) ->
  GenHom.eq(PullbackSetoid(~A, ~B, ~D, ~f, ~g), D,
    gen_comp(~PullbackSetoid(~A, ~B, ~D, ~f, ~g), ~A, ~D, ~f, ~pb_l(~A, ~B, ~D, ~f, ~g)),
    gen_comp(~PullbackSetoid(~A, ~B, ~D, ~f, ~g), ~B, ~D, ~g, ~pb_r(~A, ~B, ~D, ~f, ~g))):
  eq_comm(~ProdSetoid(~A, ~B), ~D, ~pb_leg_f(~A, ~B, ~D, ~f), ~pb_leg_g(~A, ~B, ~D, ~g))

def pb_lift(~A: GenSetoid, ~B: GenSetoid, ~D: GenSetoid, ~f: GenHom<A, D>, ~g: GenHom<B, D>, ~X: GenSetoid, ~p: GenHom<X, A>, ~q: GenHom<X, B>,
  e: GenHom.eq(X, D, gen_comp(~X, ~A, ~D, ~f, ~p), gen_comp(~X, ~B, ~D, ~g, ~q))) -> GenHom<X, PullbackSetoid(~A, ~B, ~D, ~f, ~g)>:
  eq_lift(~ProdSetoid(~A, ~B), ~D, ~pb_leg_f(~A, ~B, ~D, ~f), ~pb_leg_g(~A, ~B, ~D, ~g), ~X, ~prod_pair(~X, ~A, ~B, ~p, ~q), e)

def pb_lift_l(~A: GenSetoid, ~B: GenSetoid, ~D: GenSetoid, ~f: GenHom<A, D>, ~g: GenHom<B, D>, ~X: GenSetoid, ~p: GenHom<X, A>, ~q: GenHom<X, B>,
  ~e: GenHom.eq(X, D, gen_comp(~X, ~A, ~D, ~f, ~p), gen_comp(~X, ~B, ~D, ~g, ~q))) ->
  GenHom.eq(X, A, gen_comp(~X, ~PullbackSetoid(~A, ~B, ~D, ~f, ~g), ~A, ~pb_l(~A, ~B, ~D, ~f, ~g), ~pb_lift(~A, ~B, ~D, ~f, ~g, ~X, ~p, ~q, e)), p):
  +x => GenSetoid.eq_refl(A, GenHom.fn(X, A, p, x))

def pb_lift_r(~A: GenSetoid, ~B: GenSetoid, ~D: GenSetoid, ~f: GenHom<A, D>, ~g: GenHom<B, D>, ~X: GenSetoid, ~p: GenHom<X, A>, ~q: GenHom<X, B>,
  ~e: GenHom.eq(X, D, gen_comp(~X, ~A, ~D, ~f, ~p), gen_comp(~X, ~B, ~D, ~g, ~q))) ->
  GenHom.eq(X, B, gen_comp(~X, ~PullbackSetoid(~A, ~B, ~D, ~f, ~g), ~B, ~pb_r(~A, ~B, ~D, ~f, ~g), ~pb_lift(~A, ~B, ~D, ~f, ~g, ~X, ~p, ~q, e)), q):
  +x => GenSetoid.eq_refl(B, GenHom.fn(X, B, q, x))

def pb_uniq(~A: GenSetoid, ~B: GenSetoid, ~D: GenSetoid, ~f: GenHom<A, D>, ~g: GenHom<B, D>, ~X: GenSetoid, ~p: GenHom<X, A>, ~q: GenHom<X, B>,
  ~e: GenHom.eq(X, D, gen_comp(~X, ~A, ~D, ~f, ~p), gen_comp(~X, ~B, ~D, ~g, ~q)),
  ~k: GenHom<X, PullbackSetoid(~A, ~B, ~D, ~f, ~g)>,
  hl: GenHom.eq(X, A, gen_comp(~X, ~PullbackSetoid(~A, ~B, ~D, ~f, ~g), ~A, ~pb_l(~A, ~B, ~D, ~f, ~g), ~k), p),
  hr: GenHom.eq(X, B, gen_comp(~X, ~PullbackSetoid(~A, ~B, ~D, ~f, ~g), ~B, ~pb_r(~A, ~B, ~D, ~f, ~g), ~k), q)) ->
  GenHom.eq(X, PullbackSetoid(~A, ~B, ~D, ~f, ~g), k, pb_lift(~A, ~B, ~D, ~f, ~g, ~X, ~p, ~q, e)):
  +x => prod_pair_uniq.at(~A, ~B, EqElem.val(ProdSetoid(~A, ~B), D, pb_leg_f(~A, ~B, ~D, ~f), pb_leg_g(~A, ~B, ~D, ~g), GenHom.fn(X, PullbackSetoid(~A, ~B, ~D, ~f, ~g), k, x)), GenHom.fn(X, A, p, x), GenHom.fn(X, B, q, x), hl(x), hr(x))

# --- 2.4 Exponentials (`ExpSetoid1` & `ExpSetoid`) with Full β/η Universal Property ---

# Logical-relation / PER equivalence on function setoids (proved equivalent
# to pointwise `Hom01.eq` below, giving 1-line linear `eval.resp`!)
def ExpHomEq(-A: GenSetoid, -B: TypeSetoid, f1: Hom01<A, B>, f2: Hom01<A, B>) -> Type:
  @+a1: GenSetoid.Carrier(A) -> @+a2: GenSetoid.Carrier(A) ->
  GenSetoid.eq(A, a1, a2) -> TypeSetoid.eq(B, Hom01.fn(A, B, f1, a1), Hom01.fn(A, B, f2, a2))

def exp_eq_to_pointwise(~A: GenSetoid, ~B: TypeSetoid, -f1: Hom01<A, B>, -f2: Hom01<A, B>, h: ExpHomEq(A, B, f1, f2)) -> Hom01.eq(A, B, f1, f2):
  +a => h(a, a, GenSetoid.eq_refl(A, a))

def pointwise_to_exp_eq(~A: GenSetoid, ~B: TypeSetoid, ~f1: Hom01<A, B>, ~f2: Hom01<A, B>, h: Hom01.eq(A, B, f1, f2)) -> ExpHomEq(A, B, f1, f2):
  +a1 => +a2 => ea =>
    TypeSetoid.eq_trans(B, Hom01.fn(A, B, f1, a1), Hom01.fn(A, B, f1, a2), Hom01.fn(A, B, f2, a2),
      Hom01.resp(A, B, f1, a1, a2, ea), h(a2))

def exp_eq_refl(-A: GenSetoid, -B: TypeSetoid, f: Hom01<A, B>) -> ExpHomEq(A, B, f, f):
  match f:
    case Hom01{_, resp}: resp

def exp_eq_sym(~A: GenSetoid, ~B: TypeSetoid, f1: Hom01<A, B>, f2: Hom01<A, B>, ef: ExpHomEq(A, B, f1, f2)) -> ExpHomEq(A, B, f2, f1):
  +a1 => +a2 => ea =>
    TypeSetoid.eq_sym(B, Hom01.fn(A, B, f1, a2), Hom01.fn(A, B, f2, a1),
      ef(a2, a1, GenSetoid.eq_sym(A, a1, a2, ea)))

def exp_eq_trans(~A: GenSetoid, ~B: TypeSetoid, f1: Hom01<A, B>, f2: Hom01<A, B>, f3: Hom01<A, B>, ef12: ExpHomEq(A, B, f1, f2), ef23: ExpHomEq(A, B, f2, f3)) -> ExpHomEq(A, B, f1, f3):
  +a1 => +a2 => ea =>
    TypeSetoid.eq_trans(B, Hom01.fn(A, B, f1, a1), Hom01.fn(A, B, f2, a2), Hom01.fn(A, B, f3, a2),
      ef12(a1, a2, ea), ef23(a2, a2, GenSetoid.eq_refl(A, a2)))

def ExpSetoid1(~A: GenSetoid, ~B: TypeSetoid) -> TypeSetoid:
  TypeSetoid{
    Hom01<A, B>,
    f1 => f2 => ExpHomEq(A, B, f1, f2),
    f => exp_eq_refl(A, B, f),
    f1 => f2 => ef => exp_eq_sym(~A, ~B, f1, f2, ef),
    f1 => f2 => f3 => ef12 => ef23 => exp_eq_trans(~A, ~B, f1, f2, f3, ef12, ef23)
  }

def ExpSetoid(~A: GenSetoid, ~B: GenSetoid) -> TypeSetoid:
  ExpSetoid1(~A, ~lift_setoid(~B))

# Mixed product `S × A` (`TypeSetoid × GenSetoid -> TypeSetoid`) for `eval`
type Prod10Elem<-S: TypeSetoid, -A: GenSetoid> is Type:
  P10{fst: TypeSetoid.Carrier(S), snd: GenSetoid.Carrier(A)}

def Prod10Elem.fst(-S: TypeSetoid, -A: GenSetoid, p: Prod10Elem<S, A>) -> TypeSetoid.Carrier(S):
  P10{x, _} = p; x

def Prod10Elem.snd(-S: TypeSetoid, -A: GenSetoid, p: Prod10Elem<S, A>) -> GenSetoid.Carrier(A):
  P10{_, y} = p; y

type Prod10Eq<-S: TypeSetoid, -A: GenSetoid, -p: Prod10Elem<S, A>, -q: Prod10Elem<S, A>> is Type:
  P10Eq{efst: TypeSetoid.eq(S, Prod10Elem.fst(S, A, p), Prod10Elem.fst(S, A, q)),
        esnd: GenSetoid.eq(A, Prod10Elem.snd(S, A, p), Prod10Elem.snd(S, A, q))}

def p10_refl(~S: TypeSetoid, ~A: GenSetoid, p: Prod10Elem<S, A>) -> Prod10Eq<S, A, p, p>:
  match p:
    case P10{s, +a}: P10Eq{TypeSetoid.eq_refl(S, s), GenSetoid.eq_refl(A, a)}

def p10_sym(~S: TypeSetoid, ~A: GenSetoid, p: Prod10Elem<S, A>, q: Prod10Elem<S, A>, e: Prod10Eq<S, A, p, q>) -> Prod10Eq<S, A, q, p>:
  match p q e:
    case P10{s1, +a1} P10{s2, +a2} P10Eq{es, ea}:
      P10Eq{TypeSetoid.eq_sym(S, s1, s2, es), GenSetoid.eq_sym(A, a1, a2, ea)}

def p10_trans(~S: TypeSetoid, ~A: GenSetoid, p: Prod10Elem<S, A>, q: Prod10Elem<S, A>, r: Prod10Elem<S, A>, e1: Prod10Eq<S, A, p, q>, e2: Prod10Eq<S, A, q, r>) -> Prod10Eq<S, A, p, r>:
  match p q r e1 e2:
    case P10{s1, +a1} P10{s2, +a2} P10{s3, +a3} P10Eq{es1, ea1} P10Eq{es2, ea2}:
      P10Eq{TypeSetoid.eq_trans(S, s1, s2, s3, es1, es2), GenSetoid.eq_trans(A, a1, a2, a3, ea1, ea2)}

def Prod10(~S: TypeSetoid, ~A: GenSetoid) -> TypeSetoid:
  TypeSetoid{
    Prod10Elem<S, A>,
    p => q => Prod10Eq<S, A, p, q>,
    p => p10_refl(~S, ~A, p),
    p => q => e => p10_sym(~S, ~A, p, q, e),
    p => q => r => e1 => e2 => p10_trans(~S, ~A, p, q, r, e1, e2)
  }

def exp_eval1_fn(~A: GenSetoid, ~B: TypeSetoid, p: Prod10Elem<ExpSetoid1(~A, ~B), A>) -> TypeSetoid.Carrier(B):
  match p:
    case P10{f, a}: Hom01.fn(A, B, f, a)

def exp_eval1_resp(~A: GenSetoid, ~B: TypeSetoid, p1: Prod10Elem<ExpSetoid1(~A, ~B), A>, p2: Prod10Elem<ExpSetoid1(~A, ~B), A>, ep: Prod10Eq<ExpSetoid1(~A, ~B), A, p1, p2>) ->
  TypeSetoid.eq(B, exp_eval1_fn(~A, ~B, p1), exp_eval1_fn(~A, ~B, p2)):
  match p1 p2 ep:
    case P10{_, +a1} P10{_, +a2} P10Eq{ef, ea}: ef(a1, a2, ea)

def exp_eval1(~A: GenSetoid, ~B: TypeSetoid) -> Hom11<Prod10(~ExpSetoid1(~A, ~B), ~A), B>:
  Hom11{p => exp_eval1_fn(~A, ~B, p), p1 => p2 => ep => exp_eval1_resp(~A, ~B, p1, p2, ep)}

def exp_eval(~A: GenSetoid, ~B: GenSetoid) -> Hom11<Prod10(~ExpSetoid(~A, ~B), ~A), lift_setoid(~B)>:
  exp_eval1(~A, ~lift_setoid(~B))

# `⟨k ∘ fst, snd⟩ : X × A -> S × A`
def prod10_pair_fst_fn(~X: GenSetoid, ~A: GenSetoid, ~S: TypeSetoid, ~k: Hom01<X, S>, p: TC.Prod2<GenSetoid.Carrier(X), GenSetoid.Carrier(A)>) -> Prod10Elem<S, A>:
  match p:
    case TC.Prod2{x, a}: P10{Hom01.fn(X, S, k, x), a}

def prod10_pair_fst_resp(~X: GenSetoid, ~A: GenSetoid, ~S: TypeSetoid, ~k: Hom01<X, S>, +p1: TC.Prod2<GenSetoid.Carrier(X), GenSetoid.Carrier(A)>, +p2: TC.Prod2<GenSetoid.Carrier(X), GenSetoid.Carrier(A)>, ep: prod_eq(~X, ~A, p1, p2)) ->
  Prod10Eq<S, A, prod10_pair_fst_fn(~X, ~A, ~S, ~k, p1), prod10_pair_fst_fn(~X, ~A, ~S, ~k, p2)>:
  match p1 p2 ep:
    case TC.Prod2{+x1, _} TC.Prod2{+x2, _} B.AndIntro{ex, ea}: P10Eq{Hom01.resp(X, S, k, x1, x2, ex), ea}

def prod10_pair_fst(~X: GenSetoid, ~A: GenSetoid, ~S: TypeSetoid, ~k: Hom01<X, S>) -> Hom01<ProdSetoid(~X, ~A), Prod10(~S, ~A)>:
  Hom01{
    p => prod10_pair_fst_fn(~X, ~A, ~S, ~k, p),
    +p1 => +p2 => ep => prod10_pair_fst_resp(~X, ~A, ~S, ~k, p1, p2, ep)
  }

# Currying `curry : (X × A -> B) -> (X -> B^A)` + full β/η universal property
def exp_curry1(~X: GenSetoid, ~A: GenSetoid, ~B: TypeSetoid, ~h: Hom01<ProdSetoid(~X, ~A), B>) -> Hom01<X, ExpSetoid1(~A, ~B)>:
  Hom01{
    +x => Hom01{
      a => Hom01.fn(ProdSetoid(~X, ~A), B, h, TC.Prod2{x, a}),
      +a1 => +a2 => ea => Hom01.resp(ProdSetoid(~X, ~A), B, h, TC.Prod2{x, a1}, TC.Prod2{x, a2}, B.AndIntro{GenSetoid.eq_refl(X, x), ea})
    },
    +x1 => +x2 => ex => +a1 => +a2 => ea =>
      Hom01.resp(ProdSetoid(~X, ~A), B, h, TC.Prod2{x1, a1}, TC.Prod2{x2, a2}, B.AndIntro{ex, ea})
  }

def exp_curry(~X: GenSetoid, ~A: GenSetoid, ~B: GenSetoid, ~h: GenHom<ProdSetoid(~X, ~A), B>) -> Hom01<X, ExpSetoid(~A, ~B)>:
  exp_curry1(~X, ~A, ~lift_setoid(~B), ~hom01_of_gen(~ProdSetoid(~X, ~A), ~B, ~h))

# β-law: `eval ∘ ⟨curry(h) ∘ fst, snd⟩ ~ h`
def exp_eval_curry1.at(~X: GenSetoid, ~A: GenSetoid, ~B: TypeSetoid, ~h: Hom01<ProdSetoid(~X, ~A), B>, +p: TC.Prod2<GenSetoid.Carrier(X), GenSetoid.Carrier(A)>) ->
  TypeSetoid.eq(B,
    Hom01.fn(ProdSetoid(~X, ~A), B, hom01_comp11(~ProdSetoid(~X, ~A), ~Prod10(~ExpSetoid1(~A, ~B), ~A), ~B, ~exp_eval1(~A, ~B), ~prod10_pair_fst(~X, ~A, ~ExpSetoid1(~A, ~B), ~exp_curry1(~X, ~A, ~B, ~h))), p),
    Hom01.fn(ProdSetoid(~X, ~A), B, h, p)):
  match p:
    case TC.Prod2{+x, +a}: TypeSetoid.eq_refl(B, Hom01.fn(ProdSetoid(~X, ~A), B, h, TC.Prod2{x, a}))

def exp_eval_curry1(~X: GenSetoid, ~A: GenSetoid, ~B: TypeSetoid, ~h: Hom01<ProdSetoid(~X, ~A), B>) ->
  Hom01.eq(ProdSetoid(~X, ~A), B,
    hom01_comp11(~ProdSetoid(~X, ~A), ~Prod10(~ExpSetoid1(~A, ~B), ~A), ~B, ~exp_eval1(~A, ~B), ~prod10_pair_fst(~X, ~A, ~ExpSetoid1(~A, ~B), ~exp_curry1(~X, ~A, ~B, ~h))),
    h):
  +p => exp_eval_curry1.at(~X, ~A, ~B, ~h, p)

def exp_eval_curry(~X: GenSetoid, ~A: GenSetoid, ~B: GenSetoid, ~h: GenHom<ProdSetoid(~X, ~A), B>) ->
  Hom01.eq(ProdSetoid(~X, ~A), lift_setoid(~B),
    hom01_comp11(~ProdSetoid(~X, ~A), ~Prod10(~ExpSetoid(~A, ~B), ~A), ~lift_setoid(~B), ~exp_eval(~A, ~B), ~prod10_pair_fst(~X, ~A, ~ExpSetoid(~A, ~B), ~exp_curry(~X, ~A, ~B, ~h))),
    hom01_of_gen(~ProdSetoid(~X, ~A), ~B, ~h)):
  exp_eval_curry1(~X, ~A, ~lift_setoid(~B), ~hom01_of_gen(~ProdSetoid(~X, ~A), ~B, ~h))

# η-law (uniqueness): if `eval ∘ ⟨k ∘ fst, snd⟩ ~ h`, then `k ~ curry(h)` in `ExpSetoid1`
def exp_curry_uniq1(~X: GenSetoid, ~A: GenSetoid, ~B: TypeSetoid, ~h: Hom01<ProdSetoid(~X, ~A), B>, ~k: Hom01<X, ExpSetoid1(~A, ~B)>,
  ~hk: Hom01.eq(ProdSetoid(~X, ~A), B,
         hom01_comp11(~ProdSetoid(~X, ~A), ~Prod10(~ExpSetoid1(~A, ~B), ~A), ~B, ~exp_eval1(~A, ~B), ~prod10_pair_fst(~X, ~A, ~ExpSetoid1(~A, ~B), ~k)),
         h)) ->
  Hom01.eq(X, ExpSetoid1(~A, ~B), k, exp_curry1(~X, ~A, ~B, ~h)):
  +x => +a1 => +a2 => ea =>
    TypeSetoid.eq_trans(B,
      Hom01.fn(A, B, Hom01.fn(X, ExpSetoid1(~A, ~B), k, x), a1),
      Hom01.fn(ProdSetoid(~X, ~A), B, h, TC.Prod2{x, a1}),
      Hom01.fn(ProdSetoid(~X, ~A), B, h, TC.Prod2{x, a2}),
      hk(TC.Prod2{x, a1}),
      Hom01.resp(ProdSetoid(~X, ~A), B, h, TC.Prod2{x, a1}, TC.Prod2{x, a2}, B.AndIntro{GenSetoid.eq_refl(X, x), ea}))

def exp_curry_uniq(~X: GenSetoid, ~A: GenSetoid, ~B: GenSetoid, ~h: GenHom<ProdSetoid(~X, ~A), B>, ~k: Hom01<X, ExpSetoid(~A, ~B)>,
  ~hk: Hom01.eq(ProdSetoid(~X, ~A), lift_setoid(~B),
         hom01_comp11(~ProdSetoid(~X, ~A), ~Prod10(~ExpSetoid(~A, ~B), ~A), ~lift_setoid(~B), ~exp_eval(~A, ~B), ~prod10_pair_fst(~X, ~A, ~ExpSetoid(~A, ~B), ~k)),
         hom01_of_gen(~ProdSetoid(~X, ~A), ~B, ~h))) ->
  Hom01.eq(X, ExpSetoid(~A, ~B), k, exp_curry(~X, ~A, ~B, ~h)):
  exp_curry_uniq1(~X, ~A, ~lift_setoid(~B), ~hom01_of_gen(~ProdSetoid(~X, ~A), ~B, ~h), ~k, ~hk)

# --- 2.5 Natural Numbers Object (`NatSetoid`) & Categoricity ---

def nat_zero() -> GenHom<UnitSetoid(), NatSetoid()>:
  GenHom{_ => 0n, _ => _ => _ => {==}}

def nat_succ() -> GenHom<NatSetoid(), NatSetoid()>:
  GenHom{n => 1n+n, +n1 => +n2 => h => Equal.cong(Nat, Nat, k => 1n+k, n1, n2, h)}

def nat_rec_fn(~X: GenSetoid, ~z: GenHom<UnitSetoid(), X>, ~s: GenHom<X, X>, n: Nat) -> GenSetoid.Carrier(X):
  match n:
    case 0n: GenHom.fn(UnitSetoid(), X, z, Unit{})
    case 1n+p: GenHom.fn(X, X, s, nat_rec_fn(~X, ~z, ~s, p))

def nat_rec_resp(~X: GenSetoid, ~z: GenHom<UnitSetoid(), X>, ~s: GenHom<X, X>, +n1: Nat, +n2: Nat, h: {n1 == n2 : Nat}) ->
  GenSetoid.eq(X, nat_rec_fn(~X, ~z, ~s, n1), nat_rec_fn(~X, ~z, ~s, n2)):
  %h : GenSetoid.eq(X, nat_rec_fn(~X, ~z, ~s, n1), nat_rec_fn(~X, ~z, ~s, _))
  GenSetoid.eq_refl(X, nat_rec_fn(~X, ~z, ~s, n1))

def nat_rec(~X: GenSetoid, ~z: GenHom<UnitSetoid(), X>, ~s: GenHom<X, X>) -> GenHom<NatSetoid(), X>:
  GenHom{n => nat_rec_fn(~X, ~z, ~s, n), +n1 => +n2 => h => nat_rec_resp(~X, ~z, ~s, n1, n2, h)}

def nat_rec_zero(~X: GenSetoid, ~z: GenHom<UnitSetoid(), X>, ~s: GenHom<X, X>) ->
  GenHom.eq(UnitSetoid(), X, gen_comp(~UnitSetoid(), ~NatSetoid(), ~X, ~nat_rec(~X, ~z, ~s), ~nat_zero()), z):
  +u => GenHom.resp(UnitSetoid(), X, z, Unit{}, u, Equal.sym(Unit, u, Unit{}, unit_eq_all(u)))

def nat_rec_succ(~X: GenSetoid, ~z: GenHom<UnitSetoid(), X>, ~s: GenHom<X, X>) ->
  GenHom.eq(NatSetoid(), X,
    gen_comp(~NatSetoid(), ~NatSetoid(), ~X, ~nat_rec(~X, ~z, ~s), ~nat_succ()),
    gen_comp(~NatSetoid(), ~X, ~X, ~s, ~nat_rec(~X, ~z, ~s))):
  +n => GenSetoid.eq_refl(X, GenHom.fn(X, X, s, nat_rec_fn(~X, ~z, ~s, n)))

def nat_rec_uniq.go(~X: GenSetoid, ~z: GenHom<UnitSetoid(), X>, ~s: GenHom<X, X>, ~h: GenHom<NatSetoid(), X>,
  ~hz: GenHom.eq(UnitSetoid(), X, gen_comp(~UnitSetoid(), ~NatSetoid(), ~X, ~h, ~nat_zero()), z),
  ~hs: GenHom.eq(NatSetoid(), X, gen_comp(~NatSetoid(), ~NatSetoid(), ~X, ~h, ~nat_succ()), gen_comp(~NatSetoid(), ~X, ~X, ~s, ~h)),
  +n: Nat) -> GenSetoid.eq(X, GenHom.fn(NatSetoid(), X, h, n), nat_rec_fn(~X, ~z, ~s, n)):
  match n:
    case 0n: hz(Unit{})
    case 1n+p:
      GenSetoid.eq_trans(X,
        GenHom.fn(NatSetoid(), X, h, 1n+p),
        GenHom.fn(X, X, s, GenHom.fn(NatSetoid(), X, h, p)),
        GenHom.fn(X, X, s, nat_rec_fn(~X, ~z, ~s, p)),
        hs(p),
        GenHom.resp(X, X, s, GenHom.fn(NatSetoid(), X, h, p), nat_rec_fn(~X, ~z, ~s, p), nat_rec_uniq.go(~X, ~z, ~s, ~h, ~hz, ~hs, p)))

def nat_rec_uniq(~X: GenSetoid, ~z: GenHom<UnitSetoid(), X>, ~s: GenHom<X, X>, ~h: GenHom<NatSetoid(), X>,
  ~hz: GenHom.eq(UnitSetoid(), X, gen_comp(~UnitSetoid(), ~NatSetoid(), ~X, ~h, ~nat_zero()), z),
  ~hs: GenHom.eq(NatSetoid(), X, gen_comp(~NatSetoid(), ~NatSetoid(), ~X, ~h, ~nat_succ()), gen_comp(~NatSetoid(), ~X, ~X, ~s, ~h))) ->
  GenHom.eq(NatSetoid(), X, h, nat_rec(~X, ~z, ~s)):
  +n => nat_rec_uniq.go(~X, ~z, ~s, ~h, ~hz, ~hs, n)

# Categoricity of `NatSetoid`: unique isomorphism against ANY other NNO in `GenSetoid`
type GenNNOCategoricityCert<-N2: GenSetoid, -z2: GenHom<UnitSetoid(), N2>, -s2: GenHom<N2, N2>> is Type:
  GenNNOCategoricityCert{
    iso: GenIso<NatSetoid(), N2>,
    fwd_zero: GenHom.eq(UnitSetoid(), N2, gen_comp(~UnitSetoid(), ~NatSetoid(), ~N2, ~GenIso.fwd(NatSetoid(), N2, iso), ~nat_zero()), z2),
    fwd_succ: GenHom.eq(NatSetoid(), N2, gen_comp(~NatSetoid(), ~NatSetoid(), ~N2, ~GenIso.fwd(NatSetoid(), N2, iso), ~nat_succ()), gen_comp(~NatSetoid(), ~N2, ~N2, ~s2, ~GenIso.fwd(NatSetoid(), N2, iso)))
  }

def nat_cat_bf_z(~N2: GenSetoid, ~z2: GenHom<UnitSetoid(), N2>, ~s2: GenHom<N2, N2>, ~bwd: GenHom<N2, NatSetoid()>,
  ~hbwd_z: GenHom.eq(UnitSetoid(), NatSetoid(), gen_comp(~UnitSetoid(), ~N2, ~NatSetoid(), ~bwd, ~z2), nat_zero())) ->
  GenHom.eq(UnitSetoid(), NatSetoid(), gen_comp(~UnitSetoid(), ~NatSetoid(), ~NatSetoid(), ~gen_comp(~NatSetoid(), ~N2, ~NatSetoid(), ~bwd, ~nat_rec(~N2, ~z2, ~s2)), ~nat_zero()), nat_zero()):
  +u => Equal.trans(Nat,
    GenHom.fn(N2, NatSetoid(), bwd, GenHom.fn(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), 0n)),
    GenHom.fn(N2, NatSetoid(), bwd, GenHom.fn(UnitSetoid(), N2, z2, u)),
    0n,
    GenHom.resp(N2, NatSetoid(), bwd, GenHom.fn(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), 0n), GenHom.fn(UnitSetoid(), N2, z2, u), nat_rec_zero(~N2, ~z2, ~s2)(u)),
    hbwd_z(u))

def nat_cat_bf_s(~N2: GenSetoid, ~z2: GenHom<UnitSetoid(), N2>, ~s2: GenHom<N2, N2>, ~bwd: GenHom<N2, NatSetoid()>,
  ~hbwd_s: GenHom.eq(N2, NatSetoid(), gen_comp(~N2, ~N2, ~NatSetoid(), ~bwd, ~s2), gen_comp(~N2, ~NatSetoid(), ~NatSetoid(), ~nat_succ(), ~bwd))) ->
  GenHom.eq(NatSetoid(), NatSetoid(),
    gen_comp(~NatSetoid(), ~NatSetoid(), ~NatSetoid(), ~gen_comp(~NatSetoid(), ~N2, ~NatSetoid(), ~bwd, ~nat_rec(~N2, ~z2, ~s2)), ~nat_succ()),
    gen_comp(~NatSetoid(), ~NatSetoid(), ~NatSetoid(), ~nat_succ(), ~gen_comp(~NatSetoid(), ~N2, ~NatSetoid(), ~bwd, ~nat_rec(~N2, ~z2, ~s2)))):
  +n => Equal.trans(Nat,
    GenHom.fn(N2, NatSetoid(), bwd, GenHom.fn(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), 1n+n)),
    GenHom.fn(N2, NatSetoid(), bwd, GenHom.fn(N2, N2, s2, GenHom.fn(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), n))),
    1n+GenHom.fn(N2, NatSetoid(), bwd, GenHom.fn(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), n)),
    GenHom.resp(N2, NatSetoid(), bwd, GenHom.fn(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), 1n+n), GenHom.fn(N2, N2, s2, GenHom.fn(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), n)), nat_rec_succ(~N2, ~z2, ~s2)(n)),
    hbwd_s(GenHom.fn(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), n)))

def nat_cat_id_z() -> GenHom.eq(UnitSetoid(), NatSetoid(), gen_comp(~UnitSetoid(), ~NatSetoid(), ~NatSetoid(), ~gen_id(~NatSetoid()), ~nat_zero()), nat_zero()):
  _ => {==}

def nat_cat_id_s() -> GenHom.eq(NatSetoid(), NatSetoid(), gen_comp(~NatSetoid(), ~NatSetoid(), ~NatSetoid(), ~gen_id(~NatSetoid()), ~nat_succ()), gen_comp(~NatSetoid(), ~NatSetoid(), ~NatSetoid(), ~nat_succ(), ~gen_id(~NatSetoid()))):
  _ => {==}

def nat_cat_fb_z(~N2: GenSetoid, ~z2: GenHom<UnitSetoid(), N2>, ~s2: GenHom<N2, N2>, ~bwd: GenHom<N2, NatSetoid()>,
  ~hbwd_z: GenHom.eq(UnitSetoid(), NatSetoid(), gen_comp(~UnitSetoid(), ~N2, ~NatSetoid(), ~bwd, ~z2), nat_zero())) ->
  GenHom.eq(UnitSetoid(), N2, gen_comp(~UnitSetoid(), ~N2, ~N2, ~gen_comp(~N2, ~NatSetoid(), ~N2, ~nat_rec(~N2, ~z2, ~s2), ~bwd), ~z2), z2):
  +u => GenSetoid.eq_trans(N2,
    GenHom.fn(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), GenHom.fn(N2, NatSetoid(), bwd, GenHom.fn(UnitSetoid(), N2, z2, u))),
    GenHom.fn(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), 0n),
    GenHom.fn(UnitSetoid(), N2, z2, u),
    GenHom.resp(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), GenHom.fn(N2, NatSetoid(), bwd, GenHom.fn(UnitSetoid(), N2, z2, u)), 0n, hbwd_z(u)),
    nat_rec_zero(~N2, ~z2, ~s2)(u))

def nat_cat_fb_s(~N2: GenSetoid, ~z2: GenHom<UnitSetoid(), N2>, ~s2: GenHom<N2, N2>, ~bwd: GenHom<N2, NatSetoid()>,
  ~hbwd_s: GenHom.eq(N2, NatSetoid(), gen_comp(~N2, ~N2, ~NatSetoid(), ~bwd, ~s2), gen_comp(~N2, ~NatSetoid(), ~NatSetoid(), ~nat_succ(), ~bwd))) ->
  GenHom.eq(N2, N2,
    gen_comp(~N2, ~N2, ~N2, ~gen_comp(~N2, ~NatSetoid(), ~N2, ~nat_rec(~N2, ~z2, ~s2), ~bwd), ~s2),
    gen_comp(~N2, ~N2, ~N2, ~s2, ~gen_comp(~N2, ~NatSetoid(), ~N2, ~nat_rec(~N2, ~z2, ~s2), ~bwd))):
  +y => GenSetoid.eq_trans(N2,
    GenHom.fn(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), GenHom.fn(N2, NatSetoid(), bwd, GenHom.fn(N2, N2, s2, y))),
    GenHom.fn(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), 1n+GenHom.fn(N2, NatSetoid(), bwd, y)),
    GenHom.fn(N2, N2, s2, GenHom.fn(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), GenHom.fn(N2, NatSetoid(), bwd, y))),
    GenHom.resp(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), GenHom.fn(N2, NatSetoid(), bwd, GenHom.fn(N2, N2, s2, y)), 1n+GenHom.fn(N2, NatSetoid(), bwd, y), hbwd_s(y)),
    nat_rec_succ(~N2, ~z2, ~s2)(GenHom.fn(N2, NatSetoid(), bwd, y)))

def nat_setoid_categoricity(
  ~N2: GenSetoid,
  ~z2: GenHom<UnitSetoid(), N2>,
  ~s2: GenHom<N2, N2>,
  ~bwd: GenHom<N2, NatSetoid()>,
  ~hbwd_z: GenHom.eq(UnitSetoid(), NatSetoid(), gen_comp(~UnitSetoid(), ~N2, ~NatSetoid(), ~bwd, ~z2), nat_zero()),
  ~hbwd_s: GenHom.eq(N2, NatSetoid(), gen_comp(~N2, ~N2, ~NatSetoid(), ~bwd, ~s2), gen_comp(~N2, ~NatSetoid(), ~NatSetoid(), ~nat_succ(), ~bwd)),
  ~huniq_endo: GenHom.eq(UnitSetoid(), N2, gen_comp(~UnitSetoid(), ~N2, ~N2, ~gen_comp(~N2, ~NatSetoid(), ~N2, ~nat_rec(~N2, ~z2, ~s2), ~bwd), ~z2), z2) ->
               GenHom.eq(N2, N2, gen_comp(~N2, ~N2, ~N2, ~gen_comp(~N2, ~NatSetoid(), ~N2, ~nat_rec(~N2, ~z2, ~s2), ~bwd), ~s2), gen_comp(~N2, ~N2, ~N2, ~s2, ~gen_comp(~N2, ~NatSetoid(), ~N2, ~nat_rec(~N2, ~z2, ~s2), ~bwd))) ->
               GenHom.eq(N2, N2, gen_comp(~N2, ~NatSetoid(), ~N2, ~nat_rec(~N2, ~z2, ~s2), ~bwd), gen_id(~N2))
) -> GenNNOCategoricityCert<N2, z2, s2>:
  GenNNOCategoricityCert{
    GenIso{
      nat_rec(~N2, ~z2, ~s2),
      bwd,
      +n => Equal.trans(Nat,
        GenHom.fn(N2, NatSetoid(), bwd, GenHom.fn(NatSetoid(), N2, nat_rec(~N2, ~z2, ~s2), n)),
        nat_rec_fn(~NatSetoid(), ~nat_zero(), ~nat_succ(), n),
        n,
        nat_rec_uniq.go(~NatSetoid(), ~nat_zero(), ~nat_succ(), ~gen_comp(~NatSetoid(), ~N2, ~NatSetoid(), ~bwd, ~nat_rec(~N2, ~z2, ~s2)), ~nat_cat_bf_z(~N2, ~z2, ~s2, ~bwd, ~hbwd_z), ~nat_cat_bf_s(~N2, ~z2, ~s2, ~bwd, ~hbwd_s), n),
        Equal.sym(Nat, n, nat_rec_fn(~NatSetoid(), ~nat_zero(), ~nat_succ(), n),
          nat_rec_uniq.go(~NatSetoid(), ~nat_zero(), ~nat_succ(), ~gen_id(~NatSetoid()), ~nat_cat_id_z(), ~nat_cat_id_s(), n))),
      huniq_endo(nat_cat_fb_z(~N2, ~z2, ~s2, ~bwd, ~hbwd_z), nat_cat_fb_s(~N2, ~z2, ~s2, ~bwd, ~hbwd_s))
    },
    nat_rec_zero(~N2, ~z2, ~s2),
    nat_rec_succ(~N2, ~z2, ~s2)
  }

# Concrete NNO Categoricity Witness: `NatSetoid ≅ BNatSetoid` (Unary Nat ≅ Binary BNat)
def bnat_zero_hom() -> GenHom<UnitSetoid(), BNatSetoid()>:
  GenHom{_ => B.BNat.zero(), _ => _ => _ => {==}}

def bnat_succ_hom() -> GenHom<BNatSetoid(), BNatSetoid()>:
  GenHom{k => B.BNat.succ(k), +a => +b => h => Equal.cong(B.BNat, B.BNat, x => B.BNat.succ(x), a, b, h)}

def pos_to_nat(+p: B.Pos) -> Nat:
  match p:
    case B.P1{}: 1n
    case B.P0{+q}: Nat.add(pos_to_nat(q), pos_to_nat(q))
    case B.PI{+q}: 1n+Nat.add(pos_to_nat(q), pos_to_nat(q))

def bnat_to_nat(k: B.BNat) -> Nat:
  match k:
    case B.BZ{}: 0n
    case B.BP{p}: pos_to_nat(p)

def pos_to_nat_succ(+p: B.Pos) -> {pos_to_nat(B.Pos.succ(p)) == 1n+pos_to_nat(p) : Nat}:
  match p:
    case B.P1{}: {==}
    case B.P0{_}: {==}
    case B.PI{+q}:
      +ih = pos_to_nat_succ(q)
      +pq = pos_to_nat(q)
      +s1 = Equal.cong(Nat, Nat, t => Nat.add(t, pos_to_nat(B.Pos.succ(q))), pos_to_nat(B.Pos.succ(q)), 1n+pq, ih)
      +s2 = Equal.cong(Nat, Nat, t => Nat.add(1n+pq, t), pos_to_nat(B.Pos.succ(q)), 1n+pq, ih)
      +s3 = Equal.cong(Nat, Nat, t => 1n+t, Nat.add(pq, 1n+pq), 1n+Nat.add(pq, pq), N.nat_add_succ_r(pq, pq))
      Equal.trans(Nat, Nat.add(pos_to_nat(B.Pos.succ(q)), pos_to_nat(B.Pos.succ(q))), Nat.add(1n+pq, 1n+pq), 1n+1n+Nat.add(pq, pq),
        Equal.trans(Nat, Nat.add(pos_to_nat(B.Pos.succ(q)), pos_to_nat(B.Pos.succ(q))), Nat.add(1n+pq, pos_to_nat(B.Pos.succ(q))), Nat.add(1n+pq, 1n+pq), s1, s2),
        s3)

def bnat_to_nat_succ(+k: B.BNat) -> {bnat_to_nat(B.BNat.succ(k)) == 1n+bnat_to_nat(k) : Nat}:
  match k:
    case B.BZ{}: {==}
    case B.BP{+p}: pos_to_nat_succ(p)

def bnat_to_nat_hom() -> GenHom<BNatSetoid(), NatSetoid()>:
  GenHom{k => bnat_to_nat(k), +a => +b => h => Equal.cong(B.BNat, Nat, x => bnat_to_nat(x), a, b, h)}

def nat_to_bnat_add(+a: Nat, +b: Nat) -> {nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), Nat.add(a, b)) == B.BNat.add(nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), a), nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), b)) : B.BNat}:
  match a:
    case 0n: Equal.sym(B.BNat, B.BNat.add(B.BZ{}, nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), b)), nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), b), B.BNat.add_zero_l(nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), b)))
    case 1n+p:
      +rp = nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), p)
      +rb = nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), b)
      Equal.trans(B.BNat,
        B.BNat.succ(nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), Nat.add(p, b))),
        B.BNat.succ(B.BNat.add(rp, rb)),
        B.BNat.add(B.BNat.succ(rp), rb),
        Equal.cong(B.BNat, B.BNat, t => B.BNat.succ(t), nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), Nat.add(p, b)), B.BNat.add(rp, rb), nat_to_bnat_add(p, b)),
        Equal.sym(B.BNat, B.BNat.add(B.BNat.succ(rp), rb), B.BNat.succ(B.BNat.add(rp, rb)), B.BNat.add_succ_l(rp, rb)))

def pos_add_self(+p: B.Pos) -> {B.Pos.add(p, p) == B.P0{p} : B.Pos}:
  match p:
    case B.P1{}: {==}
    case B.P0{+q}: Equal.cong(B.Pos, B.Pos, t => B.P0{t}, B.Pos.add(q, q), B.P0{q}, pos_add_self(q))
    case B.PI{+q}:
      Equal.cong(B.Pos, B.Pos, t => B.P0{B.Pos.succ(t)}, B.Pos.add(q, q), B.P0{q}, pos_add_self(q))

def nat_to_bnat_pos_roundtrip(+p: B.Pos) -> {nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), pos_to_nat(p)) == B.BP{p} : B.BNat}:
  match p:
    case B.P1{}: {==}
    case B.P0{+q}:
      +ih = nat_to_bnat_pos_roundtrip(q)
      +rq = nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), pos_to_nat(q))
      Equal.trans(B.BNat,
        nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), Nat.add(pos_to_nat(q), pos_to_nat(q))),
        B.BNat.add(rq, rq),
        B.BP{B.P0{q}},
        nat_to_bnat_add(pos_to_nat(q), pos_to_nat(q)),
        Equal.trans(B.BNat, B.BNat.add(rq, rq), B.BNat.add(B.BP{q}, B.BP{q}), B.BP{B.P0{q}},
          Equal.trans(B.BNat, B.BNat.add(rq, rq), B.BNat.add(B.BP{q}, rq), B.BNat.add(B.BP{q}, B.BP{q}),
            Equal.cong(B.BNat, B.BNat, t => B.BNat.add(t, rq), rq, B.BP{q}, ih),
            Equal.cong(B.BNat, B.BNat, t => B.BNat.add(B.BP{q}, t), rq, B.BP{q}, ih)),
          Equal.cong(B.Pos, B.BNat, t => B.BP{t}, B.Pos.add(q, q), B.P0{q}, pos_add_self(q))))
    case B.PI{+q}:
      +ih = nat_to_bnat_pos_roundtrip(q)
      +rq = nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), pos_to_nat(q))
      +hd = Equal.trans(B.BNat,
        nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), Nat.add(pos_to_nat(q), pos_to_nat(q))),
        B.BNat.add(rq, rq),
        B.BP{B.P0{q}},
        nat_to_bnat_add(pos_to_nat(q), pos_to_nat(q)),
        Equal.trans(B.BNat, B.BNat.add(rq, rq), B.BNat.add(B.BP{q}, B.BP{q}), B.BP{B.P0{q}},
          Equal.trans(B.BNat, B.BNat.add(rq, rq), B.BNat.add(B.BP{q}, rq), B.BNat.add(B.BP{q}, B.BP{q}),
            Equal.cong(B.BNat, B.BNat, t => B.BNat.add(t, rq), rq, B.BP{q}, ih),
            Equal.cong(B.BNat, B.BNat, t => B.BNat.add(B.BP{q}, t), rq, B.BP{q}, ih)),
          Equal.cong(B.Pos, B.BNat, t => B.BP{t}, B.Pos.add(q, q), B.P0{q}, pos_add_self(q))))
      Equal.cong(B.BNat, B.BNat, t => B.BNat.succ(t), nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), Nat.add(pos_to_nat(q), pos_to_nat(q))), B.BP{B.P0{q}}, hd)

def bnat_roundtrip(+k: B.BNat) -> {nat_rec_fn(~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), bnat_to_nat(k)) == k : B.BNat}:
  match k:
    case B.BZ{}: {==}
    case B.BP{+p}: nat_to_bnat_pos_roundtrip(p)

def thm_nat_bnat_nno_categoricity() -> GenNNOCategoricityCert<BNatSetoid(), bnat_zero_hom(), bnat_succ_hom()>:
  nat_setoid_categoricity(
    ~BNatSetoid(), ~bnat_zero_hom(), ~bnat_succ_hom(), ~bnat_to_nat_hom(),
    ~(_ => {==}), ~(+k => bnat_to_nat_succ(k)),
    ~(_ => _ => +k => bnat_roundtrip(k)))


# ----------------------------------------------------------------------------
# 3. Constructive Heyting Propositional Classifier (`PropSetoid` / Ω),
#    Arbitrary Extensional Subobject Classification & Power Objects
# ----------------------------------------------------------------------------

# --- 3.1 Bi-Implication (`Iff`), `PropSetoid` (Ω) & Heyting Algebra (ZERO `propext`) ---

type Iff<-P: Type, -Q: Type> is Type:
  Iff{to: P -> Q, fro: Q -> P}

def Iff.to(-P: Type, -Q: Type, h: Iff<P, Q>) -> P -> Q:
  Iff{to, _} = h; to

def Iff.fro(-P: Type, -Q: Type, h: Iff<P, Q>) -> Q -> P:
  Iff{_, fro} = h; fro

def iff_refl(-P: Type) -> Iff<P, P>:
  Iff{x => x, x => x}

def iff_sym(-P: Type, -Q: Type, h: Iff<P, Q>) -> Iff<Q, P>:
  match h:
    case Iff{to, fro}: Iff{fro, to}

def iff_trans(-P: Type, -Q: Type, -R: Type, h1: Iff<P, Q>, h2: Iff<Q, R>) -> Iff<P, R>:
  match h1 h2:
    case Iff{t1, f1} Iff{t2, f2}: Iff{x => t2(t1(x)), z => f1(f2(z))}

def PropSetoid() -> TypeSetoid:
  TypeSetoid{
    Type,
    P => Q => Iff<P, Q>,
    P => iff_refl(P),
    P => Q => h => iff_sym(P, Q, h),
    P => Q => R => h1 => h2 => iff_trans(P, Q, R, h1, h2)
  }

# Constructive Heyting operations on `PropSetoid` (Ω)
def prop_top() -> Type: Unit
def prop_bot() -> Type: Empty
def prop_and(P: Type, Q: Type) -> Type: B.PAnd<&1, &1, P, Q>
def prop_or(P: Type, Q: Type) -> Type: B.POr<&1, &1, P, Q>
def prop_imp(P: Type, Q: Type) -> Type: P -> Q
def prop_not(P: Type) -> Type: P -> Empty

def heyting_adj_to(-P: Type, -Q: Type, -R: Type, f: prop_and(P, Q) -> R) -> P -> Q -> R:
  p => q => f(B.AndIntro{p, q})

def heyting_adj_fro.go(-P: Type, -Q: Type, -R: Type, f: P -> Q -> R, pq: prop_and(P, Q)) -> R:
  match pq:
    case B.AndIntro{p, q}: f(p, q)

def heyting_adj_fro(-P: Type, -Q: Type, -R: Type, f: P -> Q -> R) -> prop_and(P, Q) -> R:
  pq => heyting_adj_fro.go(P, Q, R, f, pq)

def thm_heyting_adjunction(-P: Type, -Q: Type, -R: Type) -> Iff<(prop_and(P, Q) -> R), (P -> Q -> R)>:
  Iff{f => heyting_adj_to(P, Q, R, f), g => heyting_adj_fro(P, Q, R, g)}

def prop_true_arr() -> Hom01<UnitSetoid(), PropSetoid()>:
  Hom01{_ => Unit, _ => _ => _ => iff_refl(Unit)}

def prop_false_arr() -> Hom01<UnitSetoid(), PropSetoid()>:
  Hom01{_ => Empty, _ => _ => _ => iff_refl(Empty)}

def thm_prop_true_ne_false() -> B.Not(Iff<Unit, Empty>):
  h => Iff.to(Unit, Empty, h, Unit{})

# --- 3.2 Arbitrary Extensional Subobjects `SubSetoid(X, P)` & Pullback Classification ---

type SubElem<-X: GenSetoid, -P: Hom01<X, PropSetoid()>> is Type:
  SubElem{val: GenSetoid.Carrier(X), holds: Hom01.fn(X, PropSetoid(), P, val)}

def SubElem.val(-X: GenSetoid, -P: Hom01<X, PropSetoid()>, s: SubElem<X, P>) -> GenSetoid.Carrier(X):
  SubElem{v, _} = s; v

def sub_eq_refl(~X: GenSetoid, ~P: Hom01<X, PropSetoid()>, s: SubElem<X, P>) -> GenSetoid.eq(X, SubElem.val(X, P, s), SubElem.val(X, P, s)):
  match s:
    case SubElem{+x, _}: GenSetoid.eq_refl(X, x)

def sub_eq_sym(~X: GenSetoid, ~P: Hom01<X, PropSetoid()>, s1: SubElem<X, P>, s2: SubElem<X, P>, h: GenSetoid.eq(X, SubElem.val(X, P, s1), SubElem.val(X, P, s2))) -> GenSetoid.eq(X, SubElem.val(X, P, s2), SubElem.val(X, P, s1)):
  match s1 s2 h:
    case SubElem{+x1, _} SubElem{+x2, _} h: GenSetoid.eq_sym(X, x1, x2, h)

def sub_eq_trans(~X: GenSetoid, ~P: Hom01<X, PropSetoid()>, s1: SubElem<X, P>, s2: SubElem<X, P>, s3: SubElem<X, P>, h1: GenSetoid.eq(X, SubElem.val(X, P, s1), SubElem.val(X, P, s2)), h2: GenSetoid.eq(X, SubElem.val(X, P, s2), SubElem.val(X, P, s3))) -> GenSetoid.eq(X, SubElem.val(X, P, s1), SubElem.val(X, P, s3)):
  match s1 s2 s3 h1 h2:
    case SubElem{+x1, _} SubElem{+x2, _} SubElem{+x3, _} h1 h2: GenSetoid.eq_trans(X, x1, x2, x3, h1, h2)

def SubSetoid(~X: GenSetoid, ~P: Hom01<X, PropSetoid()>) -> TypeSetoid:
  TypeSetoid{
    SubElem<X, P>,
    s1 => s2 => GenSetoid.eq(X, SubElem.val(X, P, s1), SubElem.val(X, P, s2)),
    s => sub_eq_refl(~X, ~P, s),
    s1 => s2 => h => sub_eq_sym(~X, ~P, s1, s2, h),
    s1 => s2 => s3 => h1 => h2 => sub_eq_trans(~X, ~P, s1, s2, s3, h1, h2)
  }

def sub_inc(~X: GenSetoid, ~P: Hom01<X, PropSetoid()>) -> Hom11<SubSetoid(~X, ~P), lift_setoid(~X)>:
  Hom11{s => SubElem.val(X, P, s), _ => _ => h => h}

def sub_inc_monic(~X: GenSetoid, ~P: Hom01<X, PropSetoid()>, ~W: GenSetoid, ~f: Hom01<W, SubSetoid(~X, ~P)>, ~g: Hom01<W, SubSetoid(~X, ~P)>,
  h: Hom01.eq(W, lift_setoid(~X), hom01_comp11(~W, ~SubSetoid(~X, ~P), ~lift_setoid(~X), ~sub_inc(~X, ~P), ~f), hom01_comp11(~W, ~SubSetoid(~X, ~P), ~lift_setoid(~X), ~sub_inc(~X, ~P), ~g))) ->
  Hom01.eq(W, SubSetoid(~X, ~P), f, g):
  +w => h(w)

# `P ∘ sub_inc` as a `Hom11<SubSetoid(X, P), PropSetoid()>`
def sub_P_comp_resp(~X: GenSetoid, ~P: Hom01<X, PropSetoid()>, s1: SubElem<X, P>, s2: SubElem<X, P>, h: GenSetoid.eq(X, SubElem.val(X, P, s1), SubElem.val(X, P, s2))) -> Iff<Hom01.fn(X, PropSetoid(), P, SubElem.val(X, P, s1)), Hom01.fn(X, PropSetoid(), P, SubElem.val(X, P, s2))>:
  match s1 s2 h:
    case SubElem{+x1, _} SubElem{+x2, _} h: Hom01.resp(X, PropSetoid(), P, x1, x2, h)

def sub_P_comp(~X: GenSetoid, ~P: Hom01<X, PropSetoid()>) -> Hom11<SubSetoid(~X, ~P), PropSetoid()>:
  Hom11{
    s => Hom01.fn(X, PropSetoid(), P, SubElem.val(X, P, s)),
    s1 => s2 => h => sub_P_comp_resp(~X, ~P, s1, s2, h)
  }

def sub_true_bang(~X: GenSetoid, ~P: Hom01<X, PropSetoid()>) -> Hom11<SubSetoid(~X, ~P), PropSetoid()>:
  Hom11{_ => Unit, _ => _ => _ => iff_refl(Unit)}

# Pullback square commutativity: `P ∘ sub_inc ~ true ∘ bang` (ZERO `propext`!)
def sub_pb_comm.at(~X: GenSetoid, ~P: Hom01<X, PropSetoid()>, s: SubElem<X, P>) -> Iff<Hom01.fn(X, PropSetoid(), P, SubElem.val(X, P, s)), Unit>:
  match s:
    case SubElem{_, holds}: Iff{_ => Unit{}, _ => holds}

def sub_pb_comm(~X: GenSetoid, ~P: Hom01<X, PropSetoid()>) -> Hom11.eq(SubSetoid(~X, ~P), PropSetoid(), sub_P_comp(~X, ~P), sub_true_bang(~X, ~P)):
  s => sub_pb_comm.at(~X, ~P, s)

# Universal pullback property of `SubSetoid(X, P)` for ANY predicate `P : X -> Ω`
def sub_pb_lift(~X: GenSetoid, ~P: Hom01<X, PropSetoid()>, ~W: GenSetoid, ~u: GenHom<W, X>, ~v: GenHom<W, UnitSetoid()>,
  e: Hom01.eq(W, PropSetoid(), hom01_comp01(~W, ~X, ~PropSetoid(), ~P, ~u), hom01_comp01(~W, ~UnitSetoid(), ~PropSetoid(), ~prop_true_arr(), ~v))) ->
  Hom01<W, SubSetoid(~X, ~P)>:
  Hom01{
    +w => SubElem{GenHom.fn(W, X, u, w), Iff.fro(Hom01.fn(X, PropSetoid(), P, GenHom.fn(W, X, u, w)), Unit, e(w), Unit{})},
    +w1 => +w2 => ew => GenHom.resp(W, X, u, w1, w2, ew)
  }

def sub_pb_lift_l(~X: GenSetoid, ~P: Hom01<X, PropSetoid()>, ~W: GenSetoid, ~u: GenHom<W, X>, ~v: GenHom<W, UnitSetoid()>,
  ~e: Hom01.eq(W, PropSetoid(), hom01_comp01(~W, ~X, ~PropSetoid(), ~P, ~u), hom01_comp01(~W, ~UnitSetoid(), ~PropSetoid(), ~prop_true_arr(), ~v))) ->
  Hom01.eq(W, lift_setoid(~X),
    hom01_comp11(~W, ~SubSetoid(~X, ~P), ~lift_setoid(~X), ~sub_inc(~X, ~P), ~sub_pb_lift(~X, ~P, ~W, ~u, ~v, e)),
    hom01_of_gen(~W, ~X, ~u)):
  +w => GenSetoid.eq_refl(X, GenHom.fn(W, X, u, w))

def sub_pb_uniq(~X: GenSetoid, ~P: Hom01<X, PropSetoid()>, ~W: GenSetoid, ~u: GenHom<W, X>, ~v: GenHom<W, UnitSetoid()>,
  ~e: Hom01.eq(W, PropSetoid(), hom01_comp01(~W, ~X, ~PropSetoid(), ~P, ~u), hom01_comp01(~W, ~UnitSetoid(), ~PropSetoid(), ~prop_true_arr(), ~v)),
  ~k: Hom01<W, SubSetoid(~X, ~P)>,
  hl: Hom01.eq(W, lift_setoid(~X), hom01_comp11(~W, ~SubSetoid(~X, ~P), ~lift_setoid(~X), ~sub_inc(~X, ~P), ~k), hom01_of_gen(~W, ~X, ~u))) ->
  Hom01.eq(W, SubSetoid(~X, ~P), k, sub_pb_lift(~X, ~P, ~W, ~u, ~v, e)):
  +w => hl(w)

# --- 3.3 Converse: Unique Classification of ANY Monomorphism `m : A ↪ X` (NO `DecMono`!) ---

type MonoImage<-A: GenSetoid, -X: GenSetoid, -m: GenHom<A, X>, -x: GenSetoid.Carrier(X)> is Data:
  MonoImage{witness: GenSetoid.Carrier(A), hit: GenSetoid.eq(X, GenHom.fn(A, X, m, witness), x)}

def MonoImage.witness(-A: GenSetoid, -X: GenSetoid, -m: GenHom<A, X>, -x: GenSetoid.Carrier(X), im: MonoImage<A, X, m, x>) -> GenSetoid.Carrier(A):
  MonoImage{w, _} = im; w

def MonoImage.hit(-A: GenSetoid, -X: GenSetoid, -m: GenHom<A, X>, -x: GenSetoid.Carrier(X), im: MonoImage<A, X, m, x>) -> GenSetoid.eq(X, GenHom.fn(A, X, m, MonoImage.witness(A, X, m, x, im)), x):
  match im:
    case MonoImage{_, h}: h

def chi_mono_trans(~A: GenSetoid, ~X: GenSetoid, ~m: GenHom<A, X>, +x1: GenSetoid.Carrier(X), +x2: GenSetoid.Carrier(X), ex: GenSetoid.eq(X, x1, x2), im: MonoImage<A, X, m, x1>) -> MonoImage<A, X, m, x2>:
  match im:
    case MonoImage{+a, h}: MonoImage{a, GenSetoid.eq_trans(X, GenHom.fn(A, X, m, a), x1, x2, h, ex)}

def chi_mono(~A: GenSetoid, ~X: GenSetoid, ~m: GenHom<A, X>) -> Hom01<X, PropSetoid()>:
  Hom01{
    x => MonoImage<A, X, m, x>,
    +x1 => +x2 => +ex => Iff{
      im => chi_mono_trans(~A, ~X, ~m, x1, x2, ex, im),
      im => chi_mono_trans(~A, ~X, ~m, x2, x1, GenSetoid.eq_sym(X, x1, x2, ex), im)
    }
  }

def chi_mono_comm(~A: GenSetoid, ~X: GenSetoid, ~m: GenHom<A, X>) ->
  Hom01.eq(A, PropSetoid(),
    hom01_comp01(~A, ~X, ~PropSetoid(), ~chi_mono(~A, ~X, ~m), ~m),
    hom01_comp01(~A, ~UnitSetoid(), ~PropSetoid(), ~prop_true_arr(), ~unit_bang(~A))):
  +a => Iff{_ => Unit{}, _ => MonoImage{a, GenSetoid.eq_refl(X, GenHom.fn(A, X, m, a))}}

# Pullback lift for ANY monomorphism `m : A ↪ X` along `chi_mono(m)`
def chi_mono_pb_lift(~A: GenSetoid, ~X: GenSetoid, ~m: GenHom<A, X>, ~hm: GenMonic(A, X, m), ~W: GenSetoid, ~u: GenHom<W, X>, ~v: GenHom<W, UnitSetoid()>,
  ~e: Hom01.eq(W, PropSetoid(), hom01_comp01(~W, ~X, ~PropSetoid(), ~chi_mono(~A, ~X, ~m), ~u), hom01_comp01(~W, ~UnitSetoid(), ~PropSetoid(), ~prop_true_arr(), ~v))) ->
  GenHom<W, A>:
  GenHom{
    +w => MonoImage.witness(A, X, m, GenHom.fn(W, X, u, w), Iff.fro(MonoImage<A, X, m, GenHom.fn(W, X, u, w)>, Unit, e(w), Unit{})),
    +w1 => +w2 => ew => (
      +im1 = Iff.fro(MonoImage<A, X, m, GenHom.fn(W, X, u, w1)>, Unit, e(w1), Unit{})
      +im2 = Iff.fro(MonoImage<A, X, m, GenHom.fn(W, X, u, w2)>, Unit, e(w2), Unit{})
      +a1 = MonoImage.witness(A, X, m, GenHom.fn(W, X, u, w1), im1)
      +a2 = MonoImage.witness(A, X, m, GenHom.fn(W, X, u, w2), im2)
      +h1 = MonoImage.hit(A, X, m, GenHom.fn(W, X, u, w1), im1)
      +h2 = MonoImage.hit(A, X, m, GenHom.fn(W, X, u, w2), im2)
      hm(a1, a2, gen_eq_trans3(~X, GenHom.fn(A, X, m, a1), GenHom.fn(W, X, u, w1), GenHom.fn(W, X, u, w2), GenHom.fn(A, X, m, a2),
        h1, GenHom.resp(W, X, u, w1, w2, ew), GenSetoid.eq_sym(X, GenHom.fn(A, X, m, a2), GenHom.fn(W, X, u, w2), h2)))
    )
  }

def chi_mono_pb_lift_l(~A: GenSetoid, ~X: GenSetoid, ~m: GenHom<A, X>, ~hm: GenMonic(A, X, m), ~W: GenSetoid, ~u: GenHom<W, X>, ~v: GenHom<W, UnitSetoid()>,
  ~e: Hom01.eq(W, PropSetoid(), hom01_comp01(~W, ~X, ~PropSetoid(), ~chi_mono(~A, ~X, ~m), ~u), hom01_comp01(~W, ~UnitSetoid(), ~PropSetoid(), ~prop_true_arr(), ~v))) ->
  GenHom.eq(W, X, gen_comp(~W, ~A, ~X, ~m, ~chi_mono_pb_lift(~A, ~X, ~m, ~hm, ~W, ~u, ~v, ~e)), u):
  +w => MonoImage.hit(A, X, m, GenHom.fn(W, X, u, w), Iff.fro(MonoImage<A, X, m, GenHom.fn(W, X, u, w)>, Unit, e(w), Unit{}))

def chi_mono_pb_lift_r(~A: GenSetoid, ~X: GenSetoid, ~m: GenHom<A, X>, ~hm: GenMonic(A, X, m), ~W: GenSetoid, ~u: GenHom<W, X>, ~v: GenHom<W, UnitSetoid()>,
  ~e: Hom01.eq(W, PropSetoid(), hom01_comp01(~W, ~X, ~PropSetoid(), ~chi_mono(~A, ~X, ~m), ~u), hom01_comp01(~W, ~UnitSetoid(), ~PropSetoid(), ~prop_true_arr(), ~v))) ->
  GenHom.eq(W, UnitSetoid(), gen_comp(~W, ~A, ~UnitSetoid(), ~unit_bang(~A), ~chi_mono_pb_lift(~A, ~X, ~m, ~hm, ~W, ~u, ~v, ~e)), v):
  +w => Equal.sym(Unit, GenHom.fn(W, UnitSetoid(), v, w), Unit{}, unit_eq_all(GenHom.fn(W, UnitSetoid(), v, w)))

def chi_mono_pb_uniq(~A: GenSetoid, ~X: GenSetoid, ~m: GenHom<A, X>, ~hm: GenMonic(A, X, m), ~W: GenSetoid, ~u: GenHom<W, X>, ~v: GenHom<W, UnitSetoid()>,
  ~e: Hom01.eq(W, PropSetoid(), hom01_comp01(~W, ~X, ~PropSetoid(), ~chi_mono(~A, ~X, ~m), ~u), hom01_comp01(~W, ~UnitSetoid(), ~PropSetoid(), ~prop_true_arr(), ~v)),
  ~k: GenHom<W, A>,
  hl: GenHom.eq(W, X, gen_comp(~W, ~A, ~X, ~m, ~k), u)) ->
  GenHom.eq(W, A, k, chi_mono_pb_lift(~A, ~X, ~m, ~hm, ~W, ~u, ~v, ~e)):
  +w => (
    +a_lift = GenHom.fn(W, A, chi_mono_pb_lift(~A, ~X, ~m, ~hm, ~W, ~u, ~v, ~e), w)
    +h_lift = chi_mono_pb_lift_l(~A, ~X, ~m, ~hm, ~W, ~u, ~v, ~e)(w)
    hm(GenHom.fn(W, A, k, w), a_lift,
      GenSetoid.eq_trans(X, GenHom.fn(A, X, m, GenHom.fn(W, A, k, w)), GenHom.fn(W, X, u, w), GenHom.fn(A, X, m, a_lift),
        hl(w), GenSetoid.eq_sym(X, GenHom.fn(A, X, m, a_lift), GenHom.fn(W, X, u, w), h_lift)))
  )

# Uniqueness of classifier `chi_mono(m)` up to pointwise bi-implication (`Iff`):
# ANY predicate `Q : X -> Ω` making `(A, m, bang)` a pullback of `true : 1 -> Ω`
# satisfies `Q(x) <-> chi_mono(m)(x)` for ALL `x : X`!
def chi_mono_unique_to.go(~A: GenSetoid, ~X: GenSetoid, ~m: GenHom<A, X>, +x: GenSetoid.Carrier(X),
  ex: B.PEx<&1, &2, GenHom<UnitSetoid(), A>, k => GenSetoid.eq(X, GenHom.fn(A, X, m, GenHom.fn(UnitSetoid(), A, k, Unit{})), x)>) -> MonoImage<A, X, m, x>:
  match ex:
    case B.ExIntro{k, hit}: MonoImage{GenHom.fn(UnitSetoid(), A, k, Unit{}), hit}

def chi_mono_unique_fro.go(~A: GenSetoid, ~X: GenSetoid, ~m: GenHom<A, X>, ~Q: Hom01<X, PropSetoid()>,
  ~hq_comm: Hom01.eq(A, PropSetoid(), hom01_comp01(~A, ~X, ~PropSetoid(), ~Q, ~m), hom01_comp01(~A, ~UnitSetoid(), ~PropSetoid(), ~prop_true_arr(), ~unit_bang(~A))),
  +x: GenSetoid.Carrier(X), im: MonoImage<A, X, m, x>) -> Hom01.fn(X, PropSetoid(), Q, x):
  match im:
    case MonoImage{+a, hit}:
      Iff.to(Hom01.fn(X, PropSetoid(), Q, GenHom.fn(A, X, m, a)), Hom01.fn(X, PropSetoid(), Q, x),
        Hom01.resp(X, PropSetoid(), Q, GenHom.fn(A, X, m, a), x, hit),
        Iff.fro(Hom01.fn(X, PropSetoid(), Q, GenHom.fn(A, X, m, a)), Unit, hq_comm(a), Unit{}))

def chi_mono_unique(
  ~A: GenSetoid,
  ~X: GenSetoid,
  ~m: GenHom<A, X>,
  ~Q: Hom01<X, PropSetoid()>,
  ~hq_comm: Hom01.eq(A, PropSetoid(), hom01_comp01(~A, ~X, ~PropSetoid(), ~Q, ~m), hom01_comp01(~A, ~UnitSetoid(), ~PropSetoid(), ~prop_true_arr(), ~unit_bang(~A))),
  ~hq_pb_pt: @+x: GenSetoid.Carrier(X) ->
             Hom01.eq(UnitSetoid(), PropSetoid(), hom01_comp01(~UnitSetoid(), ~X, ~PropSetoid(), ~Q, ~unit_const(~X, x)), prop_true_arr()) ->
             B.PEx<&1, &2, GenHom<UnitSetoid(), A>, k => GenSetoid.eq(X, GenHom.fn(A, X, m, GenHom.fn(UnitSetoid(), A, k, Unit{})), x)>
) -> Hom01.eq(X, PropSetoid(), Q, chi_mono(~A, ~X, ~m)):
  +x => Iff{
    qx => chi_mono_unique_to.go(~A, ~X, ~m, x, hq_pb_pt(x, _ => Iff{_ => Unit{}, _ => qx})),
    im => chi_mono_unique_fro.go(~A, ~X, ~m, ~Q, ~hq_comm, x, im)
  }

# --- 3.4 Full Power Objects (`PowerSetoid(X) := ExpSetoid1(X, PropSetoid)`) ---

def PowerSetoid(~X: GenSetoid) -> TypeSetoid:
  ExpSetoid1(~X, ~PropSetoid())

# Membership relation `∈ : P(X) × X -> Ω`
def power_mem(~X: GenSetoid) -> Hom11<Prod10(~PowerSetoid(~X), ~X), PropSetoid()>:
  exp_eval1(~X, ~PropSetoid())

# Universal transpose: `R : Y × X -> Ω` uniquely corresponds to `Y -> P(X)`
def power_transpose(~Y: GenSetoid, ~X: GenSetoid, ~R: Hom01<ProdSetoid(~Y, ~X), PropSetoid()>) -> Hom01<Y, PowerSetoid(~X)>:
  exp_curry1(~Y, ~X, ~PropSetoid(), ~R)

def power_mem_transpose(~Y: GenSetoid, ~X: GenSetoid, ~R: Hom01<ProdSetoid(~Y, ~X), PropSetoid()>) ->
  Hom01.eq(ProdSetoid(~Y, ~X), PropSetoid(),
    hom01_comp11(~ProdSetoid(~Y, ~X), ~Prod10(~PowerSetoid(~X), ~X), ~PropSetoid(), ~power_mem(~X), ~prod10_pair_fst(~Y, ~X, ~PowerSetoid(~X), ~power_transpose(~Y, ~X, ~R))),
    R):
  exp_eval_curry1(~Y, ~X, ~PropSetoid(), ~R)

def power_transpose_uniq(~Y: GenSetoid, ~X: GenSetoid, ~R: Hom01<ProdSetoid(~Y, ~X), PropSetoid()>, ~k: Hom01<Y, PowerSetoid(~X)>,
  ~hk: Hom01.eq(ProdSetoid(~Y, ~X), PropSetoid(),
         hom01_comp11(~ProdSetoid(~Y, ~X), ~Prod10(~PowerSetoid(~X), ~X), ~PropSetoid(), ~power_mem(~X), ~prod10_pair_fst(~Y, ~X, ~PowerSetoid(~X), ~k)),
         R)) ->
  Hom01.eq(Y, PowerSetoid(~X), k, power_transpose(~Y, ~X, ~R)):
  exp_curry_uniq1(~Y, ~X, ~PropSetoid(), ~R, ~k, ~hk)

# --- 3.5 Explicit Infinite Subsets in `P(Nat)` & Constructive Dedekind Cut in `P(Q)` ---

# Infinite subset 1: Even natural numbers `Evens ∈ PowerSetoid(NatSetoid)`
def IsEven(n: Nat) -> Data:
  B.PEx<&2, &2, Nat, k => {Nat.add(k, k) == n : Nat}>

def is_even_rw(-n1: Nat, -n2: Nat, h: {n1 == n2 : Nat}, he: IsEven(n1)) -> IsEven(n2):
  %h : IsEven(_)
  he

def even_subset() -> Hom01<NatSetoid(), PropSetoid()>:
  Hom01{
    n => IsEven(n),
    +n1 => +n2 => +h => Iff{
      he => is_even_rw(n1, n2, h, he),
      he => is_even_rw(n2, n1, Equal.sym(Nat, n1, n2, h), he)
    }
  }

def thm_even_all_doubles(+k: Nat) -> Hom01.fn(NatSetoid(), PropSetoid(), even_subset(), Nat.add(k, k)):
  B.ExIntro{k, {==}}

def thm_three_not_even.go(+k: Nat, h: {Nat.add(k, k) == 3n : Nat}) -> Empty:
  match k h:
    case 0n h0: N.nat_zero_ne_succ(2n, h0)
    case 1n h1: N.nat_zero_ne_succ(0n, N.nat_succ_inj(0n, 1n, N.nat_succ_inj(1n, 2n, h1)))
    case 2n+p h2:
      +heq = Equal.trans(Nat, Nat.add(2n+p, 2n+p), 2n+Nat.add(p, 2n+p), 3n, {==}, h2)
      +h1 = N.nat_succ_inj(1n+Nat.add(p, 2n+p), 2n, heq)
      +h0 = N.nat_succ_inj(Nat.add(p, 2n+p), 1n, h1)
      +hs = Equal.trans(Nat, 2n+Nat.add(p, p), Nat.add(p, 2n+p), 1n,
        Equal.trans(Nat, 2n+Nat.add(p, p), 1n+Nat.add(p, 1n+p), Nat.add(p, 2n+p),
          Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(p, p), Nat.add(p, 1n+p), Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), N.nat_add_succ_r(p, p))),
          Equal.sym(Nat, Nat.add(p, 2n+p), 1n+Nat.add(p, 1n+p), N.nat_add_succ_r(p, 1n+p))),
        h0)
      N.nat_zero_ne_succ(Nat.add(p, p), Equal.sym(Nat, 1n+Nat.add(p, p), 0n, N.nat_succ_inj(1n+Nat.add(p, p), 0n, hs)))

def thm_three_not_even.elim(ex: IsEven(3n)) -> Empty:
  match ex:
    case B.ExIntro{k, h}: thm_three_not_even.go(k, h)

def thm_three_not_even() -> B.Not(Hom01.fn(NatSetoid(), PropSetoid(), even_subset(), 3n)):
  ex => thm_three_not_even.elim(ex)

# Infinite subset 2: Prime numbers `Primes ∈ PowerSetoid(NatSetoid)`
def is_prime_rw(-n1: Nat, -n2: Nat, h: {n1 == n2 : Nat}, hp: N.IsPrime(n1)) -> N.IsPrime(n2):
  %h : N.IsPrime(_)
  hp

def prime_subset() -> Hom01<NatSetoid(), PropSetoid()>:
  Hom01{
    n => N.IsPrime(n),
    +n1 => +n2 => +h => Iff{
      hp => is_prime_rw(n1, n2, h, hp),
      hp => is_prime_rw(n2, n1, Equal.sym(Nat, n1, n2, h), hp)
    }
  }

def thm_two_in_primes() -> Hom01.fn(NatSetoid(), PropSetoid(), prime_subset(), 2n): {==}
def thm_three_in_primes() -> Hom01.fn(NatSetoid(), PropSetoid(), prime_subset(), 3n): {==}
def thm_five_in_primes() -> Hom01.fn(NatSetoid(), PropSetoid(), prime_subset(), 5n): {==}
def thm_four_not_in_primes() -> B.Not(Hom01.fn(NatSetoid(), PropSetoid(), prime_subset(), 4n)):
  h => B.Bool.false_ne_true(h)

# Constructive Dedekind Rational Lower Cut for √2 inside `PowerSetoid(QSetoid)`:
#   `L_√2 = { q ∈ Q | q < 0  ∨  q² < 2 }`
def DedekindSqrt2(q: B.Q) -> Data:
  B.POr<&2, &2, B.Q.lt(q, B.Q.zero()), B.Q.lt(B.Q.sq(q), B.Q.two())>

def dedekind_sqrt2_rw(+q1: B.Q, +q2: B.Q, +hq: B.Q.eq(q1, q2), h: DedekindSqrt2(q1)) -> DedekindSqrt2(q2):
  match h:
    case B.OrL{hlt}: B.OrL{B.Q.lt_rw(q1, q2, B.Q.zero(), B.Q.zero(), hq, B.Q.eq_refl(B.Q.zero()), hlt)}
    case B.OrR{hsq}: B.OrR{B.Q.lt_rw(B.Q.sq(q1), B.Q.sq(q2), B.Q.two(), B.Q.two(), B.Q.mul_congr(q1, q2, q1, q2, hq, hq), B.Q.eq_refl(B.Q.two()), hsq)}

def dedekind_sqrt2_cut() -> Hom01<QSetoid(), PropSetoid()>:
  Hom01{
    q => DedekindSqrt2(q),
    +q1 => +q2 => +hq => Iff{
      h => dedekind_sqrt2_rw(q1, q2, hq, h),
      h => dedekind_sqrt2_rw(q2, q1, B.Q.eq_sym(q1, q2, hq), h)
    }
  }

def dedekind_sqrt2_downward.pos(+q1: B.Q, +q2: B.Q, +h12: B.Q.le(q1, q2), +hsq2: B.Q.lt(B.Q.sq(q2), B.Q.two()),
  t: B.POr<&2, &2, B.Q.lt(q1, B.Q.zero()), B.POr<&2, &2, B.Q.eq(q1, B.Q.zero()), B.Q.lt(B.Q.zero(), q1)>>) -> DedekindSqrt2(q1):
  match t:
    case B.OrL{hlt}: B.OrL{hlt}
    case B.OrR{B.OrL{+heq}}:
      +hsq0 = B.Q.lt_rw(B.Q.sq(B.Q.zero()), B.Q.sq(q1), B.Q.two(), B.Q.two(),
        B.Q.mul_congr(B.Q.zero(), q1, B.Q.zero(), q1, B.Q.eq_sym(q1, B.Q.zero(), heq), B.Q.eq_sym(q1, B.Q.zero(), heq)),
        B.Q.eq_refl(B.Q.two()), B.Q.lt_of_dec(B.Q.sq(B.Q.zero()), B.Q.two(), {==}))
      B.OrR{hsq0}
    case B.OrR{B.OrR{hpos}}:
      +hq1_nn = B.Q.le_of_lt(B.Q.zero(), q1, hpos)
      +hq2_nn = B.Q.le_trans(B.Q.zero(), q1, q2, hq1_nn, h12)
      +hsq_le = B.Q.le_trans(B.Q.sq(q1), B.Q.mul(q2, q1), B.Q.sq(q2),
        B.Q.le_mul_nonneg(q1, q2, q1, h12, hq1_nn),
        B.Q.le_mul_left_nonneg(q2, q1, q2, hq2_nn, h12))
      B.OrR{B.Q.le_lt_trans(B.Q.sq(q1), B.Q.sq(q2), B.Q.two(), hsq_le, hsq2)}

def thm_dedekind_sqrt2_downward(+q1: B.Q, +q2: B.Q, +h12: B.Q.le(q1, q2), h2: DedekindSqrt2(q2)) -> DedekindSqrt2(q1):
  match h2:
    case B.OrL{hlt2}: B.OrL{B.Q.le_lt_trans(q1, q2, B.Q.zero(), h12, hlt2)}
    case B.OrR{hsq2}: dedekind_sqrt2_downward.pos(q1, q2, h12, hsq2, B.Q.tri(q1, B.Q.zero()))

def q_seven_fifths() -> B.Q: B.Q{B.Z.of_pos(B.Pos.seven()), B.Pos.five()}
def q_three_halves() -> B.Q: B.Q{B.Z.of_pos(B.Pos.three()), B.Pos.two()}

def thm_dedekind_sqrt2_inhabited_one() -> Hom01.fn(QSetoid(), PropSetoid(), dedekind_sqrt2_cut(), B.Q.one()):
  B.OrR{B.Q.lt_of_dec(B.Q.sq(B.Q.one()), B.Q.two(), {==})}

def thm_dedekind_sqrt2_contains_seven_fifths() -> Hom01.fn(QSetoid(), PropSetoid(), dedekind_sqrt2_cut(), q_seven_fifths()):
  B.OrR{B.Q.lt_of_dec(B.Q.sq(q_seven_fifths()), B.Q.two(), {==})}

def thm_dedekind_sqrt2_bounded_three_halves.go(h: DedekindSqrt2(q_three_halves())) -> Empty:
  match h:
    case B.OrL{hlt}: B.Q.lt_not_le(q_three_halves(), B.Q.zero(), hlt, B.Q.le_of_dec(B.Q.zero(), q_three_halves(), {==}))
    case B.OrR{hsq}: B.Q.lt_not_le(B.Q.sq(q_three_halves()), B.Q.two(), hsq, B.Q.le_of_dec(B.Q.two(), B.Q.sq(q_three_halves()), {==}))

def thm_dedekind_sqrt2_bounded_three_halves() -> B.Not(Hom01.fn(QSetoid(), PropSetoid(), dedekind_sqrt2_cut(), q_three_halves())):
  h => thm_dedekind_sqrt2_bounded_three_halves.go(h)


# ----------------------------------------------------------------------------
# 4. Full & Faithful Yoneda Embedding (`SmallCat` -> Presheaves, AND
#    `EC.EquiCat` -> `SmallCat` -> Presheaves!)
# ----------------------------------------------------------------------------

# --- 4.1 Small Extensional Category (`SmallCat`) with Erased-Endpoint Equivalence ---

type SmallCat is Type:
  SmallCat{
    Obj: Data,
    Hom: Obj -> Obj -> Data,
    hom_eq: @A: Obj -> @B: Obj -> Hom(A, B) -> Hom(A, B) -> Type,
    hom_eq_refl: @+A: Obj -> @+B: Obj -> @+f: Hom(A, B) -> hom_eq(A, B, f, f),
    hom_eq_sym: @+A: Obj -> @+B: Obj -> @-f: Hom(A, B) -> @-g: Hom(A, B) -> hom_eq(A, B, f, g) -> hom_eq(A, B, g, f),
    hom_eq_trans: @+A: Obj -> @+B: Obj -> @-f: Hom(A, B) -> @-g: Hom(A, B) -> @-h: Hom(A, B) -> hom_eq(A, B, f, g) -> hom_eq(A, B, g, h) -> hom_eq(A, B, f, h),
    id: @A: Obj -> Hom(A, A),
    comp: @A: Obj -> @B: Obj -> @D: Obj -> Hom(B, D) -> Hom(A, B) -> Hom(A, D),
    comp_congr: @+A: Obj -> @+B: Obj -> @+D: Obj -> @+g1: Hom(B, D) -> @+g2: Hom(B, D) -> @+f1: Hom(A, B) -> @+f2: Hom(A, B) ->
                hom_eq(B, D, g1, g2) -> hom_eq(A, B, f1, f2) -> hom_eq(A, D, comp(A, B, D, g1, f1), comp(A, B, D, g2, f2)),
    id_left: @+A: Obj -> @+B: Obj -> @+f: Hom(A, B) -> hom_eq(A, B, comp(A, B, B, id(B), f), f),
    id_right: @+A: Obj -> @+B: Obj -> @+f: Hom(A, B) -> hom_eq(A, B, comp(A, A, B, f, id(A)), f),
    comp_assoc: @+A: Obj -> @+B: Obj -> @+D: Obj -> @+E: Obj -> @+h: Hom(D, E) -> @+g: Hom(B, D) -> @+f: Hom(A, B) ->
                hom_eq(A, E, comp(A, B, E, comp(B, D, E, h, g), f), comp(A, D, E, h, comp(A, B, D, g, f)))
  }

def SmallCat.Obj(C: SmallCat) -> Data: SmallCat{Obj, _, _, _, _, _, _, _, _, _, _, _} = C; Obj
def SmallCat.Hom(C: SmallCat, A: SmallCat.Obj(C), B: SmallCat.Obj(C)) -> Data: SmallCat{_, Hom, _, _, _, _, _, _, _, _, _, _} = C; Hom(A, B)
def SmallCat.hom_eq(C: SmallCat, A: SmallCat.Obj(C), B: SmallCat.Obj(C), f: SmallCat.Hom(C, A, B), g: SmallCat.Hom(C, A, B)) -> Type: SmallCat{_, _, heq, _, _, _, _, _, _, _, _, _} = C; heq(A, B, f, g)
def SmallCat.hom_eq_refl(C: SmallCat, +A: SmallCat.Obj(C), +B: SmallCat.Obj(C), +f: SmallCat.Hom(C, A, B)) -> SmallCat.hom_eq(C, A, B, f, f): SmallCat{_, _, _, r, _, _, _, _, _, _, _, _} = C; r(A, B, f)
def SmallCat.hom_eq_sym(C: SmallCat, +A: SmallCat.Obj(C), +B: SmallCat.Obj(C), -f: SmallCat.Hom(C, A, B), -g: SmallCat.Hom(C, A, B), e: SmallCat.hom_eq(C, A, B, f, g)) -> SmallCat.hom_eq(C, A, B, g, f): SmallCat{_, _, _, _, s, _, _, _, _, _, _, _} = C; s(A, B, f, g, e)
def SmallCat.hom_eq_trans(C: SmallCat, +A: SmallCat.Obj(C), +B: SmallCat.Obj(C), -f: SmallCat.Hom(C, A, B), -g: SmallCat.Hom(C, A, B), -h: SmallCat.Hom(C, A, B), e1: SmallCat.hom_eq(C, A, B, f, g), e2: SmallCat.hom_eq(C, A, B, g, h)) -> SmallCat.hom_eq(C, A, B, f, h): SmallCat{_, _, _, _, _, t, _, _, _, _, _, _} = C; t(A, B, f, g, h, e1, e2)
def SmallCat.id(C: SmallCat, A: SmallCat.Obj(C)) -> SmallCat.Hom(C, A, A): SmallCat{_, _, _, _, _, _, id, _, _, _, _, _} = C; id(A)
def SmallCat.comp(C: SmallCat, A: SmallCat.Obj(C), B: SmallCat.Obj(C), D: SmallCat.Obj(C), g: SmallCat.Hom(C, B, D), f: SmallCat.Hom(C, A, B)) -> SmallCat.Hom(C, A, D): SmallCat{_, _, _, _, _, _, _, comp, _, _, _, _} = C; comp(A, B, D, g, f)
def SmallCat.comp_congr(C: SmallCat, +A: SmallCat.Obj(C), +B: SmallCat.Obj(C), +D: SmallCat.Obj(C), +g1: SmallCat.Hom(C, B, D), +g2: SmallCat.Hom(C, B, D), +f1: SmallCat.Hom(C, A, B), +f2: SmallCat.Hom(C, A, B), eg: SmallCat.hom_eq(C, B, D, g1, g2), ef: SmallCat.hom_eq(C, A, B, f1, f2)) -> SmallCat.hom_eq(C, A, D, SmallCat.comp(C, A, B, D, g1, f1), SmallCat.comp(C, A, B, D, g2, f2)): SmallCat{_, _, _, _, _, _, _, _, cc, _, _, _} = C; cc(A, B, D, g1, g2, f1, f2, eg, ef)
def SmallCat.id_left(C: SmallCat, +A: SmallCat.Obj(C), +B: SmallCat.Obj(C), +f: SmallCat.Hom(C, A, B)) -> SmallCat.hom_eq(C, A, B, SmallCat.comp(C, A, B, B, SmallCat.id(C, B), f), f): SmallCat{_, _, _, _, _, _, _, _, _, idl, _, _} = C; idl(A, B, f)
def SmallCat.id_right(C: SmallCat, +A: SmallCat.Obj(C), +B: SmallCat.Obj(C), +f: SmallCat.Hom(C, A, B)) -> SmallCat.hom_eq(C, A, B, SmallCat.comp(C, A, A, B, f, SmallCat.id(C, A)), f): SmallCat{_, _, _, _, _, _, _, _, _, _, idr, _} = C; idr(A, B, f)
def SmallCat.comp_assoc(C: SmallCat, +A: SmallCat.Obj(C), +B: SmallCat.Obj(C), +D: SmallCat.Obj(C), +E: SmallCat.Obj(C), +h: SmallCat.Hom(C, D, E), +g: SmallCat.Hom(C, B, D), +f: SmallCat.Hom(C, A, B)) -> SmallCat.hom_eq(C, A, E, SmallCat.comp(C, A, B, E, SmallCat.comp(C, B, D, E, h, g), f), SmallCat.comp(C, A, D, E, h, SmallCat.comp(C, A, B, D, g, f))): SmallCat{_, _, _, _, _, _, _, _, _, _, _, assoc} = C; assoc(A, B, D, E, h, g, f)

# Canonical lift of ANY `TC.ExtCat` to `SmallCat` (endpoint-packed equivalence)
type PackedExtEq<-C: TC.ExtCat, -A: TC.ExtCat.Obj(C), -B: TC.ExtCat.Obj(C), -f: TC.ExtCat.Hom(C, A, B), -g: TC.ExtCat.Hom(C, A, B)> is Data:
  PackedExtEq{
    lhs: TC.ExtCat.Hom(C, A, B),
    rhs: TC.ExtCat.Hom(C, A, B),
    el: {lhs == f : TC.ExtCat.Hom(C, A, B)},
    er: {rhs == g : TC.ExtCat.Hom(C, A, B)},
    pf: TC.ExtCat.heq(C, A, B, lhs, rhs)
  }

def packed_ext_to_heq(~C: TC.ExtCat, +A: TC.ExtCat.Obj(C), +B: TC.ExtCat.Obj(C), -f: TC.ExtCat.Hom(C, A, B), -g: TC.ExtCat.Hom(C, A, B), p: PackedExtEq<C, A, B, f, g>) -> TC.ExtCat.heq(C, A, B, f, g):
  match p:
    case PackedExtEq{+l, +r, el, er, pf}:
      %el : TC.ExtCat.heq(C, A, B, _, g)
      %er : TC.ExtCat.heq(C, A, B, l, _)
      pf

def packed_ext_sym(~C: TC.ExtCat, +A: TC.ExtCat.Obj(C), +B: TC.ExtCat.Obj(C), -f: TC.ExtCat.Hom(C, A, B), -g: TC.ExtCat.Hom(C, A, B), p: PackedExtEq<C, A, B, f, g>) -> PackedExtEq<C, A, B, g, f>:
  match p:
    case PackedExtEq{+l, +r, el, er, pf}:
      PackedExtEq{r, l, er, el, TC.ExtCat.heq_sym(C, A, B, l, r, pf)}

def packed_ext_trans_rw(~C: TC.ExtCat, +A: TC.ExtCat.Obj(C), +B: TC.ExtCat.Obj(C), -r1: TC.ExtCat.Hom(C, A, B), -l2: TC.ExtCat.Hom(C, A, B), -r2: TC.ExtCat.Hom(C, A, B), eq: {l2 == r1 : TC.ExtCat.Hom(C, A, B)}, pf: TC.ExtCat.heq(C, A, B, l2, r2)) -> TC.ExtCat.heq(C, A, B, r1, r2):
  %eq : TC.ExtCat.heq(C, A, B, _, r2)
  pf

def packed_ext_trans(~C: TC.ExtCat, +A: TC.ExtCat.Obj(C), +B: TC.ExtCat.Obj(C), -f: TC.ExtCat.Hom(C, A, B), -g: TC.ExtCat.Hom(C, A, B), -h: TC.ExtCat.Hom(C, A, B), p1: PackedExtEq<C, A, B, f, g>, p2: PackedExtEq<C, A, B, g, h>) -> PackedExtEq<C, A, B, f, h>:
  match p1 p2:
    case PackedExtEq{+l1, +r1, el1, er1, pf1} PackedExtEq{+l2, +r2, el2, er2, pf2}:
      +eq_mid = Equal.trans(TC.ExtCat.Hom(C, A, B), l2, g, r1, el2, Equal.sym(TC.ExtCat.Hom(C, A, B), r1, g, er1))
      PackedExtEq{l1, r2, el1, er2,
        TC.ExtCat.heq_trans(C, A, B, l1, r1, r2, pf1, packed_ext_trans_rw(~C, A, B, r1, l2, r2, eq_mid, pf2))}

def extcat_to_smallcat(~C: TC.ExtCat) -> SmallCat:
  SmallCat{
    TC.ExtCat.Obj(C),
    A => B => TC.ExtCat.Hom(C, A, B),
    A => B => f => g => PackedExtEq<C, A, B, f, g>,
    +A => +B => +f => PackedExtEq{f, f, {==}, {==}, TC.ExtCat.heq_refl(C, A, B, f)},
    +A => +B => f => g => p => packed_ext_sym(~C, A, B, f, g, p),
    +A => +B => f => g => h => p1 => p2 => packed_ext_trans(~C, A, B, f, g, h, p1, p2),
    A => TC.ExtCat.id(C, A),
    A => B => D => g => f => TC.ExtCat.comp(C, A, B, D, g, f),
    +A => +B => +D => +g1 => +g2 => +f1 => +f2 => eg => ef =>
      PackedExtEq{TC.ExtCat.comp(C, A, B, D, g1, f1), TC.ExtCat.comp(C, A, B, D, g2, f2), {==}, {==},
        TC.ExtCat.comp_congr(C, A, B, D, g1, g2, f1, f2, packed_ext_to_heq(~C, B, D, g1, g2, eg), packed_ext_to_heq(~C, A, B, f1, f2, ef))},
    +A => +B => +f => PackedExtEq{TC.ExtCat.comp(C, A, B, B, TC.ExtCat.id(C, B), f), f, {==}, {==}, TC.ExtCat.id_left(C, A, B, f)},
    +A => +B => +f => PackedExtEq{TC.ExtCat.comp(C, A, A, B, f, TC.ExtCat.id(C, A)), f, {==}, {==}, TC.ExtCat.id_right(C, A, B, f)},
    +A => +B => +D => +E => +h => +g => +f =>
      PackedExtEq{TC.ExtCat.comp(C, A, B, E, TC.ExtCat.comp(C, B, D, E, h, g), f), TC.ExtCat.comp(C, A, D, E, h, TC.ExtCat.comp(C, A, B, D, g, f)), {==}, {==},
        TC.ExtCat.comp_assoc(C, A, B, D, E, h, g, f)}
  }

# --- 4.2 Contravariant Presheaves (`Presheaf<C>`) & Natural Transformations (`NatTrans`) ---

type Presheaf<-C: SmallCat> is Type:
  Presheaf{
    Carrier: SmallCat.Obj(C) -> Data,
    eq: @A: SmallCat.Obj(C) -> Carrier(A) -> Carrier(A) -> Type,
    eq_refl: @+A: SmallCat.Obj(C) -> @+x: Carrier(A) -> eq(A, x, x),
    eq_sym: @+A: SmallCat.Obj(C) -> @-x: Carrier(A) -> @-y: Carrier(A) -> eq(A, x, y) -> eq(A, y, x),
    eq_trans: @+A: SmallCat.Obj(C) -> @-x: Carrier(A) -> @-y: Carrier(A) -> @-z: Carrier(A) -> eq(A, x, y) -> eq(A, y, z) -> eq(A, x, z),
    map: @A: SmallCat.Obj(C) -> @B: SmallCat.Obj(C) -> SmallCat.Hom(C, A, B) -> Carrier(B) -> Carrier(A),
    map_resp_hom: @+A: SmallCat.Obj(C) -> @+B: SmallCat.Obj(C) -> @+f1: SmallCat.Hom(C, A, B) -> @+f2: SmallCat.Hom(C, A, B) ->
                  SmallCat.hom_eq(C, A, B, f1, f2) -> @+x: Carrier(B) -> eq(A, map(A, B, f1, x), map(A, B, f2, x)),
    map_resp_elem: @+A: SmallCat.Obj(C) -> @+B: SmallCat.Obj(C) -> @+f: SmallCat.Hom(C, A, B) -> @+x: Carrier(B) -> @+y: Carrier(B) ->
                   eq(B, x, y) -> eq(A, map(A, B, f, x), map(A, B, f, y)),
    map_id: @+A: SmallCat.Obj(C) -> @+x: Carrier(A) -> eq(A, map(A, A, SmallCat.id(C, A), x), x),
    map_comp: @+A: SmallCat.Obj(C) -> @+B: SmallCat.Obj(C) -> @+D: SmallCat.Obj(C) -> @+g: SmallCat.Hom(C, B, D) -> @+f: SmallCat.Hom(C, A, B) ->
              @+x: Carrier(D) -> eq(A, map(A, D, SmallCat.comp(C, A, B, D, g, f), x), map(A, B, f, map(B, D, g, x)))
  }

def Presheaf.Carrier(-C: SmallCat, F: Presheaf<C>, A: SmallCat.Obj(C)) -> Data: Presheaf{K, _, _, _, _, _, _, _, _, _} = F; K(A)
def Presheaf.eq(-C: SmallCat, F: Presheaf<C>, A: SmallCat.Obj(C), x: Presheaf.Carrier(C, F, A), y: Presheaf.Carrier(C, F, A)) -> Type: Presheaf{_, eq, _, _, _, _, _, _, _, _} = F; eq(A, x, y)
def Presheaf.eq_refl(-C: SmallCat, F: Presheaf<C>, +A: SmallCat.Obj(C), +x: Presheaf.Carrier(C, F, A)) -> Presheaf.eq(C, F, A, x, x): Presheaf{_, _, r, _, _, _, _, _, _, _} = F; r(A, x)
def Presheaf.eq_sym(-C: SmallCat, F: Presheaf<C>, +A: SmallCat.Obj(C), -x: Presheaf.Carrier(C, F, A), -y: Presheaf.Carrier(C, F, A), e: Presheaf.eq(C, F, A, x, y)) -> Presheaf.eq(C, F, A, y, x): Presheaf{_, _, _, s, _, _, _, _, _, _} = F; s(A, x, y, e)
def Presheaf.eq_trans(-C: SmallCat, F: Presheaf<C>, +A: SmallCat.Obj(C), -x: Presheaf.Carrier(C, F, A), -y: Presheaf.Carrier(C, F, A), -z: Presheaf.Carrier(C, F, A), e1: Presheaf.eq(C, F, A, x, y), e2: Presheaf.eq(C, F, A, y, z)) -> Presheaf.eq(C, F, A, x, z): Presheaf{_, _, _, _, t, _, _, _, _, _} = F; t(A, x, y, z, e1, e2)
def Presheaf.map(-C: SmallCat, F: Presheaf<C>, A: SmallCat.Obj(C), B: SmallCat.Obj(C), f: SmallCat.Hom(C, A, B), x: Presheaf.Carrier(C, F, B)) -> Presheaf.Carrier(C, F, A): Presheaf{_, _, _, _, _, m, _, _, _, _} = F; m(A, B, f, x)
def Presheaf.map_resp_hom(-C: SmallCat, F: Presheaf<C>, +A: SmallCat.Obj(C), +B: SmallCat.Obj(C), +f1: SmallCat.Hom(C, A, B), +f2: SmallCat.Hom(C, A, B), ef: SmallCat.hom_eq(C, A, B, f1, f2), +x: Presheaf.Carrier(C, F, B)) -> Presheaf.eq(C, F, A, Presheaf.map(C, F, A, B, f1, x), Presheaf.map(C, F, A, B, f2, x)): Presheaf{_, _, _, _, _, _, mrh, _, _, _} = F; mrh(A, B, f1, f2, ef, x)
def Presheaf.map_resp_elem(-C: SmallCat, F: Presheaf<C>, +A: SmallCat.Obj(C), +B: SmallCat.Obj(C), +f: SmallCat.Hom(C, A, B), +x: Presheaf.Carrier(C, F, B), +y: Presheaf.Carrier(C, F, B), ex: Presheaf.eq(C, F, B, x, y)) -> Presheaf.eq(C, F, A, Presheaf.map(C, F, A, B, f, x), Presheaf.map(C, F, A, B, f, y)): Presheaf{_, _, _, _, _, _, _, mre, _, _} = F; mre(A, B, f, x, y, ex)
def Presheaf.map_id(-C: SmallCat, F: Presheaf<C>, +A: SmallCat.Obj(C), +x: Presheaf.Carrier(C, F, A)) -> Presheaf.eq(C, F, A, Presheaf.map(C, F, A, A, SmallCat.id(C, A), x), x): Presheaf{_, _, _, _, _, _, _, _, mid, _} = F; mid(A, x)
def Presheaf.map_comp(-C: SmallCat, F: Presheaf<C>, +A: SmallCat.Obj(C), +B: SmallCat.Obj(C), +D: SmallCat.Obj(C), +g: SmallCat.Hom(C, B, D), +f: SmallCat.Hom(C, A, B), +x: Presheaf.Carrier(C, F, D)) -> Presheaf.eq(C, F, A, Presheaf.map(C, F, A, D, SmallCat.comp(C, A, B, D, g, f), x), Presheaf.map(C, F, A, B, f, Presheaf.map(C, F, B, D, g, x))): Presheaf{_, _, _, _, _, _, _, _, _, mc} = F; mc(A, B, D, g, f, x)

# Every object evaluation of a `Presheaf<C>` IS a `TypeSetoid` (and any
# `GenSetoid`-valued presheaf embeds via `PackedSetoidEq`)!
def Presheaf.setoid(~C: SmallCat, ~F: Presheaf<C>, +A: SmallCat.Obj(C)) -> TypeSetoid:
  TypeSetoid{
    Presheaf.Carrier(C, F, A),
    x => y => Presheaf.eq(C, F, A, x, y),
    +x => Presheaf.eq_refl(C, F, A, x),
    x => y => e => Presheaf.eq_sym(C, F, A, x, y, e),
    x => y => z => e1 => e2 => Presheaf.eq_trans(C, F, A, x, y, z, e1, e2)
  }

type NatTrans<-C: SmallCat, -F: Presheaf<C>, -G: Presheaf<C>> is Type:
  NatTrans{
    comp_at: @A: SmallCat.Obj(C) -> Presheaf.Carrier(C, F, A) -> Presheaf.Carrier(C, G, A),
    comp_resp: @+A: SmallCat.Obj(C) -> @+x: Presheaf.Carrier(C, F, A) -> @+y: Presheaf.Carrier(C, F, A) ->
               Presheaf.eq(C, F, A, x, y) -> Presheaf.eq(C, G, A, comp_at(A, x), comp_at(A, y)),
    naturality: @+A: SmallCat.Obj(C) -> @+B: SmallCat.Obj(C) -> @+f: SmallCat.Hom(C, A, B) -> @+x: Presheaf.Carrier(C, F, B) ->
                Presheaf.eq(C, G, A,
                  comp_at(A, Presheaf.map(C, F, A, B, f, x)),
                  Presheaf.map(C, G, A, B, f, comp_at(B, x)))
  }

def NatTrans.comp_at(-C: SmallCat, -F: Presheaf<C>, -G: Presheaf<C>, alpha: NatTrans<C, F, G>, A: SmallCat.Obj(C), x: Presheaf.Carrier(C, F, A)) -> Presheaf.Carrier(C, G, A):
  NatTrans{at, _, _} = alpha; at(A, x)

def NatTrans.comp_resp(-C: SmallCat, -F: Presheaf<C>, -G: Presheaf<C>, alpha: NatTrans<C, F, G>, +A: SmallCat.Obj(C), +x: Presheaf.Carrier(C, F, A), +y: Presheaf.Carrier(C, F, A), e: Presheaf.eq(C, F, A, x, y)) -> Presheaf.eq(C, G, A, NatTrans.comp_at(C, F, G, alpha, A, x), NatTrans.comp_at(C, F, G, alpha, A, y)):
  NatTrans{_, resp, _} = alpha; resp(A, x, y, e)

def NatTrans.naturality(-C: SmallCat, -F: Presheaf<C>, -G: Presheaf<C>, alpha: NatTrans<C, F, G>, +A: SmallCat.Obj(C), +B: SmallCat.Obj(C), +f: SmallCat.Hom(C, A, B), +x: Presheaf.Carrier(C, F, B)) -> Presheaf.eq(C, G, A, NatTrans.comp_at(C, F, G, alpha, A, Presheaf.map(C, F, A, B, f, x)), Presheaf.map(C, G, A, B, f, NatTrans.comp_at(C, F, G, alpha, B, x))):
  NatTrans{_, _, nat} = alpha; nat(A, B, f, x)

def NatTrans.eq(-C: SmallCat, -F: Presheaf<C>, -G: Presheaf<C>, alpha: NatTrans<C, F, G>, beta: NatTrans<C, F, G>) -> Type:
  @+A: SmallCat.Obj(C) -> @+x: Presheaf.Carrier(C, F, A) ->
  Presheaf.eq(C, G, A, NatTrans.comp_at(C, F, G, alpha, A, x), NatTrans.comp_at(C, F, G, beta, A, x))

def nat_id(~C: SmallCat, ~F: Presheaf<C>) -> NatTrans<C, F, F>:
  NatTrans{
    _ => x => x,
    _ => _ => _ => e => e,
    +A => +B => +f => +x => Presheaf.eq_refl(C, F, A, Presheaf.map(C, F, A, B, f, x))
  }

def nat_comp(~C: SmallCat, ~F: Presheaf<C>, ~G: Presheaf<C>, ~H: Presheaf<C>, ~beta: NatTrans<C, G, H>, ~alpha: NatTrans<C, F, G>) -> NatTrans<C, F, H>:
  NatTrans{
    +A => x => NatTrans.comp_at(C, G, H, beta, A, NatTrans.comp_at(C, F, G, alpha, A, x)),
    +A => +x => +y => e => NatTrans.comp_resp(C, G, H, beta, A, NatTrans.comp_at(C, F, G, alpha, A, x), NatTrans.comp_at(C, F, G, alpha, A, y), NatTrans.comp_resp(C, F, G, alpha, A, x, y, e)),
    +A => +B => +f => +x =>
      Presheaf.eq_trans(C, H, A,
        NatTrans.comp_at(C, G, H, beta, A, NatTrans.comp_at(C, F, G, alpha, A, Presheaf.map(C, F, A, B, f, x))),
        NatTrans.comp_at(C, G, H, beta, A, Presheaf.map(C, G, A, B, f, NatTrans.comp_at(C, F, G, alpha, B, x))),
        Presheaf.map(C, H, A, B, f, NatTrans.comp_at(C, G, H, beta, B, NatTrans.comp_at(C, F, G, alpha, B, x))),
        NatTrans.comp_resp(C, G, H, beta, A, NatTrans.comp_at(C, F, G, alpha, A, Presheaf.map(C, F, A, B, f, x)), Presheaf.map(C, G, A, B, f, NatTrans.comp_at(C, F, G, alpha, B, x)), NatTrans.naturality(C, F, G, alpha, A, B, f, x)),
        NatTrans.naturality(C, G, H, beta, A, B, f, NatTrans.comp_at(C, F, G, alpha, B, x)))
  }

# --- 4.3 Representable Presheaf `YonedaObj`, `yoneda_map` & Yoneda Lemma (`yoneda_lemma_iso`) ---

def YonedaObj(~C: SmallCat, +X: SmallCat.Obj(C)) -> Presheaf<C>:
  Presheaf{
    A => SmallCat.Hom(C, A, X),
    A => f => g => SmallCat.hom_eq(C, A, X, f, g),
    +A => +f => SmallCat.hom_eq_refl(C, A, X, f),
    +A => f => g => e => SmallCat.hom_eq_sym(C, A, X, f, g, e),
    +A => f => g => h => e1 => e2 => SmallCat.hom_eq_trans(C, A, X, f, g, h, e1, e2),
    A => B => u => g => SmallCat.comp(C, A, B, X, g, u),
    +A => +B => +u1 => +u2 => eu => +g => SmallCat.comp_congr(C, A, B, X, g, g, u1, u2, SmallCat.hom_eq_refl(C, B, X, g), eu),
    +A => +B => +u => +g1 => +g2 => eg => SmallCat.comp_congr(C, A, B, X, g1, g2, u, u, eg, SmallCat.hom_eq_refl(C, A, B, u)),
    +A => +g => SmallCat.id_right(C, A, X, g),
    +A => +B => +D => +v => +u => +g =>
      SmallCat.hom_eq_sym(C, A, X,
        SmallCat.comp(C, A, B, X, SmallCat.comp(C, B, D, X, g, v), u),
        SmallCat.comp(C, A, D, X, g, SmallCat.comp(C, A, B, D, v, u)),
        SmallCat.comp_assoc(C, A, B, D, X, g, v, u))
  }

def yoneda_map(~C: SmallCat, +X: SmallCat.Obj(C), +Y: SmallCat.Obj(C), +f: SmallCat.Hom(C, X, Y)) ->
  NatTrans<C, YonedaObj(~C, X), YonedaObj(~C, Y)>:
  NatTrans{
    A => g => SmallCat.comp(C, A, X, Y, f, g),
    +A => +g1 => +g2 => eg => SmallCat.comp_congr(C, A, X, Y, f, f, g1, g2, SmallCat.hom_eq_refl(C, X, Y, f), eg),
    +A => +B => +u => +g =>
      SmallCat.hom_eq_sym(C, A, Y,
        SmallCat.comp(C, A, B, Y, SmallCat.comp(C, B, X, Y, f, g), u),
        SmallCat.comp(C, A, X, Y, f, SmallCat.comp(C, A, B, X, g, u)),
        SmallCat.comp_assoc(C, A, B, X, Y, f, g, u))
  }

# Yoneda Lemma: `NatTrans(YonedaObj(C, X), F) ≅ F(X)` (bijection up to setoid eq!)
def yoneda_to(~C: SmallCat, ~F: Presheaf<C>, +X: SmallCat.Obj(C), alpha: NatTrans<C, YonedaObj(~C, X), F>) -> Presheaf.Carrier(C, F, X):
  NatTrans.comp_at(C, YonedaObj(~C, X), F, alpha, X, SmallCat.id(C, X))

def yoneda_from(~C: SmallCat, ~F: Presheaf<C>, +X: SmallCat.Obj(C), +x: Presheaf.Carrier(C, F, X)) -> NatTrans<C, YonedaObj(~C, X), F>:
  NatTrans{
    A => u => Presheaf.map(C, F, A, X, u, x),
    +A => +u1 => +u2 => eu => Presheaf.map_resp_hom(C, F, A, X, u1, u2, eu, x),
    +A => +B => +g => +u => Presheaf.map_comp(C, F, A, B, X, u, g, x)
  }

def yoneda_to_from(~C: SmallCat, ~F: Presheaf<C>, +X: SmallCat.Obj(C), +x: Presheaf.Carrier(C, F, X)) ->
  Presheaf.eq(C, F, X, yoneda_to(~C, ~F, X, yoneda_from(~C, ~F, X, x)), x):
  Presheaf.map_id(C, F, X, x)

def yoneda_from_to(~C: SmallCat, ~F: Presheaf<C>, +X: SmallCat.Obj(C), alpha: NatTrans<C, YonedaObj(~C, X), F>) ->
  NatTrans.eq(C, YonedaObj(~C, X), F, yoneda_from(~C, ~F, X, yoneda_to(~C, ~F, X, alpha)), alpha):
  match alpha:
    case NatTrans{at, resp, nat}:
      +A => +u =>
        Presheaf.eq_trans(C, F, A,
          Presheaf.map(C, F, A, X, u, at(X, SmallCat.id(C, X))),
          at(A, SmallCat.comp(C, A, X, X, SmallCat.id(C, X), u)),
          at(A, u),
          Presheaf.eq_sym(C, F, A,
            at(A, SmallCat.comp(C, A, X, X, SmallCat.id(C, X), u)),
            Presheaf.map(C, F, A, X, u, at(X, SmallCat.id(C, X))),
            nat(A, X, u, SmallCat.id(C, X))),
          resp(A, SmallCat.comp(C, A, X, X, SmallCat.id(C, X), u), u, SmallCat.id_left(C, A, X, u)))

type YonedaLemmaIso<-C: SmallCat, -F: Presheaf<C>, -X: SmallCat.Obj(C)> is Type:
  YonedaLemmaIso{
    to: NatTrans<C, YonedaObj(~C, X), F> -> Presheaf.Carrier(C, F, X),
    from: Presheaf.Carrier(C, F, X) -> NatTrans<C, YonedaObj(~C, X), F>,
    to_from: @+x: Presheaf.Carrier(C, F, X) -> Presheaf.eq(C, F, X, to(from(x)), x),
    from_to: @alpha: NatTrans<C, YonedaObj(~C, X), F> -> NatTrans.eq(C, YonedaObj(~C, X), F, from(to(alpha)), alpha)
  }

def yoneda_lemma_iso(~C: SmallCat, ~F: Presheaf<C>, +X: SmallCat.Obj(C)) -> YonedaLemmaIso<C, F, X>:
  YonedaLemmaIso{
    alpha => yoneda_to(~C, ~F, X, alpha),
    +x => yoneda_from(~C, ~F, X, x),
    +x => yoneda_to_from(~C, ~F, X, x),
    alpha => yoneda_from_to(~C, ~F, X, alpha)
  }

# --- 4.4 Full & Faithful Yoneda Embedding Theorems ---

def yoneda_preserves_id(~C: SmallCat, +X: SmallCat.Obj(C)) ->
  NatTrans.eq(C, YonedaObj(~C, X), YonedaObj(~C, X), yoneda_map(~C, X, X, SmallCat.id(C, X)), nat_id(~C, ~YonedaObj(~C, X))):
  +A => +u => SmallCat.id_left(C, A, X, u)

def yoneda_preserves_comp(~C: SmallCat, +X: SmallCat.Obj(C), +Y: SmallCat.Obj(C), +Z: SmallCat.Obj(C), +g: SmallCat.Hom(C, Y, Z), +f: SmallCat.Hom(C, X, Y)) ->
  NatTrans.eq(C, YonedaObj(~C, X), YonedaObj(~C, Z),
    yoneda_map(~C, X, Z, SmallCat.comp(C, X, Y, Z, g, f)),
    nat_comp(~C, ~YonedaObj(~C, X), ~YonedaObj(~C, Y), ~YonedaObj(~C, Z), ~yoneda_map(~C, Y, Z, g), ~yoneda_map(~C, X, Y, f))):
  +A => +u => SmallCat.comp_assoc(C, A, X, Y, Z, g, f, u)

def yoneda_faithful(~C: SmallCat, +X: SmallCat.Obj(C), +Y: SmallCat.Obj(C), +f: SmallCat.Hom(C, X, Y), +g: SmallCat.Hom(C, X, Y),
  e: NatTrans.eq(C, YonedaObj(~C, X), YonedaObj(~C, Y), yoneda_map(~C, X, Y, f), yoneda_map(~C, X, Y, g))) ->
  SmallCat.hom_eq(C, X, Y, f, g):
  SmallCat.hom_eq_trans(C, X, Y, f, SmallCat.comp(C, X, X, Y, f, SmallCat.id(C, X)), g,
    SmallCat.hom_eq_sym(C, X, Y, SmallCat.comp(C, X, X, Y, f, SmallCat.id(C, X)), f, SmallCat.id_right(C, X, Y, f)),
    SmallCat.hom_eq_trans(C, X, Y, SmallCat.comp(C, X, X, Y, f, SmallCat.id(C, X)), SmallCat.comp(C, X, X, Y, g, SmallCat.id(C, X)), g,
      e(X, SmallCat.id(C, X)),
      SmallCat.id_right(C, X, Y, g)))

type YonedaFullWitness<-C: SmallCat, -X: SmallCat.Obj(C), -Y: SmallCat.Obj(C), -alpha: NatTrans<C, YonedaObj(~C, X), YonedaObj(~C, Y)>> is Type:
  YonedaFullWitness{
    morph: SmallCat.Hom(C, X, Y),
    eq_map: NatTrans.eq(C, YonedaObj(~C, X), YonedaObj(~C, Y), yoneda_map(~C, X, Y, morph), alpha)
  }

def yoneda_full(~C: SmallCat, +X: SmallCat.Obj(C), +Y: SmallCat.Obj(C), alpha: NatTrans<C, YonedaObj(~C, X), YonedaObj(~C, Y)>) ->
  YonedaFullWitness<C, X, Y, alpha>:
  match alpha:
    case NatTrans{at, resp, nat}:
      +f = at(X, SmallCat.id(C, X))
      YonedaFullWitness{
        f,
        +A => +u =>
          SmallCat.hom_eq_trans(C, A, Y,
            SmallCat.comp(C, A, X, Y, f, u),
            at(A, SmallCat.comp(C, A, X, X, SmallCat.id(C, X), u)),
            at(A, u),
            SmallCat.hom_eq_sym(C, A, Y,
              at(A, SmallCat.comp(C, A, X, X, SmallCat.id(C, X), u)),
              SmallCat.comp(C, A, X, Y, f, u),
              nat(A, X, u, SmallCat.id(C, X))),
            resp(A, SmallCat.comp(C, A, X, X, SmallCat.id(C, X), u), u, SmallCat.id_left(C, A, X, u)))
      }

type YonedaEmbeddingCert<-C: SmallCat> is Type:
  YonedaEmbeddingCert{
    preserves_id: @+X: SmallCat.Obj(C) ->
      NatTrans.eq(C, YonedaObj(~C, X), YonedaObj(~C, X), yoneda_map(~C, X, X, SmallCat.id(C, X)), nat_id(~C, ~YonedaObj(~C, X))),
    preserves_comp: @+X: SmallCat.Obj(C) -> @+Y: SmallCat.Obj(C) -> @+Z: SmallCat.Obj(C) -> @+g: SmallCat.Hom(C, Y, Z) -> @+f: SmallCat.Hom(C, X, Y) ->
      NatTrans.eq(C, YonedaObj(~C, X), YonedaObj(~C, Z),
        yoneda_map(~C, X, Z, SmallCat.comp(C, X, Y, Z, g, f)),
        nat_comp(~C, ~YonedaObj(~C, X), ~YonedaObj(~C, Y), ~YonedaObj(~C, Z), ~yoneda_map(~C, Y, Z, g), ~yoneda_map(~C, X, Y, f))),
    faithful: @+X: SmallCat.Obj(C) -> @+Y: SmallCat.Obj(C) -> @+f: SmallCat.Hom(C, X, Y) -> @+g: SmallCat.Hom(C, X, Y) ->
      NatTrans.eq(C, YonedaObj(~C, X), YonedaObj(~C, Y), yoneda_map(~C, X, Y, f), yoneda_map(~C, X, Y, g)) ->
      SmallCat.hom_eq(C, X, Y, f, g),
    full: @+X: SmallCat.Obj(C) -> @+Y: SmallCat.Obj(C) -> @alpha: NatTrans<C, YonedaObj(~C, X), YonedaObj(~C, Y)> ->
      YonedaFullWitness<C, X, Y, alpha>
  }

def thm_yoneda_embedding(~C: SmallCat) -> YonedaEmbeddingCert<C>:
  YonedaEmbeddingCert{
    +X => yoneda_preserves_id(~C, X),
    +X => +Y => +Z => +g => +f => yoneda_preserves_comp(~C, X, Y, Z, g, f),
    +X => +Y => +f => +g => e => yoneda_faithful(~C, X, Y, f, g, e),
    +X => +Y => alpha => yoneda_full(~C, X, Y, alpha)
  }

# --- 4.5 Universal Lift: ANY `EC.EquiCat` Embeds Faithfully & Fully via Yoneda! ---

def equicat_hom_eq(~E: EC.EquiCat, A: EC.EquiCat.Obj(E), B: EC.EquiCat.Obj(E), f: EC.EquiCat.Hom(E, A, B), g: EC.EquiCat.Hom(E, A, B)) -> Type:
  @+s: EC.EquiCat.State(E, A) -> {EC.EquiCat.apply(E, A, B, f, s) == EC.EquiCat.apply(E, A, B, g, s) : EC.EquiCat.State(E, B)}

def equicat_to_smallcat(~E: EC.EquiCat) -> SmallCat:
  SmallCat{
    EC.EquiCat.Obj(E),
    A => B => EC.EquiCat.Hom(E, A, B),
    A => B => f => g => equicat_hom_eq(~E, A, B, f, g),
    _ => _ => _ => _ => {==},
    +A => +B => f => g => h => +s => Equal.sym(EC.EquiCat.State(E, B), EC.EquiCat.apply(E, A, B, f, s), EC.EquiCat.apply(E, A, B, g, s), h(s)),
    +A => +B => f => g => k => h1 => h2 => +s =>
      Equal.trans(EC.EquiCat.State(E, B), EC.EquiCat.apply(E, A, B, f, s), EC.EquiCat.apply(E, A, B, g, s), EC.EquiCat.apply(E, A, B, k, s), h1(s), h2(s)),
    A => EC.EquiCat.id(E, A),
    A => B => D => g => f => EC.EquiCat.comp(E, A, B, D, g, f),
    +A => +B => +D => +g1 => +g2 => +f1 => +f2 => eg => ef => +s =>
      Equal.trans(EC.EquiCat.State(E, D),
        EC.EquiCat.apply(E, A, D, EC.EquiCat.comp(E, A, B, D, g1, f1), s),
        EC.EquiCat.apply(E, B, D, g1, EC.EquiCat.apply(E, A, B, f1, s)),
        EC.EquiCat.apply(E, A, D, EC.EquiCat.comp(E, A, B, D, g2, f2), s),
        EC.EquiCat.comp_apply(E, A, B, D, g1, f1, s),
        Equal.trans(EC.EquiCat.State(E, D),
          EC.EquiCat.apply(E, B, D, g1, EC.EquiCat.apply(E, A, B, f1, s)),
          EC.EquiCat.apply(E, B, D, g1, EC.EquiCat.apply(E, A, B, f2, s)),
          EC.EquiCat.apply(E, A, D, EC.EquiCat.comp(E, A, B, D, g2, f2), s),
          Equal.cong(EC.EquiCat.State(E, B), EC.EquiCat.State(E, D), t => EC.EquiCat.apply(E, B, D, g1, t), EC.EquiCat.apply(E, A, B, f1, s), EC.EquiCat.apply(E, A, B, f2, s), ef(s)),
          Equal.trans(EC.EquiCat.State(E, D),
            EC.EquiCat.apply(E, B, D, g1, EC.EquiCat.apply(E, A, B, f2, s)),
            EC.EquiCat.apply(E, B, D, g2, EC.EquiCat.apply(E, A, B, f2, s)),
            EC.EquiCat.apply(E, A, D, EC.EquiCat.comp(E, A, B, D, g2, f2), s),
            eg(EC.EquiCat.apply(E, A, B, f2, s)),
            Equal.sym(EC.EquiCat.State(E, D), EC.EquiCat.apply(E, A, D, EC.EquiCat.comp(E, A, B, D, g2, f2), s), EC.EquiCat.apply(E, B, D, g2, EC.EquiCat.apply(E, A, B, f2, s)), EC.EquiCat.comp_apply(E, A, B, D, g2, f2, s))))),
    +A => +B => +f => +s =>
      Equal.trans(EC.EquiCat.State(E, B),
        EC.EquiCat.apply(E, A, B, EC.EquiCat.comp(E, A, B, B, EC.EquiCat.id(E, B), f), s),
        EC.EquiCat.apply(E, B, B, EC.EquiCat.id(E, B), EC.EquiCat.apply(E, A, B, f, s)),
        EC.EquiCat.apply(E, A, B, f, s),
        EC.EquiCat.comp_apply(E, A, B, B, EC.EquiCat.id(E, B), f, s),
        EC.EquiCat.id_apply(E, B, EC.EquiCat.apply(E, A, B, f, s))),
    +A => +B => +f => +s =>
      Equal.trans(EC.EquiCat.State(E, B),
        EC.EquiCat.apply(E, A, B, EC.EquiCat.comp(E, A, A, B, f, EC.EquiCat.id(E, A)), s),
        EC.EquiCat.apply(E, A, B, f, EC.EquiCat.apply(E, A, A, EC.EquiCat.id(E, A), s)),
        EC.EquiCat.apply(E, A, B, f, s),
        EC.EquiCat.comp_apply(E, A, A, B, f, EC.EquiCat.id(E, A), s),
        Equal.cong(EC.EquiCat.State(E, A), EC.EquiCat.State(E, B), t => EC.EquiCat.apply(E, A, B, f, t), EC.EquiCat.apply(E, A, A, EC.EquiCat.id(E, A), s), s, EC.EquiCat.id_apply(E, A, s))),
    +A => +B => +D => +F => +h => +g => +f => +s =>
      Equal.trans(EC.EquiCat.State(E, F),
        EC.EquiCat.apply(E, A, F, EC.EquiCat.comp(E, A, B, F, EC.EquiCat.comp(E, B, D, F, h, g), f), s),
        EC.EquiCat.apply(E, B, F, EC.EquiCat.comp(E, B, D, F, h, g), EC.EquiCat.apply(E, A, B, f, s)),
        EC.EquiCat.apply(E, A, F, EC.EquiCat.comp(E, A, D, F, h, EC.EquiCat.comp(E, A, B, D, g, f)), s),
        EC.EquiCat.comp_apply(E, A, B, F, EC.EquiCat.comp(E, B, D, F, h, g), f, s),
        Equal.trans(EC.EquiCat.State(E, F),
          EC.EquiCat.apply(E, B, F, EC.EquiCat.comp(E, B, D, F, h, g), EC.EquiCat.apply(E, A, B, f, s)),
          EC.EquiCat.apply(E, D, F, h, EC.EquiCat.apply(E, B, D, g, EC.EquiCat.apply(E, A, B, f, s))),
          EC.EquiCat.apply(E, A, F, EC.EquiCat.comp(E, A, D, F, h, EC.EquiCat.comp(E, A, B, D, g, f)), s),
          EC.EquiCat.comp_apply(E, B, D, F, h, g, EC.EquiCat.apply(E, A, B, f, s)),
          Equal.trans(EC.EquiCat.State(E, F),
            EC.EquiCat.apply(E, D, F, h, EC.EquiCat.apply(E, B, D, g, EC.EquiCat.apply(E, A, B, f, s))),
            EC.EquiCat.apply(E, D, F, h, EC.EquiCat.apply(E, A, D, EC.EquiCat.comp(E, A, B, D, g, f), s)),
            EC.EquiCat.apply(E, A, F, EC.EquiCat.comp(E, A, D, F, h, EC.EquiCat.comp(E, A, B, D, g, f)), s),
            Equal.cong(EC.EquiCat.State(E, D), EC.EquiCat.State(E, F), t => EC.EquiCat.apply(E, D, F, h, t),
              EC.EquiCat.apply(E, B, D, g, EC.EquiCat.apply(E, A, B, f, s)),
              EC.EquiCat.apply(E, A, D, EC.EquiCat.comp(E, A, B, D, g, f), s),
              Equal.sym(EC.EquiCat.State(E, D), EC.EquiCat.apply(E, A, D, EC.EquiCat.comp(E, A, B, D, g, f), s), EC.EquiCat.apply(E, B, D, g, EC.EquiCat.apply(E, A, B, f, s)), EC.EquiCat.comp_apply(E, A, B, D, g, f, s))),
            Equal.sym(EC.EquiCat.State(E, F), EC.EquiCat.apply(E, A, F, EC.EquiCat.comp(E, A, D, F, h, EC.EquiCat.comp(E, A, B, D, g, f)), s), EC.EquiCat.apply(E, D, F, h, EC.EquiCat.apply(E, A, D, EC.EquiCat.comp(E, A, B, D, g, f), s)), EC.EquiCat.comp_apply(E, A, D, F, h, EC.EquiCat.comp(E, A, B, D, g, f), s)))))
  }

def equicat_embeds_via_yoneda(~E: EC.EquiCat) -> YonedaEmbeddingCert<equicat_to_smallcat(~E)>:
  thm_yoneda_embedding(~equicat_to_smallcat(~E))

def topos_cat_embeds_via_yoneda() -> YonedaEmbeddingCert<extcat_to_smallcat(~TC.SetoidCat())>:
  thm_yoneda_embedding(~extcat_to_smallcat(~TC.SetoidCat()))

def topos_equicat_embeds_via_yoneda() -> YonedaEmbeddingCert<equicat_to_smallcat(~TC.topos_to_zero_potential_equicat())>:
  equicat_embeds_via_yoneda(~TC.topos_to_zero_potential_equicat())

# Canonical embedding of ANY `GenSetoid` as a constant presheaf over ANY `SmallCat`
type PackedGenEq<-S: GenSetoid, -a: GenSetoid.Carrier(S), -b: GenSetoid.Carrier(S)> is Data:
  PackedGenEq{
    lhs: GenSetoid.Carrier(S),
    rhs: GenSetoid.Carrier(S),
    el: {lhs == a : GenSetoid.Carrier(S)},
    er: {rhs == b : GenSetoid.Carrier(S)},
    pf: GenSetoid.eq(S, lhs, rhs)
  }

def packed_gen_sym(~S: GenSetoid, -a: GenSetoid.Carrier(S), -b: GenSetoid.Carrier(S), p: PackedGenEq<S, a, b>) -> PackedGenEq<S, b, a>:
  match p:
    case PackedGenEq{+l, +r, el, er, pf}: PackedGenEq{r, l, er, el, GenSetoid.eq_sym(S, l, r, pf)}

def packed_gen_trans_rw(~S: GenSetoid, -r1: GenSetoid.Carrier(S), -l2: GenSetoid.Carrier(S), -r2: GenSetoid.Carrier(S), eq: {l2 == r1 : GenSetoid.Carrier(S)}, pf: GenSetoid.eq(S, l2, r2)) -> GenSetoid.eq(S, r1, r2):
  %eq : GenSetoid.eq(S, _, r2)
  pf

def packed_gen_trans(~S: GenSetoid, -a: GenSetoid.Carrier(S), -b: GenSetoid.Carrier(S), -c: GenSetoid.Carrier(S), p1: PackedGenEq<S, a, b>, p2: PackedGenEq<S, b, c>) -> PackedGenEq<S, a, c>:
  match p1 p2:
    case PackedGenEq{+l1, +r1, el1, er1, pf1} PackedGenEq{+l2, +r2, el2, er2, pf2}:
      +eq_mid = Equal.trans(GenSetoid.Carrier(S), l2, b, r1, el2, Equal.sym(GenSetoid.Carrier(S), r1, b, er1))
      PackedGenEq{l1, r2, el1, er2,
        GenSetoid.eq_trans(S, l1, r1, r2, pf1, packed_gen_trans_rw(~S, r1, l2, r2, eq_mid, pf2))}

def const_gen_presheaf(~C: SmallCat, ~S: GenSetoid) -> Presheaf<C>:
  Presheaf{
    _ => GenSetoid.Carrier(S),
    _ => a => b => PackedGenEq<S, a, b>,
    _ => +a => PackedGenEq{a, a, {==}, {==}, GenSetoid.eq_refl(S, a)},
    _ => a => b => p => packed_gen_sym(~S, a, b, p),
    _ => a => b => c => p1 => p2 => packed_gen_trans(~S, a, b, c, p1, p2),
    _ => _ => _ => x => x,
    _ => _ => _ => _ => _ => +x => PackedGenEq{x, x, {==}, {==}, GenSetoid.eq_refl(S, x)},
    _ => _ => _ => _ => _ => ex => ex,
    _ => +x => PackedGenEq{x, x, {==}, {==}, GenSetoid.eq_refl(S, x)},
    _ => _ => _ => _ => _ => +x => PackedGenEq{x, x, {==}, {==}, GenSetoid.eq_refl(S, x)}
  }

# ----------------------------------------------------------------------------
# 5. Canonical NNO Initiality across Arbitrary `TC.ElementaryToposNNO`
# ----------------------------------------------------------------------------

# --- 5.1 Canonical Numeral Interpretation & Primitive-Recursion Soundness ---

def nno_numeral(~C: TC.ExtCat, ~T: TC.HasTerminal<C>, ~NN: TC.HasNNO<C, T>, n: Nat) ->
  TC.ExtCat.Hom(C, TC.HasTerminal.One(C, T), TC.HasNNO.NNO(C, T, NN)):
  match n:
    case 0n: TC.HasNNO.zero_arr(C, T, NN)
    case 1n+p:
      TC.ExtCat.comp(C, TC.HasTerminal.One(C, T), TC.HasNNO.NNO(C, T, NN), TC.HasNNO.NNO(C, T, NN),
        TC.HasNNO.succ_arr(C, T, NN), nno_numeral(~C, ~T, ~NN, p))

def nno_iter(~C: TC.ExtCat, ~T: TC.HasTerminal<C>, +X: TC.ExtCat.Obj(C),
  +z: TC.ExtCat.Hom(C, TC.HasTerminal.One(C, T), X), +s: TC.ExtCat.Hom(C, X, X), n: Nat) ->
  TC.ExtCat.Hom(C, TC.HasTerminal.One(C, T), X):
  match n:
    case 0n: z
    case 1n+p:
      TC.ExtCat.comp(C, TC.HasTerminal.One(C, T), X, X, s, nno_iter(~C, ~T, X, z, s, p))

def thm_nno_rec_numeral(~C: TC.ExtCat, ~T: TC.HasTerminal<C>, ~NN: TC.HasNNO<C, T>,
  +X: TC.ExtCat.Obj(C), +z: TC.ExtCat.Hom(C, TC.HasTerminal.One(C, T), X), +s: TC.ExtCat.Hom(C, X, X), +n: Nat) ->
  TC.ExtCat.heq(C, TC.HasTerminal.One(C, T), X,
    TC.ExtCat.comp(C, TC.HasTerminal.One(C, T), TC.HasNNO.NNO(C, T, NN), X, TC.HasNNO.rec(C, T, NN, X, z, s), nno_numeral(~C, ~T, ~NN, n)),
    nno_iter(~C, ~T, X, z, s, n)):
  match n:
    case 0n: TC.HasNNO.rec_zero(C, T, NN, X, z, s)
    case 1n+p:
      +one = TC.HasTerminal.One(C, T)
      +nat = TC.HasNNO.NNO(C, T, NN)
      +sc = TC.HasNNO.succ_arr(C, T, NN)
      +rc = TC.HasNNO.rec(C, T, NN, X, z, s)
      +num_p = nno_numeral(~C, ~T, ~NN, p)
      +it_p = nno_iter(~C, ~T, X, z, s, p)
      +s1 = TC.ExtCat.heq_sym(C, one, X,
        TC.ExtCat.comp(C, one, nat, X, TC.ExtCat.comp(C, nat, nat, X, rc, sc), num_p),
        TC.ExtCat.comp(C, one, nat, X, rc, TC.ExtCat.comp(C, one, nat, nat, sc, num_p)),
        TC.ExtCat.comp_assoc(C, one, nat, nat, X, rc, sc, num_p))
      +s2 = TC.comp_congr_l(~C, one, nat, X,
        TC.ExtCat.comp(C, nat, nat, X, rc, sc),
        TC.ExtCat.comp(C, nat, X, X, s, rc),
        num_p,
        TC.HasNNO.rec_succ(C, T, NN, X, z, s))
      +s3 = TC.ExtCat.comp_assoc(C, one, nat, X, X, s, rc, num_p)
      +s4 = TC.comp_congr_r(~C, one, X, X, s,
        TC.ExtCat.comp(C, one, nat, X, rc, num_p), it_p,
        thm_nno_rec_numeral(~C, ~T, ~NN, X, z, s, p))
      TC.ExtCat.heq_trans(C, one, X,
        TC.ExtCat.comp(C, one, nat, X, rc, TC.ExtCat.comp(C, one, nat, nat, sc, num_p)),
        TC.ExtCat.comp(C, one, nat, X, TC.ExtCat.comp(C, nat, X, X, s, rc), num_p),
        TC.ExtCat.comp(C, one, X, X, s, it_p),
        TC.ExtCat.heq_trans(C, one, X,
          TC.ExtCat.comp(C, one, nat, X, rc, TC.ExtCat.comp(C, one, nat, nat, sc, num_p)),
          TC.ExtCat.comp(C, one, nat, X, TC.ExtCat.comp(C, nat, nat, X, rc, sc), num_p),
          TC.ExtCat.comp(C, one, nat, X, TC.ExtCat.comp(C, nat, X, X, s, rc), num_p),
          s1, s2),
        TC.ExtCat.heq_trans(C, one, X,
          TC.ExtCat.comp(C, one, nat, X, TC.ExtCat.comp(C, nat, X, X, s, rc), num_p),
          TC.ExtCat.comp(C, one, X, X, s, TC.ExtCat.comp(C, one, nat, X, rc, num_p)),
          TC.ExtCat.comp(C, one, X, X, s, it_p),
          s3, s4))

def thm_topos_nno_rec_numeral(~C: TC.ExtCat, ~ET: TC.ElementaryToposNNO<C>,
  +X: TC.ExtCat.Obj(C),
  +z: TC.ExtCat.Hom(C, TC.HasTerminal.One(C, TC.ElementaryToposNNO.term(C, ET)), X),
  +s: TC.ExtCat.Hom(C, X, X),
  +n: Nat) ->
  TC.ExtCat.heq(C, TC.HasTerminal.One(C, TC.ElementaryToposNNO.term(C, ET)), X,
    TC.ExtCat.comp(C, TC.HasTerminal.One(C, TC.ElementaryToposNNO.term(C, ET)), TC.HasNNO.NNO(C, TC.ElementaryToposNNO.term(C, ET), TC.ElementaryToposNNO.nno(C, ET)), X,
      TC.HasNNO.rec(C, TC.ElementaryToposNNO.term(C, ET), TC.ElementaryToposNNO.nno(C, ET), X, z, s),
      nno_numeral(~C, ~TC.ElementaryToposNNO.term(C, ET), ~TC.ElementaryToposNNO.nno(C, ET), n)),
    nno_iter(~C, ~TC.ElementaryToposNNO.term(C, ET), X, z, s, n)):
  thm_nno_rec_numeral(~C, ~TC.ElementaryToposNNO.term(C, ET), ~TC.ElementaryToposNNO.nno(C, ET), X, z, s, n)

# --- 5.2 Unique Isomorphism Between ANY Two NNOs (Same Terminal & Cross-Terminal) ---

# Helper: `h ∘ z ~ z` & `h ∘ s ~ s ∘ h` on an NNO forces `h ~ id`!
def nno_endo_is_id(~C: TC.ExtCat, ~T: TC.HasTerminal<C>, ~NN: TC.HasNNO<C, T>,
  +h: TC.ExtCat.Hom(C, TC.HasNNO.NNO(C, T, NN), TC.HasNNO.NNO(C, T, NN)),
  hz: TC.ExtCat.heq(C, TC.HasTerminal.One(C, T), TC.HasNNO.NNO(C, T, NN),
        TC.ExtCat.comp(C, TC.HasTerminal.One(C, T), TC.HasNNO.NNO(C, T, NN), TC.HasNNO.NNO(C, T, NN), h, TC.HasNNO.zero_arr(C, T, NN)),
        TC.HasNNO.zero_arr(C, T, NN)),
  hs: TC.ExtCat.heq(C, TC.HasNNO.NNO(C, T, NN), TC.HasNNO.NNO(C, T, NN),
        TC.ExtCat.comp(C, TC.HasNNO.NNO(C, T, NN), TC.HasNNO.NNO(C, T, NN), TC.HasNNO.NNO(C, T, NN), h, TC.HasNNO.succ_arr(C, T, NN)),
        TC.ExtCat.comp(C, TC.HasNNO.NNO(C, T, NN), TC.HasNNO.NNO(C, T, NN), TC.HasNNO.NNO(C, T, NN), TC.HasNNO.succ_arr(C, T, NN), h))) ->
  TC.ExtCat.heq(C, TC.HasNNO.NNO(C, T, NN), TC.HasNNO.NNO(C, T, NN), h, TC.ExtCat.id(C, TC.HasNNO.NNO(C, T, NN))):
  +one = TC.HasTerminal.One(C, T)
  +nat = TC.HasNNO.NNO(C, T, NN)
  +zr = TC.HasNNO.zero_arr(C, T, NN)
  +sc = TC.HasNNO.succ_arr(C, T, NN)
  +idn = TC.ExtCat.id(C, nat)
  +hid_z = TC.ExtCat.id_left(C, one, nat, zr)
  +hid_s = TC.ExtCat.heq_trans(C, nat, nat,
    TC.ExtCat.comp(C, nat, nat, nat, idn, sc), sc, TC.ExtCat.comp(C, nat, nat, nat, sc, idn),
    TC.ExtCat.id_left(C, nat, nat, sc),
    TC.ExtCat.heq_sym(C, nat, nat, TC.ExtCat.comp(C, nat, nat, nat, sc, idn), sc, TC.ExtCat.id_right(C, nat, nat, sc)))
  TC.ExtCat.heq_trans(C, nat, nat, h, TC.HasNNO.rec(C, T, NN, nat, zr, sc), idn,
    TC.HasNNO.rec_uniq(C, T, NN, nat, zr, sc, h, hz, hs),
    TC.ExtCat.heq_sym(C, nat, nat, idn, TC.HasNNO.rec(C, T, NN, nat, zr, sc),
      TC.HasNNO.rec_uniq(C, T, NN, nat, zr, sc, idn, hid_z, hid_s)))

# Helper: if `f ∘ s1 ~ s2 ∘ f` and `g ∘ s2 ~ s1 ∘ g`, then `(g ∘ f) ∘ s1 ~ s1 ∘ (g ∘ f)`
def nno_comp_succ_law(~C: TC.ExtCat, +A: TC.ExtCat.Obj(C), +B: TC.ExtCat.Obj(C),
  +s1: TC.ExtCat.Hom(C, A, A), +s2: TC.ExtCat.Hom(C, B, B),
  +f: TC.ExtCat.Hom(C, A, B), +g: TC.ExtCat.Hom(C, B, A),
  hf: TC.ExtCat.heq(C, A, B, TC.ExtCat.comp(C, A, A, B, f, s1), TC.ExtCat.comp(C, A, B, B, s2, f)),
  hg: TC.ExtCat.heq(C, B, A, TC.ExtCat.comp(C, B, B, A, g, s2), TC.ExtCat.comp(C, B, A, A, s1, g))) ->
  TC.ExtCat.heq(C, A, A,
    TC.ExtCat.comp(C, A, A, A, TC.ExtCat.comp(C, A, B, A, g, f), s1),
    TC.ExtCat.comp(C, A, A, A, s1, TC.ExtCat.comp(C, A, B, A, g, f))):
  +gf = TC.ExtCat.comp(C, A, B, A, g, f)
  +e1 = TC.ExtCat.comp_assoc(C, A, A, B, A, g, f, s1)
  +e2 = TC.comp_congr_r(~C, A, B, A, g, TC.ExtCat.comp(C, A, A, B, f, s1), TC.ExtCat.comp(C, A, B, B, s2, f), hf)
  +e3 = TC.ExtCat.heq_sym(C, A, A,
    TC.ExtCat.comp(C, A, B, A, TC.ExtCat.comp(C, B, B, A, g, s2), f),
    TC.ExtCat.comp(C, A, B, A, g, TC.ExtCat.comp(C, A, B, B, s2, f)),
    TC.ExtCat.comp_assoc(C, A, B, B, A, g, s2, f))
  +e4 = TC.comp_congr_l(~C, A, B, A, TC.ExtCat.comp(C, B, B, A, g, s2), TC.ExtCat.comp(C, B, A, A, s1, g), f, hg)
  +e5 = TC.ExtCat.comp_assoc(C, A, B, A, A, s1, g, f)
  TC.ExtCat.heq_trans(C, A, A,
    TC.ExtCat.comp(C, A, A, A, gf, s1),
    TC.ExtCat.comp(C, A, B, A, g, TC.ExtCat.comp(C, A, B, B, s2, f)),
    TC.ExtCat.comp(C, A, A, A, s1, gf),
    TC.ExtCat.heq_trans(C, A, A,
      TC.ExtCat.comp(C, A, A, A, gf, s1),
      TC.ExtCat.comp(C, A, B, A, g, TC.ExtCat.comp(C, A, A, B, f, s1)),
      TC.ExtCat.comp(C, A, B, A, g, TC.ExtCat.comp(C, A, B, B, s2, f)),
      e1, e2),
    TC.heq_trans3(~C, A, A,
      TC.ExtCat.comp(C, A, B, A, g, TC.ExtCat.comp(C, A, B, B, s2, f)),
      TC.ExtCat.comp(C, A, B, A, TC.ExtCat.comp(C, B, B, A, g, s2), f),
      TC.ExtCat.comp(C, A, B, A, TC.ExtCat.comp(C, B, A, A, s1, g), f),
      TC.ExtCat.comp(C, A, A, A, s1, gf),
      e3, e4, e5))

type NNOIsoUniqueCert<-C: TC.ExtCat, -T: TC.HasTerminal<C>, -N1: TC.HasNNO<C, T>, -N2: TC.HasNNO<C, T>> is Type:
  NNOIsoUniqueCert{
    iso: TC.ExtIso<C, TC.HasNNO.NNO(C, T, N1), TC.HasNNO.NNO(C, T, N2)>,
    fwd_zero: TC.ExtCat.heq(C, TC.HasTerminal.One(C, T), TC.HasNNO.NNO(C, T, N2),
      TC.ExtCat.comp(C, TC.HasTerminal.One(C, T), TC.HasNNO.NNO(C, T, N1), TC.HasNNO.NNO(C, T, N2), TC.HasNNO.rec(C, T, N1, TC.HasNNO.NNO(C, T, N2), TC.HasNNO.zero_arr(C, T, N2), TC.HasNNO.succ_arr(C, T, N2)), TC.HasNNO.zero_arr(C, T, N1)),
      TC.HasNNO.zero_arr(C, T, N2)),
    fwd_succ: TC.ExtCat.heq(C, TC.HasNNO.NNO(C, T, N1), TC.HasNNO.NNO(C, T, N2),
      TC.ExtCat.comp(C, TC.HasNNO.NNO(C, T, N1), TC.HasNNO.NNO(C, T, N1), TC.HasNNO.NNO(C, T, N2), TC.HasNNO.rec(C, T, N1, TC.HasNNO.NNO(C, T, N2), TC.HasNNO.zero_arr(C, T, N2), TC.HasNNO.succ_arr(C, T, N2)), TC.HasNNO.succ_arr(C, T, N1)),
      TC.ExtCat.comp(C, TC.HasNNO.NNO(C, T, N1), TC.HasNNO.NNO(C, T, N2), TC.HasNNO.NNO(C, T, N2), TC.HasNNO.succ_arr(C, T, N2), TC.HasNNO.rec(C, T, N1, TC.HasNNO.NNO(C, T, N2), TC.HasNNO.zero_arr(C, T, N2), TC.HasNNO.succ_arr(C, T, N2)))),
    fwd_unique: @+h: TC.ExtCat.Hom(C, TC.HasNNO.NNO(C, T, N1), TC.HasNNO.NNO(C, T, N2)) ->
      TC.ExtCat.heq(C, TC.HasTerminal.One(C, T), TC.HasNNO.NNO(C, T, N2), TC.ExtCat.comp(C, TC.HasTerminal.One(C, T), TC.HasNNO.NNO(C, T, N1), TC.HasNNO.NNO(C, T, N2), h, TC.HasNNO.zero_arr(C, T, N1)), TC.HasNNO.zero_arr(C, T, N2)) ->
      TC.ExtCat.heq(C, TC.HasNNO.NNO(C, T, N1), TC.HasNNO.NNO(C, T, N2), TC.ExtCat.comp(C, TC.HasNNO.NNO(C, T, N1), TC.HasNNO.NNO(C, T, N1), TC.HasNNO.NNO(C, T, N2), h, TC.HasNNO.succ_arr(C, T, N1)), TC.ExtCat.comp(C, TC.HasNNO.NNO(C, T, N1), TC.HasNNO.NNO(C, T, N2), TC.HasNNO.NNO(C, T, N2), TC.HasNNO.succ_arr(C, T, N2), h)) ->
      TC.ExtCat.heq(C, TC.HasNNO.NNO(C, T, N1), TC.HasNNO.NNO(C, T, N2), h, TC.HasNNO.rec(C, T, N1, TC.HasNNO.NNO(C, T, N2), TC.HasNNO.zero_arr(C, T, N2), TC.HasNNO.succ_arr(C, T, N2)))
  }

def thm_nno_iso_unique(~C: TC.ExtCat, ~T: TC.HasTerminal<C>, ~N1: TC.HasNNO<C, T>, ~N2: TC.HasNNO<C, T>) -> NNOIsoUniqueCert<C, T, N1, N2>:
  +one = TC.HasTerminal.One(C, T)
  +n1 = TC.HasNNO.NNO(C, T, N1); +z1 = TC.HasNNO.zero_arr(C, T, N1); +s1 = TC.HasNNO.succ_arr(C, T, N1)
  +n2 = TC.HasNNO.NNO(C, T, N2); +z2 = TC.HasNNO.zero_arr(C, T, N2); +s2 = TC.HasNNO.succ_arr(C, T, N2)
  +fwd = TC.HasNNO.rec(C, T, N1, n2, z2, s2)
  +bwd = TC.HasNNO.rec(C, T, N2, n1, z1, s1)
  +hfz = TC.HasNNO.rec_zero(C, T, N1, n2, z2, s2)
  +hfs = TC.HasNNO.rec_succ(C, T, N1, n2, z2, s2)
  +hbz = TC.HasNNO.rec_zero(C, T, N2, n1, z1, s1)
  +hbs = TC.HasNNO.rec_succ(C, T, N2, n1, z1, s1)
  +hbf_z = TC.heq_trans3(~C, one, n1,
    TC.ExtCat.comp(C, one, n1, n1, TC.ExtCat.comp(C, n1, n2, n1, bwd, fwd), z1),
    TC.ExtCat.comp(C, one, n2, n1, bwd, TC.ExtCat.comp(C, one, n1, n2, fwd, z1)),
    TC.ExtCat.comp(C, one, n2, n1, bwd, z2),
    z1,
    TC.ExtCat.comp_assoc(C, one, n1, n2, n1, bwd, fwd, z1),
    TC.comp_congr_r(~C, one, n2, n1, bwd, TC.ExtCat.comp(C, one, n1, n2, fwd, z1), z2, hfz),
    hbz)
  +hbf_s = nno_comp_succ_law(~C, n1, n2, s1, s2, fwd, bwd, hfs, hbs)
  +hfb_z = TC.heq_trans3(~C, one, n2,
    TC.ExtCat.comp(C, one, n2, n2, TC.ExtCat.comp(C, n2, n1, n2, fwd, bwd), z2),
    TC.ExtCat.comp(C, one, n1, n2, fwd, TC.ExtCat.comp(C, one, n2, n1, bwd, z2)),
    TC.ExtCat.comp(C, one, n1, n2, fwd, z1),
    z2,
    TC.ExtCat.comp_assoc(C, one, n2, n1, n2, fwd, bwd, z2),
    TC.comp_congr_r(~C, one, n1, n2, fwd, TC.ExtCat.comp(C, one, n2, n1, bwd, z2), z1, hbz),
    hfz)
  +hfb_s = nno_comp_succ_law(~C, n2, n1, s2, s1, bwd, fwd, hbs, hfs)
  NNOIsoUniqueCert{
    TC.ExtIso{
      fwd, bwd,
      nno_endo_is_id(~C, ~T, ~N1, TC.ExtCat.comp(C, n1, n2, n1, bwd, fwd), hbf_z, hbf_s),
      nno_endo_is_id(~C, ~T, ~N2, TC.ExtCat.comp(C, n2, n1, n2, fwd, bwd), hfb_z, hfb_s)
    },
    hfz, hfs,
    +h => hz => hs => TC.HasNNO.rec_uniq(C, T, N1, n2, z2, s2, h, hz, hs)
  }

# Cross-Terminal NNO Uniqueness: ANY two NNOs over ANY two terminal objects `T1, T2`
# in ANY `TC.ExtCat` are canonically and uniquely isomorphic!
type CrossTerminalNNOIsoCert<-C: TC.ExtCat, -T1: TC.HasTerminal<C>, -T2: TC.HasTerminal<C>, -N1: TC.HasNNO<C, T1>, -N2: TC.HasNNO<C, T2>> is Type:
  CrossTerminalNNOIsoCert{
    term_iso: TC.ExtIso<C, TC.HasTerminal.One(C, T1), TC.HasTerminal.One(C, T2)>,
    nno_iso: TC.ExtIso<C, TC.HasNNO.NNO(C, T1, N1), TC.HasNNO.NNO(C, T2, N2)>,
    fwd_unique: @+h: TC.ExtCat.Hom(C, TC.HasNNO.NNO(C, T1, N1), TC.HasNNO.NNO(C, T2, N2)) ->
      TC.ExtCat.heq(C, TC.HasTerminal.One(C, T1), TC.HasNNO.NNO(C, T2, N2),
        TC.ExtCat.comp(C, TC.HasTerminal.One(C, T1), TC.HasNNO.NNO(C, T1, N1), TC.HasNNO.NNO(C, T2, N2), h, TC.HasNNO.zero_arr(C, T1, N1)),
        TC.ExtCat.comp(C, TC.HasTerminal.One(C, T1), TC.HasTerminal.One(C, T2), TC.HasNNO.NNO(C, T2, N2), TC.HasNNO.zero_arr(C, T2, N2), TC.HasTerminal.bang(C, T2, TC.HasTerminal.One(C, T1)))) ->
      TC.ExtCat.heq(C, TC.HasNNO.NNO(C, T1, N1), TC.HasNNO.NNO(C, T2, N2),
        TC.ExtCat.comp(C, TC.HasNNO.NNO(C, T1, N1), TC.HasNNO.NNO(C, T1, N1), TC.HasNNO.NNO(C, T2, N2), h, TC.HasNNO.succ_arr(C, T1, N1)),
        TC.ExtCat.comp(C, TC.HasNNO.NNO(C, T1, N1), TC.HasNNO.NNO(C, T2, N2), TC.HasNNO.NNO(C, T2, N2), TC.HasNNO.succ_arr(C, T2, N2), h)) ->
      TC.ExtCat.heq(C, TC.HasNNO.NNO(C, T1, N1), TC.HasNNO.NNO(C, T2, N2), h,
        TC.HasNNO.rec(C, T1, N1, TC.HasNNO.NNO(C, T2, N2),
          TC.ExtCat.comp(C, TC.HasTerminal.One(C, T1), TC.HasTerminal.One(C, T2), TC.HasNNO.NNO(C, T2, N2), TC.HasNNO.zero_arr(C, T2, N2), TC.HasTerminal.bang(C, T2, TC.HasTerminal.One(C, T1))),
          TC.HasNNO.succ_arr(C, T2, N2)))
  }

def cross_term_zero_roundtrip(~C: TC.ExtCat, +o1: TC.ExtCat.Obj(C), +o2: TC.ExtCat.Obj(C), +n1: TC.ExtCat.Obj(C), +n2: TC.ExtCat.Obj(C),
  +tfwd: TC.ExtCat.Hom(C, o1, o2), +tbwd: TC.ExtCat.Hom(C, o2, o1),
  +ht_id: TC.ExtCat.heq(C, o1, o1, TC.ExtCat.comp(C, o1, o2, o1, tbwd, tfwd), TC.ExtCat.id(C, o1)),
  +z1: TC.ExtCat.Hom(C, o1, n1), +z2: TC.ExtCat.Hom(C, o2, n2),
  +fwd: TC.ExtCat.Hom(C, n1, n2), +bwd: TC.ExtCat.Hom(C, n2, n1),
  hfz: TC.ExtCat.heq(C, o1, n2, TC.ExtCat.comp(C, o1, n1, n2, fwd, z1), TC.ExtCat.comp(C, o1, o2, n2, z2, tfwd)),
  hbz: TC.ExtCat.heq(C, o2, n1, TC.ExtCat.comp(C, o2, n2, n1, bwd, z2), TC.ExtCat.comp(C, o2, o1, n1, z1, tbwd))) ->
  TC.ExtCat.heq(C, o1, n1, TC.ExtCat.comp(C, o1, n1, n1, TC.ExtCat.comp(C, n1, n2, n1, bwd, fwd), z1), z1):
  +e1 = TC.ExtCat.comp_assoc(C, o1, n1, n2, n1, bwd, fwd, z1)
  +e2 = TC.comp_congr_r(~C, o1, n2, n1, bwd, TC.ExtCat.comp(C, o1, n1, n2, fwd, z1), TC.ExtCat.comp(C, o1, o2, n2, z2, tfwd), hfz)
  +e3 = TC.ExtCat.heq_sym(C, o1, n1,
    TC.ExtCat.comp(C, o1, o2, n1, TC.ExtCat.comp(C, o2, n2, n1, bwd, z2), tfwd),
    TC.ExtCat.comp(C, o1, n2, n1, bwd, TC.ExtCat.comp(C, o1, o2, n2, z2, tfwd)),
    TC.ExtCat.comp_assoc(C, o1, o2, n2, n1, bwd, z2, tfwd))
  +e4 = TC.comp_congr_l(~C, o1, o2, n1, TC.ExtCat.comp(C, o2, n2, n1, bwd, z2), TC.ExtCat.comp(C, o2, o1, n1, z1, tbwd), tfwd, hbz)
  +e5 = TC.ExtCat.comp_assoc(C, o1, o2, o1, n1, z1, tbwd, tfwd)
  +e6 = TC.comp_congr_r(~C, o1, o1, n1, z1, TC.ExtCat.comp(C, o1, o2, o1, tbwd, tfwd), TC.ExtCat.id(C, o1), ht_id)
  +e7 = TC.ExtCat.id_right(C, o1, n1, z1)
  TC.ExtCat.heq_trans(C, o1, n1,
    TC.ExtCat.comp(C, o1, n1, n1, TC.ExtCat.comp(C, n1, n2, n1, bwd, fwd), z1),
    TC.ExtCat.comp(C, o1, o2, n1, TC.ExtCat.comp(C, o2, o1, n1, z1, tbwd), tfwd),
    z1,
    TC.ExtCat.heq_trans(C, o1, n1,
      TC.ExtCat.comp(C, o1, n1, n1, TC.ExtCat.comp(C, n1, n2, n1, bwd, fwd), z1),
      TC.ExtCat.comp(C, o1, n2, n1, bwd, TC.ExtCat.comp(C, o1, o2, n2, z2, tfwd)),
      TC.ExtCat.comp(C, o1, o2, n1, TC.ExtCat.comp(C, o2, o1, n1, z1, tbwd), tfwd),
      TC.ExtCat.heq_trans(C, o1, n1,
        TC.ExtCat.comp(C, o1, n1, n1, TC.ExtCat.comp(C, n1, n2, n1, bwd, fwd), z1),
        TC.ExtCat.comp(C, o1, n2, n1, bwd, TC.ExtCat.comp(C, o1, n1, n2, fwd, z1)),
        TC.ExtCat.comp(C, o1, n2, n1, bwd, TC.ExtCat.comp(C, o1, o2, n2, z2, tfwd)),
        e1, e2),
      TC.ExtCat.heq_trans(C, o1, n1,
        TC.ExtCat.comp(C, o1, n2, n1, bwd, TC.ExtCat.comp(C, o1, o2, n2, z2, tfwd)),
        TC.ExtCat.comp(C, o1, o2, n1, TC.ExtCat.comp(C, o2, n2, n1, bwd, z2), tfwd),
        TC.ExtCat.comp(C, o1, o2, n1, TC.ExtCat.comp(C, o2, o1, n1, z1, tbwd), tfwd),
        e3, e4)),
    TC.heq_trans3(~C, o1, n1,
      TC.ExtCat.comp(C, o1, o2, n1, TC.ExtCat.comp(C, o2, o1, n1, z1, tbwd), tfwd),
      TC.ExtCat.comp(C, o1, o1, n1, z1, TC.ExtCat.comp(C, o1, o2, o1, tbwd, tfwd)),
      TC.ExtCat.comp(C, o1, o1, n1, z1, TC.ExtCat.id(C, o1)),
      z1,
      e5, e6, e7))

def thm_nno_iso_cross_terminal.go(~C: TC.ExtCat, ~T1: TC.HasTerminal<C>, ~T2: TC.HasTerminal<C>, ~N1: TC.HasNNO<C, T1>, ~N2: TC.HasNNO<C, T2>,
  tiso: TC.ExtIso<C, TC.HasTerminal.One(C, T1), TC.HasTerminal.One(C, T2)>) ->
  CrossTerminalNNOIsoCert<C, T1, T2, N1, N2>:
  match tiso:
    case TC.ExtIso{+tfwd_iso, +tbwd_iso, +ht1, +ht2}:
      +o1 = TC.HasTerminal.One(C, T1); +o2 = TC.HasTerminal.One(C, T2)
      +n1 = TC.HasNNO.NNO(C, T1, N1); +z1 = TC.HasNNO.zero_arr(C, T1, N1); +s1 = TC.HasNNO.succ_arr(C, T1, N1)
      +n2 = TC.HasNNO.NNO(C, T2, N2); +z2 = TC.HasNNO.zero_arr(C, T2, N2); +s2 = TC.HasNNO.succ_arr(C, T2, N2)
      +tfwd = TC.HasTerminal.bang(C, T2, o1); +tbwd = TC.HasTerminal.bang(C, T1, o2)
      +ht1_bang = TC.ExtCat.heq_trans(C, o1, o1, TC.ExtCat.comp(C, o1, o2, o1, tbwd, tfwd), TC.HasTerminal.bang(C, T1, o1), TC.ExtCat.id(C, o1),
        TC.HasTerminal.bang_uniq(C, T1, o1, TC.ExtCat.comp(C, o1, o2, o1, tbwd, tfwd)),
        TC.ExtCat.heq_sym(C, o1, o1, TC.ExtCat.id(C, o1), TC.HasTerminal.bang(C, T1, o1), TC.HasTerminal.bang_uniq(C, T1, o1, TC.ExtCat.id(C, o1))))
      +ht2_bang = TC.ExtCat.heq_trans(C, o2, o2, TC.ExtCat.comp(C, o2, o1, o2, tfwd, tbwd), TC.HasTerminal.bang(C, T2, o2), TC.ExtCat.id(C, o2),
        TC.HasTerminal.bang_uniq(C, T2, o2, TC.ExtCat.comp(C, o2, o1, o2, tfwd, tbwd)),
        TC.ExtCat.heq_sym(C, o2, o2, TC.ExtCat.id(C, o2), TC.HasTerminal.bang(C, T2, o2), TC.HasTerminal.bang_uniq(C, T2, o2, TC.ExtCat.id(C, o2))))
      +z2_at_1 = TC.ExtCat.comp(C, o1, o2, n2, z2, tfwd)
      +z1_at_2 = TC.ExtCat.comp(C, o2, o1, n1, z1, tbwd)
      +fwd = TC.HasNNO.rec(C, T1, N1, n2, z2_at_1, s2)
      +bwd = TC.HasNNO.rec(C, T2, N2, n1, z1_at_2, s1)
      +hfz = TC.HasNNO.rec_zero(C, T1, N1, n2, z2_at_1, s2)
      +hfs = TC.HasNNO.rec_succ(C, T1, N1, n2, z2_at_1, s2)
      +hbz = TC.HasNNO.rec_zero(C, T2, N2, n1, z1_at_2, s1)
      +hbs = TC.HasNNO.rec_succ(C, T2, N2, n1, z1_at_2, s1)
      +hbf_z = cross_term_zero_roundtrip(~C, o1, o2, n1, n2, tfwd, tbwd, ht1_bang, z1, z2, fwd, bwd, hfz, hbz)
      +hbf_s = nno_comp_succ_law(~C, n1, n2, s1, s2, fwd, bwd, hfs, hbs)
      +hfb_z = cross_term_zero_roundtrip(~C, o2, o1, n2, n1, tbwd, tfwd, ht2_bang, z2, z1, bwd, fwd, hbz, hfz)
      +hfb_s = nno_comp_succ_law(~C, n2, n1, s2, s1, bwd, fwd, hbs, hfs)
      CrossTerminalNNOIsoCert{
        TC.ExtIso{tfwd_iso, tbwd_iso, ht1, ht2},
        TC.ExtIso{
          fwd, bwd,
          nno_endo_is_id(~C, ~T1, ~N1, TC.ExtCat.comp(C, n1, n2, n1, bwd, fwd), hbf_z, hbf_s),
          nno_endo_is_id(~C, ~T2, ~N2, TC.ExtCat.comp(C, n2, n1, n2, fwd, bwd), hfb_z, hfb_s)
        },
        +h => hz => hs => TC.HasNNO.rec_uniq(C, T1, N1, n2, z2_at_1, s2, h, hz, hs)
      }

def thm_nno_iso_cross_terminal(~C: TC.ExtCat, ~T1: TC.HasTerminal<C>, ~T2: TC.HasTerminal<C>, ~N1: TC.HasNNO<C, T1>, ~N2: TC.HasNNO<C, T2>) ->
  CrossTerminalNNOIsoCert<C, T1, T2, N1, N2>:
  thm_nno_iso_cross_terminal.go(~C, ~T1, ~T2, ~N1, ~N2, TC.thm_terminal_iso_unique(~C, ~T1, ~T2))

# Direct cross-topos NNO uniqueness for ANY two `TC.ElementaryToposNNO<C>` structures
def thm_topos_nno_iso_unique(~C: TC.ExtCat, ~ET1: TC.ElementaryToposNNO<C>, ~ET2: TC.ElementaryToposNNO<C>) ->
  CrossTerminalNNOIsoCert<C, TC.ElementaryToposNNO.term(C, ET1), TC.ElementaryToposNNO.term(C, ET2), TC.ElementaryToposNNO.nno(C, ET1), TC.ElementaryToposNNO.nno(C, ET2)>:
  thm_nno_iso_cross_terminal(~C, ~TC.ElementaryToposNNO.term(C, ET1), ~TC.ElementaryToposNNO.term(C, ET2), ~TC.ElementaryToposNNO.nno(C, ET1), ~TC.ElementaryToposNNO.nno(C, ET2))


# ----------------------------------------------------------------------------
# 6. Concrete End-to-End Witnesses & Top-Level `FullToposUniversalityCert`
# ----------------------------------------------------------------------------

# Concrete CCC Witness: Curried Peano addition `Nat × Nat -> Nat` via `ExpSetoid`
def nat_add_pair_fn(p: TC.Prod2<Nat, Nat>) -> Nat:
  match p:
    case TC.Prod2{a, b}: Nat.add(a, b)

def nat_add_pair_resp(+p1: TC.Prod2<Nat, Nat>, +p2: TC.Prod2<Nat, Nat>, h: prod_eq(~NatSetoid(), ~NatSetoid(), p1, p2)) ->
  {nat_add_pair_fn(p1) == nat_add_pair_fn(p2) : Nat}:
  match p1 p2 h:
    case TC.Prod2{+a1, +b1} TC.Prod2{+a2, +b2} B.AndIntro{ha, hb}:
      Equal.trans(Nat, Nat.add(a1, b1), Nat.add(a2, b1), Nat.add(a2, b2),
        Equal.cong(Nat, Nat, t => Nat.add(t, b1), a1, a2, ha),
        Equal.cong(Nat, Nat, t => Nat.add(a2, t), b1, b2, hb))

def nat_add_hom() -> GenHom<ProdSetoid(~NatSetoid(), ~NatSetoid()), NatSetoid()>:
  GenHom{p => nat_add_pair_fn(p), +p1 => +p2 => h => nat_add_pair_resp(p1, p2, h)}

# Concrete Monic Classification Witness: `k => k + k` is monic and `chi_mono(double) ~ even_subset`
def nat_double_hom() -> GenHom<NatSetoid(), NatSetoid()>:
  GenHom{
    +k => Nat.add(k, k),
    +k1 => +k2 => +h =>
      Equal.trans(Nat, Nat.add(k1, k1), Nat.add(k2, k1), Nat.add(k2, k2),
        Equal.cong(Nat, Nat, t => Nat.add(t, k1), k1, k2, h),
        Equal.cong(Nat, Nat, t => Nat.add(k2, t), k1, k2, h))
  }

def nat_double_inj(+k1: Nat, +k2: Nat, h: {Nat.add(k1, k1) == Nat.add(k2, k2) : Nat}) -> {k1 == k2 : Nat}:
  match k1 k2 h:
    case 0n 0n _: {==}
    case 0n 1n+p h0: B.Empty.elim({0n == 1n+p : Nat}, N.nat_zero_ne_succ(Nat.add(p, 1n+p), h0))
    case 1n+p 0n h0: B.Empty.elim({1n+p == 0n : Nat}, N.nat_zero_ne_succ(Nat.add(p, 1n+p), Equal.sym(Nat, 1n+Nat.add(p, 1n+p), 0n, h0)))
    case 1n+p 1n+q h1:
      +h2 = N.nat_succ_inj(Nat.add(p, 1n+p), Nat.add(q, 1n+q), h1)
      +h3 = Equal.trans(Nat, 1n+Nat.add(p, p), Nat.add(p, 1n+p), 1n+Nat.add(q, q),
        Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), N.nat_add_succ_r(p, p)),
        Equal.trans(Nat, Nat.add(p, 1n+p), Nat.add(q, 1n+q), 1n+Nat.add(q, q), h2, N.nat_add_succ_r(q, q)))
      Equal.cong(Nat, Nat, t => 1n+t, p, q, nat_double_inj(p, q, N.nat_succ_inj(Nat.add(p, p), Nat.add(q, q), h3)))

def nat_double_monic() -> GenMonic(NatSetoid(), NatSetoid(), nat_double_hom()):
  +k1 => +k2 => h => nat_double_inj(k1, k2, h)

def double_image_to_even(+n: Nat, im: MonoImage<NatSetoid(), NatSetoid(), nat_double_hom(), n>) -> IsEven(n):
  match im:
    case MonoImage{k, hit}: B.ExIntro{k, hit}

def even_to_double_image(+n: Nat, ev: IsEven(n)) -> MonoImage<NatSetoid(), NatSetoid(), nat_double_hom(), n>:
  match ev:
    case B.ExIntro{k, hit}: MonoImage{k, hit}

def thm_chi_double_is_even() -> Hom01.eq(NatSetoid(), PropSetoid(), chi_mono(~NatSetoid(), ~NatSetoid(), ~nat_double_hom()), even_subset()):
  +n => Iff{im => double_image_to_even(n, im), ev => even_to_double_image(n, ev)}

# Concrete Power Object Witness: Divisibility relation `Divides : Nat × Nat -> Ω`
# transposed to `Nat -> P(Nat)` (`d ↦ {m | d | m}`)
def divides_pair_fn(p: TC.Prod2<Nat, Nat>) -> Type:
  match p:
    case TC.Prod2{d, m}: N.Divides(d, m)

def divides_rw(-d1: Nat, -d2: Nat, -m1: Nat, -m2: Nat, hd: {d1 == d2 : Nat}, hm: {m1 == m2 : Nat}, h: N.Divides(d1, m1)) -> N.Divides(d2, m2):
  %hd : N.Divides(_, m2)
  %hm : N.Divides(d1, _)
  h

def divides_pair_resp(+p1: TC.Prod2<Nat, Nat>, +p2: TC.Prod2<Nat, Nat>, h: prod_eq(~NatSetoid(), ~NatSetoid(), p1, p2)) ->
  Iff<divides_pair_fn(p1), divides_pair_fn(p2)>:
  match p1 p2 h:
    case TC.Prod2{+d1, +m1} TC.Prod2{+d2, +m2} B.AndIntro{+hd, +hm}:
      Iff{
        dv => divides_rw(d1, d2, m1, m2, hd, hm, dv),
        dv => divides_rw(d2, d1, m2, m1, Equal.sym(Nat, d1, d2, hd), Equal.sym(Nat, m1, m2, hm), dv)
      }

def divides_rel() -> Hom01<ProdSetoid(~NatSetoid(), ~NatSetoid()), PropSetoid()>:
  Hom01{p => divides_pair_fn(p), +p1 => +p2 => h => divides_pair_resp(p1, p2, h)}

# Concrete Non-Discrete Quotient Witness on `QSetoid` (`2 * (1/2) ~_Q 1`)
def q_double_hom() -> GenHom<QSetoid(), QSetoid()>:
  GenHom{
    +q => B.Q.mul(B.Q.two(), q),
    +q1 => +q2 => hq => B.Q.mul_congr(B.Q.two(), B.Q.two(), q1, q2, B.Q.eq_refl(B.Q.two()), hq)
  }

def thm_q_double_half_is_one() -> GenSetoid.eq(QSetoid(), GenHom.fn(QSetoid(), QSetoid(), q_double_hom(), B.Q.half()), B.Q.one()):
  B.Q.le_antisymm(B.Q.mul(B.Q.two(), B.Q.half()), B.Q.one(),
    B.Q.le_of_dec(B.Q.mul(B.Q.two(), B.Q.half()), B.Q.one(), {==}),
    B.Q.le_of_dec(B.Q.one(), B.Q.mul(B.Q.two(), B.Q.half()), {==}))

# Concrete Yoneda Lemma Instance over `SetoidCat` with Constant `NatSetoid` Presheaf
def thm_yoneda_lemma_nat_instance() ->
  YonedaLemmaIso<extcat_to_smallcat(~TC.SetoidCat()), const_gen_presheaf(~extcat_to_smallcat(~TC.SetoidCat()), ~NatSetoid()), TC.TNat{}>:
  yoneda_lemma_iso(~extcat_to_smallcat(~TC.SetoidCat()), ~const_gen_presheaf(~extcat_to_smallcat(~TC.SetoidCat()), ~NatSetoid()), TC.TNat{})

# Concrete Canonical NNO Initiality & Uniqueness on `TC.SetoidCat()`
def thm_etcs_nno_iso_unique() ->
  NNOIsoUniqueCert<TC.SetoidCat(), TC.setoid_term(), TC.setoid_nno(), TC.setoid_nno()>:
  thm_nno_iso_unique(~TC.SetoidCat(), ~TC.setoid_term(), ~TC.setoid_nno(), ~TC.setoid_nno())

def thm_etcs_cross_terminal_nno_iso() ->
  CrossTerminalNNOIsoCert<TC.SetoidCat(), TC.ElementaryToposNNO.term(TC.SetoidCat(), TC.ton_etcs_topos_nno()), TC.ElementaryToposNNO.term(TC.SetoidCat(), TC.ton_etcs_topos_nno()), TC.ElementaryToposNNO.nno(TC.SetoidCat(), TC.ton_etcs_topos_nno()), TC.ElementaryToposNNO.nno(TC.SetoidCat(), TC.ton_etcs_topos_nno())>:
  thm_topos_nno_iso_unique(~TC.SetoidCat(), ~TC.ton_etcs_topos_nno(), ~TC.ton_etcs_topos_nno())

# ----------------------------------------------------------------------------
# Master Certificate Record (`FullToposUniversalityCert`) & Zero-Axiom Witness
# ----------------------------------------------------------------------------

type FullToposUniversalityCert is Type:
  MkFullToposUniversalityCert{
    # 1. Arbitrary Constructive Setoid & Non-Discrete Quotient Witness (`QSetoid`)
    q_double_half_eq_one: GenSetoid.eq(QSetoid(), GenHom.fn(QSetoid(), QSetoid(), q_double_hom(), B.Q.half()), B.Q.one()),
    q_comp_id_left: GenHom.eq(QSetoid(), QSetoid(), gen_comp(~QSetoid(), ~QSetoid(), ~QSetoid(), ~gen_id(~QSetoid()), ~q_double_hom()), q_double_hom()),
    # 2. Finite Limits, Exponentials & NNO Categoricity on `GenSetoid`
    nat_prod_fst_pair: GenHom.eq(NatSetoid(), NatSetoid(),
      gen_comp(~NatSetoid(), ~ProdSetoid(~NatSetoid(), ~NatSetoid()), ~NatSetoid(), ~prod_fst(~NatSetoid(), ~NatSetoid()), ~prod_pair(~NatSetoid(), ~NatSetoid(), ~NatSetoid(), ~nat_succ(), ~nat_double_hom())),
      nat_succ()),
    nat_pb_comm: GenHom.eq(PullbackSetoid(~NatSetoid(), ~NatSetoid(), ~NatSetoid(), ~nat_double_hom(), ~nat_succ()), NatSetoid(),
      gen_comp(~PullbackSetoid(~NatSetoid(), ~NatSetoid(), ~NatSetoid(), ~nat_double_hom(), ~nat_succ()), ~NatSetoid(), ~NatSetoid(), ~nat_double_hom(), ~pb_l(~NatSetoid(), ~NatSetoid(), ~NatSetoid(), ~nat_double_hom(), ~nat_succ())),
      gen_comp(~PullbackSetoid(~NatSetoid(), ~NatSetoid(), ~NatSetoid(), ~nat_double_hom(), ~nat_succ()), ~NatSetoid(), ~NatSetoid(), ~nat_succ(), ~pb_r(~NatSetoid(), ~NatSetoid(), ~NatSetoid(), ~nat_double_hom(), ~nat_succ()))),
    nat_add_exp_beta: Hom01.eq(ProdSetoid(~NatSetoid(), ~NatSetoid()), lift_setoid(~NatSetoid()),
      hom01_comp11(~ProdSetoid(~NatSetoid(), ~NatSetoid()), ~Prod10(~ExpSetoid(~NatSetoid(), ~NatSetoid()), ~NatSetoid()), ~lift_setoid(~NatSetoid()), ~exp_eval(~NatSetoid(), ~NatSetoid()), ~prod10_pair_fst(~NatSetoid(), ~NatSetoid(), ~ExpSetoid(~NatSetoid(), ~NatSetoid()), ~exp_curry(~NatSetoid(), ~NatSetoid(), ~NatSetoid(), ~nat_add_hom()))),
      hom01_of_gen(~ProdSetoid(~NatSetoid(), ~NatSetoid()), ~NatSetoid(), ~nat_add_hom())),
    nat_bnat_nno_categoricity: GenNNOCategoricityCert<BNatSetoid(), bnat_zero_hom(), bnat_succ_hom()>,
    # 3. Constructive Heyting Classifier (`PropSetoid`), Arbitrary Subobjects, Power Objects & Infinite/Dedekind Witnesses
    prop_heyting_adj: @-P: Type -> @-Q: Type -> @-R: Type -> Iff<(prop_and(P, Q) -> R), (P -> Q -> R)>,
    prop_nondegenerate: B.Not(Iff<Unit, Empty>),
    sub_even_pullback_comm: Hom11.eq(SubSetoid(~NatSetoid(), ~even_subset()), PropSetoid(), sub_P_comp(~NatSetoid(), ~even_subset()), sub_true_bang(~NatSetoid(), ~even_subset())),
    double_is_monic: GenMonic(NatSetoid(), NatSetoid(), nat_double_hom()),
    chi_double_matches_even: Hom01.eq(NatSetoid(), PropSetoid(), chi_mono(~NatSetoid(), ~NatSetoid(), ~nat_double_hom()), even_subset()),
    power_divides_beta: Hom01.eq(ProdSetoid(~NatSetoid(), ~NatSetoid()), PropSetoid(),
      hom01_comp11(~ProdSetoid(~NatSetoid(), ~NatSetoid()), ~Prod10(~PowerSetoid(~NatSetoid()), ~NatSetoid()), ~PropSetoid(), ~power_mem(~NatSetoid()), ~prod10_pair_fst(~NatSetoid(), ~NatSetoid(), ~PowerSetoid(~NatSetoid()), ~power_transpose(~NatSetoid(), ~NatSetoid(), ~divides_rel()))),
      divides_rel()),
    even_all_doubles: @+k: Nat -> Hom01.fn(NatSetoid(), PropSetoid(), even_subset(), Nat.add(k, k)),
    three_not_even: B.Not(Hom01.fn(NatSetoid(), PropSetoid(), even_subset(), 3n)),
    two_in_primes: Hom01.fn(NatSetoid(), PropSetoid(), prime_subset(), 2n),
    three_in_primes: Hom01.fn(NatSetoid(), PropSetoid(), prime_subset(), 3n),
    four_not_in_primes: B.Not(Hom01.fn(NatSetoid(), PropSetoid(), prime_subset(), 4n)),
    dedekind_sqrt2_downward: @+q1: B.Q -> @+q2: B.Q -> @+h12: B.Q.le(q1, q2) -> DedekindSqrt2(q2) -> DedekindSqrt2(q1),
    dedekind_sqrt2_has_one: Hom01.fn(QSetoid(), PropSetoid(), dedekind_sqrt2_cut(), B.Q.one()),
    dedekind_sqrt2_has_7_5: Hom01.fn(QSetoid(), PropSetoid(), dedekind_sqrt2_cut(), q_seven_fifths()),
    dedekind_sqrt2_excludes_3_2: B.Not(Hom01.fn(QSetoid(), PropSetoid(), dedekind_sqrt2_cut(), q_three_halves())),
    # 4. Full & Faithful Yoneda Embedding (`SmallCat` + `EC.EquiCat`) & Yoneda Lemma
    yoneda_lemma_nat: YonedaLemmaIso<extcat_to_smallcat(~TC.SetoidCat()), const_gen_presheaf(~extcat_to_smallcat(~TC.SetoidCat()), ~NatSetoid()), TC.TNat{}>,
    yoneda_topos_cat: YonedaEmbeddingCert<extcat_to_smallcat(~TC.SetoidCat())>,
    yoneda_topos_equicat: YonedaEmbeddingCert<equicat_to_smallcat(~TC.topos_to_zero_potential_equicat())>,
    # 5. Canonical NNO Initiality & Unique Isomorphism across `TC.ElementaryToposNNO`
    etcs_nno_numeral_rec: @+X: TC.TObj -> @+z: TC.THom<TC.TOne{}, X> -> @+s: TC.THom<X, X> -> @+n: Nat ->
      TC.THomEq<TC.TOne{}, X,
        TC.ExtCat.comp(TC.SetoidCat(), TC.TOne{}, TC.TNat{}, X, TC.HasNNO.rec(TC.SetoidCat(), TC.setoid_term(), TC.setoid_nno(), X, z, s), nno_numeral(~TC.SetoidCat(), ~TC.setoid_term(), ~TC.setoid_nno(), n)),
        nno_iter(~TC.SetoidCat(), ~TC.setoid_term(), X, z, s, n)>,
    etcs_nno_iso_unique: NNOIsoUniqueCert<TC.SetoidCat(), TC.setoid_term(), TC.setoid_nno(), TC.setoid_nno()>,
    etcs_cross_terminal_nno_iso: CrossTerminalNNOIsoCert<TC.SetoidCat(), TC.ElementaryToposNNO.term(TC.SetoidCat(), TC.ton_etcs_topos_nno()), TC.ElementaryToposNNO.term(TC.SetoidCat(), TC.ton_etcs_topos_nno()), TC.ElementaryToposNNO.nno(TC.SetoidCat(), TC.ton_etcs_topos_nno()), TC.ElementaryToposNNO.nno(TC.SetoidCat(), TC.ton_etcs_topos_nno())>
  }

# MASTER ZERO-AXIOM WITNESS
def ton_full_topos_universality() -> FullToposUniversalityCert:
  MkFullToposUniversalityCert{
    thm_q_double_half_is_one(),
    gen_id_left(~QSetoid(), ~QSetoid(), ~q_double_hom()),
    prod_fst_pair(~NatSetoid(), ~NatSetoid(), ~NatSetoid(), ~nat_succ(), ~nat_double_hom()),
    pb_comm(~NatSetoid(), ~NatSetoid(), ~NatSetoid(), ~nat_double_hom(), ~nat_succ()),
    exp_eval_curry(~NatSetoid(), ~NatSetoid(), ~NatSetoid(), ~nat_add_hom()),
    thm_nat_bnat_nno_categoricity(),
    P => Q => R => thm_heyting_adjunction(P, Q, R),
    thm_prop_true_ne_false(),
    sub_pb_comm(~NatSetoid(), ~even_subset()),
    nat_double_monic(),
    thm_chi_double_is_even(),
    power_mem_transpose(~NatSetoid(), ~NatSetoid(), ~divides_rel()),
    +k => thm_even_all_doubles(k),
    thm_three_not_even(),
    thm_two_in_primes(),
    thm_three_in_primes(),
    thm_four_not_in_primes(),
    +q1 => +q2 => +h12 => h2 => thm_dedekind_sqrt2_downward(q1, q2, h12, h2),
    thm_dedekind_sqrt2_inhabited_one(),
    thm_dedekind_sqrt2_contains_seven_fifths(),
    thm_dedekind_sqrt2_bounded_three_halves(),
    thm_yoneda_lemma_nat_instance(),
    topos_cat_embeds_via_yoneda(),
    topos_equicat_embeds_via_yoneda(),
    +X => +z => +s => +n => thm_nno_rec_numeral(~TC.SetoidCat(), ~TC.setoid_term(), ~TC.setoid_nno(), X, z, s, n),
    thm_etcs_nno_iso_unique(),
    thm_etcs_cross_terminal_nno_iso()
  }
