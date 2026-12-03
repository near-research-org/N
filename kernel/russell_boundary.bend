import Base
import ./rationals.bend as B

# ============================================================================
# Theory of N (`ToN`) — Constructive Structural Boundary Theorems
# (`kernel/russell_boundary.bend`)
#
# 100% pure constructive Bend 2: zero postulates, zero holes, zero escape
# hatches, mandatory structural termination. Imports strictly within `./`.
#
# Proves constructively from first principles that self-containing flat
# universes, naive comprehension, Boolean/propositional surjections, and
# internal diagonal truth predicates are impossible in ANY consistent
# foundation — showing that universe stratification (`Type 0 : Type 1 : ...`)
# is forced by consistency itself, NOT an artifact of Lean 4 or Bend 2:
#
#   1. Intuitionistic Reuse & Equivalence Substrate (`Copies`, `Rep`, `Iff`,
#      `iff_refl`, `iff_sym`, `iff_trans`, `iff_of_eq`, `unit_ne_empty_iff`,
#      `PEx0`, `ReusableFn1`, `ReusableFn2`).
#      NOTE (Affine Boundary): In pure affine logic without contraction,
#      `(Not(P) <-> P) -> Empty` has a 3-element phase-space countermodel
#      (`bot = {n >= 2}`, `P = {n >= 1}` — Grishin's theorem on consistent
#      affine comprehension). Contraction on `Data`-kinded propositions
#      (`+p : P`) together with reusable intuitionistic bi-implication
#      `Iff<A, B>` (`Rep(A -> B)` & `Rep(B -> A)`) recovers the exact
#      intuitionistic/Girard `!` boundary constructively without postulates.
#   2. Lawvere's Fixed-Point Theorem (equality & propositional versions):
#      - `lawvere_fixed_point_eq` (+ template wrapper `lawvere_fixed_point_eq_tpl`)
#      - `lawvere_fixed_point_prop_witness`
#      - `lawvere_fixed_point_prop`
#      - `lawvere_fixed_point_prop_type`
#   3. Negation Has No Fixed Point (constructive, zero LEM):
#      - `bool_not_no_fixpoint`, `bool_not_no_fixpoint_ex`
#      - `prop_not_no_fixpoint`, `prop_not_no_fixpoint_sym`, `prop_not_no_fixpoint_ex`
#   4. Cantor's Theorem (direct corollaries of Lawvere's Fixed-Point Theorem):
#      - `cantor_no_surjection_bool`, `cantor_no_surjection_bool_nat`
#      - `cantor_no_surjection_prop`
#   5. Russell's Paradox:
#      - `NaiveComprehensionUniverse` & `russell_no_naive_universal_set`
#      - `NaiveBoolUniverse` & `russell_no_naive_bool_set`
#   6. No Flat Self-Containing Predicate Universe:
#      - `FlatPredicateRetract`, `flat_retract_to_comprehension`,
#        `no_flat_universe_retract`
#      - `FlatBoolRetract` & `no_flat_bool_retract`
#   7. Tarski's Undefinability of Internal Diagonal Truth & Diagonal Lemma:
#      - `DiagonalTruthSystem` & `tarski_no_diagonal_truth`
#      - `ExplicitDiagonalTruth` & `tarski_no_explicit_diagonal_truth`
#      - `DiagonalLanguage` & `tarski_no_internal_truth`
#      - `SelfSubstCoding`, `godel_carnap_diagonal_lemma`, &
#        `tarski_from_representability`
#   8. Non-Vacuity Witnesses (`lawvere_eq_unit_witness`, `unit_ne_empty_iff`) &
#      Master Certificate `StructuralBoundaryCert` + `ton_structural_boundary()`.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Constructive Reusable Supply (`Rep`), Intuitionistic Bi-Implication
#    (`Iff`), Erased-Witness Existential (`PEx0`), & Reusable Maps
# ----------------------------------------------------------------------------

def Copies(-A: Type, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+k: A & Copies(A, k)

def Rep(-A: Type) -> Type:
  @n: Nat -> Copies(A, n)

def rep_const.go(~A: Type, ~a: A, n: Nat) -> Copies(A, n):
  match n:
    case 0n: Unit{}
    case 1n+k: (a, rep_const.go(~A, ~a, k))

def rep_const(~A: Type, ~a: A) -> Rep(A):
  n => rep_const.go(~A, ~a, n)

def rep_use1.go(-A: Type, c: A & Unit) -> A:
  (a, _) = c
  a

def rep_use1(-A: Type, r: Rep(A)) -> A:
  rep_use1.go(A, r(1n))

def rep_use2.go(-A: Type, c: A & (A & Unit)) -> A & A:
  (a1, rest) = c
  (a2, _) = rest
  (a1, a2)

def rep_use2(-A: Type, r: Rep(A)) -> A & A:
  rep_use2.go(A, r(2n))

def rep_id.go(-A: Type, n: Nat) -> Copies(A -> A, n):
  match n:
    case 0n: Unit{}
    case 1n+k: (x => x, rep_id.go(A, k))

def rep_id(-A: Type) -> Rep(A -> A):
  n => rep_id.go(A, n)

def rep_comp.go(-A: Type, -B: Type, -C: Type, n: Nat,
  fs: Copies(A -> B, n), gs: Copies(B -> C, n)) -> Copies(A -> C, n):
  match n fs gs:
    case 0n _ _: Unit{}
    case 1n+k fs gs:
      (f, fs0) = fs
      (g, gs0) = gs
      (x => g(f(x)), rep_comp.go(A, B, C, k, fs0, gs0))

def rep_comp(-A: Type, -B: Type, -C: Type,
  rf: Rep(A -> B), rg: Rep(B -> C)) -> Rep(A -> C):
  +n => rep_comp.go(A, B, C, n, rf(n), rg(n))

# Intuitionistic (reusable) bi-implication `Iff<A, B>`
type Iff<-A: Type, -B: Type> is Type:
  IffIntro{
    fwd: Rep(A -> B),
    bwd: Rep(B -> A)
  }

def iff_of_fns(~A: Type, ~B: Type, ~f: A -> B, ~g: B -> A) -> Iff<A, B>:
  IffIntro{rep_const(~(A -> B), ~f), rep_const(~(B -> A), ~g)}

def iff_mp(-A: Type, -B: Type, h: Iff<A, B>) -> A -> B:
  IffIntro{rfwd, _} = h
  rep_use1(A -> B, rfwd)

def iff_mpr(-A: Type, -B: Type, h: Iff<A, B>) -> B -> A:
  IffIntro{_, rbwd} = h
  rep_use1(B -> A, rbwd)

def iff_refl(-A: Type) -> Iff<A, A>:
  IffIntro{rep_id(A), rep_id(A)}

def iff_sym(-A: Type, -B: Type, h: Iff<A, B>) -> Iff<B, A>:
  IffIntro{rfwd, rbwd} = h
  IffIntro{rbwd, rfwd}

def iff_trans(-A: Type, -B: Type, -C: Type, hab: Iff<A, B>, hbc: Iff<B, C>) -> Iff<A, C>:
  IffIntro{fab, fba} = hab
  IffIntro{fbc, fcb} = hbc
  IffIntro{rep_comp(A, B, C, fab, fbc), rep_comp(C, B, A, fcb, fba)}

def iff_of_eq(-A: Type, -B: Type, e: {A == B : Type}) -> Iff<A, B>:
  %e : Iff<A, _>
  iff_refl(A)

# Non-degeneracy of `Iff`: `Unit` and `Empty` are NOT bi-equivalent
def unit_ne_empty_iff(h: Iff<Unit, Empty>) -> Empty:
  iff_mp(Unit, Empty, h)(Unit{})

# Existential with erased type/proposition witness (`PEx0`)
type PEx0<-A: Type, -P: @-x: A -> Type> is Type:
  Ex0Intro{-w: A, proof: P(w)}

# Reusable unary function `f : A -> Y` with pointwise coherence to spec `f`
type PointwiseEq1<-A: Data, -Y: Data, -f: @+x: A -> Y> is Type:
  MkPointwiseEq1{
    fn: @+x: A -> Y,
    eq: @+x: A -> {fn(x) == f(x) : Y}
  }

def ReusableFn1(-A: Data, -Y: Data, -f: @+x: A -> Y) -> Type:
  Rep(PointwiseEq1<A, Y, f>)

def reusable_fn1.go(~A: Data, ~Y: Data, ~f: @+x: A -> Y, n: Nat) ->
  Copies(PointwiseEq1<A, Y, f>, n):
  match n:
    case 0n: Unit{}
    case 1n+k: (MkPointwiseEq1{+x => f(x), +x => {==}}, reusable_fn1.go(~A, ~Y, ~f, k))

def reusable_fn1(~A: Data, ~Y: Data, ~f: @+x: A -> Y) -> ReusableFn1(A, Y, f):
  n => reusable_fn1.go(~A, ~Y, ~f, n)

# Reusable binary function `f : A -> A -> Y` with pointwise coherence to spec `f`
type PointwiseEq2<-A: Data, -Y: Data, -f: @+a: A -> @+x: A -> Y> is Type:
  MkPointwiseEq2{
    fn: @+a: A -> @+x: A -> Y,
    eq: @+a: A -> @+x: A -> {fn(a, x) == f(a, x) : Y}
  }

def ReusableFn2(-A: Data, -Y: Data, -f: @+a: A -> @+x: A -> Y) -> Type:
  Rep(PointwiseEq2<A, Y, f>)

def reusable_fn2.go(~A: Data, ~Y: Data, ~f: @+a: A -> @+x: A -> Y, n: Nat) ->
  Copies(PointwiseEq2<A, Y, f>, n):
  match n:
    case 0n: Unit{}
    case 1n+k: (MkPointwiseEq2{+a => +x => f(a, x), +a => +x => {==}}, reusable_fn2.go(~A, ~Y, ~f, k))

def reusable_fn2(~A: Data, ~Y: Data, ~f: @+a: A -> @+x: A -> Y) -> ReusableFn2(A, Y, f):
  n => reusable_fn2.go(~A, ~Y, ~f, n)

# ----------------------------------------------------------------------------
# 2. Lawvere's Fixed-Point Theorem (Equality & Propositional Versions)
# ----------------------------------------------------------------------------

def WeakPointSurjEq(-A: Data, -Y: Data, -f: @+a: A -> @+x: A -> Y) -> Type:
  @g: (@+x: A -> Y) -> B.PEx<&2, &0, A, a => @+x: A -> {f(a, x) == g(x) : Y}>

def HasFixpointEq(-Y: Data, -t: @+y: Y -> Y) -> Type:
  B.PEx<&2, &2, Y, y => {t(y) == y : Y}>

def lawvere_fixed_point_eq.finish(
  -A: Data, -Y: Data, -f: @+a: A -> @+x: A -> Y, -t: @+y: Y -> Y,
  -f1: @+a: A -> @+x: A -> Y, hf1: @+a: A -> @+x: A -> {f1(a, x) == f(a, x) : Y},
  f2: @+a: A -> @+x: A -> Y, hf2: @+a: A -> @+x: A -> {f2(a, x) == f(a, x) : Y},
  ex: B.PEx<&2, &0, A, a => @+x: A -> {f(a, x) == t(f1(x, x)) : Y}>
) -> HasFixpointEq(Y, t):
  match ex:
    case B.ExIntro{+a, h}:
      +y = f2(a, a)
      +e1 = hf1(a, a)
      +e2 = hf2(a, a)
      e21 = Equal.trans(Y, f2(a, a), f(a, a), f1(a, a), e2, Equal.sym(Y, f1(a, a), f(a, a), e1))
      et1 = Equal.cong(Y, Y, y => t(y), f2(a, a), f1(a, a), e21)
      eha = Equal.sym(Y, f(a, a), t(f1(a, a)), h(a))
      et2 = Equal.trans(Y, t(f2(a, a)), t(f1(a, a)), f(a, a), et1, eha)
      efin = Equal.trans(Y, t(f2(a, a)), f(a, a), f2(a, a), et2, Equal.sym(Y, f2(a, a), f(a, a), e2))
      B.ExIntro{y, efin}

def lawvere_fixed_point_eq.step(
  -A: Data, -Y: Data, -f: @+a: A -> @+x: A -> Y,
  surj: WeakPointSurjEq(A, Y, f),
  t: @+y: Y -> Y,
  pair: PointwiseEq2<A, Y, f> & PointwiseEq2<A, Y, f>
) -> HasFixpointEq(Y, t):
  (p1, p2) = pair
  MkPointwiseEq2{f1, hf1} = p1
  MkPointwiseEq2{f2, hf2} = p2
  lawvere_fixed_point_eq.finish(A, Y, f, t, f1, hf1, f2, hf2, surj(+x => t(f1(x, x))))

# THEOREM 1A (LAWVERE'S FIXED-POINT THEOREM — EQUALITY VERSION):
# If `f : A -> (A -> Y)` is weakly point-surjective, then every endomorphism
# `t : Y -> Y` has an explicit fixed point `y : Y` with `{t(y) == y : Y}`.
def lawvere_fixed_point_eq(
  -A: Data,
  -Y: Data,
  -f: @+a: A -> @+x: A -> Y,
  rf: ReusableFn2(A, Y, f),
  surj: WeakPointSurjEq(A, Y, f),
  t: @+y: Y -> Y
) -> HasFixpointEq(Y, t):
  lawvere_fixed_point_eq.step(A, Y, f, surj, t, rep_use2(PointwiseEq2<A, Y, f>, rf))

# Convenience template form for any closed Bend function `~f : A -> A -> Y`
def lawvere_fixed_point_eq_tpl(
  ~A: Data,
  ~Y: Data,
  ~f: @+a: A -> @+x: A -> Y,
  surj: WeakPointSurjEq(A, Y, f),
  t: @+y: Y -> Y
) -> HasFixpointEq(Y, t):
  lawvere_fixed_point_eq(A, Y, f, reusable_fn2(~A, ~Y, ~f), surj, t)

# Propositional weak point-surjectivity up to `Iff`
def WeakPointSurjProp(-A: Data, -f: @+a: A -> @+x: A -> Data) -> Type:
  @g: (@+x: A -> Type) -> B.PEx<&2, &0, A, a => @+x: A -> Iff<f(a, x), g(x)>>

def WeakPointSurjType(-A: Data, -f: @+a: A -> @+x: A -> Type) -> Type:
  @g: (@+x: A -> Type) -> B.PEx<&2, &0, A, a => @+x: A -> Iff<f(a, x), g(x)>>

def lawvere_fixed_point_prop_witness.go(
  -A: Data, -f: @+a: A -> @+x: A -> Data, -t: Data -> Type,
  ex: B.PEx<&2, &0, A, a => @+x: A -> Iff<f(a, x), t(f(x, x))>>
) -> B.PEx<&2, &0, A, a => Iff<t(f(a, a)), f(a, a)>>:
  match ex:
    case B.ExIntro{+a, h}:
      B.ExIntro{a, iff_sym(f(a, a), t(f(a, a)), h(a))}

# THEOREM 1B (LAWVERE'S FIXED-POINT THEOREM — PROPOSITIONAL WITNESS FORM):
# Yields the live diagonal element `a : A` whose diagonal proposition
# `p = f(a, a) : Data` satisfies `Iff<t(p), p>`.
def lawvere_fixed_point_prop_witness(
  -A: Data,
  f: @+a: A -> @+x: A -> Data,
  surj: WeakPointSurjProp(A, f),
  t: Data -> Type
) -> B.PEx<&2, &0, A, a => Iff<t(f(a, a)), f(a, a)>>:
  lawvere_fixed_point_prop_witness.go(A, f, t, surj(+x => t(f(x, x))))

def lawvere_fixed_point_prop.pack(
  -A: Data, -f: @+a: A -> @+x: A -> Data, -t: Data -> Type,
  ex: B.PEx<&2, &0, A, a => Iff<t(f(a, a)), f(a, a)>>
) -> PEx0<Data, p => Iff<t(p), p>>:
  match ex:
    case B.ExIntro{+a, h}:
      Ex0Intro{f(a, a), h}

# THEOREM 1C (LAWVERE'S FIXED-POINT THEOREM — PROPOSITIONAL / EXTENSIONAL):
# If `f : A -> (A -> Data)` is weakly point-surjective up to `Iff`, then every
# endomorphism `t : Data -> Type` has a fixed point `p : Data` with `Iff<t(p), p>`.
def lawvere_fixed_point_prop(
  -A: Data,
  f: @+a: A -> @+x: A -> Data,
  surj: WeakPointSurjProp(A, f),
  t: Data -> Type
) -> PEx0<Data, p => Iff<t(p), p>>:
  lawvere_fixed_point_prop.pack(A, f, t, lawvere_fixed_point_prop_witness(A, f, surj, t))

def lawvere_fixed_point_prop_type.go(
  -A: Data, -f: @+a: A -> @+x: A -> Type, -t: Type -> Type,
  ex: B.PEx<&2, &0, A, a => @+x: A -> Iff<f(a, x), t(f(x, x))>>
) -> PEx0<Type, p => Iff<t(p), p>>:
  match ex:
    case B.ExIntro{+a, h}:
      Ex0Intro{f(a, a), iff_sym(f(a, a), t(f(a, a)), h(a))}

# THEOREM 1D (LAWVERE'S FIXED-POINT THEOREM — GENERAL `Type` ENDOMORPHISMS):
def lawvere_fixed_point_prop_type(
  -A: Data,
  f: @+a: A -> @+x: A -> Type,
  surj: WeakPointSurjType(A, f),
  t: Type -> Type
) -> PEx0<Type, p => Iff<t(p), p>>:
  lawvere_fixed_point_prop_type.go(A, f, t, surj(+x => t(f(x, x))))

# ----------------------------------------------------------------------------
# 3. Negation Has No Fixed Point (Constructive, Zero LEM)
# ----------------------------------------------------------------------------

# THEOREM 2A: Boolean negation has no fixed point.
def bool_not_no_fixpoint(+b: Bool, h: {Bool.not(b) == b : Bool}) -> Empty:
  match b h:
    case True{} h0: B.Bool.false_ne_true(h0)
    case False{} h0: B.Bool.true_ne_false(h0)

def bool_not_no_fixpoint_ex(ex: HasFixpointEq(Bool, +b => Bool.not(b))) -> Empty:
  match ex:
    case B.ExIntro{+b, h}:
      bool_not_no_fixpoint(b, h)

# THEOREM 2B: Propositional negation `B.Not(P) = P -> Empty` has no fixed point
# (zero LEM, purely constructive contraction on `P : Data` + `Iff`).
def prop_not_no_fixpoint.go(
  -P: Data,
  fwd: B.Not(P) -> P,
  bwds: (P -> B.Not(P)) & (P -> B.Not(P))
) -> Empty:
  (bwd1, bwd2) = bwds
  +p0 = fwd(+p => bwd1(p)(p))
  bwd2(p0)(p0)

def prop_not_no_fixpoint(-P: Data, h: Iff<B.Not(P), P>) -> Empty:
  IffIntro{rfwd, rbwd} = h
  prop_not_no_fixpoint.go(P, rep_use1(B.Not(P) -> P, rfwd), rep_use2(P -> B.Not(P), rbwd))

def prop_not_no_fixpoint_sym(-P: Data, h: Iff<P, B.Not(P)>) -> Empty:
  prop_not_no_fixpoint(P, iff_sym(P, B.Not(P), h))

def prop_not_no_fixpoint_ex(ex: PEx0<Data, p => Iff<B.Not(p), p>>) -> Empty:
  match ex:
    case Ex0Intro{p, h}:
      prop_not_no_fixpoint(p, h)

# ----------------------------------------------------------------------------
# 4. Cantor's Theorem (Direct Corollaries of Lawvere's Fixed-Point Theorem)
# ----------------------------------------------------------------------------

# THEOREM 3A (CANTOR — BOOLEAN VERSION):
# No type `A` admits a weakly point-surjective map `f : A -> (A -> Bool)`.
def cantor_no_surjection_bool(
  -A: Data,
  -f: @+a: A -> @+x: A -> Bool,
  rf: ReusableFn2(A, Bool, f),
  surj: WeakPointSurjEq(A, Bool, f)
) -> Empty:
  bool_not_no_fixpoint_ex(lawvere_fixed_point_eq(A, Bool, f, rf, surj, +b => Bool.not(b)))

# Concrete specialization: Cantor's uncountability of `Nat -> Bool`
def cantor_no_surjection_bool_nat(
  -f: @+n: Nat -> @+k: Nat -> Bool,
  rf: ReusableFn2(Nat, Bool, f),
  surj: WeakPointSurjEq(Nat, Bool, f)
) -> Empty:
  cantor_no_surjection_bool(Nat, f, rf, surj)

# THEOREM 3B (CANTOR — PROPOSITIONAL / POWERSET VERSION):
# No type `A` admits a map `f : A -> (A -> Data)` weakly point-surjective
# onto all predicates `A -> Type` up to `Iff`.
def cantor_no_surjection_prop(
  -A: Data,
  f: @+a: A -> @+x: A -> Data,
  surj: WeakPointSurjProp(A, f)
) -> Empty:
  prop_not_no_fixpoint_ex(lawvere_fixed_point_prop(A, f, surj, P => B.Not(P)))

# ----------------------------------------------------------------------------
# 5. Russell's Paradox (No Naive Universal Set with Unrestricted Comprehension)
# ----------------------------------------------------------------------------

type NaiveComprehensionUniverse is Type:
  MkNaiveComprehensionUniverse{
    U: Data,
    mem: @+x: U -> @+y: U -> Data,
    compr: @P: (@+x: U -> Type) ->
           B.PEx<&2, &0, U, r => @+x: U -> Iff<mem(x, r), P(x)>>
  }

# THEOREM 4A (RUSSELL'S PARADOX — PROPOSITIONAL COMPREHENSION):
# No consistent foundation can host a flat universe with unrestricted
# comprehension. Immediate 1-line corollary of `cantor_no_surjection_prop`
# (and thus of Lawvere's Fixed-Point Theorem + `prop_not_no_fixpoint`).
def russell_no_naive_universal_set(W: NaiveComprehensionUniverse) -> Empty:
  MkNaiveComprehensionUniverse{U, mem, compr} = W
  cantor_no_surjection_prop(U, +y => +x => mem(x, y), compr)

# Decidable Boolean comprehension universe (`mem : U -> U -> Bool`)
type NaiveBoolUniverse is Type:
  MkNaiveBoolUniverse{
    U: Data,
    -mem_spec: @+x: U -> @+y: U -> Bool,
    mem_fn: ReusableFn2(U, Bool, +y => +x => mem_spec(x, y)),
    compr: @P: (@+x: U -> Bool) ->
           B.PEx<&2, &0, U, r => @+x: U -> {mem_spec(x, r) == P(x) : Bool}>
  }

# THEOREM 4B (RUSSELL'S PARADOX — BOOLEAN / DECIDABLE COMPREHENSION):
def russell_no_naive_bool_set(W: NaiveBoolUniverse) -> Empty:
  MkNaiveBoolUniverse{U, mem_spec, mem_fn, compr} = W
  cantor_no_surjection_bool(U, +y => +x => mem_spec(x, y), mem_fn, compr)

# ----------------------------------------------------------------------------
# 6. No Flat Self-Containing Predicate Universe (Stratification Necessity)
# ----------------------------------------------------------------------------

type FlatPredicateRetract is Type:
  MkFlatPredicateRetract{
    U: Data,
    encode: @P: (@+x: U -> Type) -> U,
    decode: @+u: U -> @+x: U -> Data,
    retract: @-P: (@+x: U -> Type) -> @+x: U -> Iff<decode(encode(P), x), P(x)>
  }

# Every flat predicate retract immediately induces unrestricted comprehension
def flat_retract_to_comprehension(R: FlatPredicateRetract) -> NaiveComprehensionUniverse:
  MkFlatPredicateRetract{U, encode, decode, retract} = R
  MkNaiveComprehensionUniverse{U, +x => +u => decode(u, x), P => B.ExIntro{encode(P), retract(P)}}

# THEOREM 5A (NO FLAT SELF-CONTAINING PREDICATE UNIVERSE):
# Proves inside the kernel that universe stratification (`Type 0 : Type 1 : ...`)
# is forced by logical consistency, NOT an artifact of Lean 4 or Bend 2.
def no_flat_universe_retract(R: FlatPredicateRetract) -> Empty:
  russell_no_naive_universal_set(flat_retract_to_comprehension(R))

# Boolean flat retraction (`encode : (U -> Bool) -> U`, `decode : U -> U -> Bool`)
type FlatBoolRetract is Type:
  MkFlatBoolRetract{
    U: Data,
    encode: @P: (@+x: U -> Bool) -> U,
    -decode_spec: @+u: U -> @+x: U -> Bool,
    decode_fn: ReusableFn2(U, Bool, decode_spec),
    retract: @-P: (@+x: U -> Bool) -> @+x: U -> {decode_spec(encode(P), x) == P(x) : Bool}
  }

# THEOREM 5B (NO FLAT BOOLEAN FUNCTION RETRACT):
def no_flat_bool_retract(R: FlatBoolRetract) -> Empty:
  MkFlatBoolRetract{U, encode, decode_spec, decode_fn, retract} = R
  cantor_no_surjection_bool(U, decode_spec, decode_fn, P => B.ExIntro{encode(P), retract(P)})

# ----------------------------------------------------------------------------
# 7. Tarski's Undefinability of Internal Diagonal Truth & Diagonal Lemma
# ----------------------------------------------------------------------------

# 7A. Existential Diagonal Truth System:
# A coding carrier `Code` with truth predicate `Tr : Code -> Data` and
# diagonalization `@P -> Ex(c : Code, Iff<Tr(c), P(c)>)`.
type DiagonalTruthSystem is Type:
  MkDiagonalTruthSystem{
    Code: Data,
    Tr: @+c: Code -> Data,
    diag: @P: (@+c: Code -> Type) ->
          B.PEx<&2, &0, Code, c => Iff<Tr(c), P(c)>>
  }

def tarski_no_diagonal_truth.go(
  -Code: Data, -Tr: @+c: Code -> Data,
  ex: B.PEx<&2, &0, Code, c => Iff<Tr(c), B.Not(Tr(c))>>
) -> Empty:
  match ex:
    case B.ExIntro{+c, h}:
      prop_not_no_fixpoint_sym(Tr(c), h)

# THEOREM 6A (TARSKI'S UNDEFINABILITY — EXISTENTIAL DIAGONAL TRUTH):
def tarski_no_diagonal_truth(S: DiagonalTruthSystem) -> Empty:
  MkDiagonalTruthSystem{Code, Tr, diag} = S
  tarski_no_diagonal_truth.go(Code, Tr, diag(+c => B.Not(Tr(c))))

# 7B. Explicit Diagonal Function `diag : (Code -> Type) -> Code`:
# Satisfying `Iff<Tr(diag(P)), P(diag(P))>` for every `P : Code -> Type`.
type ExplicitDiagonalTruth is Type:
  MkExplicitDiagonalTruth{
    Code: Data,
    Tr: @+c: Code -> Data,
    diag: @P: (@+c: Code -> Type) -> Code,
    t_diag: @-P: (@+c: Code -> Type) -> Iff<Tr(diag(P)), P(diag(P))>
  }

def explicit_diag_to_system(S: ExplicitDiagonalTruth) -> DiagonalTruthSystem:
  MkExplicitDiagonalTruth{Code, Tr, diag, t_diag} = S
  MkDiagonalTruthSystem{Code, Tr, P => B.ExIntro{diag(P), t_diag(P)}}

# THEOREM 6B (TARSKI'S UNDEFINABILITY — EXPLICIT `diag(P)` FORM):
def tarski_no_explicit_diagonal_truth(S: ExplicitDiagonalTruth) -> Empty:
  tarski_no_diagonal_truth(explicit_diag_to_system(S))

# 7C. Separated Gödel-Carnap Diagonal Lemma (`Holds`) + Tarski T-Schema (`Tr`):
# Any language `L` whose external truth `Holds : Code -> Data` satisfies the
# Diagonal Lemma admits NO internal truth predicate `Tr : Code -> Data`
# obeying Tarski's T-schema `@+c -> Iff<Tr(c), Holds(c)>`.
type DiagonalLanguage is Type:
  MkDiagonalLanguage{
    Code: Data,
    Holds: @+c: Code -> Data,
    diag_lemma: @P: (@+c: Code -> Type) ->
                B.PEx<&2, &0, Code, c => Iff<Holds(c), P(c)>>
  }

def DiagonalLanguage.Code(L: DiagonalLanguage) -> Data:
  MkDiagonalLanguage{Code, _, _} = L
  Code

def DiagonalLanguage.Holds(L: DiagonalLanguage, +c: DiagonalLanguage.Code(L)) -> Data:
  MkDiagonalLanguage{_, Holds, _} = L
  Holds(c)

def tarski_no_internal_truth.go(
  -Code: Data, -Holds: @+c: Code -> Data, -Tr: @+c: Code -> Data,
  t_schema: @+c: Code -> Iff<Tr(c), Holds(c)>,
  ex: B.PEx<&2, &0, Code, c => Iff<Holds(c), B.Not(Tr(c))>>
) -> Empty:
  match ex:
    case B.ExIntro{+c, h_diag}:
      prop_not_no_fixpoint_sym(Tr(c), iff_trans(Tr(c), Holds(c), B.Not(Tr(c)), t_schema(c), h_diag))

# THEOREM 6C (TARSKI'S UNDEFINABILITY — DIAGONAL LEMMA + T-SCHEMA FORM):
def tarski_no_internal_truth(
  L: DiagonalLanguage,
  Tr: @+c: DiagonalLanguage.Code(L) -> Data,
  t_schema: @+c: DiagonalLanguage.Code(L) -> Iff<Tr(c), DiagonalLanguage.Holds(L, c)>
) -> Empty:
  MkDiagonalLanguage{Code, Holds, diag_lemma} = L
  tarski_no_internal_truth.go(Code, Holds, Tr, t_schema, diag_lemma(+c => B.Not(Tr(c))))

# 7D. Constructive Gödel-Carnap Diagonal Lemma from Representability +
#     Syntactic Self-Substitution (`SelfSubstCoding`) -> Tarski Corollary:
type SelfSubstCoding is Type:
  MkSelfSubstCoding{
    Code: Data,
    Holds: @+c: Code -> Data,
    eval: @+e: Code -> @+x: Code -> Data,
    -sub_spec: @+e: Code -> Code,
    sub_fn: ReusableFn1(Code, Code, sub_spec),
    sub_sound: @+e: Code -> Iff<Holds(sub_spec(e)), eval(e, e)>,
    repr: WeakPointSurjProp(Code, eval)
  }

def SelfSubstCoding.Code(C: SelfSubstCoding) -> Data:
  MkSelfSubstCoding{Code, _, _, _, _, _, _} = C
  Code

def SelfSubstCoding.Holds(C: SelfSubstCoding, +c: SelfSubstCoding.Code(C)) -> Data:
  MkSelfSubstCoding{_, Holds, _, _, _, _, _} = C
  Holds(c)

def godel_carnap_diagonal_lemma.finish(
  -Code: Data, -Holds: @+c: Code -> Data, -eval: @+e: Code -> @+x: Code -> Data,
  -sub_spec: @+e: Code -> Code, -P: @+c: Code -> Type,
  -s1: @+e: Code -> Code, hs1: @+e: Code -> {s1(e) == sub_spec(e) : Code},
  s2: @+e: Code -> Code, hs2: @+e: Code -> {s2(e) == sub_spec(e) : Code},
  sub_sound: @+e: Code -> Iff<Holds(sub_spec(e)), eval(e, e)>,
  ex: B.PEx<&2, &0, Code, e => @+x: Code -> Iff<eval(e, x), P(s1(x))>>
) -> B.PEx<&2, &0, Code, c => Iff<Holds(c), P(c)>>:
  match ex:
    case B.ExIntro{+e, h}:
      +c = s2(e)
      +e1 = hs1(e)
      +e2 = hs2(e)
      h_holds_eq = iff_of_eq(Holds(s2(e)), Holds(sub_spec(e)), Equal.cong(Code, Type, x => Holds(x), s2(e), sub_spec(e), e2))
      h_eval_p1 = iff_trans(Holds(s2(e)), Holds(sub_spec(e)), eval(e, e), h_holds_eq, sub_sound(e))
      h_eval_p2 = iff_trans(Holds(s2(e)), eval(e, e), P(s1(e)), h_eval_p1, h(e))
      e12 = Equal.trans(Code, s1(e), sub_spec(e), s2(e), e1, Equal.sym(Code, s2(e), sub_spec(e), e2))
      h_p12 = iff_of_eq(P(s1(e)), P(s2(e)), Equal.cong(Code, Type, x => P(x), s1(e), s2(e), e12))
      B.ExIntro{c, iff_trans(Holds(s2(e)), P(s1(e)), P(s2(e)), h_eval_p2, h_p12)}

def godel_carnap_diagonal_lemma.step(
  -Code: Data, -Holds: @+c: Code -> Data, -eval: @+e: Code -> @+x: Code -> Data,
  -sub_spec: @+e: Code -> Code,
  sub_sound: @+e: Code -> Iff<Holds(sub_spec(e)), eval(e, e)>,
  repr: WeakPointSurjProp(Code, eval),
  P: @+c: Code -> Type,
  pair: PointwiseEq1<Code, Code, sub_spec> & PointwiseEq1<Code, Code, sub_spec>
) -> B.PEx<&2, &0, Code, c => Iff<Holds(c), P(c)>>:
  (p1, p2) = pair
  MkPointwiseEq1{s1, hs1} = p1
  MkPointwiseEq1{s2, hs2} = p2
  godel_carnap_diagonal_lemma.finish(Code, Holds, eval, sub_spec, P, s1, hs1, s2, hs2, sub_sound, repr(+x => P(s1(x))))

# THEOREM 6D (GÖDEL-CARNAP DIAGONAL LEMMA):
# Representability + syntactic self-substitution constructs a diagonal fixed
# point `c : Code` with `Iff<Holds(c), P(c)>` for every predicate `P`.
def godel_carnap_diagonal_lemma(
  C: SelfSubstCoding,
  P: @+c: SelfSubstCoding.Code(C) -> Type
) -> B.PEx<&2, &0, SelfSubstCoding.Code(C), c => Iff<SelfSubstCoding.Holds(C, c), P(c)>>:
  MkSelfSubstCoding{Code, Holds, eval, sub_spec, sub_fn, sub_sound, repr} = C
  godel_carnap_diagonal_lemma.step(Code, Holds, eval, sub_spec, sub_sound, repr, P,
    rep_use2(PointwiseEq1<Code, Code, sub_spec>, sub_fn))

# THEOREM 6E (TARSKI FROM REPRESENTABILITY + SELF-SUBSTITUTION):
def tarski_from_representability(
  C: SelfSubstCoding,
  Tr: @+c: SelfSubstCoding.Code(C) -> Data,
  t_schema: @+c: SelfSubstCoding.Code(C) -> Iff<Tr(c), SelfSubstCoding.Holds(C, c)>
) -> Empty:
  MkSelfSubstCoding{Code, Holds, eval, sub_spec, sub_fn, sub_sound, repr} = C
  tarski_no_internal_truth(
    MkDiagonalLanguage{Code, Holds, P => godel_carnap_diagonal_lemma.step(Code, Holds, eval, sub_spec, sub_sound, repr, P,
      rep_use2(PointwiseEq1<Code, Code, sub_spec>, sub_fn))},
    Tr,
    t_schema
  )

# ----------------------------------------------------------------------------
# 8. Constructive Non-Vacuity Witnesses & Master Certificate
# ----------------------------------------------------------------------------

def unit_eq(+a: Unit, +b: Unit) -> {a == b : Unit}:
  match a b:
    case Unit{} Unit{}: {==}

def unit_const_fn(+a: Unit, +x: Unit) -> Unit:
  Unit{}

def unit_const_surj(g: @+x: Unit -> Unit) ->
  B.PEx<&2, &0, Unit, a => @+x: Unit -> {unit_const_fn(a, x) == g(x) : Unit}>:
  B.ExIntro{Unit{}, +x => unit_eq(Unit{}, g(x))}

# Concrete non-vacuity check: `lawvere_fixed_point_eq` produces a real fixed
# point on the genuine point-surjective map `Unit -> (Unit -> Unit)`.
def lawvere_eq_unit_witness(t: @+y: Unit -> Unit) -> HasFixpointEq(Unit, t):
  lawvere_fixed_point_eq_tpl(~Unit, ~Unit, ~unit_const_fn, g => unit_const_surj(g), t)

# Master Pure Constructive Certificate Record
type StructuralBoundaryCert is Type:
  MkStructuralBoundaryCert{
    # 1. Lawvere's Fixed-Point Theorem (Equality + Propositional)
    lawvere_eq: @-A: Data -> @-Y: Data -> @-f: (@+a: A -> @+x: A -> Y) ->
      ReusableFn2(A, Y, f) -> WeakPointSurjEq(A, Y, f) ->
      @t: (@+y: Y -> Y) -> HasFixpointEq(Y, t),
    lawvere_prop_witness: @-A: Data -> @f: (@+a: A -> @+x: A -> Data) ->
      WeakPointSurjProp(A, f) -> @t: (Data -> Type) ->
      B.PEx<&2, &0, A, a => Iff<t(f(a, a)), f(a, a)>>,
    lawvere_prop: @-A: Data -> @f: (@+a: A -> @+x: A -> Data) ->
      WeakPointSurjProp(A, f) -> @t: (Data -> Type) ->
      PEx0<Data, p => Iff<t(p), p>>,
    lawvere_prop_type: @-A: Data -> @f: (@+a: A -> @+x: A -> Type) ->
      WeakPointSurjType(A, f) -> @t: (Type -> Type) ->
      PEx0<Type, p => Iff<t(p), p>>,
    # 2. Negation Has No Fixed Point (Constructive, Zero LEM)
    bool_not_no_fix: @+b: Bool -> {Bool.not(b) == b : Bool} -> Empty,
    prop_not_no_fix: @-P: Data -> Iff<B.Not(P), P> -> Empty,
    # 3. Cantor's Theorem (Boolean + Nat->Bool + Propositional)
    cantor_bool: @-A: Data -> @-f: (@+a: A -> @+x: A -> Bool) ->
      ReusableFn2(A, Bool, f) -> WeakPointSurjEq(A, Bool, f) -> Empty,
    cantor_bool_nat: @-f: (@+n: Nat -> @+k: Nat -> Bool) ->
      ReusableFn2(Nat, Bool, f) -> WeakPointSurjEq(Nat, Bool, f) -> Empty,
    cantor_prop: @-A: Data -> @f: (@+a: A -> @+x: A -> Data) ->
      WeakPointSurjProp(A, f) -> Empty,
    # 4. Russell's Paradox (Propositional + Decidable Boolean Comprehension)
    russell_naive_set: NaiveComprehensionUniverse -> Empty,
    russell_naive_bool_set: NaiveBoolUniverse -> Empty,
    # 5. No Flat Self-Containing Predicate / Boolean Universe
    no_flat_universe: FlatPredicateRetract -> Empty,
    no_flat_bool_universe: FlatBoolRetract -> Empty,
    # 6. Tarski's Undefinability & Gödel-Carnap Diagonal Lemma
    tarski_diagonal_truth: DiagonalTruthSystem -> Empty,
    tarski_explicit_diagonal_truth: ExplicitDiagonalTruth -> Empty,
    tarski_internal_truth: @L: DiagonalLanguage ->
      @Tr: (@+c: DiagonalLanguage.Code(L) -> Data) ->
      (@+c: DiagonalLanguage.Code(L) -> Iff<Tr(c), DiagonalLanguage.Holds(L, c)>) -> Empty,
    godel_carnap_diag: @C: SelfSubstCoding ->
      @P: (@+c: SelfSubstCoding.Code(C) -> Type) ->
      B.PEx<&2, &0, SelfSubstCoding.Code(C), c => Iff<SelfSubstCoding.Holds(C, c), P(c)>>,
    tarski_representability: @C: SelfSubstCoding ->
      @Tr: (@+c: SelfSubstCoding.Code(C) -> Data) ->
      (@+c: SelfSubstCoding.Code(C) -> Iff<Tr(c), SelfSubstCoding.Holds(C, c)>) -> Empty,
    # 7. Equivalence Laws & Constructive Non-Vacuity Witnesses
    iff_refl_law: @-A: Type -> Iff<A, A>,
    iff_sym_law: @-A: Type -> @-B: Type -> Iff<A, B> -> Iff<B, A>,
    iff_trans_law: @-A: Type -> @-B: Type -> @-C: Type -> Iff<A, B> -> Iff<B, C> -> Iff<A, C>,
    iff_non_degenerate: Iff<Unit, Empty> -> Empty,
    lawvere_unit_non_vacuous: @t: (@+y: Unit -> Unit) -> HasFixpointEq(Unit, t)
  }

def ton_structural_boundary() -> StructuralBoundaryCert:
  MkStructuralBoundaryCert{
    A => Y => f => rf => surj => t => lawvere_fixed_point_eq(A, Y, f, rf, surj, t),
    A => f => surj => t => lawvere_fixed_point_prop_witness(A, f, surj, t),
    A => f => surj => t => lawvere_fixed_point_prop(A, f, surj, t),
    A => f => surj => t => lawvere_fixed_point_prop_type(A, f, surj, t),
    +b => h => bool_not_no_fixpoint(b, h),
    P => h => prop_not_no_fixpoint(P, h),
    A => f => rf => surj => cantor_no_surjection_bool(A, f, rf, surj),
    f => rf => surj => cantor_no_surjection_bool_nat(f, rf, surj),
    A => f => surj => cantor_no_surjection_prop(A, f, surj),
    W => russell_no_naive_universal_set(W),
    W => russell_no_naive_bool_set(W),
    R => no_flat_universe_retract(R),
    R => no_flat_bool_retract(R),
    S => tarski_no_diagonal_truth(S),
    S => tarski_no_explicit_diagonal_truth(S),
    L => Tr => t_schema => tarski_no_internal_truth(L, Tr, t_schema),
    C => P => godel_carnap_diagonal_lemma(C, P),
    C => Tr => t_schema => tarski_from_representability(C, Tr, t_schema),
    A => iff_refl(A),
    A => B => h => iff_sym(A, B, h),
    A => B => C => hab => hbc => iff_trans(A, B, C, hab, hbc),
    h => unit_ne_empty_iff(h),
    t => lawvere_eq_unit_witness(t)
  }
