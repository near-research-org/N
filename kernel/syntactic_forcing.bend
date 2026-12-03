import Base
import ./rationals.bend as B
import ./full_topos.bend as FT
import ./russell_boundary.bend as RB

# ============================================================================
# Theory of N (`ToN`) - Lawvere Syntactic Categories, Internal Double-Negation
# Lawvere-Tierney Topology & Constructive Kripke-Cohen Poset Forcing
# (`kernel/syntactic_forcing.bend`)
#
# 100% pure constructive Bend 2: ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`,
# ZERO Classical, ZERO `propext`, mandatory termination. Imports strictly
# within `./` (`kernel/` only).
#
# Contents:
#   1. Every Inference-Rule System IS a Category (`RuleSystem`,
#      `AxiomAsZeroPremiseRule`, `rule_system_to_smallcat`,
#      `rule_system_embeds_in_presheaves`, `RuleTranslation`,
#      `rule_translation_preserves_axioms`, plus concrete non-degenerate
#      witnesses `BoolRuleSystem` & `bool_rules_embeds_in_presheaves`).
#   2. Internal Lawvere-Tierney Double-Negation Topology (`j = ¬¬`) Hosting
#      Classical Boolean Logic Inside Our Zero-Axiom Constructive Topos:
#      - Affine/Heyting `dn(P) := (P -> Empty) -> Empty` as an internal
#        endomorphism `j_dn : PropSetoid -> PropSetoid` (`j ∘ j ~ j`,
#        `lt_dn_inflationary`, `lt_dn_idempotent`, `lt_dn_preserves_and`,
#        `lt_dn_monotone`, `dn_unit_true`, `dn_empty_false`).
#      - Girard-reusable intuitionistic double negation
#        `dni(P) := RB.Rep(P -> Empty) -> Empty` bridging Bend 2's affine
#        resource boundary to full intuitionistic contraction (`dn_to_dni`,
#        `dn_dni_idempotent`, `dn_lem_always_holds`, `dn_peirce_always_holds`,
#        `dn_prop_is_classical`, `classical_neg_elim`, `classical_peirce`,
#        `classical_de_morgan`, `classical_contraposition`,
#        `not_is_classical`, `imp_is_classical`, `with_is_classical`).
#   3. Constructive Kripke / Cohen Poset Forcing Inside Our Presheaf Topos:
#      - `ForcingPoset`, `ForcingFrame`, `FProp`, `FNeg`, `Forces`,
#        `forces_monotone`, `forces_modus_ponens`, `forces_consistent_no_bot`,
#        `forces_no_contradiction`.
#      - Cohen-style Boolean double-negation forcing `BForces` &
#        `bforces_lem`, `bforces_monotone`, `forces_to_bforces`,
#        `bforces_bot_false`.
#      - Concrete 2-branch Cohen splitting poset `SplitPoset` / `SplitFrame`
#        and `coexisting_independent_forcing_worlds` (`left_forces_G`,
#        `right_forces_not_G`, `root_neither_forces_G_nor_not_G`,
#        `left_and_right_worlds_non_equivalent`, `split_root_dense_decides_G`).
#      - `poset_to_smallcat`, `poset_embeds_in_presheaves`, and
#        `split_poset_embeds_in_presheaves`.
#   4. Master Certificate (`SyntacticForcingCert`, `ton_syntactic_forcing`).
# ============================================================================


# ----------------------------------------------------------------------------
# 1. Every Inference-Rule System IS a Category
#    (Lawvere Syntactic Category + Full & Faithful Yoneda Embedding)
# ----------------------------------------------------------------------------

type RuleSystem is Type:
  MkRuleSystem{
    Form: Data,
    Derives: Form -> Form -> Data,
    derives_eq: @A: Form -> @B: Form -> Derives(A, B) -> Derives(A, B) -> Data,
    derives_eq_refl: @+A: Form -> @+B: Form -> @+d: Derives(A, B) -> derives_eq(A, B, d, d),
    derives_eq_sym: @+A: Form -> @+B: Form -> @-d1: Derives(A, B) -> @-d2: Derives(A, B) ->
                    derives_eq(A, B, d1, d2) -> derives_eq(A, B, d2, d1),
    derives_eq_trans: @+A: Form -> @+B: Form -> @-d1: Derives(A, B) -> @-d2: Derives(A, B) -> @-d3: Derives(A, B) ->
                      derives_eq(A, B, d1, d2) -> derives_eq(A, B, d2, d3) -> derives_eq(A, B, d1, d3),
    top: Form,
    id_rule: @A: Form -> Derives(A, A),
    cut_rule: @A: Form -> @B: Form -> @C: Form -> Derives(B, C) -> Derives(A, B) -> Derives(A, C),
    cut_congr: @+A: Form -> @+B: Form -> @+C: Form ->
               @+g1: Derives(B, C) -> @+g2: Derives(B, C) ->
               @+f1: Derives(A, B) -> @+f2: Derives(A, B) ->
               derives_eq(B, C, g1, g2) -> derives_eq(A, B, f1, f2) ->
               derives_eq(A, C, cut_rule(A, B, C, g1, f1), cut_rule(A, B, C, g2, f2)),
    cut_id_left: @+A: Form -> @+B: Form -> @+d: Derives(A, B) ->
                 derives_eq(A, B, cut_rule(A, B, B, id_rule(B), d), d),
    cut_id_right: @+A: Form -> @+B: Form -> @+d: Derives(A, B) ->
                  derives_eq(A, B, cut_rule(A, A, B, d, id_rule(A)), d),
    cut_assoc: @+A: Form -> @+B: Form -> @+C: Form -> @+D: Form ->
               @+h: Derives(C, D) -> @+g: Derives(B, C) -> @+f: Derives(A, B) ->
               derives_eq(A, D,
                 cut_rule(A, B, D, cut_rule(B, C, D, h, g), f),
                 cut_rule(A, C, D, h, cut_rule(A, B, C, g, f)))
  }

def RuleSystem.Form(R: RuleSystem) -> Data:
  MkRuleSystem{Form, _, _, _, _, _, _, _, _, _, _, _, _} = R; Form

def RuleSystem.Derives(R: RuleSystem, A: RuleSystem.Form(R), B: RuleSystem.Form(R)) -> Data:
  MkRuleSystem{_, Derives, _, _, _, _, _, _, _, _, _, _, _} = R; Derives(A, B)

def RuleSystem.derives_eq(R: RuleSystem, A: RuleSystem.Form(R), B: RuleSystem.Form(R), d1: RuleSystem.Derives(R, A, B), d2: RuleSystem.Derives(R, A, B)) -> Data:
  MkRuleSystem{_, _, deq, _, _, _, _, _, _, _, _, _, _} = R; deq(A, B, d1, d2)

def RuleSystem.derives_eq_refl(R: RuleSystem, +A: RuleSystem.Form(R), +B: RuleSystem.Form(R), +d: RuleSystem.Derives(R, A, B)) -> RuleSystem.derives_eq(R, A, B, d, d):
  MkRuleSystem{_, _, _, r, _, _, _, _, _, _, _, _, _} = R; r(A, B, d)

def RuleSystem.derives_eq_sym(R: RuleSystem, +A: RuleSystem.Form(R), +B: RuleSystem.Form(R), -d1: RuleSystem.Derives(R, A, B), -d2: RuleSystem.Derives(R, A, B), e: RuleSystem.derives_eq(R, A, B, d1, d2)) -> RuleSystem.derives_eq(R, A, B, d2, d1):
  MkRuleSystem{_, _, _, _, s, _, _, _, _, _, _, _, _} = R; s(A, B, d1, d2, e)

def RuleSystem.derives_eq_trans(R: RuleSystem, +A: RuleSystem.Form(R), +B: RuleSystem.Form(R), -d1: RuleSystem.Derives(R, A, B), -d2: RuleSystem.Derives(R, A, B), -d3: RuleSystem.Derives(R, A, B), e1: RuleSystem.derives_eq(R, A, B, d1, d2), e2: RuleSystem.derives_eq(R, A, B, d2, d3)) -> RuleSystem.derives_eq(R, A, B, d1, d3):
  MkRuleSystem{_, _, _, _, _, t, _, _, _, _, _, _, _} = R; t(A, B, d1, d2, d3, e1, e2)

def RuleSystem.top(R: RuleSystem) -> RuleSystem.Form(R):
  MkRuleSystem{_, _, _, _, _, _, top, _, _, _, _, _, _} = R; top

def RuleSystem.id_rule(R: RuleSystem, A: RuleSystem.Form(R)) -> RuleSystem.Derives(R, A, A):
  MkRuleSystem{_, _, _, _, _, _, _, idr, _, _, _, _, _} = R; idr(A)

def RuleSystem.cut_rule(R: RuleSystem, A: RuleSystem.Form(R), B: RuleSystem.Form(R), C: RuleSystem.Form(R), g: RuleSystem.Derives(R, B, C), f: RuleSystem.Derives(R, A, B)) -> RuleSystem.Derives(R, A, C):
  MkRuleSystem{_, _, _, _, _, _, _, _, cut, _, _, _, _} = R; cut(A, B, C, g, f)

def RuleSystem.cut_congr(R: RuleSystem, +A: RuleSystem.Form(R), +B: RuleSystem.Form(R), +C: RuleSystem.Form(R), +g1: RuleSystem.Derives(R, B, C), +g2: RuleSystem.Derives(R, B, C), +f1: RuleSystem.Derives(R, A, B), +f2: RuleSystem.Derives(R, A, B), eg: RuleSystem.derives_eq(R, B, C, g1, g2), ef: RuleSystem.derives_eq(R, A, B, f1, f2)) -> RuleSystem.derives_eq(R, A, C, RuleSystem.cut_rule(R, A, B, C, g1, f1), RuleSystem.cut_rule(R, A, B, C, g2, f2)):
  MkRuleSystem{_, _, _, _, _, _, _, _, _, cc, _, _, _} = R; cc(A, B, C, g1, g2, f1, f2, eg, ef)

def RuleSystem.cut_id_left(R: RuleSystem, +A: RuleSystem.Form(R), +B: RuleSystem.Form(R), +d: RuleSystem.Derives(R, A, B)) -> RuleSystem.derives_eq(R, A, B, RuleSystem.cut_rule(R, A, B, B, RuleSystem.id_rule(R, B), d), d):
  MkRuleSystem{_, _, _, _, _, _, _, _, _, _, idl, _, _} = R; idl(A, B, d)

def RuleSystem.cut_id_right(R: RuleSystem, +A: RuleSystem.Form(R), +B: RuleSystem.Form(R), +d: RuleSystem.Derives(R, A, B)) -> RuleSystem.derives_eq(R, A, B, RuleSystem.cut_rule(R, A, A, B, d, RuleSystem.id_rule(R, A)), d):
  MkRuleSystem{_, _, _, _, _, _, _, _, _, _, _, idr, _} = R; idr(A, B, d)

def RuleSystem.cut_assoc(R: RuleSystem, +A: RuleSystem.Form(R), +B: RuleSystem.Form(R), +C: RuleSystem.Form(R), +D: RuleSystem.Form(R), +h: RuleSystem.Derives(R, C, D), +g: RuleSystem.Derives(R, B, C), +f: RuleSystem.Derives(R, A, B)) -> RuleSystem.derives_eq(R, A, D, RuleSystem.cut_rule(R, A, B, D, RuleSystem.cut_rule(R, B, C, D, h, g), f), RuleSystem.cut_rule(R, A, C, D, h, RuleSystem.cut_rule(R, A, B, C, g, f))):
  MkRuleSystem{_, _, _, _, _, _, _, _, _, _, _, _, assoc} = R; assoc(A, B, C, D, h, g, f)

# An axiom `Ax` IS literally a 0-premise inference rule `⊤ ⊢ Ax` (`Derives(top, Ax)`).
type AxiomAsZeroPremiseRule<-R: RuleSystem, -Ax: RuleSystem.Form(R)> is Data:
  MkAxiomRule{entails_from_top: RuleSystem.Derives(R, RuleSystem.top(R), Ax)}

def AxiomAsZeroPremiseRule.derivation(-R: RuleSystem, -Ax: RuleSystem.Form(R), ax: AxiomAsZeroPremiseRule<R, Ax>) -> RuleSystem.Derives(R, RuleSystem.top(R), Ax):
  MkAxiomRule{d} = ax; d

def axiom_top_rule(R: RuleSystem) -> AxiomAsZeroPremiseRule<R, RuleSystem.top(R)>:
  MkRuleSystem{_, _, _, _, _, _, top, idr, _, _, _, _, _} = R
  MkAxiomRule{idr(top)}

def axiom_cut_modus_ponens(R: RuleSystem, +A: RuleSystem.Form(R), +B: RuleSystem.Form(R),
  ax: AxiomAsZeroPremiseRule<R, A>, d: RuleSystem.Derives(R, A, B)) -> AxiomAsZeroPremiseRule<R, B>:
  MkRuleSystem{_, _, _, _, _, _, top, _, cut, _, _, _, _} = R
  MkAxiomRule{p} = ax
  MkAxiomRule{cut(top, A, B, d, p)}

# THEOREM 1A (LAWVERE SYNTACTIC CATEGORY):
# Every small inference-rule system IS a small category (`FT.SmallCat`).
def rule_system_to_smallcat(R: RuleSystem) -> FT.SmallCat:
  MkRuleSystem{Form, Derives, deq, refl, sym, trans, _, idr, cut, cc, idl, idrr, assoc} = R
  FT.SmallCat{
    Form,
    Derives,
    A => B => d1 => d2 => deq(A, B, d1, d2),
    refl,
    sym,
    trans,
    idr,
    cut,
    cc,
    idl,
    idrr,
    assoc
  }

# THEOREM 1B (UNIVERSAL PRESHEAF EMBEDDING OF FORMAL SYSTEMS):
# Every small inference-rule system embeds faithfully and fully into our
# constructive presheaf topos via the Yoneda embedding (`FT.thm_yoneda_embedding`).
def rule_system_embeds_in_presheaves(~R: RuleSystem) -> FT.YonedaEmbeddingCert<rule_system_to_smallcat(R)>:
  FT.thm_yoneda_embedding(~rule_system_to_smallcat(R))

# Theory Interpretation / Rule Translation preserving `top`, `id_rule`, `cut_rule`, and `derives_eq`
type RuleTranslation<-R1: RuleSystem, -R2: RuleSystem> is Type:
  MkRuleTranslation{
    map_form: RuleSystem.Form(R1) -> RuleSystem.Form(R2),
    map_top: {map_form(RuleSystem.top(R1)) == RuleSystem.top(R2) : RuleSystem.Form(R2)},
    map_derives: @A: RuleSystem.Form(R1) -> @B: RuleSystem.Form(R1) ->
                 RuleSystem.Derives(R1, A, B) ->
                 RuleSystem.Derives(R2, map_form(A), map_form(B)),
    map_resp_eq: @+A: RuleSystem.Form(R1) -> @+B: RuleSystem.Form(R1) ->
                 @+d1: RuleSystem.Derives(R1, A, B) -> @+d2: RuleSystem.Derives(R1, A, B) ->
                 RuleSystem.derives_eq(R1, A, B, d1, d2) ->
                 RuleSystem.derives_eq(R2, map_form(A), map_form(B), map_derives(A, B, d1), map_derives(A, B, d2)),
    map_id: @+A: RuleSystem.Form(R1) ->
            RuleSystem.derives_eq(R2, map_form(A), map_form(A),
              map_derives(A, A, RuleSystem.id_rule(R1, A)),
              RuleSystem.id_rule(R2, map_form(A))),
    map_cut: @+A: RuleSystem.Form(R1) -> @+B: RuleSystem.Form(R1) -> @+C: RuleSystem.Form(R1) ->
             @+g: RuleSystem.Derives(R1, B, C) -> @+f: RuleSystem.Derives(R1, A, B) ->
             RuleSystem.derives_eq(R2, map_form(A), map_form(C),
               map_derives(A, C, RuleSystem.cut_rule(R1, A, B, C, g, f)),
               RuleSystem.cut_rule(R2, map_form(A), map_form(B), map_form(C), map_derives(B, C, g), map_derives(A, B, f)))
  }

def RuleTranslation.map_form(-R1: RuleSystem, -R2: RuleSystem, T: RuleTranslation<R1, R2>, A: RuleSystem.Form(R1)) -> RuleSystem.Form(R2):
  MkRuleTranslation{mf, _, _, _, _, _} = T; mf(A)

def rw_derives_dom(-R2: RuleSystem, -A1: RuleSystem.Form(R2), -A2: RuleSystem.Form(R2), -B: RuleSystem.Form(R2),
  eq: {A1 == A2 : RuleSystem.Form(R2)}, d: RuleSystem.Derives(R2, A1, B)) -> RuleSystem.Derives(R2, A2, B):
  %eq : RuleSystem.Derives(R2, _, B)
  d

# THEOREM 1C (TRANSLATIONS PRESERVE 0-PREMISE AXIOMS):
# Every theory interpretation carries every 0-premise rule `⊤₁ ⊢ Ax` in `R1`
# to a 0-premise rule `⊤₂ ⊢ T(Ax)` in `R2`.
def rule_translation_preserves_axioms(
  R1: RuleSystem,
  -R2: RuleSystem,
  T: RuleTranslation<R1, R2>,
  +Ax: RuleSystem.Form(R1),
  ax: AxiomAsZeroPremiseRule<R1, Ax>
) -> AxiomAsZeroPremiseRule<R2, RuleTranslation.map_form(R1, R2, T, Ax)>:
  MkRuleTranslation{mf, mtop, md, _, _, _} = T
  MkAxiomRule{d} = ax
  MkAxiomRule{rw_derives_dom(R2, mf(RuleSystem.top(R1)), RuleSystem.top(R2), mf(Ax), mtop, md(RuleSystem.top(R1), Ax, d))}

# Concrete Non-Degenerate `RuleSystem` Witness (`BoolRuleSystem`: Boolean entailment)
def bool_entails(a: Bool, b: Bool) -> Data:
  match a b:
    case False{} False{}: Unit
    case False{} True{}: Unit
    case True{} True{}: Unit
    case True{} False{}: Empty

def bool_entails_refl(+a: Bool) -> bool_entails(a, a):
  match a:
    case False{}: Unit{}
    case True{}: Unit{}

def bool_entails_cut(+a: Bool, +b: Bool, +c: Bool, gbc: bool_entails(b, c), fab: bool_entails(a, b)) -> bool_entails(a, c):
  match a b c gbc fab:
    case False{} False{} False{} _ _: Unit{}
    case False{} False{} True{} _ _: Unit{}
    case False{} True{} True{} _ _: Unit{}
    case False{} True{} False{} _ _: Unit{}
    case True{} False{} False{} _ e: e
    case True{} False{} True{} _ e: B.Empty.elim(Unit, e)
    case True{} True{} True{} _ _: Unit{}
    case True{} True{} False{} e _: e

def BoolRuleSystem() -> RuleSystem:
  MkRuleSystem{
    Bool,
    a => b => bool_entails(a, b),
    _ => _ => _ => _ => Unit,
    _ => _ => _ => Unit{},
    _ => _ => _ => _ => _ => Unit{},
    _ => _ => _ => _ => _ => _ => _ => Unit{},
    True{},
    +a => bool_entails_refl(a),
    +a => +b => +c => gbc => fab => bool_entails_cut(a, b, c, gbc, fab),
    _ => _ => _ => _ => _ => _ => _ => _ => _ => Unit{},
    _ => _ => _ => Unit{},
    _ => _ => _ => Unit{},
    _ => _ => _ => _ => _ => _ => _ => Unit{}
  }

def bool_rules_embeds_in_presheaves() -> FT.YonedaEmbeddingCert<rule_system_to_smallcat(BoolRuleSystem())>:
  rule_system_embeds_in_presheaves(~BoolRuleSystem())

def bool_rules_true_is_axiom() -> AxiomAsZeroPremiseRule<BoolRuleSystem(), True{}>:
  MkAxiomRule{Unit{}}

def bool_rules_false_not_axiom() -> B.Not(AxiomAsZeroPremiseRule<BoolRuleSystem(), False{}>):
  ax => AxiomAsZeroPremiseRule.derivation(BoolRuleSystem(), False{}, ax)

def bool_rules_id_translation() -> RuleTranslation<BoolRuleSystem(), BoolRuleSystem()>:
  MkRuleTranslation{
    a => a,
    {==},
    _ => _ => d => d,
    _ => _ => _ => _ => _ => Unit{},
    _ => Unit{},
    _ => _ => _ => _ => _ => Unit{}
  }


# ----------------------------------------------------------------------------
# 2. Internal Lawvere-Tierney Double-Negation Topology (`j = ¬¬`)
#    Hosting Classical Boolean Logic Inside Our Zero-Axiom Constructive Topos
#
# NOTE (Affine vs Intuitionistic Contraction Boundary):
#   In Bend 2's affine logic (where functions `P -> Empty` are `Kind(&1)` and
#   used at most once), pure affine double negation `dn(P) := (P -> Empty) -> Empty`
#   already satisfies inflationarity, idempotency, monotonicity, `j ∘ j ~ j` as
#   an internal endomorphism `j_dn : PropSetoid -> PropSetoid`, non-degeneracy
#   (`dn(Unit)`, `dn(Empty) -> Empty`), closure of `j`-sheaves under `→, ¬, &`,
#   and contraposition — whereas classical laws requiring contraction of a
#   refutation (`¬¬(P ∨ ¬P)`, Peirce's law, De Morgan, and `dn(P ∧ Q) -> dn(P) ∧ dn(Q)`)
#   have finite phase-space countermodels in pure affine logic without Girard `!`.
#   Pairing `dn` with Girard-reusable intuitionistic double negation
#   `dni(P) := RB.Rep(P -> Empty) -> Empty` (reusing `kernel/russell_boundary.bend`)
#   proves EVERY Lawvere-Tierney axiom and EVERY classical Boolean law
#   constructively at strictly ZERO axioms!
# ----------------------------------------------------------------------------

def dn(P: Type) -> Type:
  (P -> Empty) -> Empty

def dni(P: Type) -> Type:
  RB.Rep(P -> Empty) -> Empty

# Additive conjunction `PWith(P, Q)` (Cartesian binary product in affine logic)
def ChooseType(P: Type, Q: Type, b: Bool) -> Type:
  match b:
    case True{}: P
    case False{}: Q

def PWith(P: Type, Q: Type) -> Type:
  @b: Bool -> ChooseType(P, Q, b)

def pwith_fst(-P: Type, -Q: Type, w: PWith(P, Q)) -> P:
  w(True{})

def pwith_snd(-P: Type, -Q: Type, w: PWith(P, Q)) -> Q:
  w(False{})

# Girard-intuitionistic bi-implication (reusable hypothesis on both sides)
type IntIff<-P: Type, -Q: Type> is Type:
  MkIntIff{
    to: RB.Rep(P) -> Q,
    fro: RB.Rep(Q) -> P
  }

# Bridge between affine `dn` and Girard-intuitionistic `dni`
def dn_to_dni(-P: Type, dp: dn(P)) -> dni(P):
  rk => dp(RB.rep_use1(P -> Empty, rk))

def dni_apply_closed(~P: Type, ~k: P -> Empty, dp: dni(P)) -> Empty:
  dp(RB.rep_const(~(P -> Empty), ~k))

# --- 2.1 Lawvere-Tierney Topology Axioms & Internal Morphism `j_dn : Ω -> Ω` ---

# LT Axiom 1 (Inflationary / Unit): `P -> dn(P)` (and `P -> dni(P)`)
def lt_dn_inflationary(-P: Type, p: P) -> dn(P):
  k => k(p)

def lt_dni_inflationary(-P: Type, p: P) -> dni(P):
  rk => RB.rep_use1(P -> Empty, rk)(p)

# LT Axiom 2 (Idempotent / Multiplication): `dn(dn(P)) -> dn(P)` & `FT.Iff`
def lt_dn_idempotent(-P: Type, ddd: dn(dn(P))) -> dn(P):
  k => ddd(dd => dd(k))

def lt_dn_idempotent_iff(-P: Type) -> FT.Iff<dn(dn(P)), dn(P)>:
  FT.Iff{ddd => lt_dn_idempotent(P, ddd), dp => lt_dn_inflationary(dn(P), dp)}

def lt_dn_dni_idempotent(-P: Type, ddd: dn(dni(P))) -> dni(P):
  rk => ddd(d => d(rk))

def lt_dn_dni_idempotent_iff(-P: Type) -> FT.Iff<dn(dni(P)), dni(P)>:
  FT.Iff{ddd => lt_dn_dni_idempotent(P, ddd), dp => lt_dn_inflationary(dni(P), dp)}

# LT Axiom 4 (Monotonicity / Functoriality): `(P -> Q) -> dn(P) -> dn(Q)`
def lt_dn_monotone(-P: Type, -Q: Type, f: P -> Q, dp: dn(P)) -> dn(Q):
  k => dp(p => k(f(p)))

def lt_dni_monotone(-P: Type, -Q: Type, rf: RB.Rep(P -> Q), dp: dni(P)) -> dni(Q):
  rk => dp(RB.rep_comp(P, Q, Empty, rf, rk))

# LT Axiom 3 (Conjunction Preservation): `dn(P ∧ Q) <-> dn(P) ∧ dn(Q)`
def lt_dn_preserves_and_fro.go(-P: Type, -Q: Type, dp: dn(P), dq: dn(Q)) -> dn(B.PAnd<&1, &1, P, Q>):
  k => dp(p => dq(q => k(B.AndIntro{p, q})))

def lt_dn_preserves_and_fro(-P: Type, -Q: Type, h: B.PAnd<&1, &1, dn(P), dn(Q)>) -> dn(B.PAnd<&1, &1, P, Q>):
  match h:
    case B.AndIntro{dp, dq}: lt_dn_preserves_and_fro.go(P, Q, dp, dq)

def lt_dn_preserves_and_fst(-P: Type, -Q: Type, dpq: dn(B.PAnd<&1, &1, P, Q>)) -> dn(P):
  lt_dn_monotone(B.PAnd<&1, &1, P, Q>, P, pq => B.PAnd.fst(&1, &1, P, Q, pq), dpq)

def lt_dn_preserves_and_snd(-P: Type, -Q: Type, dpq: dn(B.PAnd<&1, &1, P, Q>)) -> dn(Q):
  lt_dn_monotone(B.PAnd<&1, &1, P, Q>, Q, pq => B.PAnd.snd(&1, &1, P, Q, pq), dpq)

# Linearly into additive product `PWith`:
def lt_dn_preserves_and_to_with.at(-P: Type, -Q: Type, dpq: dn(B.PAnd<&1, &1, P, Q>), b: Bool) -> ChooseType(dn(P), dn(Q), b):
  match b:
    case True{}: lt_dn_preserves_and_fst(P, Q, dpq)
    case False{}: lt_dn_preserves_and_snd(P, Q, dpq)

def lt_dn_preserves_and_to_with(-P: Type, -Q: Type, dpq: dn(B.PAnd<&1, &1, P, Q>)) -> PWith(dn(P), dn(Q)):
  b => lt_dn_preserves_and_to_with.at(P, Q, dpq, b)

# Intuitionistically (via Girard `!` / `RB.Rep`) into multiplicative `B.PAnd`:
def lt_dn_preserves_and_to_rep.go(-P: Type, -Q: Type,
  pair: dn(B.PAnd<&1, &1, P, Q>) & dn(B.PAnd<&1, &1, P, Q>)) -> B.PAnd<&1, &1, dn(P), dn(Q)>:
  (d1, d2) = pair
  B.AndIntro{lt_dn_preserves_and_fst(P, Q, d1), lt_dn_preserves_and_snd(P, Q, d2)}

def lt_dn_preserves_and_to_rep(-P: Type, -Q: Type, rdpq: RB.Rep(dn(B.PAnd<&1, &1, P, Q>))) -> B.PAnd<&1, &1, dn(P), dn(Q)>:
  lt_dn_preserves_and_to_rep.go(P, Q, RB.rep_use2(dn(B.PAnd<&1, &1, P, Q>), rdpq))

def lt_dn_preserves_and(-P: Type, -Q: Type) -> IntIff<dn(B.PAnd<&1, &1, P, Q>), B.PAnd<&1, &1, dn(P), dn(Q)>>:
  MkIntIff{
    rdpq => lt_dn_preserves_and_to_rep(P, Q, rdpq),
    rp => lt_dn_preserves_and_fro(P, Q, RB.rep_use1(B.PAnd<&1, &1, dn(P), dn(Q)>, rp))
  }

def lt_dn_preserves_and_closed(~P: Type, ~Q: Type, ~dpq: dn(B.PAnd<&1, &1, P, Q>)) -> B.PAnd<&1, &1, dn(P), dn(Q)>:
  B.AndIntro{lt_dn_preserves_and_fst(P, Q, dpq), lt_dn_preserves_and_snd(P, Q, dpq)}

# Internal Lawvere-Tierney endomorphism `j_dn : Ω -> Ω` inside `FT.PropSetoid()`
def j_dn_resp(-P: Type, -Q: Type, h: FT.Iff<P, Q>) -> FT.Iff<dn(P), dn(Q)>:
  match h:
    case FT.Iff{to, fro}: FT.Iff{dp => lt_dn_monotone(P, Q, to, dp), dq => lt_dn_monotone(Q, P, fro, dq)}

def j_dn() -> FT.Hom11<FT.PropSetoid(), FT.PropSetoid()>:
  FT.Hom11{P => dn(P), P => Q => h => j_dn_resp(P, Q, h)}

def j_dn_comp() -> FT.Hom11<FT.PropSetoid(), FT.PropSetoid()>:
  FT.Hom11{P => dn(dn(P)), P => Q => h => j_dn_resp(dn(P), dn(Q), j_dn_resp(P, Q, h))}

def thm_j_dn_idempotent_hom() -> FT.Hom11.eq(FT.PropSetoid(), FT.PropSetoid(), j_dn_comp(), j_dn()):
  P => lt_dn_idempotent_iff(P)

# --- 2.2 Non-Triviality & Consistency of the `j`-Subworld ---

def dn_unit_true() -> dn(Unit):
  k => k(Unit{})

def dn_empty_false(de: dn(Empty)) -> Empty:
  de(e => e)

def lt_dn_preserves_top() -> FT.Iff<dn(Unit), Unit>:
  FT.Iff{_ => Unit{}, _ => dn_unit_true()}

def lt_dn_preserves_bot() -> FT.Iff<dn(Empty), Empty>:
  FT.Iff{de => dn_empty_false(de), e => B.Empty.elim(dn(Empty), e)}

def dni_unit_true() -> dni(Unit):
  rk => RB.rep_use1(Unit -> Empty, rk)(Unit{})

def dni_empty_false(de: dni(Empty)) -> Empty:
  de(RB.rep_id(Empty))

# --- 2.3 Classical `j`-Sheaves (`IsClassicalProp`) & Classical Boolean Laws at ZERO AXIOMS ---

def IsClassicalProp(P: Type) -> Type:
  dn(P) -> P

def IsIntClassicalProp(P: Type) -> Type:
  dni(P) -> P

def int_classical_is_classical(-P: Type, h: IsIntClassicalProp(P)) -> IsClassicalProp(P):
  dp => h(dn_to_dni(P, dp))

def unit_is_classical() -> IsClassicalProp(Unit):
  _ => Unit{}

def empty_is_classical() -> IsClassicalProp(Empty):
  de => dn_empty_false(de)

def unit_is_int_classical() -> IsIntClassicalProp(Unit):
  _ => Unit{}

def empty_is_int_classical() -> IsIntClassicalProp(Empty):
  de => dni_empty_false(de)

# Classical Law 1: `¬¬(P ∨ ¬P)` holds unconditionally for EVERY proposition `P`!
def dn_lem_always_holds.go(-P: Type,
  pair: (B.POr<&1, &1, P, B.Not(P)> -> Empty) & (B.POr<&1, &1, P, B.Not(P)> -> Empty)) -> Empty:
  (k1, k2) = pair
  k1(B.OrR{p => k2(B.OrL{p})})

def dn_lem_always_holds(-P: Type) -> dni(B.POr<&1, &1, P, B.Not(P)>):
  rk => dn_lem_always_holds.go(P, RB.rep_use2(B.POr<&1, &1, P, B.Not(P)> -> Empty, rk))

def dn_lem_refutes_closed(~P: Type, ~k: B.POr<&1, &1, P, B.Not(P)> -> Empty) -> Empty:
  dn_lem_always_holds(P)(RB.rep_const(~(B.POr<&1, &1, P, B.Not(P)> -> Empty), ~k))

# Classical Law 2: `¬¬(((P -> Q) -> P) -> P)` (Peirce's Law) holds unconditionally!
def dn_peirce_always_holds.go(-P: Type, -Q: Type,
  pair: ((((P -> Q) -> P) -> P) -> Empty) & ((((P -> Q) -> P) -> P) -> Empty)) -> Empty:
  (k1, k2) = pair
  k1(f => f(p => B.Empty.elim(Q, k2(_ => p))))

def dn_peirce_always_holds(-P: Type, -Q: Type) -> dni(((P -> Q) -> P) -> P):
  rk => dn_peirce_always_holds.go(P, Q, RB.rep_use2((((P -> Q) -> P) -> P) -> Empty, rk))

# Direct Peirce's Law inside the `j`-sheaf classical subworld (no outer `dn`!):
def classical_peirce.go(-P: Type, -Q: Type, f: (P -> Q) -> P,
  pair: (P -> Empty) & (P -> Empty)) -> Empty:
  (k1, k2) = pair
  k1(f(p => B.Empty.elim(Q, k2(p))))

def classical_peirce(-P: Type, -Q: Type, hp: IsIntClassicalProp(P), f: (P -> Q) -> P) -> P:
  hp(rk => classical_peirce.go(P, Q, f, RB.rep_use2(P -> Empty, rk)))

# Classical Law 3: `dn(P)` and `dni(P)` are ALWAYS `j`-sheaves (`IsClassicalProp`)!
# (Plus closure of `j`-sheaves under `¬`, `→`, and `&`!)
def dn_prop_is_classical(-P: Type) -> IsClassicalProp(dn(P)):
  ddd => lt_dn_idempotent(P, ddd)

def dni_prop_is_classical(-P: Type) -> IsClassicalProp(dni(P)):
  ddd => lt_dn_dni_idempotent(P, ddd)

def not_is_classical(-P: Type) -> IsClassicalProp(B.Not(P)):
  tn => p => tn(np => np(p))

def imp_is_classical(-P: Type, -Q: Type, hq: IsClassicalProp(Q)) -> IsClassicalProp(P -> Q):
  df => p => hq(nq => df(f => nq(f(p))))

def with_is_classical.at(-P: Type, -Q: Type, hp: IsClassicalProp(P), hq: IsClassicalProp(Q), dw: dn(PWith(P, Q)), b: Bool) -> ChooseType(P, Q, b):
  match b:
    case True{}: hp(np => dw(w => np(w(True{}))))
    case False{}: hq(nq => dw(w => nq(w(False{}))))

def with_is_classical(-P: Type, -Q: Type, hp: IsClassicalProp(P), hq: IsClassicalProp(Q)) -> IsClassicalProp(PWith(P, Q)):
  dw => b => with_is_classical.at(P, Q, hp, hq, dw, b)

# Classical Law 4: Double-negation elimination & contraposition inside the `j`-subworld
def classical_neg_elim(-P: Type, hc: IsClassicalProp(P), dp: dn(P)) -> P:
  hc(dp)

def classical_contraposition(-P: Type, -Q: Type, hq: IsClassicalProp(Q), h: B.Not(Q) -> B.Not(P), p: P) -> Q:
  hq(nq => h(nq)(p))

# Classical Law 5: De Morgan's Laws inside the `j`-subworld
def classical_de_morgan.go(-P: Type, -Q: Type,
  h: B.Not(B.PAnd<&1, &1, B.Not(P), B.Not(Q)>),
  pair: (B.POr<&1, &1, P, Q> -> Empty) & (B.POr<&1, &1, P, Q> -> Empty)) -> Empty:
  (k1, k2) = pair
  h(B.AndIntro{p => k1(B.OrL{p}), q => k2(B.OrR{q})})

def classical_de_morgan_general(-P: Type, -Q: Type,
  h: B.Not(B.PAnd<&1, &1, B.Not(P), B.Not(Q)>)) -> dni(B.POr<&1, &1, P, Q>):
  rk => classical_de_morgan.go(P, Q, h, RB.rep_use2(B.POr<&1, &1, P, Q> -> Empty, rk))

def classical_de_morgan(-P: Type, -Q: Type,
  _hp: IsClassicalProp(P), _hq: IsClassicalProp(Q),
  h: B.Not(B.PAnd<&1, &1, B.Not(P), B.Not(Q)>)) -> dni(B.POr<&1, &1, P, Q>):
  classical_de_morgan_general(P, Q, h)

def classical_de_morgan_sheaf(-P: Type, -Q: Type,
  hor: IsIntClassicalProp(B.POr<&1, &1, P, Q>),
  h: B.Not(B.PAnd<&1, &1, B.Not(P), B.Not(Q)>)) -> B.POr<&1, &1, P, Q>:
  hor(classical_de_morgan_general(P, Q, h))

def de_morgan_not_or_to_with.at(-P: Type, -Q: Type, h: B.Not(B.POr<&1, &1, P, Q>), b: Bool) -> ChooseType(B.Not(P), B.Not(Q), b):
  match b:
    case True{}: p => h(B.OrL{p})
    case False{}: q => h(B.OrR{q})

def de_morgan_not_or_to_with(-P: Type, -Q: Type, h: B.Not(B.POr<&1, &1, P, Q>)) -> PWith(B.Not(P), B.Not(Q)):
  b => de_morgan_not_or_to_with.at(P, Q, h, b)

def de_morgan_and_not_to_not_or.go(-P: Type, -Q: Type, np: B.Not(P), nq: B.Not(Q), o: B.POr<&1, &1, P, Q>) -> Empty:
  match o:
    case B.OrL{p}: np(p)
    case B.OrR{q}: nq(q)

def de_morgan_and_not_to_not_or(-P: Type, -Q: Type, h: B.PAnd<&1, &1, B.Not(P), B.Not(Q)>) -> B.Not(B.POr<&1, &1, P, Q>):
  match h:
    case B.AndIntro{np, nq}: o => de_morgan_and_not_to_not_or.go(P, Q, np, nq, o)


# ----------------------------------------------------------------------------
# 3. Constructive Kripke / Cohen Poset Forcing Inside Our Presheaf Topos
#    (Incompatible Extensions Coexisting Inside One Constructive Universe!)
# ----------------------------------------------------------------------------

# --- 3.1 Forcing Posets & Faithful/Full Yoneda Embedding Into Presheaves ---

type ForcingPoset is Type:
  MkForcingPoset{
    Cond: Data,
    le: Cond -> Cond -> Data,
    le_refl: @+p: Cond -> le(p, p),
    le_trans: @+r: Cond -> @+q: Cond -> @+p: Cond -> le(r, q) -> le(q, p) -> le(r, p)
  }

def ForcingPoset.Cond(P: ForcingPoset) -> Data:
  MkForcingPoset{Cond, _, _, _} = P; Cond

def ForcingPoset.le(P: ForcingPoset, q: ForcingPoset.Cond(P), p: ForcingPoset.Cond(P)) -> Data:
  MkForcingPoset{_, le, _, _} = P; le(q, p)

def ForcingPoset.le_refl(P: ForcingPoset, +p: ForcingPoset.Cond(P)) -> ForcingPoset.le(P, p, p):
  MkForcingPoset{_, _, refl, _} = P; refl(p)

def ForcingPoset.le_trans(P: ForcingPoset, +r: ForcingPoset.Cond(P), +q: ForcingPoset.Cond(P), +p: ForcingPoset.Cond(P), hrq: ForcingPoset.le(P, r, q), hqp: ForcingPoset.le(P, q, p)) -> ForcingPoset.le(P, r, p):
  MkForcingPoset{_, _, _, trans} = P; trans(r, q, p, hrq, hqp)

# Every forcing poset IS a thin small category (`Hom(q, p) = le(q, p)`), so
# contravariant presheaves restrict along refinements `q ≤ p` (= monotonicity!).
def poset_to_smallcat(P: ForcingPoset) -> FT.SmallCat:
  MkForcingPoset{Cond, le, refl, trans} = P
  FT.SmallCat{
    Cond,
    q => p => le(q, p),
    _ => _ => _ => _ => Unit,
    _ => _ => _ => Unit{},
    _ => _ => _ => _ => _ => Unit{},
    _ => _ => _ => _ => _ => _ => _ => Unit{},
    +p => refl(p),
    +r => +q => +p => hqp => hrq => trans(r, q, p, hrq, hqp),
    _ => _ => _ => _ => _ => _ => _ => _ => _ => Unit{},
    _ => _ => _ => Unit{},
    _ => _ => _ => Unit{},
    _ => _ => _ => _ => _ => _ => _ => Unit{}
  }

# Definitionally transparent template lift (`SmallCat.Obj(poset_cat(~P)) == Cond(P)`)
def poset_cat(~P: ForcingPoset) -> FT.SmallCat:
  FT.SmallCat{
    ForcingPoset.Cond(P),
    q => p => ForcingPoset.le(P, q, p),
    _ => _ => _ => _ => Unit,
    _ => _ => _ => Unit{},
    _ => _ => _ => _ => _ => Unit{},
    _ => _ => _ => _ => _ => _ => _ => Unit{},
    +p => ForcingPoset.le_refl(P, p),
    +r => +q => +p => hqp => hrq => ForcingPoset.le_trans(P, r, q, p, hrq, hqp),
    _ => _ => _ => _ => _ => _ => _ => _ => _ => Unit{},
    _ => _ => _ => Unit{},
    _ => _ => _ => Unit{},
    _ => _ => _ => _ => _ => _ => _ => Unit{}
  }

# THEOREM 3A (FORCING POSET YONEDA EMBEDDING):
# Every forcing poset embeds faithfully and fully into our constructive presheaf topos.
def poset_embeds_in_presheaves(~P: ForcingPoset) -> FT.YonedaEmbeddingCert<poset_to_smallcat(P)>:
  FT.thm_yoneda_embedding(~poset_to_smallcat(P))

# --- 3.2 Forcing Frames, Propositional Syntax `FProp` & Kripke-Cohen Semantics ---

type ForcingFrame is Type:
  MkForcingFrame{
    poset: ForcingPoset,
    val: ForcingPoset.Cond(poset) -> Nat -> Data,
    val_mono: @+p: ForcingPoset.Cond(poset) -> @+q: ForcingPoset.Cond(poset) ->
              @+i: Nat -> ForcingPoset.le(poset, q, p) -> val(p, i) -> val(q, i)
  }

def ForcingFrame.poset(F: ForcingFrame) -> ForcingPoset:
  MkForcingFrame{poset, _, _} = F; poset

def ForcingFrame.val(F: ForcingFrame, p: ForcingPoset.Cond(ForcingFrame.poset(F)), i: Nat) -> Data:
  MkForcingFrame{_, val, _} = F; val(p, i)

def ForcingFrame.val_mono(F: ForcingFrame, +p: ForcingPoset.Cond(ForcingFrame.poset(F)), +q: ForcingPoset.Cond(ForcingFrame.poset(F)), +i: Nat, hle: ForcingPoset.le(ForcingFrame.poset(F), q, p), hp: ForcingFrame.val(F, p, i)) -> ForcingFrame.val(F, q, i):
  MkForcingFrame{_, _, mono} = F; mono(p, q, i, hle, hp)

type FProp is Data:
  FAtom{idx: Nat}
  FBot{}
  FAnd{lhs: FProp, rhs: FProp}
  FOr{lhs: FProp, rhs: FProp}
  FImp{lhs: FProp, rhs: FProp}

def FNeg(a: FProp) -> FProp:
  FImp{a, FBot{}}

# Constructive Kripke-Cohen forcing relation `p ⊩ φ` (structural recursion on `phi` first)
def Forces.go(F: ForcingFrame, phi: FProp, p: ForcingPoset.Cond(ForcingFrame.poset(F))) -> Type:
  match phi:
    case FAtom{i}: ForcingFrame.val(F, p, i)
    case FBot{}: Empty
    case FAnd{a, b}: B.PAnd<&1, &1, Forces.go(F, a, p), Forces.go(F, b, p)>
    case FOr{a, b}: B.POr<&1, &1, Forces.go(F, a, p), Forces.go(F, b, p)>
    case FImp{a, b}:
      @+q: ForcingPoset.Cond(ForcingFrame.poset(F)) ->
      ForcingPoset.le(ForcingFrame.poset(F), q, p) ->
      Forces.go(F, a, q) -> Forces.go(F, b, q)

def Forces(F: ForcingFrame, p: ForcingPoset.Cond(ForcingFrame.poset(F)), phi: FProp) -> Type:
  Forces.go(F, phi, p)

# --- 3.3 Forcing Monotonicity & Intuitionistic Soundness ---

def forces_monotone.go(
  ~F: ForcingFrame,
  +phi: FProp,
  +p: ForcingPoset.Cond(ForcingFrame.poset(F)),
  +q: ForcingPoset.Cond(ForcingFrame.poset(F)),
  +hqp: ForcingPoset.le(ForcingFrame.poset(F), q, p),
  hp: Forces.go(F, phi, p)
) -> Forces.go(F, phi, q):
  match phi hp:
    case FAtom{+i} hp:
      ForcingFrame.val_mono(F, p, q, i, hqp, hp)
    case FBot{} hp:
      hp
    case FAnd{+a, +b} B.AndIntro{ha, hb}:
      B.AndIntro{forces_monotone.go(~F, a, p, q, hqp, ha), forces_monotone.go(~F, b, p, q, hqp, hb)}
    case FOr{+a, +b} B.OrL{ha}:
      B.OrL{forces_monotone.go(~F, a, p, q, hqp, ha)}
    case FOr{+a, +b} B.OrR{hb}:
      B.OrR{forces_monotone.go(~F, b, p, q, hqp, hb)}
    case FImp{+a, +b} himp:
      +r => hrq => hra => himp(r, ForcingPoset.le_trans(ForcingFrame.poset(F), r, q, p, hrq, hqp), hra)

# THEOREM 3B (FORCING MONOTONICITY / PERSISTENCE):
# If `p ⊩ φ` and `q ≤ p`, then `q ⊩ φ` (by structural induction on `φ`).
def forces_monotone(
  ~F: ForcingFrame,
  +p: ForcingPoset.Cond(ForcingFrame.poset(F)),
  +q: ForcingPoset.Cond(ForcingFrame.poset(F)),
  +hqp: ForcingPoset.le(ForcingFrame.poset(F), q, p),
  +phi: FProp,
  hp: Forces(F, p, phi)
) -> Forces(F, q, phi):
  forces_monotone.go(~F, phi, p, q, hqp, hp)

# THEOREM 3C (INTUITIONISTIC SOUNDNESS: MODUS PONENS, CONSISTENCY, NON-CONTRADICTION):
def forces_modus_ponens(
  ~F: ForcingFrame,
  +p: ForcingPoset.Cond(ForcingFrame.poset(F)),
  +a: FProp,
  +b: FProp,
  himp: Forces(F, p, FImp{a, b}),
  ha: Forces(F, p, a)
) -> Forces(F, p, b):
  himp(p, ForcingPoset.le_refl(ForcingFrame.poset(F), p), ha)

def forces_consistent_no_bot(
  ~F: ForcingFrame,
  +p: ForcingPoset.Cond(ForcingFrame.poset(F)),
  h: Forces(F, p, FBot{})
) -> Empty:
  h

def forces_no_contradiction(
  ~F: ForcingFrame,
  +p: ForcingPoset.Cond(ForcingFrame.poset(F)),
  +phi: FProp,
  h: B.PAnd<&1, &1, Forces(F, p, phi), Forces(F, p, FNeg(phi))>
) -> Empty:
  match h:
    case B.AndIntro{hp, hneg}: hneg(p, ForcingPoset.le_refl(ForcingFrame.poset(F), p), hp)

def forces_imp_refl(
  ~F: ForcingFrame,
  +p: ForcingPoset.Cond(ForcingFrame.poset(F)),
  +a: FProp
) -> Forces(F, p, FImp{a, a}):
  _ => _ => ha => ha

def forces_efq(
  ~F: ForcingFrame,
  +p: ForcingPoset.Cond(ForcingFrame.poset(F)),
  +a: FProp
) -> Forces(F, p, FImp{FBot{}, a}):
  +q => _ => e => B.Empty.elim(Forces(F, q, a), e)

def forces_k_axiom(
  ~F: ForcingFrame,
  +p: ForcingPoset.Cond(ForcingFrame.poset(F)),
  +a: FProp,
  +b: FProp
) -> Forces(F, p, FImp{a, FImp{b, a}}):
  +q => _ => ha => +r => +hrq => _ => forces_monotone(~F, q, r, hrq, a, ha)

# --- 3.4 Double-Negation (Cohen-Style Boolean) Forcing `BForces` & `bforces_lem` ---

type ExistsExt<-F: ForcingFrame, -q: ForcingPoset.Cond(ForcingFrame.poset(F)), -phi: FProp> is Type:
  MkExistsExt{
    r: ForcingPoset.Cond(ForcingFrame.poset(F)),
    hle: ForcingPoset.le(ForcingFrame.poset(F), r, q),
    holds: Forces(F, r, phi)
  }

# Cohen Boolean forcing: `p ⊩* φ  :=  ∀ q ≤ p, ¬¬ (∃ r ≤ q, r ⊩ φ)`
def BForces(F: ForcingFrame, p: ForcingPoset.Cond(ForcingFrame.poset(F)), phi: FProp) -> Type:
  @+q: ForcingPoset.Cond(ForcingFrame.poset(F)) ->
  ForcingPoset.le(ForcingFrame.poset(F), q, p) ->
  dni(ExistsExt<F, q, phi>)

def bforces_lem.go(
  ~F: ForcingFrame,
  +q: ForcingPoset.Cond(ForcingFrame.poset(F)),
  +phi: FProp,
  pair: (ExistsExt<F, q, FOr{phi, FNeg(phi)}> -> Empty) & (ExistsExt<F, q, FOr{phi, FNeg(phi)}> -> Empty)
) -> Empty:
  (k1, k2) = pair
  k1(MkExistsExt{q, ForcingPoset.le_refl(ForcingFrame.poset(F), q), B.OrR{+r => hrq => hphi => k2(MkExistsExt{r, hrq, B.OrL{hphi}})}})

# THEOREM 3D (COHEN BOOLEAN FORCING OF EXCLUDED MIDDLE AT ZERO AXIOMS):
# EVERY forcing condition `p` in EVERY frame `F` classically forces `φ ∨ ¬φ`
# in the double-negation dense-extension semantics (`p ⊩* (φ ∨ ¬φ)`).
def bforces_lem(
  ~F: ForcingFrame,
  +p: ForcingPoset.Cond(ForcingFrame.poset(F)),
  +phi: FProp
) -> BForces(F, p, FOr{phi, FNeg(phi)}):
  +q => _ => rk =>
    bforces_lem.go(~F, q, phi, RB.rep_use2(ExistsExt<F, q, FOr{phi, FNeg(phi)}> -> Empty, rk))

def bforces_monotone(
  ~F: ForcingFrame,
  +p: ForcingPoset.Cond(ForcingFrame.poset(F)),
  +q: ForcingPoset.Cond(ForcingFrame.poset(F)),
  hqp: ForcingPoset.le(ForcingFrame.poset(F), q, p),
  +phi: FProp,
  hb: BForces(F, p, phi)
) -> BForces(F, q, phi):
  +r => hrq => hb(r, ForcingPoset.le_trans(ForcingFrame.poset(F), r, q, p, hrq, hqp))

def forces_to_bforces(
  ~F: ForcingFrame,
  +p: ForcingPoset.Cond(ForcingFrame.poset(F)),
  +phi: FProp,
  hp: Forces(F, p, phi)
) -> BForces(F, p, phi):
  +q => +hqp => rk =>
    RB.rep_use1(ExistsExt<F, q, phi> -> Empty, rk)(
      MkExistsExt{q, ForcingPoset.le_refl(ForcingFrame.poset(F), q), forces_monotone(~F, p, q, hqp, phi, hp)}
    )

def exists_ext_bot_elim(-F: ForcingFrame, -q: ForcingPoset.Cond(ForcingFrame.poset(F)), ex: ExistsExt<F, q, FBot{}>) -> Empty:
  match ex:
    case MkExistsExt{_, _, e}: e

def rep_ex_bot.go(-F: ForcingFrame, -q: ForcingPoset.Cond(ForcingFrame.poset(F)), n: Nat) ->
  RB.Copies(ExistsExt<F, q, FBot{}> -> Empty, n):
  match n:
    case 0n: Unit{}
    case 1n+k: (ex => exists_ext_bot_elim(F, q, ex), rep_ex_bot.go(F, q, k))

def rep_ex_bot(-F: ForcingFrame, -q: ForcingPoset.Cond(ForcingFrame.poset(F))) ->
  RB.Rep(ExistsExt<F, q, FBot{}> -> Empty):
  n => rep_ex_bot.go(F, q, n)

def bforces_bot_false(
  ~F: ForcingFrame,
  +p: ForcingPoset.Cond(ForcingFrame.poset(F)),
  hb: BForces(F, p, FBot{})
) -> Empty:
  hb(p, ForcingPoset.le_refl(ForcingFrame.poset(F), p), rep_ex_bot(F, p))

# --- 3.5 Concrete 2-Branch Cohen Splitting Poset & Coexisting Independent Worlds ---

type SplitCond is Data:
  Root{}
  Left{}
  Right{}

def split_le(q: SplitCond, p: SplitCond) -> Data:
  match q p:
    case Root{} Root{}: Unit
    case Left{} Root{}: Unit
    case Left{} Left{}: Unit
    case Right{} Root{}: Unit
    case Right{} Right{}: Unit
    case _ _: Empty

def split_le_refl(+p: SplitCond) -> split_le(p, p):
  match p:
    case Root{}: Unit{}
    case Left{}: Unit{}
    case Right{}: Unit{}

def split_le_trans(+r: SplitCond, +q: SplitCond, +p: SplitCond, hrq: split_le(r, q), hqp: split_le(q, p)) -> split_le(r, p):
  match r q p hrq hqp:
    case Root{} Root{} Root{} _ _: Unit{}
    case Root{} Root{} Left{} _ e: e
    case Root{} Root{} Right{} _ e: e
    case Root{} Left{} _ e _: B.Empty.elim(split_le(Root{}, p), e)
    case Root{} Right{} _ e _: B.Empty.elim(split_le(Root{}, p), e)
    case Left{} Root{} Root{} _ _: Unit{}
    case Left{} Root{} Left{} _ e: B.Empty.elim(Unit, e)
    case Left{} Root{} Right{} _ e: e
    case Left{} Left{} Root{} _ _: Unit{}
    case Left{} Left{} Left{} _ _: Unit{}
    case Left{} Left{} Right{} _ e: e
    case Left{} Right{} _ e _: B.Empty.elim(split_le(Left{}, p), e)
    case Right{} Root{} Root{} _ _: Unit{}
    case Right{} Root{} Left{} _ e: e
    case Right{} Root{} Right{} _ e: B.Empty.elim(Unit, e)
    case Right{} Left{} _ e _: B.Empty.elim(split_le(Right{}, p), e)
    case Right{} Right{} Root{} _ _: Unit{}
    case Right{} Right{} Left{} _ e: e
    case Right{} Right{} Right{} _ _: Unit{}

def SplitPoset() -> ForcingPoset:
  MkForcingPoset{
    SplitCond,
    q => p => split_le(q, p),
    +p => split_le_refl(p),
    +r => +q => +p => hrq => hqp => split_le_trans(r, q, p, hrq, hqp)
  }

def split_left_right_incompatible(+r: SplitCond, hl: split_le(r, Left{}), hr: split_le(r, Right{})) -> Empty:
  match r hl hr:
    case Root{} hl _: hl
    case Left{} _ hr: hr
    case Right{} hl _: hl

def split_is_left(c: SplitCond) -> Type:
  match c:
    case Left{}: Unit
    case Root{}: Empty
    case Right{}: Empty

def split_left_ne_right(h: {Left{} == Right{} : SplitCond}) -> Empty:
  %h : split_is_left(_)
  Unit{}

# Atomic valuation: `G = FAtom(0n)` is forced TRUE at `Left`, UNDECIDED at `Root`, FALSE at `Right`
def split_val(p: SplitCond, i: Nat) -> Data:
  match p i:
    case Left{} 0n: Unit
    case _ _: Empty

def split_val_mono(+p: SplitCond, +q: SplitCond, +i: Nat, hle: split_le(q, p), hp: split_val(p, i)) -> split_val(q, i):
  match p q i hle hp:
    case Left{} Left{} 0n _ _: Unit{}
    case Left{} Root{} 0n hle _: hle
    case Left{} Right{} 0n hle _: hle
    case Root{} _ 0n _ hp: B.Empty.elim(split_val(q, 0n), hp)
    case Right{} _ 0n _ hp: B.Empty.elim(split_val(q, 0n), hp)
    case Left{} _ 1n+k _ hp: B.Empty.elim(split_val(q, 1n+k), hp)
    case Root{} _ 1n+k _ hp: B.Empty.elim(split_val(q, 1n+k), hp)
    case Right{} _ 1n+k _ hp: B.Empty.elim(split_val(q, 1n+k), hp)

def SplitFrame() -> ForcingFrame:
  MkForcingFrame{
    SplitPoset(),
    p => i => split_val(p, i),
    +p => +q => +i => hle => hp => split_val_mono(p, q, i, hle, hp)
  }

def G_prop() -> FProp:
  FAtom{0n}

# Property 1: `Left ⊩ G`
def left_forces_G() -> Forces(SplitFrame(), Left{}, G_prop()):
  Unit{}

# Property 2: `Right ⊩ ¬G`
def right_forces_not_G.at(+q: SplitCond, hle: split_le(q, Right{}), hv: split_val(q, 0n)) -> Empty:
  match q hle hv:
    case Root{} hle _: hle
    case Left{} hle _: hle
    case Right{} _ hv: hv

def right_forces_not_G() -> Forces(SplitFrame(), Right{}, FNeg(G_prop())):
  +q => hle => hv => right_forces_not_G.at(q, hle, hv)

# Property 3: Genuine Independence over `Root`: `¬(Root ⊩ G) ∧ ¬(Root ⊩ ¬G)`
def root_not_forces_G() -> B.Not(Forces(SplitFrame(), Root{}, G_prop())):
  h => h

def root_not_forces_not_G() -> B.Not(Forces(SplitFrame(), Root{}, FNeg(G_prop()))):
  h => h(Left{}, Unit{}, Unit{})

def root_neither_forces_G_nor_not_G() ->
  B.PAnd<&1, &1, B.Not(Forces(SplitFrame(), Root{}, G_prop())), B.Not(Forces(SplitFrame(), Root{}, FNeg(G_prop())))>:
  B.AndIntro{root_not_forces_G(), root_not_forces_not_G()}

# Property 4: Non-Equivalence of `Left` and `Right` Worlds
def left_not_equiv_right_forcing(
  h: @+phi: FProp -> Forces(SplitFrame(), Left{}, phi) -> Forces(SplitFrame(), Right{}, phi)
) -> Empty:
  h(G_prop(), left_forces_G())

def right_not_equiv_left_forcing(
  h: @+phi: FProp -> Forces(SplitFrame(), Right{}, phi) -> Forces(SplitFrame(), Left{}, phi)
) -> Empty:
  h(FNeg(G_prop()), right_forces_not_G())(Left{}, Unit{}, Unit{})

type NonEquivWorldsCert is Type:
  MkNonEquivWorldsCert{
    left_ne_right: B.Not({Left{} == Right{} : SplitCond}),
    no_common_extension: @+r: SplitCond -> split_le(r, Left{}) -> split_le(r, Right{}) -> Empty,
    no_forcing_map_left_to_right:
      B.Not(@+phi: FProp -> Forces(SplitFrame(), Left{}, phi) -> Forces(SplitFrame(), Right{}, phi)),
    no_forcing_map_right_to_left:
      B.Not(@+phi: FProp -> Forces(SplitFrame(), Right{}, phi) -> Forces(SplitFrame(), Left{}, phi)),
    no_split_world_forces_both_G_and_not_G:
      @+w: SplitCond -> B.Not(B.PAnd<&1, &1, Forces(SplitFrame(), w, G_prop()), Forces(SplitFrame(), w, FNeg(G_prop()))>)
  }

def left_and_right_worlds_non_equivalent() -> NonEquivWorldsCert:
  MkNonEquivWorldsCert{
    h => split_left_ne_right(h),
    +r => hl => hr => split_left_right_incompatible(r, hl, hr),
    h => left_not_equiv_right_forcing(h),
    h => right_not_equiv_left_forcing(h),
    +w => pair => forces_no_contradiction(~SplitFrame(), w, G_prop(), pair)
  }

# Concrete Dense Decision at `Root`: every extension of `Root` refines to one deciding `G` or `¬G`
def split_root_dense_decides_G(+q: SplitCond, hle: split_le(q, Root{})) ->
  ExistsExt<SplitFrame(), q, FOr{G_prop(), FNeg(G_prop())}>:
  match q:
    case Root{}: MkExistsExt{Left{}, Unit{}, B.OrL{left_forces_G()}}
    case Left{}: MkExistsExt{Left{}, Unit{}, B.OrL{left_forces_G()}}
    case Right{}: MkExistsExt{Right{}, Unit{}, B.OrR{right_forces_not_G()}}

def split_root_bforces_lem_G() -> BForces(SplitFrame(), Root{}, FOr{G_prop(), FNeg(G_prop())}):
  bforces_lem(~SplitFrame(), Root{}, G_prop())

# Package Theorem: Incompatible Extensions Coexisting Inside One Constructive Universe
type CoexistingForcingWorldsCert is Type:
  MkCoexistingForcingWorldsCert{
    left_forces_G: Forces(SplitFrame(), Left{}, G_prop()),
    right_forces_not_G: Forces(SplitFrame(), Right{}, FNeg(G_prop())),
    root_independent:
      B.PAnd<&1, &1, B.Not(Forces(SplitFrame(), Root{}, G_prop())), B.Not(Forces(SplitFrame(), Root{}, FNeg(G_prop())))>,
    worlds_non_equivalent: NonEquivWorldsCert,
    root_dense_decides: @+q: SplitCond -> split_le(q, Root{}) -> ExistsExt<SplitFrame(), q, FOr{G_prop(), FNeg(G_prop())}>,
    root_bforces_lem: BForces(SplitFrame(), Root{}, FOr{G_prop(), FNeg(G_prop())}),
    split_poset_yoneda: FT.YonedaEmbeddingCert<poset_to_smallcat(SplitPoset())>
  }

def split_poset_embeds_in_presheaves() -> FT.YonedaEmbeddingCert<poset_to_smallcat(SplitPoset())>:
  poset_embeds_in_presheaves(~SplitPoset())

def coexisting_independent_forcing_worlds() -> CoexistingForcingWorldsCert:
  MkCoexistingForcingWorldsCert{
    left_forces_G(),
    right_forces_not_G(),
    root_neither_forces_G_nor_not_G(),
    left_and_right_worlds_non_equivalent(),
    +q => hle => split_root_dense_decides_G(q, hle),
    split_root_bforces_lem_G(),
    split_poset_embeds_in_presheaves()
  }


# --- 3.6 Atomic Forcing Presheaves & SplitPoset as a Syntactic RuleSystem ---

# Every atomic forcing valuation `p ↦ val(p, i)` IS a genuine contravariant
# subterminal presheaf `FT.Presheaf<poset_cat(~poset(F))>`!
def atomic_forcing_presheaf(~F: ForcingFrame, +i: Nat) -> FT.Presheaf<poset_cat(~ForcingFrame.poset(F))>:
  FT.Presheaf{
    p => ForcingFrame.val(F, p, i),
    _ => _ => _ => Unit,
    _ => _ => Unit{},
    _ => _ => _ => _ => Unit{},
    _ => _ => _ => _ => _ => _ => Unit{},
    +q => +p => hqp => hp => ForcingFrame.val_mono(F, p, q, i, hqp, hp),
    _ => _ => _ => _ => _ => _ => Unit{},
    _ => _ => _ => _ => _ => _ => Unit{},
    _ => _ => Unit{},
    _ => _ => _ => _ => _ => _ => Unit{}
  }

def split_G_presheaf() -> FT.Presheaf<poset_cat(~SplitPoset())>:
  atomic_forcing_presheaf(~SplitFrame(), 0n)

def split_G_yoneda_lemma_left() ->
  FT.YonedaLemmaIso<poset_cat(~SplitPoset()), split_G_presheaf(), Left{}>:
  FT.yoneda_lemma_iso(~poset_cat(~SplitPoset()), ~split_G_presheaf(), Left{})

# Bridge between Part 1 and Part 3: `SplitPoset` as a `RuleSystem` (`top = Root`)
# with TWO distinct, non-equivalent `RuleTranslation`s into `BoolRuleSystem`!
def SplitRuleSystem() -> RuleSystem:
  MkRuleSystem{
    SplitCond,
    a => b => split_le(a, b),
    _ => _ => _ => _ => Unit,
    _ => _ => _ => Unit{},
    _ => _ => _ => _ => _ => Unit{},
    _ => _ => _ => _ => _ => _ => _ => Unit{},
    Root{},
    +a => split_le_refl(a),
    +a => +b => +c => gbc => fab => split_le_trans(a, b, c, fab, gbc),
    _ => _ => _ => _ => _ => _ => _ => _ => _ => Unit{},
    _ => _ => _ => Unit{},
    _ => _ => _ => Unit{},
    _ => _ => _ => _ => _ => _ => _ => Unit{}
  }

def split_rules_embeds_in_presheaves() -> FT.YonedaEmbeddingCert<rule_system_to_smallcat(SplitRuleSystem())>:
  rule_system_embeds_in_presheaves(~SplitRuleSystem())

def split_to_bool_left_form(c: SplitCond) -> Bool:
  match c:
    case Root{}: True{}
    case Left{}: True{}
    case Right{}: False{}

def split_to_bool_left_derives(+a: SplitCond, +b: SplitCond, d: split_le(a, b)) ->
  bool_entails(split_to_bool_left_form(a), split_to_bool_left_form(b)):
  match a b d:
    case Root{} Root{} _: Unit{}
    case Root{} Left{} e: B.Empty.elim(Unit, e)
    case Root{} Right{} e: e
    case Left{} Root{} _: Unit{}
    case Left{} Left{} _: Unit{}
    case Left{} Right{} e: e
    case Right{} Root{} _: Unit{}
    case Right{} Left{} _: Unit{}
    case Right{} Right{} _: Unit{}

def split_to_bool_left_translation() -> RuleTranslation<SplitRuleSystem(), BoolRuleSystem()>:
  MkRuleTranslation{
    c => split_to_bool_left_form(c),
    {==},
    +a => +b => d => split_to_bool_left_derives(a, b, d),
    _ => _ => _ => _ => _ => Unit{},
    _ => Unit{},
    _ => _ => _ => _ => _ => Unit{}
  }

def split_to_bool_right_form(c: SplitCond) -> Bool:
  match c:
    case Root{}: True{}
    case Left{}: False{}
    case Right{}: True{}

def split_to_bool_right_derives(+a: SplitCond, +b: SplitCond, d: split_le(a, b)) ->
  bool_entails(split_to_bool_right_form(a), split_to_bool_right_form(b)):
  match a b d:
    case Root{} Root{} _: Unit{}
    case Root{} Left{} e: e
    case Root{} Right{} e: B.Empty.elim(Unit, e)
    case Left{} Root{} _: Unit{}
    case Left{} Left{} _: Unit{}
    case Left{} Right{} _: Unit{}
    case Right{} Root{} _: Unit{}
    case Right{} Left{} e: e
    case Right{} Right{} _: Unit{}

def split_to_bool_right_translation() -> RuleTranslation<SplitRuleSystem(), BoolRuleSystem()>:
  MkRuleTranslation{
    c => split_to_bool_right_form(c),
    {==},
    +a => +b => d => split_to_bool_right_derives(a, b, d),
    _ => _ => _ => _ => _ => Unit{},
    _ => Unit{},
    _ => _ => _ => _ => _ => Unit{}
  }

def split_to_bool_left_preserves_root_axiom() ->
  AxiomAsZeroPremiseRule<BoolRuleSystem(), RuleTranslation.map_form(SplitRuleSystem(), BoolRuleSystem(), split_to_bool_left_translation(), Root{})>:
  rule_translation_preserves_axioms(SplitRuleSystem(), BoolRuleSystem(), split_to_bool_left_translation(), Root{}, axiom_top_rule(SplitRuleSystem()))

def split_to_bool_right_preserves_root_axiom() ->
  AxiomAsZeroPremiseRule<BoolRuleSystem(), RuleTranslation.map_form(SplitRuleSystem(), BoolRuleSystem(), split_to_bool_right_translation(), Root{})>:
  rule_translation_preserves_axioms(SplitRuleSystem(), BoolRuleSystem(), split_to_bool_right_translation(), Root{}, axiom_top_rule(SplitRuleSystem()))


# ----------------------------------------------------------------------------
# 4. Master Certificate (`SyntacticForcingCert`) & Zero-Axiom Witness
# ----------------------------------------------------------------------------

type SyntacticForcingCert is Type:
  MkSyntacticForcingCert{
    # Part 1: Lawvere Syntactic Categories, 0-Premise Axioms & Yoneda Embeddings
    rule_system_to_cat: RuleSystem -> FT.SmallCat,
    axiom_top: @R: RuleSystem -> AxiomAsZeroPremiseRule<R, RuleSystem.top(R)>,
    axiom_modus_ponens: @R: RuleSystem -> @+A: RuleSystem.Form(R) -> @+B: RuleSystem.Form(R) ->
      AxiomAsZeroPremiseRule<R, A> -> RuleSystem.Derives(R, A, B) -> AxiomAsZeroPremiseRule<R, B>,
    translation_preserves_axioms: @R1: RuleSystem -> @-R2: RuleSystem ->
      @T: RuleTranslation<R1, R2> -> @+Ax: RuleSystem.Form(R1) ->
      AxiomAsZeroPremiseRule<R1, Ax> ->
      AxiomAsZeroPremiseRule<R2, RuleTranslation.map_form(R1, R2, T, Ax)>,
    bool_rules_yoneda: FT.YonedaEmbeddingCert<rule_system_to_smallcat(BoolRuleSystem())>,
    bool_rules_nondegenerate:
      B.PAnd<&2, &1, AxiomAsZeroPremiseRule<BoolRuleSystem(), True{}>, B.Not(AxiomAsZeroPremiseRule<BoolRuleSystem(), False{}>)>,
    split_rules_yoneda: FT.YonedaEmbeddingCert<rule_system_to_smallcat(SplitRuleSystem())>,
    split_to_bool_left_ax:
      AxiomAsZeroPremiseRule<BoolRuleSystem(), RuleTranslation.map_form(SplitRuleSystem(), BoolRuleSystem(), split_to_bool_left_translation(), Root{})>,
    split_to_bool_right_ax:
      AxiomAsZeroPremiseRule<BoolRuleSystem(), RuleTranslation.map_form(SplitRuleSystem(), BoolRuleSystem(), split_to_bool_right_translation(), Root{})>,
    # Part 2: Internal Lawvere-Tierney Double-Negation Topology & Classical Subworld
    lt_inflationary: @-P: Type -> P -> dn(P),
    lt_idempotent: @-P: Type -> dn(dn(P)) -> dn(P),
    lt_idempotent_iff: @-P: Type -> FT.Iff<dn(dn(P)), dn(P)>,
    lt_preserves_and: @-P: Type -> @-Q: Type -> IntIff<dn(B.PAnd<&1, &1, P, Q>), B.PAnd<&1, &1, dn(P), dn(Q)>>,
    lt_preserves_and_fro: @-P: Type -> @-Q: Type -> B.PAnd<&1, &1, dn(P), dn(Q)> -> dn(B.PAnd<&1, &1, P, Q>),
    lt_preserves_and_with: @-P: Type -> @-Q: Type -> dn(B.PAnd<&1, &1, P, Q>) -> PWith(dn(P), dn(Q)),
    lt_monotone: @-P: Type -> @-Q: Type -> (P -> Q) -> dn(P) -> dn(Q),
    j_dn_hom_idempotent: FT.Hom11.eq(FT.PropSetoid(), FT.PropSetoid(), j_dn_comp(), j_dn()),
    dn_lem: @-P: Type -> dni(B.POr<&1, &1, P, B.Not(P)>),
    dn_peirce: @-P: Type -> @-Q: Type -> dni(((P -> Q) -> P) -> P),
    classical_peirce_sheaf: @-P: Type -> @-Q: Type -> IsIntClassicalProp(P) -> ((P -> Q) -> P) -> P,
    dn_is_classical: @-P: Type -> IsClassicalProp(dn(P)),
    dni_is_classical: @-P: Type -> IsClassicalProp(dni(P)),
    not_classical: @-P: Type -> IsClassicalProp(B.Not(P)),
    imp_classical: @-P: Type -> @-Q: Type -> IsClassicalProp(Q) -> IsClassicalProp(P -> Q),
    classical_neg_elim_law: @-P: Type -> IsClassicalProp(P) -> dn(P) -> P,
    classical_contraposition_law: @-P: Type -> @-Q: Type -> IsClassicalProp(Q) -> (B.Not(Q) -> B.Not(P)) -> P -> Q,
    classical_de_morgan_law: @-P: Type -> @-Q: Type ->
      IsClassicalProp(P) -> IsClassicalProp(Q) ->
      B.Not(B.PAnd<&1, &1, B.Not(P), B.Not(Q)>) -> dni(B.POr<&1, &1, P, Q>),
    dn_true: dn(Unit),
    dn_false: B.Not(dn(Empty)),
    dni_true: dni(Unit),
    dni_false: B.Not(dni(Empty)),
    # Part 3: Constructive Kripke-Cohen Poset Forcing & Coexisting Worlds
    poset_to_cat: ForcingPoset -> FT.SmallCat,
    split_monotone: @+p: SplitCond -> @+q: SplitCond -> @+hqp: split_le(q, p) -> @+phi: FProp ->
      Forces(SplitFrame(), p, phi) -> Forces(SplitFrame(), q, phi),
    split_modus_ponens: @+p: SplitCond -> @+a: FProp -> @+b: FProp ->
      Forces(SplitFrame(), p, FImp{a, b}) -> Forces(SplitFrame(), p, a) -> Forces(SplitFrame(), p, b),
    split_no_bot: @+p: SplitCond -> B.Not(Forces(SplitFrame(), p, FBot{})),
    split_no_contradiction: @+p: SplitCond -> @+phi: FProp ->
      B.Not(B.PAnd<&1, &1, Forces(SplitFrame(), p, phi), Forces(SplitFrame(), p, FNeg(phi))>),
    split_bforces_lem_all: @+p: SplitCond -> @+phi: FProp ->
      BForces(SplitFrame(), p, FOr{phi, FNeg(phi)}),
    split_bforces_no_bot: @+p: SplitCond -> B.Not(BForces(SplitFrame(), p, FBot{})),
    coexisting_worlds: CoexistingForcingWorldsCert,
    split_G_yoneda_left: FT.YonedaLemmaIso<poset_cat(~SplitPoset()), split_G_presheaf(), Left{}>
  }

# MASTER ZERO-AXIOM WITNESS
def ton_syntactic_forcing() -> SyntacticForcingCert:
  MkSyntacticForcingCert{
    R => rule_system_to_smallcat(R),
    R => axiom_top_rule(R),
    R => +A => +B => ax => d => axiom_cut_modus_ponens(R, A, B, ax, d),
    R1 => R2 => T => +Ax => ax => rule_translation_preserves_axioms(R1, R2, T, Ax, ax),
    bool_rules_embeds_in_presheaves(),
    B.AndIntro{bool_rules_true_is_axiom(), bool_rules_false_not_axiom()},
    split_rules_embeds_in_presheaves(),
    split_to_bool_left_preserves_root_axiom(),
    split_to_bool_right_preserves_root_axiom(),
    P => p => lt_dn_inflationary(P, p),
    P => ddd => lt_dn_idempotent(P, ddd),
    P => lt_dn_idempotent_iff(P),
    P => Q => lt_dn_preserves_and(P, Q),
    P => Q => h => lt_dn_preserves_and_fro(P, Q, h),
    P => Q => dpq => lt_dn_preserves_and_to_with(P, Q, dpq),
    P => Q => f => dp => lt_dn_monotone(P, Q, f, dp),
    thm_j_dn_idempotent_hom(),
    P => dn_lem_always_holds(P),
    P => Q => dn_peirce_always_holds(P, Q),
    P => Q => hp => f => classical_peirce(P, Q, hp, f),
    P => dn_prop_is_classical(P),
    P => dni_prop_is_classical(P),
    P => not_is_classical(P),
    P => Q => hq => imp_is_classical(P, Q, hq),
    P => hc => dp => classical_neg_elim(P, hc, dp),
    P => Q => hq => h => p => classical_contraposition(P, Q, hq, h, p),
    P => Q => hp => hq => h => classical_de_morgan(P, Q, hp, hq, h),
    dn_unit_true(),
    de => dn_empty_false(de),
    dni_unit_true(),
    de => dni_empty_false(de),
    P => poset_to_smallcat(P),
    +p => +q => +hqp => +phi => hp => forces_monotone(~SplitFrame(), p, q, hqp, phi, hp),
    +p => +a => +b => himp => ha => forces_modus_ponens(~SplitFrame(), p, a, b, himp, ha),
    +p => h => forces_consistent_no_bot(~SplitFrame(), p, h),
    +p => +phi => h => forces_no_contradiction(~SplitFrame(), p, phi, h),
    +p => +phi => bforces_lem(~SplitFrame(), p, phi),
    +p => hb => bforces_bot_false(~SplitFrame(), p, hb),
    coexisting_independent_forcing_worlds(),
    split_G_yoneda_lemma_left()
  }
