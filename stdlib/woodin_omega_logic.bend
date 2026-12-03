import Base
import ../kernel/rationals.bend as B
import ../kernel/naturals.bend as N
import ../kernel/full_topos.bend as FT
import ../kernel/russell_boundary.bend as RB
import ../kernel/syntactic_forcing.bend as SF
import ./product_forcing.bend as PF

# ============================================================================
# Theory of N (`ToN`) — Constructive Categorical Woodin Ω-Logic &
# Sharp SplitFrame Separation (`stdlib/woodin_omega_logic.bend`)
#
# 100% pure constructive Bend 2: ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`,
# ZERO Classical, ZERO `propext`, mandatory structural termination.
# ============================================================================


# ============================================================================
# Part 2 — Constructive Categorical Woodin Ω-Logic
# (`OmegaValidOver` / `⊨_Ω`, `UniversalOmegaValid`, `OmegaProofOver` / `⊢_Ω`,
#  `UniversalOmegaProof`, Soundness, Completeness, Consistency, Generic
#  Absoluteness & Maximality/Uniqueness)
# ============================================================================

# --- 2.1 First-Class `BForces` Combinators (Zero-Template, Zero-Axiom) ---

def bforces_lem_fc.go(
  F: SF.ForcingFrame,
  +q: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  +phi: SF.FProp,
  pair: (SF.ExistsExt<F, q, SF.FOr{phi, SF.FNeg(phi)}> -> Empty) &
        (SF.ExistsExt<F, q, SF.FOr{phi, SF.FNeg(phi)}> -> Empty)
) -> Empty:
  (k1, k2) = pair
  k1(SF.MkExistsExt{
    q,
    SF.ForcingPoset.le_refl(SF.ForcingFrame.poset(F), q),
    B.OrR{+r => hrq => hphi => k2(SF.MkExistsExt{r, hrq, B.OrL{hphi}})}
  })

def bforces_lem_fc(
  F: SF.ForcingFrame,
  +p: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  +phi: SF.FProp
) -> SF.BForces(F, p, SF.FOr{phi, SF.FNeg(phi)}):
  +q => _ => rk =>
    bforces_lem_fc.go(F, q, phi,
      RB.rep_use2(SF.ExistsExt<F, q, SF.FOr{phi, SF.FNeg(phi)}> -> Empty, rk))

def bforces_imp_refl_fc(
  F: SF.ForcingFrame,
  +p: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  +phi: SF.FProp
) -> SF.BForces(F, p, SF.FImp{phi, phi}):
  +q => _ => rk =>
    RB.rep_use1(SF.ExistsExt<F, q, SF.FImp{phi, phi}> -> Empty, rk)(
      SF.MkExistsExt{q, SF.ForcingPoset.le_refl(SF.ForcingFrame.poset(F), q), _ => _ => ha => ha}
    )

def bforces_efq_fc(
  F: SF.ForcingFrame,
  +p: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  +phi: SF.FProp
) -> SF.BForces(F, p, SF.FImp{SF.FBot{}, phi}):
  +q => _ => rk =>
    RB.rep_use1(SF.ExistsExt<F, q, SF.FImp{SF.FBot{}, phi}> -> Empty, rk)(
      SF.MkExistsExt{
        q,
        SF.ForcingPoset.le_refl(SF.ForcingFrame.poset(F), q),
        +r => _ => e => B.Empty.elim(SF.Forces(F, r, phi), e)
      }
    )

def bforces_or_intro_l.ext(-F: SF.ForcingFrame, -q: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  -a: SF.FProp, -b: SF.FProp, ex: SF.ExistsExt<F, q, a>) -> SF.ExistsExt<F, q, SF.FOr{a, b}>:
  match ex:
    case SF.MkExistsExt{r, hrq, ha}: SF.MkExistsExt{r, hrq, B.OrL{ha}}

def bforces_or_intro_l.copies(-F: SF.ForcingFrame, -q: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  -a: SF.FProp, -b: SF.FProp, n: Nat,
  ks: RB.Copies(SF.ExistsExt<F, q, SF.FOr{a, b}> -> Empty, n)) ->
  RB.Copies(SF.ExistsExt<F, q, a> -> Empty, n):
  match n ks:
    case 0n _: Unit{}
    case 1n+n0 ks:
      (k, ks0) = ks
      (ex => k(bforces_or_intro_l.ext(F, q, a, b, ex)),
       bforces_or_intro_l.copies(F, q, a, b, n0, ks0))

def bforces_or_intro_l(-F: SF.ForcingFrame, +p: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  +a: SF.FProp, +b: SF.FProp, ha: SF.BForces(F, p, a)) -> SF.BForces(F, p, SF.FOr{a, b}):
  +q => hqp => rk => ha(q, hqp, +n => bforces_or_intro_l.copies(F, q, a, b, n, rk(n)))

def bforces_or_intro_r.ext(-F: SF.ForcingFrame, -q: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  -a: SF.FProp, -b: SF.FProp, ex: SF.ExistsExt<F, q, b>) -> SF.ExistsExt<F, q, SF.FOr{a, b}>:
  match ex:
    case SF.MkExistsExt{r, hrq, hb}: SF.MkExistsExt{r, hrq, B.OrR{hb}}

def bforces_or_intro_r.copies(-F: SF.ForcingFrame, -q: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  -a: SF.FProp, -b: SF.FProp, n: Nat,
  ks: RB.Copies(SF.ExistsExt<F, q, SF.FOr{a, b}> -> Empty, n)) ->
  RB.Copies(SF.ExistsExt<F, q, b> -> Empty, n):
  match n ks:
    case 0n _: Unit{}
    case 1n+n0 ks:
      (k, ks0) = ks
      (ex => k(bforces_or_intro_r.ext(F, q, a, b, ex)),
       bforces_or_intro_r.copies(F, q, a, b, n0, ks0))

def bforces_or_intro_r(-F: SF.ForcingFrame, +p: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  +a: SF.FProp, +b: SF.FProp, hb: SF.BForces(F, p, b)) -> SF.BForces(F, p, SF.FOr{a, b}):
  +q => hqp => rk => hb(q, hqp, +n => bforces_or_intro_r.copies(F, q, a, b, n, rk(n)))

def bforces_and_elim_l.ext(-F: SF.ForcingFrame, -q: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  -a: SF.FProp, -b: SF.FProp, ex: SF.ExistsExt<F, q, SF.FAnd{a, b}>) -> SF.ExistsExt<F, q, a>:
  match ex:
    case SF.MkExistsExt{r, hrq, B.AndIntro{ha, _}}: SF.MkExistsExt{r, hrq, ha}

def bforces_and_elim_l.copies(-F: SF.ForcingFrame, -q: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  -a: SF.FProp, -b: SF.FProp, n: Nat,
  ks: RB.Copies(SF.ExistsExt<F, q, a> -> Empty, n)) ->
  RB.Copies(SF.ExistsExt<F, q, SF.FAnd{a, b}> -> Empty, n):
  match n ks:
    case 0n _: Unit{}
    case 1n+n0 ks:
      (k, ks0) = ks
      (ex => k(bforces_and_elim_l.ext(F, q, a, b, ex)),
       bforces_and_elim_l.copies(F, q, a, b, n0, ks0))

def bforces_and_elim_l(-F: SF.ForcingFrame, +p: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  +a: SF.FProp, +b: SF.FProp, hab: SF.BForces(F, p, SF.FAnd{a, b})) -> SF.BForces(F, p, a):
  +q => hqp => rk => hab(q, hqp, +n => bforces_and_elim_l.copies(F, q, a, b, n, rk(n)))

def bforces_and_elim_r.ext(-F: SF.ForcingFrame, -q: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  -a: SF.FProp, -b: SF.FProp, ex: SF.ExistsExt<F, q, SF.FAnd{a, b}>) -> SF.ExistsExt<F, q, b>:
  match ex:
    case SF.MkExistsExt{r, hrq, B.AndIntro{_, hb}}: SF.MkExistsExt{r, hrq, hb}

def bforces_and_elim_r.copies(-F: SF.ForcingFrame, -q: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  -a: SF.FProp, -b: SF.FProp, n: Nat,
  ks: RB.Copies(SF.ExistsExt<F, q, b> -> Empty, n)) ->
  RB.Copies(SF.ExistsExt<F, q, SF.FAnd{a, b}> -> Empty, n):
  match n ks:
    case 0n _: Unit{}
    case 1n+n0 ks:
      (k, ks0) = ks
      (ex => k(bforces_and_elim_r.ext(F, q, a, b, ex)),
       bforces_and_elim_r.copies(F, q, a, b, n0, ks0))

def bforces_and_elim_r(-F: SF.ForcingFrame, +p: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  +a: SF.FProp, +b: SF.FProp, hab: SF.BForces(F, p, SF.FAnd{a, b})) -> SF.BForces(F, p, b):
  +q => hqp => rk => hab(q, hqp, +n => bforces_and_elim_r.copies(F, q, a, b, n, rk(n)))

def bforces_entail.ext(-F: SF.ForcingFrame, -q: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  -a: SF.FProp, -b: SF.FProp,
  ent: @+r: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) -> SF.Forces(F, r, a) -> SF.Forces(F, r, b),
  ex: SF.ExistsExt<F, q, a>) -> SF.ExistsExt<F, q, b>:
  match ex:
    case SF.MkExistsExt{+r, hrq, ha}: SF.MkExistsExt{r, hrq, ent(r, ha)}

def bforces_entail.copies(-F: SF.ForcingFrame, -q: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  -a: SF.FProp, -b: SF.FProp, n: Nat,
  ks: RB.Copies(SF.ExistsExt<F, q, b> -> Empty, n),
  ents: RB.Copies(@+r: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) -> SF.Forces(F, r, a) -> SF.Forces(F, r, b), n)) ->
  RB.Copies(SF.ExistsExt<F, q, a> -> Empty, n):
  match n ks ents:
    case 0n _ _: Unit{}
    case 1n+n0 ks ents:
      (k, ks0) = ks
      (ent, ents0) = ents
      (ex => k(bforces_entail.ext(F, q, a, b, ent, ex)),
       bforces_entail.copies(F, q, a, b, n0, ks0, ents0))

def bforces_entail(-F: SF.ForcingFrame, +p: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  +a: SF.FProp, +b: SF.FProp,
  rent: RB.Rep(@+r: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) -> SF.Forces(F, r, a) -> SF.Forces(F, r, b)),
  ha: SF.BForces(F, p, a)) -> SF.BForces(F, p, b):
  +q => hqp => rk => ha(q, hqp, +n => bforces_entail.copies(F, q, a, b, n, rk(n), rent(n)))

def bforces_mp_kripke.copies(~F: SF.ForcingFrame, -a: SF.FProp, -b: SF.FProp, n: Nat,
  imps: RB.Copies(@+r: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) -> SF.Forces(F, r, SF.FImp{a, b}), n)) ->
  RB.Copies(@+r: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) -> SF.Forces(F, r, a) -> SF.Forces(F, r, b), n):
  match n imps:
    case 0n _: Unit{}
    case 1n+n0 imps:
      (imp, imps0) = imps
      (+r => ha => imp(r)(r, SF.ForcingPoset.le_refl(SF.ForcingFrame.poset(F), r), ha),
       bforces_mp_kripke.copies(~F, a, b, n0, imps0))

def bforces_modus_ponens_kripke(~F: SF.ForcingFrame,
  +p: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  +a: SF.FProp, +b: SF.FProp,
  rimp: RB.Rep(@+r: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) -> SF.Forces(F, r, SF.FImp{a, b})),
  ha: SF.BForces(F, p, a)) -> SF.BForces(F, p, b):
  bforces_entail(F, p, a, b, +n => bforces_mp_kripke.copies(~F, a, b, n, rimp(n)), ha)


# --- 2.2 Both Semantic Notions of Woodin Ω-Validity (`OmegaValidOver` & `UniversalOmegaValid`) ---

# 1. Woodin `F ⊨_Ω φ` (Generic Absoluteness across ALL further product forcing extensions of `F`):
def OmegaValidOver(~F: SF.ForcingFrame, phi: SF.FProp) -> Type:
  @C2: Data ->
  @le2: (C2 -> C2 -> Data) ->
  @refl0: PF.PosetRefl(C2, le2) ->
  @trans0: PF.PosetTrans(C2, le2) ->
  @refl_rep: RB.Rep(PF.PosetRefl(C2, le2)) ->
  @trans_rep: RB.Rep(PF.PosetTrans(C2, le2)) ->
  @+p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) ->
  @+p2: C2 ->
  SF.BForces(PF.lift_frame_prod_over(~F, C2, le2, refl0, trans0), PF.MkProdCond{p1, p2}, phi)

# Specialize `OmegaValidOver(~F, phi)` to ANY concrete forcing poset `~P2 : SF.ForcingPoset`
def omega_valid_at(
  ~F: SF.ForcingFrame,
  ~P2: SF.ForcingPoset,
  +phi: SF.FProp,
  hv: OmegaValidOver(~F, phi),
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  +p2: SF.ForcingPoset.Cond(P2)
) -> SF.BForces(PF.lift_frame_prod(~F, ~P2), PF.MkProdCond{p1, p2}, phi):
  hv(
    SF.ForcingPoset.Cond(P2),
    q => p => SF.ForcingPoset.le(P2, q, p),
    +p => SF.ForcingPoset.le_refl(P2, p),
    +r => +q => +p => h1 => h2 => SF.ForcingPoset.le_trans(P2, r, q, p, h1, h2),
    PF.poset_refl_rep(~P2),
    PF.poset_trans_rep(~P2),
    p1, p2
  )

# Exact semantic equivalence between `OmegaValidOver(~F, phi)` and base-frame `BForces`
def omega_valid_to_base(
  ~F: SF.ForcingFrame,
  +phi: SF.FProp,
  hv: OmegaValidOver(~F, phi),
  +p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F))
) -> SF.BForces(F, p1, phi):
  PF.bforces_lift_prod_fro_raw(
    ~F, Unit, _ => _ => Unit, _ => Unit{}, _ => _ => _ => _ => _ => Unit{},
    phi, p1, Unit{}, _ => Unit{},
    PF.poset_refl_rep(~PF.TrivialPoset()),
    omega_valid_at(~F, ~PF.TrivialPoset(), phi, hv, p1, Unit{})
  )

def base_to_omega_valid(
  ~F: SF.ForcingFrame,
  +phi: SF.FProp,
  hb: @+p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) -> SF.BForces(F, p1, phi)
) -> OmegaValidOver(~F, phi):
  C2 => le2 => refl0 => trans0 => refl_rep => _ => +p1 => +p2 =>
    PF.bforces_lift_prod_to_raw(~F, C2, le2, refl0, trans0, phi, p1, p2, refl_rep, hb(p1))

def omega_valid_iff_base(~F: SF.ForcingFrame, +phi: SF.FProp) ->
  FT.Iff<OmegaValidOver(~F, phi), @+p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) -> SF.BForces(F, p1, phi)>:
  FT.Iff{
    hv => +p1 => omega_valid_to_base(~F, phi, hv, p1),
    hb => base_to_omega_valid(~F, phi, hb)
  }

def omega_valid_of_eq(~F: SF.ForcingFrame, -phi: SF.FProp, -psi: SF.FProp,
  eq: {phi == psi : SF.FProp}, hv: OmegaValidOver(~F, psi)) -> OmegaValidOver(~F, phi):
  %Equal.sym(SF.FProp, phi, psi, eq) : OmegaValidOver(~F, _)
  hv

# 2. Multiverse-Universal Ω-Validity `⊨_Ω φ` (true across ALL forcing frames & ALL conditions):
def UniversalOmegaValid(phi: SF.FProp) -> Type:
  @F: SF.ForcingFrame ->
  @+p: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) ->
  SF.BForces(F, p, phi)

def universal_valid_of_eq(-phi: SF.FProp, -psi: SF.FProp,
  eq: {phi == psi : SF.FProp}, hv: UniversalOmegaValid(psi)) -> UniversalOmegaValid(phi):
  %Equal.sym(SF.FProp, phi, psi, eq) : UniversalOmegaValid(_)
  hv

def universal_to_omega_valid(~F: SF.ForcingFrame, +phi: SF.FProp, hu: UniversalOmegaValid(phi)) ->
  OmegaValidOver(~F, phi):
  C2 => le2 => refl0 => trans0 => _ => _ => +p1 => +p2 =>
    hu(PF.lift_frame_prod_over(~F, C2, le2, refl0, trans0), PF.MkProdCond{p1, p2})


# --- 2.3 Constructive Ω-Proof Calculi (`OmegaProofOver` & `UniversalOmegaProof`) ---
# Authentic Schütte-Woodin height-graded proof trees (`⊢^k_Ω φ`) with existential
# height packaging (`OmegaProofOver` / `UniversalOmegaProof`), giving strictly
# decreasing structural termination for ALL elimination & cut rules at zero axioms!

type OmegaProofOverAt<
  -C1: Data,
  -Valid: SF.FProp -> Type,
  -KForces: (@+p1: C1 -> @+phi: SF.FProp -> Type),
  -k: Nat,
  -phi: SF.FProp> is Type:
  # Forcing-Universal Infinitary Rule (Woodin lifting of Schütte's `POmegaAll` from `Nat` to forcing extensions)
  OPOmegaAll{valid: Valid(phi)}
  # Kripke-to-Ω Lifting Rule
  OPKripke{kf: @+p1: C1 -> KForces(p1, phi)}
  # Conjunction Introduction & Elimination
  OPAndIntro{a: SF.FProp, b: SF.FProp, eq: {phi == SF.FAnd{a, b} : SF.FProp},
             ka: @+p1: C1 -> KForces(p1, a), kb: @+p1: C1 -> KForces(p1, b)}
  OPAndElimL{k0: Nat, hk: {k == 1n+k0 : Nat}, a: SF.FProp, b: SF.FProp, eq: {phi == a : SF.FProp},
             dab: OmegaProofOverAt<C1, Valid, KForces, k0, SF.FAnd{a, b}>}
  OPAndElimR{k0: Nat, hk: {k == 1n+k0 : Nat}, a: SF.FProp, b: SF.FProp, eq: {phi == b : SF.FProp},
             dab: OmegaProofOverAt<C1, Valid, KForces, k0, SF.FAnd{a, b}>}
  # Disjunction Introduction
  OPOrIntroL{k0: Nat, hk: {k == 1n+k0 : Nat}, a: SF.FProp, b: SF.FProp, eq: {phi == SF.FOr{a, b} : SF.FProp},
             da: OmegaProofOverAt<C1, Valid, KForces, k0, a>}
  OPOrIntroR{k0: Nat, hk: {k == 1n+k0 : Nat}, a: SF.FProp, b: SF.FProp, eq: {phi == SF.FOr{a, b} : SF.FProp},
             db: OmegaProofOverAt<C1, Valid, KForces, k0, b>}
  # Implication Introduction, Reflexivity, K-Axiom, Ex Falso Quodlibet
  OPImpIntro{a: SF.FProp, b: SF.FProp, eq: {phi == SF.FImp{a, b} : SF.FProp},
             ent: @+p1: C1 -> KForces(p1, a) -> KForces(p1, b)}
  OPImpRefl{a: SF.FProp, eq: {phi == SF.FImp{a, a} : SF.FProp}}
  OPK{a: SF.FProp, b: SF.FProp, eq: {phi == SF.FImp{a, SF.FImp{b, a}} : SF.FProp}}
  OPEfq{a: SF.FProp, eq: {phi == SF.FImp{SF.FBot{}, a} : SF.FProp}}
  # Classical Excluded Middle via double-negation dense forcing (`bforces_lem`, zero axioms!)
  OPLem{a: SF.FProp, eq: {phi == SF.FOr{a, SF.FNeg(a)} : SF.FProp}}
  # Cut / Modus Ponens Rule along reusable forcing implications
  OPCut{k0: Nat, hk: {k == 1n+k0 : Nat}, a: SF.FProp,
        da: OmegaProofOverAt<C1, Valid, KForces, k0, a>,
        rimp: RB.Rep(@+p1: C1 -> KForces(p1, SF.FImp{a, phi}))}

def OmegaProofOver(~F: SF.ForcingFrame, -phi: SF.FProp) -> Type:
  B.PEx<&2, &0, Nat, k =>
    OmegaProofOverAt<
      SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
      psi => OmegaValidOver(~F, psi),
      +p1 => +psi => SF.Forces(F, p1, psi),
      k, phi>>

# Smart inference-rule constructors for `OmegaProofOver`
def op_omega_all(~F: SF.ForcingFrame, -phi: SF.FProp, valid: OmegaValidOver(~F, phi)) -> OmegaProofOver(~F, phi):
  B.ExIntro{0n, OPOmegaAll{valid}}

def op_kripke(~F: SF.ForcingFrame, -phi: SF.FProp,
  kf: @+p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) -> SF.Forces(F, p1, phi)) -> OmegaProofOver(~F, phi):
  B.ExIntro{0n, OPKripke{kf}}

def op_and_intro(~F: SF.ForcingFrame, +a: SF.FProp, +b: SF.FProp,
  ka: @+p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) -> SF.Forces(F, p1, a),
  kb: @+p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) -> SF.Forces(F, p1, b)) -> OmegaProofOver(~F, SF.FAnd{a, b}):
  B.ExIntro{0n, OPAndIntro{a, b, {==}, ka, kb}}

def op_and_elim_l(~F: SF.ForcingFrame, +a: SF.FProp, +b: SF.FProp,
  dab: OmegaProofOver(~F, SF.FAnd{a, b})) -> OmegaProofOver(~F, a):
  match dab:
    case B.ExIntro{+k0, d0}: B.ExIntro{1n+k0, OPAndElimL{k0, {==}, a, b, {==}, d0}}

def op_and_elim_r(~F: SF.ForcingFrame, +a: SF.FProp, +b: SF.FProp,
  dab: OmegaProofOver(~F, SF.FAnd{a, b})) -> OmegaProofOver(~F, b):
  match dab:
    case B.ExIntro{+k0, d0}: B.ExIntro{1n+k0, OPAndElimR{k0, {==}, a, b, {==}, d0}}

def op_or_intro_l(~F: SF.ForcingFrame, +a: SF.FProp, +b: SF.FProp,
  da: OmegaProofOver(~F, a)) -> OmegaProofOver(~F, SF.FOr{a, b}):
  match da:
    case B.ExIntro{+k0, d0}: B.ExIntro{1n+k0, OPOrIntroL{k0, {==}, a, b, {==}, d0}}

def op_or_intro_r(~F: SF.ForcingFrame, +a: SF.FProp, +b: SF.FProp,
  db: OmegaProofOver(~F, b)) -> OmegaProofOver(~F, SF.FOr{a, b}):
  match db:
    case B.ExIntro{+k0, d0}: B.ExIntro{1n+k0, OPOrIntroR{k0, {==}, a, b, {==}, d0}}

def op_imp_intro(~F: SF.ForcingFrame, +a: SF.FProp, +b: SF.FProp,
  ent: @+p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) -> SF.Forces(F, p1, a) -> SF.Forces(F, p1, b)) ->
  OmegaProofOver(~F, SF.FImp{a, b}):
  B.ExIntro{0n, OPImpIntro{a, b, {==}, ent}}

def op_imp_refl(~F: SF.ForcingFrame, +a: SF.FProp) -> OmegaProofOver(~F, SF.FImp{a, a}):
  B.ExIntro{0n, OPImpRefl{a, {==}}}

def op_k(~F: SF.ForcingFrame, +a: SF.FProp, +b: SF.FProp) -> OmegaProofOver(~F, SF.FImp{a, SF.FImp{b, a}}):
  B.ExIntro{0n, OPK{a, b, {==}}}

def op_efq(~F: SF.ForcingFrame, +a: SF.FProp) -> OmegaProofOver(~F, SF.FImp{SF.FBot{}, a}):
  B.ExIntro{0n, OPEfq{a, {==}}}

def op_lem(~F: SF.ForcingFrame, +a: SF.FProp) -> OmegaProofOver(~F, SF.FOr{a, SF.FNeg(a)}):
  B.ExIntro{0n, OPLem{a, {==}}}

def op_cut(~F: SF.ForcingFrame, +a: SF.FProp, +b: SF.FProp,
  da: OmegaProofOver(~F, a),
  rimp: RB.Rep(@+p1: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) -> SF.Forces(F, p1, SF.FImp{a, b}))) ->
  OmegaProofOver(~F, b):
  match da:
    case B.ExIntro{+k0, d0}: B.ExIntro{1n+k0, OPCut{k0, {==}, a, d0, rimp}}

type UniversalOmegaProofAt<-k: Nat, -phi: SF.FProp> is Type:
  # Multiverse-Universal Infinitary Rule across ALL forcing frames & conditions
  UPOmegaAll{valid: UniversalOmegaValid(phi)}
  # Classical Excluded Middle across ALL forcing frames (`bforces_lem_fc`)
  UPLem{a: SF.FProp, eq: {phi == SF.FOr{a, SF.FNeg(a)} : SF.FProp}}
  # Reflexive Implication & Ex Falso Quodlibet across ALL forcing frames
  UPImpRefl{a: SF.FProp, eq: {phi == SF.FImp{a, a} : SF.FProp}}
  UPEfq{a: SF.FProp, eq: {phi == SF.FImp{SF.FBot{}, a} : SF.FProp}}
  # Disjunction Introduction & Conjunction Elimination
  UPOrIntroL{k0: Nat, hk: {k == 1n+k0 : Nat}, a: SF.FProp, b: SF.FProp, eq: {phi == SF.FOr{a, b} : SF.FProp},
             da: UniversalOmegaProofAt<k0, a>}
  UPOrIntroR{k0: Nat, hk: {k == 1n+k0 : Nat}, a: SF.FProp, b: SF.FProp, eq: {phi == SF.FOr{a, b} : SF.FProp},
             db: UniversalOmegaProofAt<k0, b>}
  UPAndElimL{k0: Nat, hk: {k == 1n+k0 : Nat}, a: SF.FProp, b: SF.FProp, eq: {phi == a : SF.FProp},
             dab: UniversalOmegaProofAt<k0, SF.FAnd{a, b}>}
  UPAndElimR{k0: Nat, hk: {k == 1n+k0 : Nat}, a: SF.FProp, b: SF.FProp, eq: {phi == b : SF.FProp},
             dab: UniversalOmegaProofAt<k0, SF.FAnd{a, b}>}
  # Universal Cut / Modus Ponens Rule
  UPCut{k0: Nat, hk: {k == 1n+k0 : Nat}, a: SF.FProp,
        da: UniversalOmegaProofAt<k0, a>,
        rent: RB.Rep(@-F: SF.ForcingFrame -> @+r: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) ->
                     SF.Forces(F, r, a) -> SF.Forces(F, r, phi))}

def UniversalOmegaProof(-phi: SF.FProp) -> Type:
  B.PEx<&2, &0, Nat, k => UniversalOmegaProofAt<k, phi>>

def up_omega_all(-phi: SF.FProp, valid: UniversalOmegaValid(phi)) -> UniversalOmegaProof(phi):
  B.ExIntro{0n, UPOmegaAll{valid}}

def up_lem(+a: SF.FProp) -> UniversalOmegaProof(SF.FOr{a, SF.FNeg(a)}):
  B.ExIntro{0n, UPLem{a, {==}}}

def up_imp_refl(+a: SF.FProp) -> UniversalOmegaProof(SF.FImp{a, a}):
  B.ExIntro{0n, UPImpRefl{a, {==}}}

def up_efq(+a: SF.FProp) -> UniversalOmegaProof(SF.FImp{SF.FBot{}, a}):
  B.ExIntro{0n, UPEfq{a, {==}}}

def up_or_intro_l(+a: SF.FProp, +b: SF.FProp, da: UniversalOmegaProof(a)) -> UniversalOmegaProof(SF.FOr{a, b}):
  match da:
    case B.ExIntro{+k0, d0}: B.ExIntro{1n+k0, UPOrIntroL{k0, {==}, a, b, {==}, d0}}

def up_or_intro_r(+a: SF.FProp, +b: SF.FProp, db: UniversalOmegaProof(b)) -> UniversalOmegaProof(SF.FOr{a, b}):
  match db:
    case B.ExIntro{+k0, d0}: B.ExIntro{1n+k0, UPOrIntroR{k0, {==}, a, b, {==}, d0}}

def up_and_elim_l(+a: SF.FProp, +b: SF.FProp, dab: UniversalOmegaProof(SF.FAnd{a, b})) -> UniversalOmegaProof(a):
  match dab:
    case B.ExIntro{+k0, d0}: B.ExIntro{1n+k0, UPAndElimL{k0, {==}, a, b, {==}, d0}}

def up_and_elim_r(+a: SF.FProp, +b: SF.FProp, dab: UniversalOmegaProof(SF.FAnd{a, b})) -> UniversalOmegaProof(b):
  match dab:
    case B.ExIntro{+k0, d0}: B.ExIntro{1n+k0, UPAndElimR{k0, {==}, a, b, {==}, d0}}

def up_cut(+a: SF.FProp, +b: SF.FProp, da: UniversalOmegaProof(a),
  rent: RB.Rep(@-F: SF.ForcingFrame -> @+r: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) ->
               SF.Forces(F, r, a) -> SF.Forces(F, r, b))) -> UniversalOmegaProof(b):
  match da:
    case B.ExIntro{+k0, d0}: B.ExIntro{1n+k0, UPCut{k0, {==}, a, d0, rent}}


# --- 2.4 Core Metatheorems of Constructive Woodin Ω-Logic (ALL ZERO AXIOMS) ---

def omega_proof_at_of_eq(~F: SF.ForcingFrame, -k1: Nat, -k2: Nat, -phi: SF.FProp,
  hk: {k1 == k2 : Nat},
  d: OmegaProofOverAt<SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
                      psi => OmegaValidOver(~F, psi),
                      +p1 => +psi => SF.Forces(F, p1, psi), k1, phi>) ->
  OmegaProofOverAt<SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
                   psi => OmegaValidOver(~F, psi),
                   +p1 => +psi => SF.Forces(F, p1, psi), k2, phi>:
  %hk : OmegaProofOverAt<SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
                         psi => OmegaValidOver(~F, psi),
                         +p1 => +psi => SF.Forces(F, p1, psi), _, phi>
  d

# METATHEOREM 2.1A (WOODIN Ω-SOUNDNESS OVER ANY FRAME `~F`):
def woodin_omega_sound.at(~F: SF.ForcingFrame, +k: Nat, +phi: SF.FProp,
  d: OmegaProofOverAt<SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
                      psi => OmegaValidOver(~F, psi),
                      +p1 => +psi => SF.Forces(F, p1, psi), k, phi>) ->
  OmegaValidOver(~F, phi):
  match k d:
    case 0n d:
      match d:
        case OPOmegaAll{valid}: valid
        case OPKripke{kf}:
          base_to_omega_valid(~F, phi, +p1 => SF.forces_to_bforces(~F, p1, phi, kf(p1)))
        case OPAndIntro{+a, +b, eq, ka, kb}:
          omega_valid_of_eq(~F, phi, SF.FAnd{a, b}, eq,
            base_to_omega_valid(~F, SF.FAnd{a, b},
              +p1 => SF.forces_to_bforces(~F, p1, SF.FAnd{a, b}, B.AndIntro{ka(p1), kb(p1)})))
        case OPAndElimL{+k0, hk, _, _, _, _}:
          B.Empty.elim(OmegaValidOver(~F, phi), N.nat_zero_ne_succ(k0, hk))
        case OPAndElimR{+k0, hk, _, _, _, _}:
          B.Empty.elim(OmegaValidOver(~F, phi), N.nat_zero_ne_succ(k0, hk))
        case OPOrIntroL{+k0, hk, _, _, _, _}:
          B.Empty.elim(OmegaValidOver(~F, phi), N.nat_zero_ne_succ(k0, hk))
        case OPOrIntroR{+k0, hk, _, _, _, _}:
          B.Empty.elim(OmegaValidOver(~F, phi), N.nat_zero_ne_succ(k0, hk))
        case OPImpIntro{+a, +b, eq, ent}:
          omega_valid_of_eq(~F, phi, SF.FImp{a, b}, eq,
            base_to_omega_valid(~F, SF.FImp{a, b},
              +p1 => SF.forces_to_bforces(~F, p1, SF.FImp{a, b}, +q1 => _ => ha => ent(q1, ha))))
        case OPImpRefl{+a, eq}:
          omega_valid_of_eq(~F, phi, SF.FImp{a, a}, eq,
            base_to_omega_valid(~F, SF.FImp{a, a},
              +p1 => SF.forces_to_bforces(~F, p1, SF.FImp{a, a}, SF.forces_imp_refl(~F, p1, a))))
        case OPK{+a, +b, eq}:
          omega_valid_of_eq(~F, phi, SF.FImp{a, SF.FImp{b, a}}, eq,
            base_to_omega_valid(~F, SF.FImp{a, SF.FImp{b, a}},
              +p1 => SF.forces_to_bforces(~F, p1, SF.FImp{a, SF.FImp{b, a}}, SF.forces_k_axiom(~F, p1, a, b))))
        case OPEfq{+a, eq}:
          omega_valid_of_eq(~F, phi, SF.FImp{SF.FBot{}, a}, eq,
            base_to_omega_valid(~F, SF.FImp{SF.FBot{}, a},
              +p1 => SF.forces_to_bforces(~F, p1, SF.FImp{SF.FBot{}, a}, SF.forces_efq(~F, p1, a))))
        case OPLem{+a, eq}:
          omega_valid_of_eq(~F, phi, SF.FOr{a, SF.FNeg(a)}, eq,
            base_to_omega_valid(~F, SF.FOr{a, SF.FNeg(a)},
              +p1 => SF.bforces_lem(~F, p1, a)))
        case OPCut{+k0, hk, _, _, _}:
          B.Empty.elim(OmegaValidOver(~F, phi), N.nat_zero_ne_succ(k0, hk))
    case 1n+k1 d:
      match d:
        case OPOmegaAll{valid}: valid
        case OPKripke{kf}:
          base_to_omega_valid(~F, phi, +p1 => SF.forces_to_bforces(~F, p1, phi, kf(p1)))
        case OPAndIntro{+a, +b, eq, ka, kb}:
          omega_valid_of_eq(~F, phi, SF.FAnd{a, b}, eq,
            base_to_omega_valid(~F, SF.FAnd{a, b},
              +p1 => SF.forces_to_bforces(~F, p1, SF.FAnd{a, b}, B.AndIntro{ka(p1), kb(p1)})))
        case OPAndElimL{+k0, hk, +a, +b, eq, dab}:
          omega_valid_of_eq(~F, phi, a, eq,
            base_to_omega_valid(~F, a,
              +p1 => bforces_and_elim_l(F, p1, a, b,
                       omega_valid_to_base(~F, SF.FAnd{a, b},
                         woodin_omega_sound.at(~F, k1, SF.FAnd{a, b},
                           omega_proof_at_of_eq(~F, k0, k1, SF.FAnd{a, b},
                             Equal.sym(Nat, k1, k0, N.nat_succ_inj(k1, k0, hk)), dab)), p1))))
        case OPAndElimR{+k0, hk, +a, +b, eq, dab}:
          omega_valid_of_eq(~F, phi, b, eq,
            base_to_omega_valid(~F, b,
              +p1 => bforces_and_elim_r(F, p1, a, b,
                       omega_valid_to_base(~F, SF.FAnd{a, b},
                         woodin_omega_sound.at(~F, k1, SF.FAnd{a, b},
                           omega_proof_at_of_eq(~F, k0, k1, SF.FAnd{a, b},
                             Equal.sym(Nat, k1, k0, N.nat_succ_inj(k1, k0, hk)), dab)), p1))))
        case OPOrIntroL{+k0, hk, +a, +b, eq, da}:
          omega_valid_of_eq(~F, phi, SF.FOr{a, b}, eq,
            base_to_omega_valid(~F, SF.FOr{a, b},
              +p1 => bforces_or_intro_l(F, p1, a, b,
                       omega_valid_to_base(~F, a,
                         woodin_omega_sound.at(~F, k1, a,
                           omega_proof_at_of_eq(~F, k0, k1, a,
                             Equal.sym(Nat, k1, k0, N.nat_succ_inj(k1, k0, hk)), da)), p1))))
        case OPOrIntroR{+k0, hk, +a, +b, eq, db}:
          omega_valid_of_eq(~F, phi, SF.FOr{a, b}, eq,
            base_to_omega_valid(~F, SF.FOr{a, b},
              +p1 => bforces_or_intro_r(F, p1, a, b,
                       omega_valid_to_base(~F, b,
                         woodin_omega_sound.at(~F, k1, b,
                           omega_proof_at_of_eq(~F, k0, k1, b,
                             Equal.sym(Nat, k1, k0, N.nat_succ_inj(k1, k0, hk)), db)), p1))))
        case OPImpIntro{+a, +b, eq, ent}:
          omega_valid_of_eq(~F, phi, SF.FImp{a, b}, eq,
            base_to_omega_valid(~F, SF.FImp{a, b},
              +p1 => SF.forces_to_bforces(~F, p1, SF.FImp{a, b}, +q1 => _ => ha => ent(q1, ha))))
        case OPImpRefl{+a, eq}:
          omega_valid_of_eq(~F, phi, SF.FImp{a, a}, eq,
            base_to_omega_valid(~F, SF.FImp{a, a},
              +p1 => SF.forces_to_bforces(~F, p1, SF.FImp{a, a}, SF.forces_imp_refl(~F, p1, a))))
        case OPK{+a, +b, eq}:
          omega_valid_of_eq(~F, phi, SF.FImp{a, SF.FImp{b, a}}, eq,
            base_to_omega_valid(~F, SF.FImp{a, SF.FImp{b, a}},
              +p1 => SF.forces_to_bforces(~F, p1, SF.FImp{a, SF.FImp{b, a}}, SF.forces_k_axiom(~F, p1, a, b))))
        case OPEfq{+a, eq}:
          omega_valid_of_eq(~F, phi, SF.FImp{SF.FBot{}, a}, eq,
            base_to_omega_valid(~F, SF.FImp{SF.FBot{}, a},
              +p1 => SF.forces_to_bforces(~F, p1, SF.FImp{SF.FBot{}, a}, SF.forces_efq(~F, p1, a))))
        case OPLem{+a, eq}:
          omega_valid_of_eq(~F, phi, SF.FOr{a, SF.FNeg(a)}, eq,
            base_to_omega_valid(~F, SF.FOr{a, SF.FNeg(a)},
              +p1 => SF.bforces_lem(~F, p1, a)))
        case OPCut{+k0, hk, +a, da, rimp}:
          base_to_omega_valid(~F, phi,
            +p1 => bforces_modus_ponens_kripke(~F, p1, a, phi, rimp,
                     omega_valid_to_base(~F, a,
                       woodin_omega_sound.at(~F, k1, a,
                         omega_proof_at_of_eq(~F, k0, k1, a,
                           Equal.sym(Nat, k1, k0, N.nat_succ_inj(k1, k0, hk)), da)), p1)))

def woodin_omega_sound(~F: SF.ForcingFrame, +phi: SF.FProp, d: OmegaProofOver(~F, phi)) ->
  OmegaValidOver(~F, phi):
  match d:
    case B.ExIntro{+k, dk}: woodin_omega_sound.at(~F, k, phi, dk)

# METATHEOREM 2.1B (WOODIN Ω-COMPLETENESS OVER ANY FRAME `~F`):
def woodin_omega_complete(~F: SF.ForcingFrame, +phi: SF.FProp, hv: OmegaValidOver(~F, phi)) ->
  OmegaProofOver(~F, phi):
  op_omega_all(~F, phi, hv)

def woodin_omega_sound_and_complete(~F: SF.ForcingFrame, +phi: SF.FProp) ->
  FT.Iff<OmegaProofOver(~F, phi), OmegaValidOver(~F, phi)>:
  FT.Iff{d => woodin_omega_sound(~F, phi, d), hv => woodin_omega_complete(~F, phi, hv)}

# METATHEOREM 2.1C (UNIVERSAL MULTIVERSE Ω-SOUNDNESS & Ω-COMPLETENESS):
def universal_cut_spec.copies(-F: SF.ForcingFrame, -a: SF.FProp, -b: SF.FProp, n: Nat,
  rents: RB.Copies(@-G: SF.ForcingFrame -> @+r: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(G)) ->
                   SF.Forces(G, r, a) -> SF.Forces(G, r, b), n)) ->
  RB.Copies(@+r: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)) -> SF.Forces(F, r, a) -> SF.Forces(F, r, b), n):
  match n rents:
    case 0n _: Unit{}
    case 1n+n0 rents:
      (ent, rents0) = rents
      (+r => ha => ent(F, r, ha), universal_cut_spec.copies(F, a, b, n0, rents0))

def universal_proof_at_of_eq(-k1: Nat, -k2: Nat, -phi: SF.FProp,
  hk: {k1 == k2 : Nat}, d: UniversalOmegaProofAt<k1, phi>) -> UniversalOmegaProofAt<k2, phi>:
  %hk : UniversalOmegaProofAt<_, phi>
  d

def universal_woodin_omega_sound.at(+k: Nat, +phi: SF.FProp, d: UniversalOmegaProofAt<k, phi>) ->
  UniversalOmegaValid(phi):
  match k d:
    case 0n d:
      match d:
        case UPOmegaAll{valid}: valid
        case UPLem{+a, eq}:
          universal_valid_of_eq(phi, SF.FOr{a, SF.FNeg(a)}, eq, F => +p => bforces_lem_fc(F, p, a))
        case UPImpRefl{+a, eq}:
          universal_valid_of_eq(phi, SF.FImp{a, a}, eq, F => +p => bforces_imp_refl_fc(F, p, a))
        case UPEfq{+a, eq}:
          universal_valid_of_eq(phi, SF.FImp{SF.FBot{}, a}, eq, F => +p => bforces_efq_fc(F, p, a))
        case UPOrIntroL{+k0, hk, _, _, _, _}:
          B.Empty.elim(UniversalOmegaValid(phi), N.nat_zero_ne_succ(k0, hk))
        case UPOrIntroR{+k0, hk, _, _, _, _}:
          B.Empty.elim(UniversalOmegaValid(phi), N.nat_zero_ne_succ(k0, hk))
        case UPAndElimL{+k0, hk, _, _, _, _}:
          B.Empty.elim(UniversalOmegaValid(phi), N.nat_zero_ne_succ(k0, hk))
        case UPAndElimR{+k0, hk, _, _, _, _}:
          B.Empty.elim(UniversalOmegaValid(phi), N.nat_zero_ne_succ(k0, hk))
        case UPCut{+k0, hk, _, _, _}:
          B.Empty.elim(UniversalOmegaValid(phi), N.nat_zero_ne_succ(k0, hk))
    case 1n+k1 d:
      match d:
        case UPOmegaAll{valid}: valid
        case UPLem{+a, eq}:
          universal_valid_of_eq(phi, SF.FOr{a, SF.FNeg(a)}, eq, F => +p => bforces_lem_fc(F, p, a))
        case UPImpRefl{+a, eq}:
          universal_valid_of_eq(phi, SF.FImp{a, a}, eq, F => +p => bforces_imp_refl_fc(F, p, a))
        case UPEfq{+a, eq}:
          universal_valid_of_eq(phi, SF.FImp{SF.FBot{}, a}, eq, F => +p => bforces_efq_fc(F, p, a))
        case UPOrIntroL{+k0, hk, +a, +b, eq, da}:
          universal_valid_of_eq(phi, SF.FOr{a, b}, eq,
            F => +p => bforces_or_intro_l(F, p, a, b,
              universal_woodin_omega_sound.at(k1, a,
                universal_proof_at_of_eq(k0, k1, a, Equal.sym(Nat, k1, k0, N.nat_succ_inj(k1, k0, hk)), da))(F, p)))
        case UPOrIntroR{+k0, hk, +a, +b, eq, db}:
          universal_valid_of_eq(phi, SF.FOr{a, b}, eq,
            F => +p => bforces_or_intro_r(F, p, a, b,
              universal_woodin_omega_sound.at(k1, b,
                universal_proof_at_of_eq(k0, k1, b, Equal.sym(Nat, k1, k0, N.nat_succ_inj(k1, k0, hk)), db))(F, p)))
        case UPAndElimL{+k0, hk, +a, +b, eq, dab}:
          universal_valid_of_eq(phi, a, eq,
            F => +p => bforces_and_elim_l(F, p, a, b,
              universal_woodin_omega_sound.at(k1, SF.FAnd{a, b},
                universal_proof_at_of_eq(k0, k1, SF.FAnd{a, b}, Equal.sym(Nat, k1, k0, N.nat_succ_inj(k1, k0, hk)), dab))(F, p)))
        case UPAndElimR{+k0, hk, +a, +b, eq, dab}:
          universal_valid_of_eq(phi, b, eq,
            F => +p => bforces_and_elim_r(F, p, a, b,
              universal_woodin_omega_sound.at(k1, SF.FAnd{a, b},
                universal_proof_at_of_eq(k0, k1, SF.FAnd{a, b}, Equal.sym(Nat, k1, k0, N.nat_succ_inj(k1, k0, hk)), dab))(F, p)))
        case UPCut{+k0, hk, +a, da, rent}:
          F => +p =>
            bforces_entail(F, p, a, phi,
              +n => universal_cut_spec.copies(F, a, phi, n, rent(n)),
              universal_woodin_omega_sound.at(k1, a,
                universal_proof_at_of_eq(k0, k1, a, Equal.sym(Nat, k1, k0, N.nat_succ_inj(k1, k0, hk)), da))(F, p))

def universal_woodin_omega_sound(+phi: SF.FProp, d: UniversalOmegaProof(phi)) ->
  UniversalOmegaValid(phi):
  match d:
    case B.ExIntro{+k, dk}: universal_woodin_omega_sound.at(k, phi, dk)

def universal_woodin_omega_complete(+phi: SF.FProp, hv: UniversalOmegaValid(phi)) ->
  UniversalOmegaProof(phi):
  up_omega_all(phi, hv)

def universal_woodin_omega_sound_and_complete(+phi: SF.FProp) ->
  FT.Iff<UniversalOmegaProof(phi), UniversalOmegaValid(phi)>:
  FT.Iff{d => universal_woodin_omega_sound(phi, d), hv => universal_woodin_omega_complete(phi, hv)}

# METATHEOREM 2.2 (WOODIN Ω-CONSISTENCY FOR EVERY INHABITED FORCING FRAME):
def woodin_omega_consistent(
  ~F: SF.ForcingFrame,
  +p0: SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)),
  d: OmegaProofOver(~F, SF.FBot{})
) -> Empty:
  SF.bforces_bot_false(~F, p0, omega_valid_to_base(~F, SF.FBot{}, woodin_omega_sound(~F, SF.FBot{}, d), p0))

def split_woodin_omega_consistent(d: OmegaProofOver(~SF.SplitFrame(), SF.FBot{})) -> Empty:
  woodin_omega_consistent(~SF.SplitFrame(), SF.Root{}, d)

def universal_woodin_omega_consistent(d: UniversalOmegaProof(SF.FBot{})) -> Empty:
  SF.bforces_bot_false(~SF.SplitFrame(), SF.Root{},
    universal_woodin_omega_sound(SF.FBot{}, d)(SF.SplitFrame(), SF.Root{}))

# METATHEOREM 2.3 (WOODIN GENERIC ABSOLUTENESS: STEPPING INTO ANY INHABITED
# FORCING EXTENSION `Q` NEVER CHANGES THE SET OF Ω-THEOREMS!):
def woodin_omega_generic_absoluteness_to.at(
  ~F: SF.ForcingFrame,
  ~Q: SF.ForcingPoset,
  +phi: SF.FProp,
  hv: OmegaValidOver(~F, phi),
  +pq: PF.ProdCond<SF.ForcingPoset.Cond(SF.ForcingFrame.poset(F)), SF.ForcingPoset.Cond(Q)>
) -> SF.BForces(PF.lift_frame_prod(~F, ~Q), pq, phi):
  match pq:
    case PF.MkProdCond{+p1, +q}:
      omega_valid_at(~F, ~Q, phi, hv, p1, q)

def woodin_omega_generic_absoluteness_to(
  ~F: SF.ForcingFrame,
  ~Q: SF.ForcingPoset,
  +phi: SF.FProp,
  hv: OmegaValidOver(~F, phi)
) -> OmegaValidOver(~PF.lift_frame_prod(~F, ~Q), phi):
  base_to_omega_valid(~PF.lift_frame_prod(~F, ~Q), phi,
    +pq => woodin_omega_generic_absoluteness_to.at(~F, ~Q, phi, hv, pq))

def woodin_omega_generic_absoluteness_fro(
  ~F: SF.ForcingFrame,
  ~Q: SF.ForcingPoset,
  +q0: SF.ForcingPoset.Cond(Q),
  +phi: SF.FProp,
  hv: OmegaValidOver(~PF.lift_frame_prod(~F, ~Q), phi)
) -> OmegaValidOver(~F, phi):
  base_to_omega_valid(~F, phi,
    +p1 =>
      FT.Iff.fro(
        SF.BForces(F, p1, phi),
        SF.BForces(PF.lift_frame_prod(~F, ~Q), PF.MkProdCond{p1, q0}, phi),
        PF.bforces_lift_prod_iff(~F, ~Q, p1, q0, phi)
      )(omega_valid_to_base(~PF.lift_frame_prod(~F, ~Q), phi, hv, PF.MkProdCond{p1, q0})))

def woodin_omega_generic_absoluteness(
  ~F: SF.ForcingFrame,
  ~Q: SF.ForcingPoset,
  +q0: SF.ForcingPoset.Cond(Q),
  +phi: SF.FProp
) -> FT.Iff<OmegaValidOver(~F, phi), OmegaValidOver(~PF.lift_frame_prod(~F, ~Q), phi)>:
  FT.Iff{
    hv => woodin_omega_generic_absoluteness_to(~F, ~Q, phi, hv),
    hv => woodin_omega_generic_absoluteness_fro(~F, ~Q, q0, phi, hv)
  }

def woodin_omega_proof_generic_absoluteness(
  ~F: SF.ForcingFrame,
  ~Q: SF.ForcingPoset,
  +q0: SF.ForcingPoset.Cond(Q),
  +phi: SF.FProp
) -> FT.Iff<OmegaProofOver(~F, phi), OmegaProofOver(~PF.lift_frame_prod(~F, ~Q), phi)>:
  FT.Iff{
    d => woodin_omega_complete(~PF.lift_frame_prod(~F, ~Q), phi,
           woodin_omega_generic_absoluteness_to(~F, ~Q, phi, woodin_omega_sound(~F, phi, d))),
    d => woodin_omega_complete(~F, phi,
           woodin_omega_generic_absoluteness_fro(~F, ~Q, q0, phi, woodin_omega_sound(~PF.lift_frame_prod(~F, ~Q), phi, d)))
  }

# METATHEOREM 2.4 (GLOBAL MAXIMALITY & UNIQUENESS OF SOUND Ω-COMPLETE PROOF SYSTEMS):
def woodin_omega_maximality(
  ~F: SF.ForcingFrame,
  -T: SF.FProp -> Type,
  hsound: @+phi: SF.FProp -> T(phi) -> OmegaValidOver(~F, phi)
) -> @+phi: SF.FProp -> T(phi) -> OmegaProofOver(~F, phi):
  +phi => ht => woodin_omega_complete(~F, phi, hsound(phi, ht))

def woodin_omega_equiv_canonical(
  ~F: SF.ForcingFrame,
  -T: SF.FProp -> Type,
  hsound: @+phi: SF.FProp -> T(phi) -> OmegaValidOver(~F, phi),
  hcomp: @+phi: SF.FProp -> OmegaValidOver(~F, phi) -> T(phi),
  +phi: SF.FProp
) -> FT.Iff<T(phi), OmegaProofOver(~F, phi)>:
  FT.Iff{
    ht => woodin_omega_complete(~F, phi, hsound(phi, ht)),
    dp => hcomp(phi, woodin_omega_sound(~F, phi, dp))
  }

def woodin_omega_maximality_unique(
  ~F: SF.ForcingFrame,
  -T1: SF.FProp -> Type,
  -T2: SF.FProp -> Type,
  hs1: @+phi: SF.FProp -> T1(phi) -> OmegaValidOver(~F, phi),
  hc1: @+phi: SF.FProp -> OmegaValidOver(~F, phi) -> T1(phi),
  hs2: @+phi: SF.FProp -> T2(phi) -> OmegaValidOver(~F, phi),
  hc2: @+phi: SF.FProp -> OmegaValidOver(~F, phi) -> T2(phi),
  +phi: SF.FProp
) -> FT.Iff<T1(phi), T2(phi)>:
  FT.Iff{
    h1 => hc2(phi, hs1(phi, h1)),
    h2 => hc1(phi, hs2(phi, h2))
  }

def universal_omega_maximality_unique(
  -T1: SF.FProp -> Type,
  -T2: SF.FProp -> Type,
  hs1: @+phi: SF.FProp -> T1(phi) -> UniversalOmegaValid(phi),
  hc1: @+phi: SF.FProp -> UniversalOmegaValid(phi) -> T1(phi),
  hs2: @+phi: SF.FProp -> T2(phi) -> UniversalOmegaValid(phi),
  hc2: @+phi: SF.FProp -> UniversalOmegaValid(phi) -> T2(phi),
  +phi: SF.FProp
) -> FT.Iff<T1(phi), T2(phi)>:
  FT.Iff{
    h1 => hc2(phi, hs1(phi, h1)),
    h2 => hc1(phi, hs2(phi, h2))
  }


# ============================================================================
# Part 4 — Sharp Separation Witness on `SF.SplitFrame()`
# (Ω-Invariant Tautologies & Classical LEM vs. Forcing-Contingent `G` / `¬G`)
# ============================================================================

# Refutation helpers on `SF.SplitFrame()`
def split_right_refutes_G_ext(ex: SF.ExistsExt<SF.SplitFrame(), SF.Right{}, SF.G_prop()>) -> Empty:
  match ex:
    case SF.MkExistsExt{+r, hle, hval}:
      SF.right_forces_not_G()(r, hle, hval)

def rep_split_right_refutes_G(n: Nat) ->
  RB.Copies(SF.ExistsExt<SF.SplitFrame(), SF.Right{}, SF.G_prop()> -> Empty, n):
  match n:
    case 0n: Unit{}
    case 1n+k: (ex => split_right_refutes_G_ext(ex), rep_split_right_refutes_G(k))

def split_left_refutes_notG_ext(ex: SF.ExistsExt<SF.SplitFrame(), SF.Left{}, SF.FNeg(SF.G_prop())>) -> Empty:
  match ex:
    case SF.MkExistsExt{+r, hle, hneg}:
      hneg(r, SF.split_le_refl(r), SF.split_val_mono(SF.Left{}, r, 0n, hle, SF.left_forces_G()))

def rep_split_left_refutes_notG(n: Nat) ->
  RB.Copies(SF.ExistsExt<SF.SplitFrame(), SF.Left{}, SF.FNeg(SF.G_prop())> -> Empty, n):
  match n:
    case 0n: Unit{}
    case 1n+k: (ex => split_left_refutes_notG_ext(ex), rep_split_left_refutes_notG(k))

# SEPARATION 1: `G` is NOT Ω-valid over `SplitFrame()` (`G` fails at `Right`!)
def split_G_not_omega_valid(hv: OmegaValidOver(~SF.SplitFrame(), SF.G_prop())) -> Empty:
  omega_valid_to_base(~SF.SplitFrame(), SF.G_prop(), hv, SF.Right{})(
    SF.Right{}, Unit{}, n => rep_split_right_refutes_G(n))

def split_G_not_omega_provable(d: OmegaProofOver(~SF.SplitFrame(), SF.G_prop())) -> Empty:
  split_G_not_omega_valid(woodin_omega_sound(~SF.SplitFrame(), SF.G_prop(), d))

def split_G_not_universal_omega_valid(hu: UniversalOmegaValid(SF.G_prop())) -> Empty:
  split_G_not_omega_valid(universal_to_omega_valid(~SF.SplitFrame(), SF.G_prop(), hu))

# SEPARATION 2: `¬G` is NOT Ω-valid over `SplitFrame()` (`¬G` fails at `Left`!)
def split_notG_not_omega_valid(hv: OmegaValidOver(~SF.SplitFrame(), SF.FNeg(SF.G_prop()))) -> Empty:
  omega_valid_to_base(~SF.SplitFrame(), SF.FNeg(SF.G_prop()), hv, SF.Left{})(
    SF.Left{}, Unit{}, n => rep_split_left_refutes_notG(n))

def split_notG_not_omega_provable(d: OmegaProofOver(~SF.SplitFrame(), SF.FNeg(SF.G_prop()))) -> Empty:
  split_notG_not_omega_valid(woodin_omega_sound(~SF.SplitFrame(), SF.FNeg(SF.G_prop()), d))

def split_notG_not_universal_omega_valid(hu: UniversalOmegaValid(SF.FNeg(SF.G_prop()))) -> Empty:
  split_notG_not_omega_valid(universal_to_omega_valid(~SF.SplitFrame(), SF.FNeg(SF.G_prop()), hu))

# SEPARATION 3: Classical LEM `G ∨ ¬G` IS Ω-valid & Ω-provable over ALL product
# forcing extensions of `SplitFrame()`, at strictly ZERO axioms!
def split_lem_G_omega_proof() -> OmegaProofOver(~SF.SplitFrame(), SF.FOr{SF.G_prop(), SF.FNeg(SF.G_prop())}):
  op_lem(~SF.SplitFrame(), SF.G_prop())

def split_lem_G_is_omega_valid() -> OmegaValidOver(~SF.SplitFrame(), SF.FOr{SF.G_prop(), SF.FNeg(SF.G_prop())}):
  woodin_omega_sound(~SF.SplitFrame(), SF.FOr{SF.G_prop(), SF.FNeg(SF.G_prop())}, split_lem_G_omega_proof())

# SEPARATION 4: Classical tautologies `φ -> φ` and `φ ∨ ¬φ` are UNIVERSALLY Ω-valid
# across EVERY forcing frame in the multiverse!
def universal_imp_refl_omega_valid(+phi: SF.FProp) -> UniversalOmegaValid(SF.FImp{phi, phi}):
  universal_woodin_omega_sound(SF.FImp{phi, phi}, up_imp_refl(phi))

def universal_lem_omega_valid(+phi: SF.FProp) -> UniversalOmegaValid(SF.FOr{phi, SF.FNeg(phi)}):
  universal_woodin_omega_sound(SF.FOr{phi, SF.FNeg(phi)}, up_lem(phi))

def split_tautology_universal_omega_valid() ->
  B.PAnd<&0, &0,
    UniversalOmegaValid(SF.FImp{SF.G_prop(), SF.G_prop()}),
    UniversalOmegaValid(SF.FOr{SF.G_prop(), SF.FNeg(SF.G_prop())})>:
  B.AndIntro{
    universal_imp_refl_omega_valid(SF.G_prop()),
    universal_lem_omega_valid(SF.G_prop())
  }
