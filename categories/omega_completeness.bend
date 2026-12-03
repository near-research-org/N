import Base
import ./rationals.bend as B
import ./naturals.bend as N
import ./compass.bend as K

# ============================================================================
# Theory of N (`ToN`) - Full Constructive ω-Soundness, ω-Completeness,
# Consistency, Cut-Admissibility & Standard-Model Truth Equivalence
# (`categories/omega_completeness.bend`)
#
# 100% pure Bend 2: ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`,
# mandatory termination. Upgrades `H_ω` in `categories/compass.bend` to full
# first-order Peano arithmetic with genuine infinitary ω-quantification:
#   1. Exact ground arithmetic decision procedures (`nat_eq_bool`, `nat_le_bool`).
#   2. First-order arithmetic (`ArithTerm`, `ArithForm`, Tait `NNFForm`), De
#      Morgan involution (`neg_form_involutive`), `to_nnf`, and `HoldsInN`.
#   3. Schütte/Tait infinitary ω-proof calculus (`OmegaProof`, `POmegaAll`) &
#      canonical inversion (`omega_invert`).
#   4. Core Metatheorems: ω-Soundness (`omega_sound`), ω-Completeness
#      (`omega_complete`), ω-Consistency (`omega_consistent`), Non-Contradiction
#      (`omega_no_contradiction`), Schütte Cut-Admissibility (`omega_cut`),
#      Truth-Derivability Equivalence (`omega_sound_and_complete`), and
#      Quantifier-Free Decidability (`qf_dec`).
#   5. Exact `compass.bend` (`H_ω`) Bridge (`compass_bool_to_omega_proof`,
#      `compass_pi1_iff_omega_all_eq`, `compass_h_omega_bridge`) + Concrete
#      Peano ω-Theorems (`omega_thm_add_zero_r`, `omega_thm_add_comm`,
#      `omega_thm_mul_comm`, `omega_thm_unbounded`,
#      `omega_thm_every_ge2_has_prime_divisor`, `omega_thm_prime_factorization`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Exact Ground Arithmetic Decision Procedures (`nat_eq_bool`, `nat_le_bool`)
# ----------------------------------------------------------------------------

def nat_eq_bool(a: Nat, b: Nat) -> Bool:
  match a b:
    case 0n 0n: True{}
    case 1n+a1 1n+b1: nat_eq_bool(a1, b1)
    case _ _: False{}

def nat_le_bool(a: Nat, b: Nat) -> Bool:
  match a b:
    case 0n _: True{}
    case 1n+_ 0n: False{}
    case 1n+a1 1n+b1: nat_le_bool(a1, b1)

def nat_eq_bool_refl(+a: Nat) -> {nat_eq_bool(a, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+a1: nat_eq_bool_refl(a1)

def nat_eq_bool_sound(+a: Nat, +b: Nat, h: {nat_eq_bool(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+b1 hf: B.Empty.elim({0n == 1n+b1 : Nat}, N.bool_false_ne_true(hf))
    case 1n+a1 0n hf: B.Empty.elim({1n+a1 == 0n : Nat}, N.bool_false_ne_true(hf))
    case 1n+a1 1n+b1 h1: Equal.cong(Nat, Nat, t => 1n+t, a1, b1, nat_eq_bool_sound(a1, b1, h1))

def nat_eq_bool_complete(+a: Nat, +b: Nat, h: {a == b : Nat}) -> {nat_eq_bool(a, b) == True{} : Bool}:
  %h : {nat_eq_bool(a, _) == True{} : Bool}
  nat_eq_bool_refl(a)

def nat_eq_bool_false_sound(+a: Nat, +b: Nat, h: {nat_eq_bool(a, b) == False{} : Bool}) -> B.Not({a == b : Nat}):
  heq => B.Bool.true_ne_false(Equal.trans(Bool, True{}, nat_eq_bool(a, b), False{},
    Equal.sym(Bool, nat_eq_bool(a, b), True{}, nat_eq_bool_complete(a, b, heq)), h))

def nat_eq_bool_false_complete.go(+a: Nat, +b: Nat, bv: Bool, hb: {nat_eq_bool(a, b) == bv : Bool},
  hne: B.Not({a == b : Nat})) -> {nat_eq_bool(a, b) == False{} : Bool}:
  match bv hb:
    case True{} ht: B.Empty.elim({nat_eq_bool(a, b) == False{} : Bool}, hne(nat_eq_bool_sound(a, b, ht)))
    case False{} hf: hf
def nat_eq_bool_false_complete(+a: Nat, +b: Nat, hne: B.Not({a == b : Nat})) -> {nat_eq_bool(a, b) == False{} : Bool}:
  nat_eq_bool_false_complete.go(a, b, nat_eq_bool(a, b), {==}, hne)

def nat_le_bool_sound.lift(+a1: Nat, +b1: Nat, h: N.NatLe(a1, b1)) -> N.NatLe(1n+a1, 1n+b1):
  match h:
    case B.ExIntro{+d, hd}: B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a1, d), b1, hd)}
def nat_le_bool_sound(+a: Nat, +b: Nat, h: {nat_le_bool(a, b) == True{} : Bool}) -> N.NatLe(a, b):
  match a b h:
    case 0n _ _: B.ExIntro{b, {==}}
    case 1n+a1 0n hf: B.Empty.elim(N.NatLe(1n+a1, 0n), N.bool_false_ne_true(hf))
    case 1n+a1 1n+b1 h1: nat_le_bool_sound.lift(a1, b1, nat_le_bool_sound(a1, b1, h1))

def nat_le_bool_false_sound.lift(+a1: Nat, +b1: Nat, h: N.NatLt(b1, a1)) -> N.NatLt(1n+b1, 1n+a1):
  match h:
    case B.ExIntro{+d, hd}: B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(b1, d), a1, hd)}
def nat_le_bool_false_sound(+a: Nat, +b: Nat, h: {nat_le_bool(a, b) == False{} : Bool}) -> N.NatLt(b, a):
  match a b h:
    case 0n _ ht: B.Empty.elim(N.NatLt(b, 0n), B.Bool.true_ne_false(ht))
    case 1n+a1 0n _: B.ExIntro{a1, {==}}
    case 1n+a1 1n+b1 h1: nat_le_bool_false_sound.lift(a1, b1, nat_le_bool_false_sound(a1, b1, h1))

def nat_le_bool_complete.go(+a: Nat, +b: Nat, bv: Bool, hb: {nat_le_bool(a, b) == bv : Bool},
  hle: N.NatLe(a, b)) -> {nat_le_bool(a, b) == True{} : Bool}:
  match bv hb:
    case True{} ht: ht
    case False{} hf: B.Empty.elim({nat_le_bool(a, b) == True{} : Bool}, N.nat_lt_not_le(b, a, nat_le_bool_false_sound(a, b, hf), hle))
def nat_le_bool_complete(+a: Nat, +b: Nat, hle: N.NatLe(a, b)) -> {nat_le_bool(a, b) == True{} : Bool}:
  nat_le_bool_complete.go(a, b, nat_le_bool(a, b), {==}, hle)

def nat_le_bool_false_complete.go(+a: Nat, +b: Nat, bv: Bool, hb: {nat_le_bool(a, b) == bv : Bool},
  hlt: N.NatLt(b, a)) -> {nat_le_bool(a, b) == False{} : Bool}:
  match bv hb:
    case True{} ht: B.Empty.elim({nat_le_bool(a, b) == False{} : Bool}, N.nat_lt_not_le(b, a, hlt, nat_le_bool_sound(a, b, ht)))
    case False{} hf: hf
def nat_le_bool_false_complete(+a: Nat, +b: Nat, hlt: N.NatLt(b, a)) -> {nat_le_bool(a, b) == False{} : Bool}:
  nat_le_bool_false_complete.go(a, b, nat_le_bool(a, b), {==}, hlt)

# ----------------------------------------------------------------------------
# 2. First-Order Peano Arithmetic Syntax, NNF Negation & Standard-Model Truth
# ----------------------------------------------------------------------------

type ArithTerm is Data:
  TVar{idx: Nat}
  TZero{}
  TSucc{t: ArithTerm}
  TAdd{a: ArithTerm, b: ArithTerm}
  TMul{a: ArithTerm, b: ArithTerm}

def numeral(n: Nat) -> ArithTerm:
  match n:
    case 0n: TZero{}
    case 1n+p: TSucc{numeral(p)}

def env_get(env: List<&2, Nat>, idx: Nat) -> Nat:
  match env idx:
    case Nil{} _: 0n
    case Con{x, _} 0n: x
    case Con{_, rest} 1n+k: env_get(rest, k)

def eval(+env: List<&2, Nat>, t: ArithTerm) -> Nat:
  match t:
    case TVar{i}: env_get(env, i)
    case TZero{}: 0n
    case TSucc{x}: 1n+eval(env, x)
    case TAdd{a, b}: Nat.add(eval(env, a), eval(env, b))
    case TMul{a, b}: N.nat_mul(eval(env, a), eval(env, b))

def eval_numeral(+env: List<&2, Nat>, +n: Nat) -> {eval(env, numeral(n)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, x => 1n+x, eval(env, numeral(p)), p, eval_numeral(env, p))

# Tait-style Negation Normal Form (`NNFForm`): negation pushed to ground atoms
type NNFForm is Data:
  FEq{t1: ArithTerm, t2: ArithTerm}
  FNeq{t1: ArithTerm, t2: ArithTerm}
  FLe{t1: ArithTerm, t2: ArithTerm}
  FGt{t1: ArithTerm, t2: ArithTerm}
  FAnd{a: NNFForm, b: NNFForm}
  FOr{a: NNFForm, b: NNFForm}
  FAll{body: NNFForm}
  FEx{body: NNFForm}

def FTrue() -> NNFForm: FEq{TZero{}, TZero{}}
def FFalse() -> NNFForm: FEq{TZero{}, TSucc{TZero{}}}

# Syntactic De Morgan Negation & Exact Zero-Axiom Involution
def neg_form(phi: NNFForm) -> NNFForm:
  match phi:
    case FEq{t1, t2}: FNeq{t1, t2}
    case FNeq{t1, t2}: FEq{t1, t2}
    case FLe{t1, t2}: FGt{t1, t2}
    case FGt{t1, t2}: FLe{t1, t2}
    case FAnd{a, b}: FOr{neg_form(a), neg_form(b)}
    case FOr{a, b}: FAnd{neg_form(a), neg_form(b)}
    case FAll{body}: FEx{neg_form(body)}
    case FEx{body}: FAll{neg_form(body)}

def nnf_and_congr(-a1: NNFForm, -a2: NNFForm, -b1: NNFForm, -b2: NNFForm,
  ha: {a1 == a2 : NNFForm}, hb: {b1 == b2 : NNFForm}) -> {FAnd{a1, b1} == FAnd{a2, b2} : NNFForm}:
  %ha : {FAnd{a1, b1} == FAnd{_, b2} : NNFForm}
  %hb : {FAnd{a1, b1} == FAnd{a1, _} : NNFForm}
  {==}

def nnf_or_congr(-a1: NNFForm, -a2: NNFForm, -b1: NNFForm, -b2: NNFForm,
  ha: {a1 == a2 : NNFForm}, hb: {b1 == b2 : NNFForm}) -> {FOr{a1, b1} == FOr{a2, b2} : NNFForm}:
  %ha : {FOr{a1, b1} == FOr{_, b2} : NNFForm}
  %hb : {FOr{a1, b1} == FOr{a1, _} : NNFForm}
  {==}

def neg_form_involutive(+phi: NNFForm) -> {neg_form(neg_form(phi)) == phi : NNFForm}:
  match phi:
    case FEq{_, _}: {==}
    case FNeq{_, _}: {==}
    case FLe{_, _}: {==}
    case FGt{_, _}: {==}
    case FAnd{+a, +b}: nnf_and_congr(neg_form(neg_form(a)), a, neg_form(neg_form(b)), b, neg_form_involutive(a), neg_form_involutive(b))
    case FOr{+a, +b}: nnf_or_congr(neg_form(neg_form(a)), a, neg_form(neg_form(b)), b, neg_form_involutive(a), neg_form_involutive(b))
    case FAll{+body}: Equal.cong(NNFForm, NNFForm, x => FAll{x}, neg_form(neg_form(body)), body, neg_form_involutive(body))
    case FEx{+body}: Equal.cong(NNFForm, NNFForm, x => FEx{x}, neg_form(neg_form(body)), body, neg_form_involutive(body))

# Full First-Order Arithmetic Surface Language (`ArithForm`) -> `NNFForm`
type ArithForm is Data:
  SEq{t1: ArithTerm, t2: ArithTerm}
  SLe{t1: ArithTerm, t2: ArithTerm}
  SNot{f: ArithForm}
  SAnd{a: ArithForm, b: ArithForm}
  SOr{a: ArithForm, b: ArithForm}
  SImp{a: ArithForm, b: ArithForm}
  SAll{body: ArithForm}
  SEx{body: ArithForm}

def to_nnf(f: ArithForm, pol: Bool) -> NNFForm:
  match f pol:
    case SEq{t1, t2} True{}: FEq{t1, t2}
    case SEq{t1, t2} False{}: FNeq{t1, t2}
    case SLe{t1, t2} True{}: FLe{t1, t2}
    case SLe{t1, t2} False{}: FGt{t1, t2}
    case SNot{g} True{}: to_nnf(g, False{})
    case SNot{g} False{}: to_nnf(g, True{})
    case SAnd{a, b} True{}: FAnd{to_nnf(a, True{}), to_nnf(b, True{})}
    case SAnd{a, b} False{}: FOr{to_nnf(a, False{}), to_nnf(b, False{})}
    case SOr{a, b} True{}: FOr{to_nnf(a, True{}), to_nnf(b, True{})}
    case SOr{a, b} False{}: FAnd{to_nnf(a, False{}), to_nnf(b, False{})}
    case SImp{a, b} True{}: FOr{to_nnf(a, False{}), to_nnf(b, True{})}
    case SImp{a, b} False{}: FAnd{to_nnf(a, True{}), to_nnf(b, False{})}
    case SAll{body} True{}: FAll{to_nnf(body, True{})}
    case SAll{body} False{}: FEx{to_nnf(body, False{})}
    case SEx{body} True{}: FEx{to_nnf(body, True{})}
    case SEx{body} False{}: FAll{to_nnf(body, False{})}

def to_nnf_neg(+f: ArithForm) -> {to_nnf(f, False{}) == neg_form(to_nnf(f, True{})) : NNFForm}:
  match f:
    case SEq{_, _}: {==}
    case SLe{_, _}: {==}
    case SNot{+g}:
      %Equal.sym(NNFForm, to_nnf(g, False{}), neg_form(to_nnf(g, True{})), to_nnf_neg(g)) : {to_nnf(g, True{}) == neg_form(_) : NNFForm}
      Equal.sym(NNFForm, neg_form(neg_form(to_nnf(g, True{}))), to_nnf(g, True{}), neg_form_involutive(to_nnf(g, True{})))
    case SAnd{+a, +b}: nnf_or_congr(to_nnf(a, False{}), neg_form(to_nnf(a, True{})), to_nnf(b, False{}), neg_form(to_nnf(b, True{})), to_nnf_neg(a), to_nnf_neg(b))
    case SOr{+a, +b}: nnf_and_congr(to_nnf(a, False{}), neg_form(to_nnf(a, True{})), to_nnf(b, False{}), neg_form(to_nnf(b, True{})), to_nnf_neg(a), to_nnf_neg(b))
    case SImp{+a, +b}:
      %Equal.sym(NNFForm, to_nnf(a, False{}), neg_form(to_nnf(a, True{})), to_nnf_neg(a)) : {FAnd{to_nnf(a, True{}), to_nnf(b, False{})} == FAnd{neg_form(_), neg_form(to_nnf(b, True{}))} : NNFForm}
      nnf_and_congr(to_nnf(a, True{}), neg_form(neg_form(to_nnf(a, True{}))), to_nnf(b, False{}), neg_form(to_nnf(b, True{})),
        Equal.sym(NNFForm, neg_form(neg_form(to_nnf(a, True{}))), to_nnf(a, True{}), neg_form_involutive(to_nnf(a, True{}))), to_nnf_neg(b))
    case SAll{+body}: Equal.cong(NNFForm, NNFForm, x => FEx{x}, to_nnf(body, False{}), neg_form(to_nnf(body, True{})), to_nnf_neg(body))
    case SEx{+body}: Equal.cong(NNFForm, NNFForm, x => FAll{x}, to_nnf(body, False{}), neg_form(to_nnf(body, True{})), to_nnf_neg(body))

# Standard-Model Truth Semantics in `ℕ` (`HoldsInN`)
def HoldsInN(+phi: NNFForm, +env: List<&2, Nat>) -> Type:
  match phi:
    case FEq{t1, t2}: {eval(env, t1) == eval(env, t2) : Nat}
    case FNeq{t1, t2}: B.Not({eval(env, t1) == eval(env, t2) : Nat})
    case FLe{t1, t2}: N.NatLe(eval(env, t1), eval(env, t2))
    case FGt{t1, t2}: N.NatLt(eval(env, t2), eval(env, t1))
    case FAnd{a, b}: B.PAnd<&0, &0, HoldsInN(a, env), HoldsInN(b, env)>
    case FOr{a, b}: B.POr<&0, &0, HoldsInN(a, env), HoldsInN(b, env)>
    case FAll{body}: @+n: Nat -> HoldsInN(body, Con{n, env})
    case FEx{body}: B.PEx<&2, &0, Nat, n => HoldsInN(body, Con{n, env})>
def SentenceHolds(+phi: NNFForm) -> Type: HoldsInN(phi, Nil{})

# ----------------------------------------------------------------------------
# 3. Genuine Infinitary ω-Rule Proof System (`OmegaProof`) & Inversion
# ----------------------------------------------------------------------------

type OmegaProof<-env: List<&2, Nat>, -phi: NNFForm> is Type:
  PEq{t1: ArithTerm, t2: ArithTerm, eq: {phi == FEq{t1, t2} : NNFForm}, dec: {nat_eq_bool(eval(env, t1), eval(env, t2)) == True{} : Bool}}
  PNeq{t1: ArithTerm, t2: ArithTerm, eq: {phi == FNeq{t1, t2} : NNFForm}, dec: {nat_eq_bool(eval(env, t1), eval(env, t2)) == False{} : Bool}}
  PLe{t1: ArithTerm, t2: ArithTerm, eq: {phi == FLe{t1, t2} : NNFForm}, dec: {nat_le_bool(eval(env, t1), eval(env, t2)) == True{} : Bool}}
  PGt{t1: ArithTerm, t2: ArithTerm, eq: {phi == FGt{t1, t2} : NNFForm}, dec: {nat_le_bool(eval(env, t1), eval(env, t2)) == False{} : Bool}}
  PAndIntro{a: NNFForm, b: NNFForm, eq: {phi == FAnd{a, b} : NNFForm}, da: OmegaProof<env, a>, db: OmegaProof<env, b>}
  POrIntroL{a: NNFForm, b: NNFForm, eq: {phi == FOr{a, b} : NNFForm}, da: OmegaProof<env, a>}
  POrIntroR{a: NNFForm, b: NNFForm, eq: {phi == FOr{a, b} : NNFForm}, db: OmegaProof<env, b>}
  POmegaAll{body: NNFForm, eq: {phi == FAll{body} : NNFForm}, all: @+n: Nat -> OmegaProof<Con{n, env}, body>}
  PExIntro{body: NNFForm, n: Nat, eq: {phi == FEx{body} : NNFForm}, wit: OmegaProof<Con{n, env}, body>}

def SentenceProof(-phi: NNFForm) -> Type: OmegaProof<Nil{}, phi>

def omega_proof_of_eq(-env: List<&2, Nat>, -phi: NNFForm, -psi: NNFForm, eq: {phi == psi : NNFForm},
  d: OmegaProof<env, psi>) -> OmegaProof<env, phi>:
  %Equal.sym(NNFForm, phi, psi, eq) : OmegaProof<env, _>
  d

# Inversion Lemma for the Cut-Free ω-Calculus (`OmegaStep` + `omega_invert`)
def OmegaStep(+phi: NNFForm, +env: List<&2, Nat>) -> Type:
  match phi:
    case FEq{t1, t2}: {nat_eq_bool(eval(env, t1), eval(env, t2)) == True{} : Bool}
    case FNeq{t1, t2}: {nat_eq_bool(eval(env, t1), eval(env, t2)) == False{} : Bool}
    case FLe{t1, t2}: {nat_le_bool(eval(env, t1), eval(env, t2)) == True{} : Bool}
    case FGt{t1, t2}: {nat_le_bool(eval(env, t1), eval(env, t2)) == False{} : Bool}
    case FAnd{a, b}: B.PAnd<&0, &0, OmegaProof<env, a>, OmegaProof<env, b>>
    case FOr{a, b}: B.POr<&0, &0, OmegaProof<env, a>, OmegaProof<env, b>>
    case FAll{body}: @+n: Nat -> OmegaProof<Con{n, env}, body>
    case FEx{body}: B.PEx<&2, &0, Nat, n => OmegaProof<Con{n, env}, body>>

def omega_step_of_eq(-env: List<&2, Nat>, -phi: NNFForm, -psi: NNFForm, eq: {phi == psi : NNFForm},
  s: OmegaStep(psi, env)) -> OmegaStep(phi, env):
  %Equal.sym(NNFForm, phi, psi, eq) : OmegaStep(_, env)
  s

def omega_invert(-env: List<&2, Nat>, -phi: NNFForm, d: OmegaProof<env, phi>) -> OmegaStep(phi, env):
  match d:
    case PEq{t1, t2, eq, dec}: omega_step_of_eq(env, phi, FEq{t1, t2}, eq, dec)
    case PNeq{t1, t2, eq, dec}: omega_step_of_eq(env, phi, FNeq{t1, t2}, eq, dec)
    case PLe{t1, t2, eq, dec}: omega_step_of_eq(env, phi, FLe{t1, t2}, eq, dec)
    case PGt{t1, t2, eq, dec}: omega_step_of_eq(env, phi, FGt{t1, t2}, eq, dec)
    case PAndIntro{a, b, eq, da, db}: omega_step_of_eq(env, phi, FAnd{a, b}, eq, B.AndIntro{da, db})
    case POrIntroL{a, b, eq, da}: omega_step_of_eq(env, phi, FOr{a, b}, eq, B.OrL{da})
    case POrIntroR{a, b, eq, db}: omega_step_of_eq(env, phi, FOr{a, b}, eq, B.OrR{db})
    case POmegaAll{body, eq, all}: omega_step_of_eq(env, phi, FAll{body}, eq, all)
    case PExIntro{body, n, eq, wit}: omega_step_of_eq(env, phi, FEx{body}, eq, B.ExIntro{n, wit})

# ----------------------------------------------------------------------------
# 4. Core Metatheorems: ω-Soundness, ω-Completeness, Consistency,
#    Cut-Admissibility & Ground/Quantifier-Free Decidability
# ----------------------------------------------------------------------------

# THEOREM 1 (FULL ω-SOUNDNESS): Every infinitary ω-proof is true in `ℕ`!
def omega_sound.step(+phi: NNFForm, +env: List<&2, Nat>, s: OmegaStep(phi, env)) -> HoldsInN(phi, env):
  match phi s:
    case FEq{+t1, +t2} dec: nat_eq_bool_sound(eval(env, t1), eval(env, t2), dec)
    case FNeq{+t1, +t2} dec: nat_eq_bool_false_sound(eval(env, t1), eval(env, t2), dec)
    case FLe{+t1, +t2} dec: nat_le_bool_sound(eval(env, t1), eval(env, t2), dec)
    case FGt{+t1, +t2} dec: nat_le_bool_false_sound(eval(env, t1), eval(env, t2), dec)
    case FAnd{+a, +b} B.AndIntro{da, db}:
      B.AndIntro{omega_sound.step(a, env, omega_invert(env, a, da)), omega_sound.step(b, env, omega_invert(env, b, db))}
    case FOr{+a, +b} B.OrL{da}: B.OrL{omega_sound.step(a, env, omega_invert(env, a, da))}
    case FOr{+a, +b} B.OrR{db}: B.OrR{omega_sound.step(b, env, omega_invert(env, b, db))}
    case FAll{+body} all: +n => omega_sound.step(body, Con{n, env}, omega_invert(Con{n, env}, body, all(n)))
    case FEx{+body} B.ExIntro{+n, wit}: B.ExIntro{n, omega_sound.step(body, Con{n, env}, omega_invert(Con{n, env}, body, wit))}
def omega_sound(+env: List<&2, Nat>, +phi: NNFForm, d: OmegaProof<env, phi>) -> HoldsInN(phi, env):
  omega_sound.step(phi, env, omega_invert(env, phi, d))
def sentence_omega_sound(+phi: NNFForm, d: SentenceProof(phi)) -> SentenceHolds(phi):
  omega_sound(Nil{}, phi, d)

# THEOREM 2 (FULL ω-COMPLETENESS): Every true formula in `ℕ` has an ω-proof!
def omega_complete.go(+phi: NNFForm, +env: List<&2, Nat>, h: HoldsInN(phi, env)) -> OmegaProof<env, phi>:
  match phi h:
    case FEq{+t1, +t2} h: PEq{t1, t2, {==}, nat_eq_bool_complete(eval(env, t1), eval(env, t2), h)}
    case FNeq{+t1, +t2} h: PNeq{t1, t2, {==}, nat_eq_bool_false_complete(eval(env, t1), eval(env, t2), h)}
    case FLe{+t1, +t2} h: PLe{t1, t2, {==}, nat_le_bool_complete(eval(env, t1), eval(env, t2), h)}
    case FGt{+t1, +t2} h: PGt{t1, t2, {==}, nat_le_bool_false_complete(eval(env, t1), eval(env, t2), h)}
    case FAnd{+a, +b} B.AndIntro{ha, hb}: PAndIntro{a, b, {==}, omega_complete.go(a, env, ha), omega_complete.go(b, env, hb)}
    case FOr{+a, +b} B.OrL{ha}: POrIntroL{a, b, {==}, omega_complete.go(a, env, ha)}
    case FOr{+a, +b} B.OrR{hb}: POrIntroR{a, b, {==}, omega_complete.go(b, env, hb)}
    case FAll{+body} hall: POmegaAll{body, {==}, +n => omega_complete.go(body, Con{n, env}, hall(n))}
    case FEx{+body} B.ExIntro{+n, hn}: PExIntro{body, n, {==}, omega_complete.go(body, Con{n, env}, hn)}
def omega_complete(+env: List<&2, Nat>, +phi: NNFForm, h: HoldsInN(phi, env)) -> OmegaProof<env, phi>:
  omega_complete.go(phi, env, h)
def sentence_omega_complete(+phi: NNFForm, h: SentenceHolds(phi)) -> SentenceProof(phi):
  omega_complete(Nil{}, phi, h)

# THEOREM 3A (ω-CONSISTENCY): `0 = 1` (`FFalse`) is unprovable!
law omega_consistent:
  B.Not(SentenceProof(FFalse()))
def omega_consistent():
  d => N.nat_zero_ne_succ(0n, sentence_omega_sound(FFalse(), d))

# THEOREM 3B (NON-CONTRADICTION): No `phi` and `~phi` both hold or derive!
def holds_no_contradiction.go(+phi: NNFForm, +env: List<&2, Nat>,
  hp: HoldsInN(phi, env), hn: HoldsInN(neg_form(phi), env)) -> Empty:
  match phi hp hn:
    case FEq{_, _} hp hn: hn(hp)
    case FNeq{_, _} hp hn: hp(hn)
    case FLe{+t1, +t2} hp hn: N.nat_lt_not_le(eval(env, t2), eval(env, t1), hn, hp)
    case FGt{+t1, +t2} hp hn: N.nat_lt_not_le(eval(env, t2), eval(env, t1), hp, hn)
    case FAnd{+a, +b} B.AndIntro{ha, hb} B.OrL{hna}: holds_no_contradiction.go(a, env, ha, hna)
    case FAnd{+a, +b} B.AndIntro{ha, hb} B.OrR{hnb}: holds_no_contradiction.go(b, env, hb, hnb)
    case FOr{+a, +b} B.OrL{ha} B.AndIntro{hna, _}: holds_no_contradiction.go(a, env, ha, hna)
    case FOr{+a, +b} B.OrR{hb} B.AndIntro{_, hnb}: holds_no_contradiction.go(b, env, hb, hnb)
    case FAll{+body} hall B.ExIntro{+n, hnb}: holds_no_contradiction.go(body, Con{n, env}, hall(n), hnb)
    case FEx{+body} B.ExIntro{+n, hpb} hnall: holds_no_contradiction.go(body, Con{n, env}, hpb, hnall(n))
def holds_no_contradiction(+env: List<&2, Nat>, +phi: NNFForm,
  hp: HoldsInN(phi, env), hn: HoldsInN(neg_form(phi), env)) -> Empty:
  holds_no_contradiction.go(phi, env, hp, hn)

def omega_no_contradiction.go(+env: List<&2, Nat>, +phi: NNFForm,
  pair: B.PAnd<&0, &0, OmegaProof<env, phi>, OmegaProof<env, neg_form(phi)>>) -> Empty:
  match pair:
    case B.AndIntro{dp, dn}: holds_no_contradiction(env, phi, omega_sound(env, phi, dp), omega_sound(env, neg_form(phi), dn))
def omega_no_contradiction(+env: List<&2, Nat>, +phi: NNFForm) ->
  B.Not(B.PAnd<&0, &0, OmegaProof<env, phi>, OmegaProof<env, neg_form(phi)>>):
  pair => omega_no_contradiction.go(env, phi, pair)

# THEOREM 3C (SCHÜTTE CUT-ADMISSIBILITY / MODUS PONENS IN CUT-FREE ω-LOGIC):
def omega_cut.go(+env: List<&2, Nat>, +phi: NNFForm, +psi: NNFForm,
  hphi: HoldsInN(phi, env), himp: B.POr<&0, &0, HoldsInN(neg_form(phi), env), HoldsInN(psi, env)>) -> OmegaProof<env, psi>:
  match himp:
    case B.OrL{hneg}: B.Empty.elim(OmegaProof<env, psi>, holds_no_contradiction(env, phi, hphi, hneg))
    case B.OrR{hpsi}: omega_complete(env, psi, hpsi)
def omega_cut(+env: List<&2, Nat>, +phi: NNFForm, +psi: NNFForm,
  dphi: OmegaProof<env, phi>, dimp: OmegaProof<env, FOr{neg_form(phi), psi}>) -> OmegaProof<env, psi>:
  omega_cut.go(env, phi, psi, omega_sound(env, phi, dphi), omega_sound(env, FOr{neg_form(phi), psi}, dimp))

def omega_double_neg_intro(-env: List<&2, Nat>, +phi: NNFForm,
  d: OmegaProof<env, phi>) -> OmegaProof<env, neg_form(neg_form(phi))>:
  omega_proof_of_eq(env, neg_form(neg_form(phi)), phi, neg_form_involutive(phi), d)
def omega_double_neg_elim(-env: List<&2, Nat>, +phi: NNFForm,
  d: OmegaProof<env, neg_form(neg_form(phi))>) -> OmegaProof<env, phi>:
  omega_proof_of_eq(env, phi, neg_form(neg_form(phi)), Equal.sym(NNFForm, neg_form(neg_form(phi)), phi, neg_form_involutive(phi)), d)

# THEOREM 4 (TRUTH-DERIVABILITY EQUIVALENCE & DECIDABLE GROUND / QF FRAGMENT):
def omega_sound_and_complete(+env: List<&2, Nat>, +phi: NNFForm) ->
  B.PAnd<&0, &0, OmegaProof<env, phi> -> HoldsInN(phi, env), HoldsInN(phi, env) -> OmegaProof<env, phi>>:
  B.AndIntro{d => omega_sound(env, phi, d), h => omega_complete(env, phi, h)}
def sentence_sound_and_complete(+phi: NNFForm) ->
  B.PAnd<&0, &0, SentenceProof(phi) -> SentenceHolds(phi), SentenceHolds(phi) -> SentenceProof(phi)>:
  omega_sound_and_complete(Nil{}, phi)

def ground_eq_dec.go(+env: List<&2, Nat>, +t1: ArithTerm, +t2: ArithTerm,
  bv: Bool, hb: {nat_eq_bool(eval(env, t1), eval(env, t2)) == bv : Bool}) ->
  B.POr<&0, &0, OmegaProof<env, FEq{t1, t2}>, OmegaProof<env, FNeq{t1, t2}>>:
  match bv hb:
    case True{} ht: B.OrL{PEq{t1, t2, {==}, ht}}
    case False{} hf: B.OrR{PNeq{t1, t2, {==}, hf}}
def ground_eq_dec(+env: List<&2, Nat>, +t1: ArithTerm, +t2: ArithTerm) ->
  B.POr<&0, &0, OmegaProof<env, FEq{t1, t2}>, OmegaProof<env, FNeq{t1, t2}>>:
  ground_eq_dec.go(env, t1, t2, nat_eq_bool(eval(env, t1), eval(env, t2)), {==})

def ground_le_dec.go(+env: List<&2, Nat>, +t1: ArithTerm, +t2: ArithTerm,
  bv: Bool, hb: {nat_le_bool(eval(env, t1), eval(env, t2)) == bv : Bool}) ->
  B.POr<&0, &0, OmegaProof<env, FLe{t1, t2}>, OmegaProof<env, FGt{t1, t2}>>:
  match bv hb:
    case True{} ht: B.OrL{PLe{t1, t2, {==}, ht}}
    case False{} hf: B.OrR{PGt{t1, t2, {==}, hf}}
def ground_le_dec(+env: List<&2, Nat>, +t1: ArithTerm, +t2: ArithTerm) ->
  B.POr<&0, &0, OmegaProof<env, FLe{t1, t2}>, OmegaProof<env, FGt{t1, t2}>>:
  ground_le_dec.go(env, t1, t2, nat_le_bool(eval(env, t1), eval(env, t2)), {==})

def IsQF(phi: NNFForm) -> Data:
  match phi:
    case FEq{_, _}: Unit
    case FNeq{_, _}: Unit
    case FLe{_, _}: Unit
    case FGt{_, _}: Unit
    case FAnd{a, b}: B.PAnd<&2, &2, IsQF(a), IsQF(b)>
    case FOr{a, b}: B.PAnd<&2, &2, IsQF(a), IsQF(b)>
    case FAll{_}: Empty
    case FEx{_}: Empty

def qf_dec.and(+env: List<&2, Nat>, +a: NNFForm, +b: NNFForm,
  da: B.POr<&0, &0, OmegaProof<env, a>, OmegaProof<env, neg_form(a)>>,
  db: B.POr<&0, &0, OmegaProof<env, b>, OmegaProof<env, neg_form(b)>>) ->
  B.POr<&0, &0, OmegaProof<env, FAnd{a, b}>, OmegaProof<env, FOr{neg_form(a), neg_form(b)}>>:
  match da db:
    case B.OrL{pa} B.OrL{pb}: B.OrL{PAndIntro{a, b, {==}, pa, pb}}
    case B.OrL{_} B.OrR{pnb}: B.OrR{POrIntroR{neg_form(a), neg_form(b), {==}, pnb}}
    case B.OrR{pna} _: B.OrR{POrIntroL{neg_form(a), neg_form(b), {==}, pna}}
def qf_dec.or(+env: List<&2, Nat>, +a: NNFForm, +b: NNFForm,
  da: B.POr<&0, &0, OmegaProof<env, a>, OmegaProof<env, neg_form(a)>>,
  db: B.POr<&0, &0, OmegaProof<env, b>, OmegaProof<env, neg_form(b)>>) ->
  B.POr<&0, &0, OmegaProof<env, FOr{a, b}>, OmegaProof<env, FAnd{neg_form(a), neg_form(b)}>>:
  match da db:
    case B.OrL{pa} _: B.OrL{POrIntroL{a, b, {==}, pa}}
    case B.OrR{_} B.OrL{pb}: B.OrL{POrIntroR{a, b, {==}, pb}}
    case B.OrR{pna} B.OrR{pnb}: B.OrR{PAndIntro{neg_form(a), neg_form(b), {==}, pna, pnb}}
def qf_dec.swap(-A: Type, -B: Type, r: B.POr<&0, &0, A, B>) -> B.POr<&0, &0, B, A>:
  match r:
    case B.OrL{a}: B.OrR{a}
    case B.OrR{b}: B.OrL{b}
def qf_dec(+env: List<&2, Nat>, +phi: NNFForm, hqf: IsQF(phi)) ->
  B.POr<&0, &0, OmegaProof<env, phi>, OmegaProof<env, neg_form(phi)>>:
  match phi hqf:
    case FEq{+t1, +t2} _: ground_eq_dec(env, t1, t2)
    case FNeq{+t1, +t2} _: qf_dec.swap(OmegaProof<env, FEq{t1, t2}>, OmegaProof<env, FNeq{t1, t2}>, ground_eq_dec(env, t1, t2))
    case FLe{+t1, +t2} _: ground_le_dec(env, t1, t2)
    case FGt{+t1, +t2} _: qf_dec.swap(OmegaProof<env, FLe{t1, t2}>, OmegaProof<env, FGt{t1, t2}>, ground_le_dec(env, t1, t2))
    case FAnd{+a, +b} B.AndIntro{ha, hb}: qf_dec.and(env, a, b, qf_dec(env, a, ha), qf_dec(env, b, hb))
    case FOr{+a, +b} B.AndIntro{ha, hb}: qf_dec.or(env, a, b, qf_dec(env, a, ha), qf_dec(env, b, hb))
    case FAll{+body} e: B.Empty.elim(B.POr<&0, &0, OmegaProof<env, FAll{body}>, OmegaProof<env, FEx{neg_form(body)}>>, e)
    case FEx{+body} e: B.Empty.elim(B.POr<&0, &0, OmegaProof<env, FEx{body}>, OmegaProof<env, FAll{neg_form(body)}>>, e)

# ----------------------------------------------------------------------------
# 5. Bridge to `categories/compass.bend` (`H_ω`) & Concrete Peano ω-Theorems
# ----------------------------------------------------------------------------

def bool_to_nnf(b: Bool) -> NNFForm:
  match b:
    case True{}: FTrue()
    case False{}: FFalse()

def embed_bool_formula(f: K.BoolFormula) -> NNFForm:
  match f:
    case K.BAtom{b}: bool_to_nnf(b)
    case K.BNot{g}: neg_form(embed_bool_formula(g))
    case K.BAnd{a, b}: FAnd{embed_bool_formula(a), embed_bool_formula(b)}

def embed_lift(-f: K.BoolFormula, -g: K.BoolFormula, eq: {f == g : K.BoolFormula},
  d: SentenceProof(embed_bool_formula(g))) -> SentenceProof(embed_bool_formula(f)):
  omega_proof_of_eq(Nil{}, embed_bool_formula(f), embed_bool_formula(g),
    Equal.cong(K.BoolFormula, NNFForm, embed_bool_formula, f, g, eq), d)

def compass_bool_to_omega_proof(-f: K.BoolFormula, d: K.Derives(0n, f)) -> SentenceProof(embed_bool_formula(f)):
  match d:
    case K.DBAtomTrue{eq}: embed_lift(f, K.BAtom{True{}}, eq, PEq{TZero{}, TZero{}, {==}, {==}})
    case K.DBNotFalse{eq}: embed_lift(f, K.BNot{K.BAtom{False{}}}, eq, PNeq{TZero{}, TSucc{TZero{}}, {==}, {==}})
    case K.DBDoubleNeg{g, eq, sub}:
      embed_lift(f, K.BNot{K.BNot{g}}, eq, omega_double_neg_intro(Nil{}, embed_bool_formula(g), compass_bool_to_omega_proof(g, sub)))
    case K.DBAnd{a, b, eq, da, db}:
      embed_lift(f, K.BAnd{a, b}, eq, PAndIntro{embed_bool_formula(a), embed_bool_formula(b), {==},
        compass_bool_to_omega_proof(a, da), compass_bool_to_omega_proof(b, db)})
    case K.DBNotAndL{a, b, eq, da}:
      embed_lift(f, K.BNot{K.BAnd{a, b}}, eq, POrIntroL{neg_form(embed_bool_formula(a)), neg_form(embed_bool_formula(b)), {==},
        compass_bool_to_omega_proof(K.BNot{a}, da)})
    case K.DBNotAndR{a, b, eq, db}:
      embed_lift(f, K.BNot{K.BAnd{a, b}}, eq, POrIntroR{neg_form(embed_bool_formula(a)), neg_form(embed_bool_formula(b)), {==},
        compass_bool_to_omega_proof(K.BNot{b}, db)})

def eq_pred(+t1: ArithTerm, +t2: ArithTerm, +n: Nat) -> Bool:
  nat_eq_bool(eval(Con{n, Nil{}}, t1), eval(Con{n, Nil{}}, t2))

# Exact Π^0_1 Bridge: `∀n. t1(n) = t2(n)` in `OmegaProof` <-> `K.Derives(1n, K.Pi1(...))`
def compass_pi1_iff_omega_all_eq(+t1: ArithTerm, +t2: ArithTerm) ->
  B.PAnd<&0, &0,
    SentenceProof(FAll{FEq{t1, t2}}) -> K.Derives(1n, K.Pi1(n => eq_pred(t1, t2, n))),
    K.Derives(1n, K.Pi1(n => eq_pred(t1, t2, n))) -> SentenceProof(FAll{FEq{t1, t2}})>:
  B.AndIntro{
    d => K.DSOmega{n => K.BAtom{eq_pred(t1, t2, n)}, {==},
      +n => K.h_omega_atom_of_true(eq_pred(t1, t2, n),
        nat_eq_bool_complete(eval(Con{n, Nil{}}, t1), eval(Con{n, Nil{}}, t2), sentence_omega_sound(FAll{FEq{t1, t2}}, d)(n)))},
    dk => POmegaAll{FEq{t1, t2}, {==},
      +n => PEq{t1, t2, {==}, K.h_omega_sound(1n, K.Pi1(k => eq_pred(t1, t2, k)), dk)(n)}}
  }

# THEOREM 5 (UNIFIED `compass.bend` `H_ω` <-> `OmegaProof` BRIDGE):
def compass_h_omega_bridge() ->
  B.PAnd<&0, &0,
    B.PAnd<&0, &0, B.Not(K.Derives(0n, K.BAtom{False{}})), B.Not(SentenceProof(FFalse()))>,
    B.PAnd<&0, &0, K.Derives(0n, K.BAtom{False{}}) -> SentenceProof(FFalse()), SentenceProof(FFalse()) -> K.Derives(0n, K.BAtom{False{}})>>:
  B.AndIntro{
    B.AndIntro{K.h_omega_consistent(), omega_consistent()},
    B.AndIntro{dk => compass_bool_to_omega_proof(K.BAtom{False{}}, dk),
               d => B.Empty.elim(K.Derives(0n, K.BAtom{False{}}), omega_consistent()(d))}
  }

# --- Concrete Infinitary Peano Arithmetic Theorems Inside `OmegaProof` ---

def FormAddZeroR() -> NNFForm: FAll{FEq{TAdd{TVar{0n}, TZero{}}, TVar{0n}}}
def FormAddComm() -> NNFForm: FAll{FAll{FEq{TAdd{TVar{1n}, TVar{0n}}, TAdd{TVar{0n}, TVar{1n}}}}}
def FormMulComm() -> NNFForm: FAll{FAll{FEq{TMul{TVar{1n}, TVar{0n}}, TMul{TVar{0n}, TVar{1n}}}}}
def FormUnbounded() -> NNFForm: FAll{FEx{FGt{TVar{0n}, TVar{1n}}}}

def omega_thm_add_zero_r() -> SentenceProof(FormAddZeroR()):
  sentence_omega_complete(FormAddZeroR(), +n => N.nat_add_zero_r(n))
def omega_thm_add_comm() -> SentenceProof(FormAddComm()):
  sentence_omega_complete(FormAddComm(), +a => +b => N.nat_add_comm(a, b))
def omega_thm_mul_comm() -> SentenceProof(FormMulComm()):
  sentence_omega_complete(FormMulComm(), +a => +b => N.nat_mul_comm(a, b))
def omega_thm_unbounded() -> SentenceProof(FormUnbounded()):
  sentence_omega_complete(FormUnbounded(),
    +n => B.ExIntro{1n+n, B.ExIntro{0n, Equal.cong(Nat, Nat, t => 1n+t, Nat.add(n, 0n), n, N.nat_add_zero_r(n))}})

# First-Order Peano Primality (`v0 = p`): `2 ≤ p ∧ ∀d. ∀q. (d * q ≠ p ∨ d = 1 ∨ d = p)`
def FormIsPrime() -> NNFForm:
  FAnd{FLe{TSucc{TSucc{TZero{}}}, TVar{0n}},
    FAll{FAll{FOr{FNeq{TMul{TVar{1n}, TVar{0n}}, TVar{2n}}, FOr{FEq{TVar{1n}, TSucc{TZero{}}}, FEq{TVar{1n}, TVar{2n}}}}}}}

def prime_holds_lift(+p: Nat, +d: Nat, +q: Nat, r: B.POr<&2, &2, {d == 1n : Nat}, {d == p : Nat}>) ->
  B.POr<&0, &0, B.Not({N.nat_mul(d, q) == p : Nat}), B.POr<&0, &0, {d == 1n : Nat}, {d == p : Nat}>>:
  match r:
    case B.OrL{h1}: B.OrR{B.OrL{h1}}
    case B.OrR{hp_eq}: B.OrR{B.OrR{hp_eq}}
def prime_holds_step(+p: Nat, +hp: N.IsPrime(p), +d: Nat, +q: Nat,
  bv: Bool, hb: {nat_eq_bool(N.nat_mul(d, q), p) == bv : Bool}) ->
  B.POr<&0, &0, B.Not({N.nat_mul(d, q) == p : Nat}), B.POr<&0, &0, {d == 1n : Nat}, {d == p : Nat}>>:
  match bv hb:
    case False{} hf: B.OrL{nat_eq_bool_false_sound(N.nat_mul(d, q), p, hf)}
    case True{} ht: prime_holds_lift(p, d, q, N.prime_divisors(p, hp, d, B.ExIntro{q, nat_eq_bool_sound(N.nat_mul(d, q), p, ht)}))
def prime_holds(+env: List<&2, Nat>, +p: Nat, +hp: N.IsPrime(p)) -> HoldsInN(FormIsPrime(), Con{p, env}):
  B.AndIntro{N.prime_ge2(p, hp), +d => +q => prime_holds_step(p, hp, d, q, nat_eq_bool(N.nat_mul(d, q), p), {==})}
def omega_is_prime_proof(+env: List<&2, Nat>, +p: Nat, +hp: N.IsPrime(p)) -> OmegaProof<Con{p, env}, FormIsPrime()>:
  omega_complete(Con{p, env}, FormIsPrime(), prime_holds(env, p, hp))

# Genuine 3-alternation (`∀ ∃ ∀`) Peano theorem inside `OmegaProof` via `N.nat_factorize`:
def FormEveryGe2HasPrimeDivisor() -> NNFForm:
  FAll{FOr{FLe{TVar{0n}, TSucc{TZero{}}}, FEx{FAnd{FormIsPrime(), FEx{FEq{TMul{TVar{1n}, TVar{0n}}, TVar{2n}}}}}}}

def prime_divisor_of_factorization(+n2: Nat, pf: N.PrimeFactorization<2n+n2>) ->
  B.PEx<&2, &0, Nat, p => B.PAnd<&0, &0, HoldsInN(FormIsPrime(), Con{p, Con{2n+n2, Nil{}}}),
    B.PEx<&2, &0, Nat, q => {N.nat_mul(p, q) == 2n+n2 : Nat}>>>:
  match pf:
    case N.PFact{Nil{}, _, _, hprod}:
      B.Empty.elim(B.PEx<&2, &0, Nat, p => B.PAnd<&0, &0, HoldsInN(FormIsPrime(), Con{p, Con{2n+n2, Nil{}}}),
        B.PEx<&2, &0, Nat, q => {N.nat_mul(p, q) == 2n+n2 : Nat}>>>, N.nat_zero_ne_succ(n2, N.nat_succ_inj(0n, 1n+n2, hprod)))
    case N.PFact{Con{+p, +pt}, B.AndIntro{+hp, _}, _, hprod}:
      B.ExIntro{p, B.AndIntro{prime_holds(Con{2n+n2, Nil{}}, p, hp), B.ExIntro{N.list_prod(pt), hprod}}}
def every_ge2_has_prime_divisor_holds(+n: Nat) ->
  HoldsInN(FOr{FLe{TVar{0n}, TSucc{TZero{}}}, FEx{FAnd{FormIsPrime(), FEx{FEq{TMul{TVar{1n}, TVar{0n}}, TVar{2n}}}}}}, Con{n, Nil{}}):
  match n:
    case 0n: B.OrL{B.ExIntro{1n, {==}}}
    case 1n: B.OrL{B.ExIntro{0n, {==}}}
    case 2n+n2: B.OrR{prime_divisor_of_factorization(n2, N.nat_factorize(2n+n2, B.ExIntro{1n+n2, {==}}))}
def omega_thm_every_ge2_has_prime_divisor() -> SentenceProof(FormEveryGe2HasPrimeDivisor()):
  sentence_omega_complete(FormEveryGe2HasPrimeDivisor(), +n => every_ge2_has_prime_divisor_holds(n))

# Full Syntactic Prime Factorization Certificate inside `OmegaProof` for EVERY `n >= 1`:
def term_prod(ps: List<&2, Nat>) -> ArithTerm:
  match ps:
    case Nil{}: TSucc{TZero{}}
    case Con{p, rest}: TMul{numeral(p), term_prod(rest)}
def eval_term_prod(+env: List<&2, Nat>, +ps: List<&2, Nat>) -> {eval(env, term_prod(ps)) == N.list_prod(ps) : Nat}:
  match ps:
    case Nil{}: {==}
    case Con{+p, +rest}:
      %eval_numeral(env, p) : {N.nat_mul(eval(env, numeral(p)), eval(env, term_prod(rest))) == N.nat_mul(_, N.list_prod(rest)) : Nat}
      %eval_term_prod(env, rest) : {N.nat_mul(eval(env, numeral(p)), eval(env, term_prod(rest))) == N.nat_mul(eval(env, numeral(p)), _) : Nat}
      {==}

def AllOmegaPrime(ps: List<&2, Nat>) -> Type:
  match ps:
    case Nil{}: Unit
    case Con{+p, rest}: B.PAnd<&0, &0, OmegaProof<Con{p, Nil{}}, FormIsPrime()>, AllOmegaPrime(rest)>
def all_omega_prime_of_all_primes(+ps: List<&2, Nat>, +hp: N.AllPrimes(ps)) -> AllOmegaPrime(ps):
  match ps hp:
    case Nil{} _: Unit{}
    case Con{+p, +rest} B.AndIntro{+h1, +hrest}: B.AndIntro{omega_is_prime_proof(Nil{}, p, h1), all_omega_prime_of_all_primes(rest, hrest)}

type OmegaPrimeFactorization<-n: Nat> is Type:
  OPFact{ps: List<&2, Nat>, hprimes: AllOmegaPrime(ps), hsorted: N.SortedLe(2n, ps), hproof: SentenceProof(FEq{term_prod(ps), numeral(n)})}

def omega_thm_prime_factorization.go(+n: Nat, pf: N.PrimeFactorization<n>) -> OmegaPrimeFactorization<n>:
  match pf:
    case N.PFact{+ps, +hprimes, +hsorted, hprod}:
      heq = Equal.trans(Nat, eval(Nil{}, term_prod(ps)), N.list_prod(ps), eval(Nil{}, numeral(n)), eval_term_prod(Nil{}, ps),
        Equal.trans(Nat, N.list_prod(ps), n, eval(Nil{}, numeral(n)), hprod, Equal.sym(Nat, eval(Nil{}, numeral(n)), n, eval_numeral(Nil{}, n))))
      OPFact{ps, all_omega_prime_of_all_primes(ps, hprimes), hsorted, sentence_omega_complete(FEq{term_prod(ps), numeral(n)}, heq)}
def omega_thm_prime_factorization(+n: Nat, hpos: N.NatLe(1n, n)) -> OmegaPrimeFactorization<n>:
  omega_thm_prime_factorization.go(n, N.nat_factorize(n, hpos))
