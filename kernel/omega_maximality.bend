import Base
import ./rationals.bend as B
import ./omega_completeness.bend as OC

# ============================================================================
# Theory of N (`ToN`) - Constructive Global Uniqueness & Maximality of
# ω-Complete First-Order Peano Arithmetic (`kernel/omega_maximality.bend`)
#
# 100% pure constructive Bend 2: zero postulates, zero holes, zero escape
# hatches, strictly intuitionistic, mandatory termination. Imports strictly
# within `./` (`kernel/` only).
#
# Proves that `OC.OmegaProof` / `OC.SentenceProof` is the constructively
# unique maximal sound first-order arithmetic system:
#   1. Theory Interface & Concrete Systems (`TheorySound`,
#      `TheoryOmegaComplete`, `SoundOmegaTheory`, `OmegaTheory`, `TruthTheory`,
#      `DoubleNegOmegaTheory`).
#   2. Global Maximality (`sound_theory_embeds_in_omega`,
#      `sound_env_theory_embeds_in_omega`, `omega_embeds_in_complete_theory`,
#      `sound_omega_complete_equiv_omega`, `omega_no_proper_sound_extension`).
#   3. Global Uniqueness (`sound_omega_complete_bi_impl`,
#      `sound_omega_complete_unique_theorems`,
#      `sound_omega_complete_unique_symmetric`, `omega_vs_truth_unique`,
#      `omega_vs_double_neg_unique`).
#   4. Structural Transfer to Every Sound ω-Complete System
#      (`sound_omega_complete_consistent`,
#      `sound_omega_complete_no_contradiction`,
#      `sound_omega_complete_cut_admissible`,
#      `sound_omega_complete_double_neg_equiv`,
#      `complete_theory_proves_every_ge2_has_prime_divisor`).
#   5. Falsity Exclusion & Refutation Obstruction (`no_false_sentence_provable`,
#      `refuted_sentence_contradicts_omega`, `omega_refuted_contradicts_provable`,
#      `refuted_arith_sentence_contradicts_omega`,
#      `sound_theory_no_false_sentence`, `sound_theory_no_refuted_sentence`,
#      `consistent_omega_extension_rejects_refuted`).
#   6. Zero Incompleteness Gap & Quantifier-Free Dichotomy
#      (`no_true_sentence_escapes_omega`, `no_true_sentence_unprovable`,
#      `no_true_arith_sentence_escapes_omega`, `qf_sentence_syntactic_dichotomy`,
#      `qf_sentence_semantic_dichotomy`, `qf_sentence_exclusive_dichotomy`,
#      `qf_sentence_decidable_in_complete`).
#   7. Consistency-Refutation Equivalence & QF Constructive Upgrade
#      (`consistent_with_omega_not_refuted`,
#      `not_refuted_implies_consistent_with_omega`,
#      `consistent_with_omega_iff_not_refuted`, `unprovable_in_omega_not_true`,
#      `unprovable_iff_not_true`, `consistent_with_omega_qf_provable`).
#   8. Master Certificate (`OmegaMaximalityCert`, `ton_omega_maximality`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Theory Predicates, Packaged Systems & Concrete Inhabitants
# ----------------------------------------------------------------------------

def TheorySound(-T: OC.NNFForm -> Type) -> Type:
  @+f: OC.NNFForm -> T(f) -> OC.HoldsInN(f, Nil{})

def TheoryOmegaComplete(-T: OC.NNFForm -> Type) -> Type:
  @+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T(f)

type SoundOmegaTheory<-T: OC.NNFForm -> Type> is Type:
  MkSoundOmegaTheory{
    sound: @+f: OC.NNFForm -> T(f) -> OC.HoldsInN(f, Nil{}),
    complete: @+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T(f)
  }

def SoundOmegaTheory.sound(-T: OC.NNFForm -> Type, S: SoundOmegaTheory<T>) -> TheorySound(T):
  match S:
    case MkSoundOmegaTheory{s, _}: s

def SoundOmegaTheory.complete(-T: OC.NNFForm -> Type, S: SoundOmegaTheory<T>) -> TheoryOmegaComplete(T):
  match S:
    case MkSoundOmegaTheory{_, c}: c

# Three distinct concrete sound & ω-complete theories (anti-vacuity witnesses):
# (a) Syntactic infinitary ω-proof calculus (`OC.SentenceProof`)
def OmegaTheory(f: OC.NNFForm) -> Type:
  OC.SentenceProof(f)

def omega_is_sound() -> TheorySound(OmegaTheory):
  +f => dp => OC.sentence_omega_sound(f, dp)

def omega_is_omega_complete() -> TheoryOmegaComplete(OmegaTheory):
  +f => h => OC.sentence_omega_complete(f, h)

def omega_sound_omega_theory() -> SoundOmegaTheory<OmegaTheory>:
  MkSoundOmegaTheory{omega_is_sound(), omega_is_omega_complete()}

# (b) Standard-model semantic truth in `ℕ` (`OC.HoldsInN(_, Nil{})`)
def TruthTheory(f: OC.NNFForm) -> Type:
  OC.HoldsInN(f, Nil{})

def truth_is_sound() -> TheorySound(TruthTheory):
  +f => h => h

def truth_is_omega_complete() -> TheoryOmegaComplete(TruthTheory):
  +f => h => h

def truth_sound_omega_theory() -> SoundOmegaTheory<TruthTheory>:
  MkSoundOmegaTheory{truth_is_sound(), truth_is_omega_complete()}

# (c) Double-negated ω-provability (`OC.SentenceProof(neg_form(neg_form(f)))`)
def DoubleNegOmegaTheory(f: OC.NNFForm) -> Type:
  OC.SentenceProof(OC.neg_form(OC.neg_form(f)))

def double_neg_omega_is_sound() -> TheorySound(DoubleNegOmegaTheory):
  +f => ddn => OC.sentence_omega_sound(f, OC.omega_double_neg_elim(Nil{}, f, ddn))

def double_neg_omega_is_omega_complete() -> TheoryOmegaComplete(DoubleNegOmegaTheory):
  +f => h => OC.omega_double_neg_intro(Nil{}, f, OC.sentence_omega_complete(f, h))

def double_neg_omega_sound_omega_theory() -> SoundOmegaTheory<DoubleNegOmegaTheory>:
  MkSoundOmegaTheory{double_neg_omega_is_sound(), double_neg_omega_is_omega_complete()}

# ----------------------------------------------------------------------------
# 2. Global Maximality: Every Sound Arithmetic Theory Embeds in `OmegaProof`
# ----------------------------------------------------------------------------

# THEOREM 1 (UNIVERSAL EMBEDDING OF SOUND THEORIES):
# Any first-order arithmetic theory `T` sound in the standard model `ℕ`
# constructively embeds into `OC.SentenceProof`.
def sound_theory_embeds_in_omega(
  -T: OC.NNFForm -> Type,
  hsound: @+f: OC.NNFForm -> T(f) -> OC.HoldsInN(f, Nil{})
) -> @+f: OC.NNFForm -> T(f) -> OC.SentenceProof(f):
  +f => ht => OC.sentence_omega_complete(f, hsound(f, ht))

# Open-formula generalization over arbitrary environments `env : List<&2, Nat>`:
def sound_env_theory_embeds_in_omega(
  -T: List<&2, Nat> -> OC.NNFForm -> Type,
  hsound: @+env: List<&2, Nat> -> @+f: OC.NNFForm -> T(env, f) -> OC.HoldsInN(f, env)
) -> @+env: List<&2, Nat> -> @+f: OC.NNFForm -> T(env, f) -> OC.OmegaProof<env, f>:
  +env => +f => ht => OC.omega_complete(env, f, hsound(env, f, ht))

# Dual universality: `OC.SentenceProof` embeds into every ω-complete theory `T`.
def omega_embeds_in_complete_theory(
  -T: OC.NNFForm -> Type,
  hcomp: @+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T(f)
) -> @+f: OC.NNFForm -> OC.SentenceProof(f) -> T(f):
  +f => dp => hcomp(f, OC.sentence_omega_sound(f, dp))

# Canonical pointwise equivalence of any sound & ω-complete theory with `OmegaProof`.
def sound_omega_complete_equiv_omega(
  -T: OC.NNFForm -> Type,
  hsound: @+f: OC.NNFForm -> T(f) -> OC.HoldsInN(f, Nil{}),
  hcomp: @+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T(f),
  +f: OC.NNFForm
) -> B.PAnd<&0, &0, T(f) -> OC.SentenceProof(f), OC.SentenceProof(f) -> T(f)>:
  B.AndIntro{
    ht => OC.sentence_omega_complete(f, hsound(f, ht)),
    dp => hcomp(f, OC.sentence_omega_sound(f, dp))
  }

# No proper sound extension: any sound theory extending `OC.SentenceProof`
# has the exact same theorem set as `OC.SentenceProof`.
def omega_no_proper_sound_extension(
  -T: OC.NNFForm -> Type,
  hext: @+f: OC.NNFForm -> OC.SentenceProof(f) -> T(f),
  hsound: @+f: OC.NNFForm -> T(f) -> OC.HoldsInN(f, Nil{}),
  +f: OC.NNFForm
) -> B.PAnd<&0, &0, T(f) -> OC.SentenceProof(f), OC.SentenceProof(f) -> T(f)>:
  B.AndIntro{
    ht => OC.sentence_omega_complete(f, hsound(f, ht)),
    dp => hext(f, dp)
  }

# ----------------------------------------------------------------------------
# 3. Constructive Global Uniqueness of Sound ω-Complete Theories
# ----------------------------------------------------------------------------

# Pointwise bi-implication of theorem sets between any two sound, ω-complete systems.
def sound_omega_complete_bi_impl(
  -T1: OC.NNFForm -> Type,
  -T2: OC.NNFForm -> Type,
  hs1: @+f: OC.NNFForm -> T1(f) -> OC.HoldsInN(f, Nil{}),
  hc1: @+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T1(f),
  hs2: @+f: OC.NNFForm -> T2(f) -> OC.HoldsInN(f, Nil{}),
  hc2: @+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T2(f),
  +f: OC.NNFForm
) -> B.PAnd<&0, &0, T1(f) -> T2(f), T2(f) -> T1(f)>:
  B.AndIntro{
    h1 => hc2(f, hs1(f, h1)),
    h2 => hc1(f, hs2(f, h2))
  }

# THEOREM 2 (GLOBAL UNIQUENESS OF SOUND ω-COMPLETE ARITHMETIC):
# Any two sound and ω-complete arithmetic systems `T1, T2` prove the exact
# same sentences (`T1(f) <-> T2(f)`) AND coincide canonically with `OmegaProof`
# (`T1(f) <-> OC.SentenceProof(f)`).
def sound_omega_complete_unique_theorems(
  ~T1: OC.NNFForm -> Type,
  ~T2: OC.NNFForm -> Type,
  ~hs1: @+f: OC.NNFForm -> T1(f) -> OC.HoldsInN(f, Nil{}),
  ~hc1: @+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T1(f),
  ~hs2: @+f: OC.NNFForm -> T2(f) -> OC.HoldsInN(f, Nil{}),
  ~hc2: @+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T2(f)
) -> @+f: OC.NNFForm ->
  B.PAnd<&0, &0,
    B.PAnd<&0, &0, T1(f) -> T2(f), T2(f) -> T1(f)>,
    B.PAnd<&0, &0, T1(f) -> OC.SentenceProof(f), OC.SentenceProof(f) -> T1(f)>>:
  +f =>
  B.AndIntro{
    B.AndIntro{
      h1 => hc2(f, hs1(f, h1)),
      h2 => hc1(f, hs2(f, h2))
    },
    B.AndIntro{
      h1 => OC.sentence_omega_complete(f, hs1(f, h1)),
      dp => hc1(f, OC.sentence_omega_sound(f, dp))
    }
  }

# Full symmetric uniqueness (also including `T2(f) <-> OC.SentenceProof(f)`):
def sound_omega_complete_unique_symmetric(
  ~T1: OC.NNFForm -> Type,
  ~T2: OC.NNFForm -> Type,
  ~hs1: @+f: OC.NNFForm -> T1(f) -> OC.HoldsInN(f, Nil{}),
  ~hc1: @+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T1(f),
  ~hs2: @+f: OC.NNFForm -> T2(f) -> OC.HoldsInN(f, Nil{}),
  ~hc2: @+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T2(f)
) -> @+f: OC.NNFForm ->
  B.PAnd<&0, &0,
    B.PAnd<&0, &0, T1(f) -> T2(f), T2(f) -> T1(f)>,
    B.PAnd<&0, &0,
      B.PAnd<&0, &0, T1(f) -> OC.SentenceProof(f), OC.SentenceProof(f) -> T1(f)>,
      B.PAnd<&0, &0, T2(f) -> OC.SentenceProof(f), OC.SentenceProof(f) -> T2(f)>>>:
  +f =>
  B.AndIntro{
    B.AndIntro{
      h1 => hc2(f, hs1(f, h1)),
      h2 => hc1(f, hs2(f, h2))
    },
    B.AndIntro{
      B.AndIntro{
        h1 => OC.sentence_omega_complete(f, hs1(f, h1)),
        dp => hc1(f, OC.sentence_omega_sound(f, dp))
      },
      B.AndIntro{
        h2 => OC.sentence_omega_complete(f, hs2(f, h2)),
        dp => hc2(f, OC.sentence_omega_sound(f, dp))
      }
    }
  }

# Concrete anti-vacuity instantiations across distinct sound ω-complete systems:
def omega_vs_truth_unique() -> @+f: OC.NNFForm ->
  B.PAnd<&0, &0,
    B.PAnd<&0, &0, OmegaTheory(f) -> TruthTheory(f), TruthTheory(f) -> OmegaTheory(f)>,
    B.PAnd<&0, &0, OmegaTheory(f) -> OC.SentenceProof(f), OC.SentenceProof(f) -> OmegaTheory(f)>>:
  sound_omega_complete_unique_theorems(
    ~OmegaTheory, ~TruthTheory,
    ~omega_is_sound(), ~omega_is_omega_complete(),
    ~truth_is_sound(), ~truth_is_omega_complete())

def omega_vs_double_neg_unique() -> @+f: OC.NNFForm ->
  B.PAnd<&0, &0,
    B.PAnd<&0, &0, DoubleNegOmegaTheory(f) -> OmegaTheory(f), OmegaTheory(f) -> DoubleNegOmegaTheory(f)>,
    B.PAnd<&0, &0, DoubleNegOmegaTheory(f) -> OC.SentenceProof(f), OC.SentenceProof(f) -> DoubleNegOmegaTheory(f)>>:
  sound_omega_complete_unique_theorems(
    ~DoubleNegOmegaTheory, ~OmegaTheory,
    ~double_neg_omega_is_sound(), ~double_neg_omega_is_omega_complete(),
    ~omega_is_sound(), ~omega_is_omega_complete())

# ----------------------------------------------------------------------------
# 4. Structural Transfer to Every Sound ω-Complete Theory
# ----------------------------------------------------------------------------

# Every sound arithmetic theory is consistent (`T(FFalse()) -> Empty`).
def sound_omega_complete_consistent(
  -T: OC.NNFForm -> Type,
  hsound: @+f: OC.NNFForm -> T(f) -> OC.HoldsInN(f, Nil{})
) -> B.Not(T(OC.FFalse())):
  hfalse => OC.omega_consistent()(OC.sentence_omega_complete(OC.FFalse(), hsound(OC.FFalse(), hfalse)))

# Every sound arithmetic theory is non-contradictory.
def sound_omega_complete_no_contradiction.go(
  ~T: OC.NNFForm -> Type,
  ~hsound: @+g: OC.NNFForm -> T(g) -> OC.HoldsInN(g, Nil{}),
  +f: OC.NNFForm,
  pair: B.PAnd<&0, &0, T(f), T(OC.neg_form(f))>
) -> Empty:
  match pair:
    case B.AndIntro{hp, hn}:
      OC.holds_no_contradiction(Nil{}, f, hsound(f, hp), hsound(OC.neg_form(f), hn))

def sound_omega_complete_no_contradiction(
  ~T: OC.NNFForm -> Type,
  ~hsound: @+g: OC.NNFForm -> T(g) -> OC.HoldsInN(g, Nil{}),
  +f: OC.NNFForm
) -> B.Not(B.PAnd<&0, &0, T(f), T(OC.neg_form(f))>):
  pair => sound_omega_complete_no_contradiction.go(~T, ~hsound, f, pair)

# Schütte cut-admissibility (modus ponens) transfers to EVERY sound & ω-complete theory `T`.
def sound_omega_complete_cut_admissible(
  ~T: OC.NNFForm -> Type,
  ~hsound: @+g: OC.NNFForm -> T(g) -> OC.HoldsInN(g, Nil{}),
  ~hcomp: @+g: OC.NNFForm -> OC.HoldsInN(g, Nil{}) -> T(g),
  +phi: OC.NNFForm,
  +psi: OC.NNFForm,
  hp: T(phi),
  himp: T(OC.FOr{OC.neg_form(phi), psi})
) -> T(psi):
  hcomp(psi, OC.sentence_omega_sound(psi,
    OC.omega_cut(Nil{}, phi, psi,
      OC.sentence_omega_complete(phi, hsound(phi, hp)),
      OC.sentence_omega_complete(OC.FOr{OC.neg_form(phi), psi}, hsound(OC.FOr{OC.neg_form(phi), psi}, himp)))))

# Double-negation equivalence transfers to EVERY sound & ω-complete theory `T`.
def sound_omega_complete_double_neg_equiv(
  ~T: OC.NNFForm -> Type,
  ~hsound: @+g: OC.NNFForm -> T(g) -> OC.HoldsInN(g, Nil{}),
  ~hcomp: @+g: OC.NNFForm -> OC.HoldsInN(g, Nil{}) -> T(g),
  +f: OC.NNFForm
) -> B.PAnd<&0, &0, T(f) -> T(OC.neg_form(OC.neg_form(f))), T(OC.neg_form(OC.neg_form(f))) -> T(f)>:
  B.AndIntro{
    ht => hcomp(OC.neg_form(OC.neg_form(f)),
      OC.sentence_omega_sound(OC.neg_form(OC.neg_form(f)),
        OC.omega_double_neg_intro(Nil{}, f, OC.sentence_omega_complete(f, hsound(f, ht))))),
    hddn => hcomp(f,
      OC.sentence_omega_sound(f,
        OC.omega_double_neg_elim(Nil{}, f,
          OC.sentence_omega_complete(OC.neg_form(OC.neg_form(f)), hsound(OC.neg_form(OC.neg_form(f)), hddn)))))
  }

# Concrete Peano theorem transfer: every ω-complete theory proves that every n >= 2 has a prime divisor.
def complete_theory_proves_every_ge2_has_prime_divisor(
  -T: OC.NNFForm -> Type,
  hcomp: @+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T(f)
) -> T(OC.FormEveryGe2HasPrimeDivisor()):
  omega_embeds_in_complete_theory(T, hcomp)(
    OC.FormEveryGe2HasPrimeDivisor(),
    OC.omega_thm_every_ge2_has_prime_divisor())

# ----------------------------------------------------------------------------
# 5. Falsity Exclusion & Refutation Obstruction
# ----------------------------------------------------------------------------

# THEOREM 3A (NO FALSE SENTENCE PROVABLE):
# If `f` cannot hold in `ℕ`, then `f` has no `OC.SentenceProof`.
def no_false_sentence_provable(
  +f: OC.NNFForm,
  hfalse: OC.HoldsInN(f, Nil{}) -> Empty
) -> OC.SentenceProof(f) -> Empty:
  dp => hfalse(OC.sentence_omega_sound(f, dp))

# THEOREM 3B (REFUTED SENTENCE CONTRADICTS `OmegaProof`):
# If `~f` holds in `ℕ`, then adjoining or deriving `f` in `OmegaProof` derives `Empty`.
def refuted_sentence_contradicts_omega(
  +f: OC.NNFForm,
  href: OC.HoldsInN(OC.neg_form(f), Nil{})
) -> OC.SentenceProof(f) -> Empty:
  dp => OC.holds_no_contradiction(Nil{}, f, OC.sentence_omega_sound(f, dp), href)

# Syntactic variant: a proof of `~f` contradicts any proof of `f`.
def omega_refuted_contradicts_provable(
  +f: OC.NNFForm,
  dneg: OC.SentenceProof(OC.neg_form(f))
) -> OC.SentenceProof(f) -> Empty:
  dp => OC.omega_no_contradiction(Nil{}, f)(B.AndIntro{dp, dneg})

# Surface first-order language (`OC.ArithForm`) refutation obstruction via `OC.to_nnf_neg`:
def refuted_arith_sentence_contradicts_omega(
  +a: OC.ArithForm,
  href: OC.HoldsInN(OC.to_nnf(a, False{}), Nil{})
) -> OC.SentenceProof(OC.to_nnf(a, True{})) -> Empty:
  refuted_sentence_contradicts_omega(
    OC.to_nnf(a, True{}),
    B.Eq.subst(OC.NNFForm, phi => OC.HoldsInN(phi, Nil{}),
      OC.to_nnf(a, False{}), OC.neg_form(OC.to_nnf(a, True{})),
      OC.to_nnf_neg(a), href))

# Any sound theory `T` rejects semantically false sentences and refuted sentences.
def sound_theory_no_false_sentence(
  -T: OC.NNFForm -> Type,
  hsound: @+f: OC.NNFForm -> T(f) -> OC.HoldsInN(f, Nil{}),
  +f: OC.NNFForm,
  hfalse: OC.HoldsInN(f, Nil{}) -> Empty
) -> T(f) -> Empty:
  ht => hfalse(hsound(f, ht))

def sound_theory_no_refuted_sentence(
  -T: OC.NNFForm -> Type,
  hsound: @+f: OC.NNFForm -> T(f) -> OC.HoldsInN(f, Nil{}),
  +f: OC.NNFForm,
  href: OC.HoldsInN(OC.neg_form(f), Nil{})
) -> T(f) -> Empty:
  ht => OC.holds_no_contradiction(Nil{}, f, hsound(f, ht), href)

# Purely syntactic maximality (Lindenbaum/Post obstruction):
# Even without assuming semantic soundness of `T`, ANY non-contradictory
# extension `T` of `OC.SentenceProof` rejects every sentence refuted in `ℕ`.
def consistent_omega_extension_rejects_refuted(
  -T: OC.NNFForm -> Type,
  hext: @+g: OC.NNFForm -> OC.SentenceProof(g) -> T(g),
  hnc: @+g: OC.NNFForm -> T(g) -> T(OC.neg_form(g)) -> Empty,
  +f: OC.NNFForm,
  href: OC.HoldsInN(OC.neg_form(f), Nil{})
) -> T(f) -> Empty:
  htf => hnc(f, htf, hext(OC.neg_form(f), OC.sentence_omega_complete(OC.neg_form(f), href)))

# ----------------------------------------------------------------------------
# 6. Zero Gödel Incompleteness Gap & Quantifier-Free Syntactic Dichotomy
# ----------------------------------------------------------------------------

# THEOREM 4A (ZERO INCOMPLETENESS GAP):
# Every sentence true in `ℕ` has a constructive `OC.SentenceProof`.
def no_true_sentence_escapes_omega(
  +f: OC.NNFForm,
  htrue: OC.HoldsInN(f, Nil{})
) -> OC.SentenceProof(f):
  OC.sentence_omega_complete(f, htrue)

# No true sentence can be unprovable in `OmegaProof`.
def no_true_sentence_unprovable(
  +f: OC.NNFForm,
  htrue: OC.HoldsInN(f, Nil{}),
  hunprov: OC.SentenceProof(f) -> Empty
) -> Empty:
  hunprov(no_true_sentence_escapes_omega(f, htrue))

# Surface first-order language (`OC.ArithForm`) lift via `OC.to_nnf`.
def no_true_arith_sentence_escapes_omega(
  +a: OC.ArithForm,
  htrue: OC.HoldsInN(OC.to_nnf(a, True{}), Nil{})
) -> OC.SentenceProof(OC.to_nnf(a, True{})):
  no_true_sentence_escapes_omega(OC.to_nnf(a, True{}), htrue)

# THEOREM 4B (CONSTRUCTIVE SYNTACTIC DICHOTOMY FOR QUANTIFIER-FREE SENTENCES):
# Every quantifier-free sentence `f` (`OC.IsQF(f)`) is constructively decided
# syntactically in `OmegaProof`: either `SentenceProof(f)` or `SentenceProof(~f)`.
def qf_sentence_syntactic_dichotomy(
  +f: OC.NNFForm,
  hqf: OC.IsQF(f)
) -> B.POr<&0, &0, OC.SentenceProof(f), OC.SentenceProof(OC.neg_form(f))>:
  OC.qf_dec(Nil{}, f, hqf)

# Exclusive syntactic dichotomy for quantifier-free sentences (decided and never both):
def qf_sentence_exclusive_dichotomy(
  +f: OC.NNFForm,
  hqf: OC.IsQF(f)
) ->
  B.PAnd<&0, &0,
    B.POr<&0, &0, OC.SentenceProof(f), OC.SentenceProof(OC.neg_form(f))>,
    B.Not(B.PAnd<&0, &0, OC.SentenceProof(f), OC.SentenceProof(OC.neg_form(f))>)>:
  B.AndIntro{
    qf_sentence_syntactic_dichotomy(f, hqf),
    OC.omega_no_contradiction(Nil{}, f)
  }

# Semantic dichotomy corollary for quantifier-free sentences:
def qf_sentence_semantic_dichotomy.map(
  +f: OC.NNFForm,
  r: B.POr<&0, &0, OC.SentenceProof(f), OC.SentenceProof(OC.neg_form(f))>
) -> B.POr<&0, &0, OC.HoldsInN(f, Nil{}), OC.HoldsInN(OC.neg_form(f), Nil{})>:
  match r:
    case B.OrL{dp}: B.OrL{OC.sentence_omega_sound(f, dp)}
    case B.OrR{dn}: B.OrR{OC.sentence_omega_sound(OC.neg_form(f), dn)}

def qf_sentence_semantic_dichotomy(
  +f: OC.NNFForm,
  hqf: OC.IsQF(f)
) -> B.POr<&0, &0, OC.HoldsInN(f, Nil{}), OC.HoldsInN(OC.neg_form(f), Nil{})>:
  qf_sentence_semantic_dichotomy.map(f, qf_sentence_syntactic_dichotomy(f, hqf))

# Every ω-complete theory `T` constructively decides every quantifier-free sentence:
def qf_sentence_decidable_in_complete.map(
  -T: OC.NNFForm -> Type,
  hcomp: @+g: OC.NNFForm -> OC.HoldsInN(g, Nil{}) -> T(g),
  +f: OC.NNFForm,
  r: B.POr<&0, &0, OC.HoldsInN(f, Nil{}), OC.HoldsInN(OC.neg_form(f), Nil{})>
) -> B.POr<&0, &0, T(f), T(OC.neg_form(f))>:
  match r:
    case B.OrL{hp}: B.OrL{hcomp(f, hp)}
    case B.OrR{hn}: B.OrR{hcomp(OC.neg_form(f), hn)}

def qf_sentence_decidable_in_complete(
  -T: OC.NNFForm -> Type,
  hcomp: @+g: OC.NNFForm -> OC.HoldsInN(g, Nil{}) -> T(g),
  +f: OC.NNFForm,
  hqf: OC.IsQF(f)
) -> B.POr<&0, &0, T(f), T(OC.neg_form(f))>:
  qf_sentence_decidable_in_complete.map(T, hcomp, f, qf_sentence_semantic_dichotomy(f, hqf))

# ----------------------------------------------------------------------------
# 7. Consistency-Refutation Boundary & Constructive QF Upgrade
# ----------------------------------------------------------------------------

# THEOREM 5 (CONSISTENT WITH `OmegaProof` => NOT REFUTED IN `ℕ`):
# If `~f` is unprovable in `OmegaProof`, then `~f` cannot hold in `ℕ`.
def consistent_with_omega_not_refuted(
  +f: OC.NNFForm,
  hcons: OC.SentenceProof(OC.neg_form(f)) -> Empty
) -> OC.HoldsInN(OC.neg_form(f), Nil{}) -> Empty:
  hneg => hcons(OC.sentence_omega_complete(OC.neg_form(f), hneg))

# Exact converse: if `~f` cannot hold in `ℕ`, then `~f` is unprovable in `OmegaProof`.
def not_refuted_implies_consistent_with_omega(
  +f: OC.NNFForm,
  hnotref: OC.HoldsInN(OC.neg_form(f), Nil{}) -> Empty
) -> OC.SentenceProof(OC.neg_form(f)) -> Empty:
  dneg => hnotref(OC.sentence_omega_sound(OC.neg_form(f), dneg))

# Exact constructive bi-implication between consistency with `OmegaProof` and non-refutation in `ℕ`.
def consistent_with_omega_iff_not_refuted(+f: OC.NNFForm) ->
  B.PAnd<&0, &0,
    (OC.SentenceProof(OC.neg_form(f)) -> Empty) -> (OC.HoldsInN(OC.neg_form(f), Nil{}) -> Empty),
    (OC.HoldsInN(OC.neg_form(f), Nil{}) -> Empty) -> (OC.SentenceProof(OC.neg_form(f)) -> Empty)>:
  B.AndIntro{
    hcons => consistent_with_omega_not_refuted(f, hcons),
    hnotref => not_refuted_implies_consistent_with_omega(f, hnotref)
  }

# Dual constructive bi-implication: unprovability in `OmegaProof` <-> semantic falsity in `ℕ`.
def unprovable_in_omega_not_true(
  +f: OC.NNFForm,
  hunprov: OC.SentenceProof(f) -> Empty
) -> OC.HoldsInN(f, Nil{}) -> Empty:
  htrue => hunprov(OC.sentence_omega_complete(f, htrue))

def unprovable_iff_not_true(+f: OC.NNFForm) ->
  B.PAnd<&0, &0,
    (OC.SentenceProof(f) -> Empty) -> (OC.HoldsInN(f, Nil{}) -> Empty),
    (OC.HoldsInN(f, Nil{}) -> Empty) -> (OC.SentenceProof(f) -> Empty)>:
  B.AndIntro{
    hunprov => unprovable_in_omega_not_true(f, hunprov),
    hfalse => no_false_sentence_provable(f, hfalse)
  }

# Constructive upgrade on the quantifier-free fragment:
# For any QF sentence `f`, consistency with `OmegaProof` constructively yields `SentenceProof(f)`.
def consistent_with_omega_qf_provable.go(
  +f: OC.NNFForm,
  hcons: OC.SentenceProof(OC.neg_form(f)) -> Empty,
  r: B.POr<&0, &0, OC.SentenceProof(f), OC.SentenceProof(OC.neg_form(f))>
) -> OC.SentenceProof(f):
  match r:
    case B.OrL{dp}: dp
    case B.OrR{dn}: B.Empty.elim(OC.SentenceProof(f), hcons(dn))

def consistent_with_omega_qf_provable(
  +f: OC.NNFForm,
  hqf: OC.IsQF(f),
  hcons: OC.SentenceProof(OC.neg_form(f)) -> Empty
) -> OC.SentenceProof(f):
  consistent_with_omega_qf_provable.go(f, hcons, qf_sentence_syntactic_dichotomy(f, hqf))

# ----------------------------------------------------------------------------
# 8. Master Certificate `OmegaMaximalityCert` & Unconditional Witness
# ----------------------------------------------------------------------------

type OmegaMaximalityCert is Type:
  MkOmegaMaximalityCert{
    # 1. Global Maximality (Universal Embedding of Every Sound Arithmetic Theory)
    embeds_sound:
      @-T: (OC.NNFForm -> Type) ->
      (@+f: OC.NNFForm -> T(f) -> OC.HoldsInN(f, Nil{})) ->
      @+f: OC.NNFForm -> T(f) -> OC.SentenceProof(f),
    no_proper_sound_ext:
      @-T: (OC.NNFForm -> Type) ->
      (@+f: OC.NNFForm -> OC.SentenceProof(f) -> T(f)) ->
      (@+f: OC.NNFForm -> T(f) -> OC.HoldsInN(f, Nil{})) ->
      @+f: OC.NNFForm -> B.PAnd<&0, &0, T(f) -> OC.SentenceProof(f), OC.SentenceProof(f) -> T(f)>,
    # 2. Constructive Global Uniqueness (Bi-implication & Canonical Equivalence with `OmegaProof`)
    unique_bi_impl:
      @-T1: (OC.NNFForm -> Type) ->
      @-T2: (OC.NNFForm -> Type) ->
      (@+f: OC.NNFForm -> T1(f) -> OC.HoldsInN(f, Nil{})) ->
      (@+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T1(f)) ->
      (@+f: OC.NNFForm -> T2(f) -> OC.HoldsInN(f, Nil{})) ->
      (@+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T2(f)) ->
      @+f: OC.NNFForm -> B.PAnd<&0, &0, T1(f) -> T2(f), T2(f) -> T1(f)>,
    canonical_equiv_omega:
      @-T: (OC.NNFForm -> Type) ->
      (@+f: OC.NNFForm -> T(f) -> OC.HoldsInN(f, Nil{})) ->
      (@+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T(f)) ->
      @+f: OC.NNFForm -> B.PAnd<&0, &0, T(f) -> OC.SentenceProof(f), OC.SentenceProof(f) -> T(f)>,
    # 3. Falsity Exclusion & Refutation Obstruction
    no_false_provable:
      @+f: OC.NNFForm -> (OC.HoldsInN(f, Nil{}) -> Empty) -> OC.SentenceProof(f) -> Empty,
    refuted_contradicts:
      @+f: OC.NNFForm -> OC.HoldsInN(OC.neg_form(f), Nil{}) -> OC.SentenceProof(f) -> Empty,
    refuted_arith_contradicts:
      @+a: OC.ArithForm -> OC.HoldsInN(OC.to_nnf(a, False{}), Nil{}) -> OC.SentenceProof(OC.to_nnf(a, True{})) -> Empty,
    consistent_ext_rejects_refuted:
      @-T: (OC.NNFForm -> Type) ->
      (@+g: OC.NNFForm -> OC.SentenceProof(g) -> T(g)) ->
      (@+g: OC.NNFForm -> T(g) -> T(OC.neg_form(g)) -> Empty) ->
      @+f: OC.NNFForm -> OC.HoldsInN(OC.neg_form(f), Nil{}) -> T(f) -> Empty,
    # 4. Zero Incompleteness Gap & QF Syntactic Dichotomy
    no_true_escapes:
      @+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> OC.SentenceProof(f),
    qf_dichotomy:
      @+f: OC.NNFForm -> OC.IsQF(f) -> B.POr<&0, &0, OC.SentenceProof(f), OC.SentenceProof(OC.neg_form(f))>,
    qf_exclusive_dichotomy:
      @+f: OC.NNFForm -> OC.IsQF(f) ->
        B.PAnd<&0, &0,
          B.POr<&0, &0, OC.SentenceProof(f), OC.SentenceProof(OC.neg_form(f))>,
          B.Not(B.PAnd<&0, &0, OC.SentenceProof(f), OC.SentenceProof(OC.neg_form(f))>)>,
    # 5. Consistency-Refutation Equivalence & QF Constructive Upgrade
    consistent_not_refuted:
      @+f: OC.NNFForm -> (OC.SentenceProof(OC.neg_form(f)) -> Empty) -> OC.HoldsInN(OC.neg_form(f), Nil{}) -> Empty,
    consistent_iff_not_refuted:
      @+f: OC.NNFForm ->
        B.PAnd<&0, &0,
          (OC.SentenceProof(OC.neg_form(f)) -> Empty) -> (OC.HoldsInN(OC.neg_form(f), Nil{}) -> Empty),
          (OC.HoldsInN(OC.neg_form(f), Nil{}) -> Empty) -> (OC.SentenceProof(OC.neg_form(f)) -> Empty)>,
    consistent_qf_provable:
      @+f: OC.NNFForm -> OC.IsQF(f) -> (OC.SentenceProof(OC.neg_form(f)) -> Empty) -> OC.SentenceProof(f),
    # 6. Anti-Vacuity: Distinct Concrete Sound ω-Complete Systems & Consistency
    omega_theory_wit: SoundOmegaTheory<OmegaTheory>,
    truth_theory_wit: SoundOmegaTheory<TruthTheory>,
    double_neg_theory_wit: SoundOmegaTheory<DoubleNegOmegaTheory>,
    omega_consistent_wit: B.Not(OC.SentenceProof(OC.FFalse()))
  }

def ton_omega_maximality() -> OmegaMaximalityCert:
  MkOmegaMaximalityCert{
    T => hsound => sound_theory_embeds_in_omega(T, hsound),
    T => hext => hsound => +f => omega_no_proper_sound_extension(T, hext, hsound, f),
    T1 => T2 => hs1 => hc1 => hs2 => hc2 => +f => sound_omega_complete_bi_impl(T1, T2, hs1, hc1, hs2, hc2, f),
    T => hsound => hcomp => +f => sound_omega_complete_equiv_omega(T, hsound, hcomp, f),
    +f => hfalse => no_false_sentence_provable(f, hfalse),
    +f => href => refuted_sentence_contradicts_omega(f, href),
    +a => href => refuted_arith_sentence_contradicts_omega(a, href),
    T => hext => hnc => +f => href => consistent_omega_extension_rejects_refuted(T, hext, hnc, f, href),
    +f => htrue => no_true_sentence_escapes_omega(f, htrue),
    +f => hqf => qf_sentence_syntactic_dichotomy(f, hqf),
    +f => hqf => qf_sentence_exclusive_dichotomy(f, hqf),
    +f => hcons => consistent_with_omega_not_refuted(f, hcons),
    +f => consistent_with_omega_iff_not_refuted(f),
    +f => hqf => hcons => consistent_with_omega_qf_provable(f, hqf, hcons),
    omega_sound_omega_theory(),
    truth_sound_omega_theory(),
    double_neg_omega_sound_omega_theory(),
    OC.omega_consistent()
  }
