import ProofConstruction.Arithmetic

/-!+Explicit management of hypotheses for finite construction certificates.

Restriction is proved by induction over certificate constructors; it does not
turn arbitrary semantic equalities into certificates. Combining certificates
keeps all their original domain conditions. Logical case splitting is stated
at the semantic proposition level, without adding a certificate constructor.
-/
namespace ProofConstruction.Arithmetic
open RHSerialization.Native
noncomputable section

theorem DefinedOn.restrict {D E : ℂ → Prop} {a : Expr}
    (h : DefinedOn D a) (subset : ∀ z, E z → D z) : DefinedOn E a :=
  fun z hz => h z (subset z hz)

theorem NonzeroOn.restrict {D E : ℂ → Prop} {a : Expr}
    (h : NonzeroOn D a) (subset : ∀ z, E z → D z) : NonzeroOn E a :=
  fun z hz => h z (subset z hz)

/-- A proof on a domain remains a proof when its hypotheses are strengthened. -/
theorem Certificate.restrict {D E : ℂ → Prop} {a b : Expr}
    (certificate : Certificate D a b) (subset : ∀ z, E z → D z) :
    Certificate E a b := by
  induction certificate with
  | refl ha => exact .refl (ha.restrict subset)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | windCongr _ _ ih₁ ih₂ => exact .windCongr ih₁ ih₂
  | spinCongr _ _ ih₁ ih₂ => exact .spinCongr ih₁ ih₂
  | clickCongr k _ hn ih => exact .clickCongr k ih (hn.restrict subset)
  | rootCongr _ _ hd ha ihd iha =>
    exact .rootCongr ihd iha (hd.restrict subset) (ha.restrict subset)
  | powerCongr _ _ ha iha ihe => exact .powerCongr iha ihe (ha.restrict subset)
  | windAssoc a b c ha hb hc =>
    exact .windAssoc a b c (ha.restrict subset) (hb.restrict subset) (hc.restrict subset)
  | windComm a b ha hb => exact .windComm a b (ha.restrict subset) (hb.restrict subset)
  | windZero a ha => exact .windZero a (ha.restrict subset)
  | spinAssoc a b c ha hb hc =>
    exact .spinAssoc a b c (ha.restrict subset) (hb.restrict subset) (hc.restrict subset)
  | spinComm a b ha hb => exact .spinComm a b (ha.restrict subset) (hb.restrict subset)
  | spinUnit a ha => exact .spinUnit a (ha.restrict subset)
  | distributivity a b c ha hb hc =>
    exact .distributivity a b c (ha.restrict subset) (hb.restrict subset) (hc.restrict subset)
  | signedClickCancellation k operand hd hn =>
    exact .signedClickCancellation k operand (hd.restrict subset) (hn.restrict subset)
  | reciprocalCancellation a hd hn =>
    exact .reciprocalCancellation a (hd.restrict subset) (hn.restrict subset)
  | spinCancel _ hn ih => exact .spinCancel ih (hn.restrict subset)
  | ringAsClicks r => exact .ringAsClicks r
  | clicksWind k l => exact .clicksWind k l
  | clicksSpin k l => exact .clicksSpin k l

/-- Transitivity retains both certificates' domain hypotheses. -/
theorem Certificate.transOnIntersection {D E : ℂ → Prop} {a b c : Expr}
    (first : Certificate D a b) (second : Certificate E b c) :
    Certificate (fun z => D z ∧ E z) a c :=
  .trans (first.restrict (fun _ h => h.1)) (second.restrict (fun _ h => h.2))

theorem Certificate.windOnIntersection {D E : ℂ → Prop} {a a' b b' : Expr}
    (first : Certificate D a a') (second : Certificate E b b') :
    Certificate (fun z => D z ∧ E z) (.wind a b) (.wind a' b') :=
  .windCongr (first.restrict (fun _ h => h.1)) (second.restrict (fun _ h => h.2))

theorem Certificate.spinOnIntersection {D E : ℂ → Prop} {a a' b b' : Expr}
    (first : Certificate D a a') (second : Certificate E b b') :
    Certificate (fun z => D z ∧ E z) (.spin a b) (.spin a' b') :=
  .spinCongr (first.restrict (fun _ h => h.1)) (second.restrict (fun _ h => h.2))

/-- Nonzero side conditions can themselves be transported across a certificate. -/
theorem Certificate.nonzero_iff {D : ℂ → Prop} {a b : Expr}
    (certificate : Certificate D a b) : NonzeroOn D a ↔ NonzeroOn D b := by
  constructor
  · intro ha z hz
    rw [← (certificate.sound z hz).2.2]
    exact ha z hz
  · intro hb z hz
    rw [(certificate.sound z hz).2.2]
    exact hb z hz

/-- Logical case coverage combines semantic statements, rather than silently
discarding the domains or introducing an arbitrary-equality certificate rule. -/
theorem equivalentOn_union_iff {D E : ℂ → Prop} {a b : Expr} :
    EquivalentOn (fun z => D z ∨ E z) a b ↔
      EquivalentOn D a b ∧ EquivalentOn E a b := by
  constructor
  · intro h
    exact ⟨fun z hz => h z (Or.inl hz), fun z hz => h z (Or.inr hz)⟩
  · rintro ⟨hd, he⟩ z (hz | hz)
    · exact hd z hz
    · exact he z hz

#print axioms Certificate.restrict
#print axioms Certificate.transOnIntersection
#print axioms Certificate.nonzero_iff
#print axioms equivalentOn_union_iff

end
end ProofConstruction.Arithmetic
