import Kernel

open N1

-- child-order
def record_0 : Proof (.placement (.center [(.center [(.center [])]), (.center [])]) (.center [(.center []), (.center [(.center [])])])) :=
  (.placement (Placement.trans (Placement.trans (Placement.refl (.center [(.center [(.center [])]), (.center [])])) (Placement.swap [] (.center [(.center [])]) (.center []) [])) (Placement.symm (Placement.refl (.center [(.center []), (.center [(.center [])])])))))
example : record_0.holes = [] := rfl
theorem record_0_closed (line : Shape → ℕ) :
    Claim.holds line (.placement (.center [(.center [(.center [])]), (.center [])]) (.center [(.center []), (.center [(.center [])])])) := record_0.closed rfl line
#print axioms record_0_closed

-- reverse-order
def record_1 : Proof (.placement (.center [(.center []), (.center [(.center [])])]) (.center [(.center [(.center [])]), (.center [])])) :=
  (.placement (Placement.trans (Placement.refl (.center [(.center []), (.center [(.center [])])])) (Placement.trans (Placement.symm (Placement.trans (Placement.trans (Placement.refl (.center [(.center [(.center [])]), (.center [])])) (Placement.swap [] (.center [(.center [])]) (.center []) [])) (Placement.symm (Placement.refl (.center [(.center []), (.center [(.center [])])]))))) (Placement.refl (.center [(.center [(.center [])]), (.center [])])))))
example : record_1.holes = [] := rfl
theorem record_1_closed (line : Shape → ℕ) :
    Claim.holds line (.placement (.center [(.center []), (.center [(.center [])])]) (.center [(.center [(.center [])]), (.center [])])) := record_1.closed rfl line
#print axioms record_1_closed

-- round-trip
def record_2 : Proof (.placement (.center [(.center [(.center [])]), (.center [])]) (.center [(.center [(.center [])]), (.center [])])) :=
  (.placement (Placement.trans (Placement.refl (.center [(.center [(.center [])]), (.center [])])) (Placement.trans (Placement.trans (Placement.trans (Placement.refl (.center [(.center [(.center [])]), (.center [])])) (Placement.swap [] (.center [(.center [])]) (.center []) [])) (Placement.symm (Placement.refl (.center [(.center []), (.center [(.center [])])])))) (Placement.trans (Placement.refl (.center [(.center []), (.center [(.center [])])])) (Placement.trans (Placement.trans (Placement.refl (.center [(.center []), (.center [(.center [])])])) (Placement.trans (Placement.symm (Placement.trans (Placement.trans (Placement.refl (.center [(.center [(.center [])]), (.center [])])) (Placement.swap [] (.center [(.center [])]) (.center []) [])) (Placement.symm (Placement.refl (.center [(.center []), (.center [(.center [])])]))))) (Placement.refl (.center [(.center [(.center [])]), (.center [])])))) (Placement.refl (.center [(.center [(.center [])]), (.center [])])))))))
example : record_2.holes = [] := rfl
theorem record_2_closed (line : Shape → ℕ) :
    Claim.holds line (.placement (.center [(.center [(.center [])]), (.center [])]) (.center [(.center [(.center [])]), (.center [])])) := record_2.closed rfl line
#print axioms record_2_closed

-- new-center
def record_3 : Proof (.placement (.center [(.center [(.center [(.center [])]), (.center [])])]) (.center [(.center [(.center []), (.center [(.center [])])])])) :=
  (.placement (Placement.trans (Placement.refl (.center [(.center [(.center [(.center [])]), (.center [])])])) (Placement.trans (Placement.wrap (Placement.trans (Placement.trans (Placement.refl (.center [(.center [(.center [])]), (.center [])])) (Placement.swap [] (.center [(.center [])]) (.center []) [])) (Placement.symm (Placement.refl (.center [(.center []), (.center [(.center [])])]))))) (Placement.refl (.center [(.center [(.center []), (.center [(.center [])])])])))))
example : record_3.holes = [] := rfl
theorem record_3_closed (line : Shape → ℕ) :
    Claim.holds line (.placement (.center [(.center [(.center [(.center [])]), (.center [])])]) (.center [(.center [(.center []), (.center [(.center [])])])])) := record_3.closed rfl line
#print axioms record_3_closed

-- merge-centers
def record_4 : Proof (.placement (.center [(.center [(.center [])]), (.center []), (.center []), (.center [(.center [])])]) (.center [(.center []), (.center [(.center [])]), (.center [(.center [])]), (.center [])])) :=
  (.placement (Placement.trans (Placement.refl (.center [(.center [(.center [])]), (.center []), (.center []), (.center [(.center [])])])) (Placement.trans (Placement.merge (Placement.trans (Placement.trans (Placement.refl (.center [(.center [(.center [])]), (.center [])])) (Placement.swap [] (.center [(.center [])]) (.center []) [])) (Placement.symm (Placement.refl (.center [(.center []), (.center [(.center [])])])))) (Placement.trans (Placement.refl (.center [(.center []), (.center [(.center [])])])) (Placement.trans (Placement.symm (Placement.trans (Placement.trans (Placement.refl (.center [(.center [(.center [])]), (.center [])])) (Placement.swap [] (.center [(.center [])]) (.center []) [])) (Placement.symm (Placement.refl (.center [(.center []), (.center [(.center [])])]))))) (Placement.refl (.center [(.center [(.center [])]), (.center [])]))))) (Placement.refl (.center [(.center []), (.center [(.center [])]), (.center [(.center [])]), (.center [])])))))
example : record_4.holes = [] := rfl
theorem record_4_closed (line : Shape → ℕ) :
    Claim.holds line (.placement (.center [(.center [(.center [])]), (.center []), (.center []), (.center [(.center [])])]) (.center [(.center []), (.center [(.center [])]), (.center [(.center [])]), (.center [])])) := record_4.closed rfl line
#print axioms record_4_closed

-- line-seven-eight
def record_5 : Proof (.next (.center [(.center [(.center []), (.center [])])]) (.center [(.center []), (.center []), (.center [])])) :=
  (.lineHole ⟨"agreeing-line.7-to-8", (.center [(.center [(.center []), (.center [])])]), (.center [(.center []), (.center []), (.center [])])⟩)
example : record_5.holes = [⟨"agreeing-line.7-to-8", (.center [(.center [(.center []), (.center [])])]), (.center [(.center []), (.center []), (.center [])])⟩] := rfl
theorem record_5_conditional (line : Shape → ℕ)
    (holes : ∀ h ∈ record_5.holes, h.holds line) :
    Claim.holds line (.next (.center [(.center [(.center []), (.center [])])]) (.center [(.center []), (.center []), (.center [])])) := record_5.sound line holes
#print axioms record_5_conditional

-- line-reordered
def record_6 : Proof (.next (.center [(.center [(.center [])]), (.center [])]) (.center [(.center [(.center []), (.center [])])])) :=
  (.lineHole ⟨"agreeing-line.6-to-7", (.center [(.center [(.center [])]), (.center [])]), (.center [(.center [(.center []), (.center [])])])⟩)
example : record_6.holes = [⟨"agreeing-line.6-to-7", (.center [(.center [(.center [])]), (.center [])]), (.center [(.center [(.center []), (.center [])])])⟩] := rfl
theorem record_6_conditional (line : Shape → ℕ)
    (holes : ∀ h ∈ record_6.holes, h.holds line) :
    Claim.holds line (.next (.center [(.center [(.center [])]), (.center [])]) (.center [(.center [(.center []), (.center [])])])) := record_6.sound line holes
#print axioms record_6_conditional

-- same-line-record
def record_7 : Proof (.next (.center [(.center []), (.center [(.center [])])]) (.center [(.center [(.center []), (.center [])])])) :=
  (.transport (Placement.trans (Placement.trans (Placement.refl (.center [(.center [(.center [])]), (.center [])])) (Placement.swap [] (.center [(.center [])]) (.center []) [])) (Placement.symm (Placement.refl (.center [(.center []), (.center [(.center [])])])))) (Placement.refl (.center [(.center [(.center []), (.center [])])])) record_6)
example : record_7.holes = [⟨"agreeing-line.6-to-7", (.center [(.center [(.center [])]), (.center [])]), (.center [(.center [(.center []), (.center [])])])⟩] := rfl
theorem record_7_conditional (line : Shape → ℕ)
    (holes : ∀ h ∈ record_7.holes, h.holds line) :
    Claim.holds line (.next (.center [(.center []), (.center [(.center [])])]) (.center [(.center [(.center []), (.center [])])])) := record_7.sound line holes
#print axioms record_7_conditional

-- nested-order
def record_8 : Proof (.placement (.center [(.center [(.center [(.center [])]), (.center [])])]) (.center [(.center [(.center []), (.center [(.center [])])])])) :=
  (.placement (Placement.trans (Placement.trans (Placement.refl (.center [(.center [(.center [(.center [])]), (.center [])])])) (Placement.inside [] [] (Placement.trans (Placement.refl (.center [(.center [(.center [])]), (.center [])])) (Placement.swap [] (.center [(.center [])]) (.center []) [])))) (Placement.symm (Placement.refl (.center [(.center [(.center []), (.center [(.center [])])])])))))
example : record_8.holes = [] := rfl
theorem record_8_closed (line : Shape → ℕ) :
    Claim.holds line (.placement (.center [(.center [(.center [(.center [])]), (.center [])])]) (.center [(.center [(.center []), (.center [(.center [])])])])) := record_8.closed rfl line
#print axioms record_8_closed
