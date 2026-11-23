import FTN

/-!
The actual tick.one / tick.next proof fragment used by market rounds020–024,
with a banked theorem citation counted as one proof line. This is a cost model
for certificate construction, not the entire search engine or elapsed seconds.
The ordinary arithmetic tick index has an exact FTN-history reading. Reusing a
banked receipt does not preserve the identification of that index with new work.
-/
namespace Economics.MarketTicks

/-- tick.one proves tick0, tick.next proves the successor. -/
inductive Tick : Nat → Prop
  | one : Tick 0
  | next : Tick n → Tick (n+1)

/-- Each constructor is one emitted proof line, as in the legacy kernel's
certificate format. `cite` uses a previously checked theorem as a single rule. -/
inductive Certificate (bank : Finset Nat) : Nat → Nat → Prop
  | one : Certificate bank 0 1
  | next : Certificate bank n cost → Certificate bank (n+1) (cost+1)
  | cite : n ∈ bank → Certificate bank n 1

theorem every_tick (n : Nat) : Tick n := by
  induction n with
  | zero => exact Tick.one
  | succ n ih => exact Tick.next ih

/-- No truth is acquired by the bank: the citation's endpoint is still a tick. -/
theorem certificate_sound {bank : Finset Nat} {n cost : Nat}
    (_h : Certificate bank n cost) : Tick n := every_tick n

/-- With no bank, unary tick proofs have exactly n+1 emitted lines. -/
theorem empty_bank_exact_cost {n cost : Nat} (h : Certificate ∅ n cost) : cost = n+1 := by
  induction h with
  | one => rfl
  | next h ih => omega
  | cite hn => simp at hn

/-- A concrete positive connection to FTN: n arithmetic ticks are realized by
an allowed Isomorphism history of precisely length n, for every character. -/
theorem ftn_reaches_each_tick {q : Nat} (χ : DirichletCharacter ℂ q) (n : Nat) :
    ∃ history, N.Isomorphism χ history ∧ history.length = n := by
  induction n with
  | zero => exact ⟨[],N.Isomorphism.bigbang,rfl⟩
  | succ n ih =>
    obtain ⟨history,hh,hlen⟩ := ih
    refine ⟨_,N.Isomorphism.next hh,?_⟩
    simp [hlen]

/-- Banking a checked endpoint creates a one-line certificate regardless of
how many unary ticks it denotes. This is the source of the old learner's reuse. -/
theorem banked_endpoint_cost (n : Nat) : Certificate {n} n 1 :=
  Certificate.cite (by simp)

/-- Hence an arithmetic endpoint cannot also be a bank-independent measure of
new certificate work. The positive FTN tick reading above remains valid. -/
theorem no_endpoint_only_certificate_cost :
    ¬ ∃ work : Nat → Nat, ∀ bank : Finset Nat, ∀ n cost : Nat,
      Certificate bank n cost → work n = cost := by
  rintro ⟨work,hw⟩
  have bare : Certificate ∅ 2 3 := Certificate.next (Certificate.next Certificate.one)
  have h3 := hw ∅ 2 3 bare
  have h1 := hw {2} 2 1 (banked_endpoint_cost 2)
  omega

/-- The obstruction already occurs with two fully checked bare tick steps,
not from an unproved mathematical or economic hypothesis. -/
theorem banked_work_differs_from_endpoint :
    Certificate {2} 2 1 ∧ (1 : Nat) ≠ 2+1 := by
  exact ⟨banked_endpoint_cost 2,by decide⟩

#print axioms empty_bank_exact_cost
#print axioms ftn_reaches_each_tick
#print axioms no_endpoint_only_certificate_cost
#print axioms banked_work_differs_from_endpoint

end Economics.MarketTicks
