prelude
import Kernel

-- I. Balance-Sheet Proofs: Annihilation (`=`), Surplus (`≤`, `≥`, `<`, `>`), Deficit (`≠`, `≰`, `≱`)
2 + 2 = 4
10 - 3 = 7
4 ≤ 9
9 ≥ 4
4 < 9
9 > 4
2 + 2 ≠ 5
9 ≰ 4
4 ≱ 9

-- II. Exact Split (`∣`) & State Multiplication (`*`)
3 ∣ 12
3 * 4 = 12
2 * 3 - 1 * 5 = 1

-- III. Balanced Binary Large-Integer Proofs (O(log₂ n) depth, zero maxRecDepth)
99 + 1 = 100
1000 + 234 = 1234
100000 ≤ 100001
1000000 + 234567 = 1234567
3 ∣ 1000002

-- IV. 3D/4D Hurwitz Spins (`i`, `j`, `k`, `+`, unary & binary `-`, `*`, `conj`, `norm2`)
i * j = k
j * k = i
k * i = j
i * j ≠ -k
0 ≠ i
0 = Spin.zero
i + j - j = i
Spin.norm2 (i * j) = Spin.norm2 k
Spin.norm2 (i * j) = Spin.norm2 i * Spin.norm2 j
Spin.norm2 (Spin.scalar (Signed.pos 25)) = 625
Spin.scalar (Signed.pos 500) = Spin.scalar (Signed.pos 500)
Spin.scalar (Signed.pos 500) ≠ Spin.scalar (Signed.pos 501)

-- V. Named Proofs & Symbolic Zero-Axiom Laws
p_annihilate : 2 + 2 = 4
p_surplus_le : 4 ≤ 9
p_surplus_ge : 9 ≥ 4
p_surplus_lt : 4 < 9
p_surplus_gt : 9 > 4
p_apart      : 2 + 2 ≠ 5
p_deficit    : 9 ≰ 4
p_not_ge     : 4 ≱ 9
p_split      : 3 ∣ 12
p_big_add    : 1000000 + 234567 = 1234567
p_big_le     : 100000 ≤ 100001
p_spin_ijk   : i * j = k
p_spin_neq   : i * j ≠ -k
p_zero_neq_i : 0 ≠ i
p_zero_eq_sp : 0 = Spin.zero
p_spin_norm  : Spin.norm2 (i * j) = Spin.norm2 k
p_spin_n25   : Spin.norm2 (Spin.scalar (Signed.pos 25)) = 625
p_spin_500   : Spin.scalar (Signed.pos 500) = Spin.scalar (Signed.pos 500)
p_spin_500n  : Spin.scalar (Signed.pos 500) ≠ Spin.scalar (Signed.pos 501)

def law_balanceSelf (a : State) : Balanced a a := balanceSelf a
noncomputable def law_addComm (a b : State) : Balanced (State.join a b) (State.join b a) := addComm a b
noncomputable def law_addAssoc (a b c : State) :
    Balanced (State.join (State.join a b) c) (State.join a (State.join b c)) := addAssoc a b c
noncomputable def law_cancelOpposite (a : State) :
    Balanced (State.join a (State.flip a)) State.empty := cancelOpposite a
noncomputable def law_noFreeLunch (inflow outflow : State) (h : Balanced inflow outflow) :
    Balanced (State.join inflow (State.flip outflow)) State.empty := noFreeLunch inflow outflow h
noncomputable def law_spinConjSelf (a : Spin) :
    SpinBalanced (Spin.mul a (Spin.conj a)) (Spin.scalar (Spin.norm2Signed a)) := spinConjSelf a
noncomputable def law_spinNormMul (a b : Spin) :
    Balanced (Spin.norm2 (Spin.mul a b))
             (Signed.mul (Spin.norm2Signed a) (Spin.norm2Signed b)).toState := spinNormMul a b

-- VI. Zero-Axiom Verification Audit (every declaration must report `does not depend on any axioms`)
#print axioms p_annihilate
#print axioms p_surplus_le
#print axioms p_surplus_ge
#print axioms p_surplus_lt
#print axioms p_surplus_gt
#print axioms p_apart
#print axioms p_deficit
#print axioms p_not_ge
#print axioms p_split
#print axioms p_big_add
#print axioms p_big_le
#print axioms p_spin_ijk
#print axioms p_spin_neq
#print axioms p_zero_neq_i
#print axioms p_zero_eq_sp
#print axioms p_spin_norm
#print axioms p_spin_n25
#print axioms p_spin_500
#print axioms p_spin_500n
#print axioms law_balanceSelf
#print axioms law_addComm
#print axioms law_addAssoc
#print axioms law_cancelOpposite
#print axioms law_noFreeLunch
#print axioms law_spinConjSelf
#print axioms law_spinNormMul
