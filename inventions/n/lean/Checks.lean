import FTN

-- These are proofs about the actual shared definitions, not another implementation.
#print axioms N.Isomorphism
#print axioms N.birth_update
#print axioms N.births_eq_bornBy
#print axioms N.spin_eq_moebius
#print axioms N.tickBirths_eq_births
#print axioms N.tickSpin_eq_spin
#print axioms N.tickForce_eq_walk
#print axioms FTN.seq_grown
#print axioms FTN.distanceEq_iff_grown_eq
#print axioms FTN.hasDerivAt_atom_epsilon_up_grown
#print axioms FTN.hasDerivAt_epsilon_grown

example : N.tickSpin 5 = -1 := by decide
example : N.tickForce 5 = -2 := by decide

-- A concrete obstruction to inferring monotone force energy from unit clocks.
example : N.tickForce 5 ^ 2 > N.tickForce 4 ^ 2 + N.tickSpin 5 ^ 2 := by decide
