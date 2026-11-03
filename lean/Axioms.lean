import NTLab

-- `lake env lean Axioms.lean` prints the axioms each headline theorem depends on.
-- Expected for every line: [propext, Classical.choice, Quot.sound]

-- A357559
#print axioms Bala357559.bala_conj1
#print axioms Bala357559.bala_conj4
#print axioms Bala357559.main3
#print axioms Bala357559.main4
#print axioms Bala357559.bala_conj2_m4
#print axioms Bala357559.main5
#print axioms Bala357559.main5_even
#print axioms Bala357559.bala_conj3_m5
#print axioms Bala357559.main6
#print axioms Bala357559.bala_conj2_m6
#print axioms Bala357559.main7
#print axioms Bala357559.main7_even
#print axioms Bala357559.bala_conj3_m7
#print axioms Bala357559.main8
#print axioms Bala357559.bala_conj2_m8

-- A374605 / A374606 (carry-count step and small cases of the transformed identities)
#print axioms NTLab.Bala374605.term_val
#print axioms NTLab.Bala374605.term_padicValRat
#print axioms NTLab.Bala374605.a_eq_rhs_small
#print axioms NTLab.Bala374606.term_valB
#print axioms NTLab.Bala374606.term_padicValRatB
#print axioms NTLab.Bala374606.b_eq_rhsB_small
